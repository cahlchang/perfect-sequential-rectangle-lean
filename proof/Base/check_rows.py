"""Verify the bundled cut table against the numerical Lean declarations.

Run this file from the directory containing cuts.txt and the 45 data modules.
This is a data cross-check. The Lean files carry the mathematical proof.
"""

from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import re
import sys
from typing import NamedTuple

CUTS_SHA256 = "151f48016faba832ac43b2b86d84670411cd0d04213873ec9a661badfa30d5e7"
LEAN_SHA256 = "a15a96afb56eb47ae3a3563cd0383b4a90f41a707fe641402e3dbc6275861c18"

GROUPS = "ABC"
REGULAR_STARTS = range(1, 31, 5)
END_STARTS = range(0, 90, 10)
SOURCE_NAMES = sorted(
    [f"Regular{g}{i:02}.lean" for g in GROUPS for i in REGULAR_STARTS]
    + [f"End{g}{i:02}.lean" for g in GROUPS for i in END_STARTS]
)
SOURCE_NAME = re.compile(r"(?:Regular|End)[ABC][0-9]{2}\.lean")
DECLARATION = re.compile(r"^def ([A-Za-z0-9_]+)\b", re.M)
REGULAR = re.compile(
    r"^def (regular[ABC][0-9]{2}) : Row ([0-9]+) ([0-9]+) ([0-9]+) :=\s+"
    r"rowOf\s*\[([^\]]*)\](?=\s+rfl\b)",
    re.M,
)
END_PART = re.compile(
    r"^def (end[ABC][0-9]{2}part[0-9]+) : Batch ([0-9]+) base([ABC]) :=\s+"
    r"batchOf ([0-9]+)\s*\[([^\]]*)\](?=\s+rfl\b)",
    re.M,
)
END_JOIN = re.compile(
    r"^def (end[ABC][0-9]{2}) : Batch ([0-9]+) base([ABC]) := ([^\r\n]+)$",
    re.M,
)
PAIR = re.compile(r"\(\s*([0-9]+)\s*,\s*([0-9]+)\s*\)")
TRIPLE = re.compile(r"\(\s*([0-9]+)\s*,\s*([0-9]+)\s*,\s*([0-9]+)\s*\)")
CUT_ROW = re.compile(r"([RE]) ([0-9]+) ([0-9]+) ([0-9]+) ([0-9]+) ([0-9]+) ([0-9]+) (-|[0-7]+)")


class CheckError(ValueError):
    """Input does not match the bundled cut data."""


class Cut(NamedTuple):
    kind: str
    group: int
    level: int
    slot: int
    prime: int
    cut: int
    children: int
    rows: str


def require(condition, description):
    if not condition:
        raise CheckError(description)


def tuple_values(pattern, body, location):
    matches = list(pattern.finditer(body))
    require(bool(matches), f"{location}: no numerical rows")
    end = 0
    for index, match in enumerate(matches):
        require(body[end:match.start()].strip() == ("," if index else ""),
                f"{location}: malformed tuple list")
        end = match.end()
    require(not body[end:].strip(), f"{location}: text after tuple list")
    return [tuple(map(int, match.groups())) for match in matches]


def is_prime(number):
    if number < 2:
        return False
    if number % 2 == 0:
        return number == 2
    return all(number % divisor for divisor in range(3, isqrt(number) + 1, 2))


def child_count(prime, cut, limit, location):
    other = prime - cut
    require(524288 < prime < 786433 and is_prime(prime), f"{location}: invalid prime")
    require(0 < cut < other < 524288 and gcd(cut, other) == 1, f"{location}: invalid cut")
    count = 2
    dividend, divisor = other, cut
    while divisor:
        quotient, remainder = divmod(dividend, divisor)
        count += 2 * quotient
        require(count <= limit, f"{location}: too many children")
        dividend, divisor = divisor, remainder
    return count


def decode_rows(code, count, location):
    """Take one low three-bit digit per child, even after the code becomes zero."""
    require(code >= 0 and count >= 0, f"{location}: invalid row code or child count")
    digits = []
    for _ in range(count):
        code, digit = divmod(code, 8)
        digits.append(str(digit))
    require(code == 0, f"{location}: row code exceeds the child count")
    return "".join(digits)


def read_cuts(data):
    lines = data.decode("ascii").splitlines()
    require(bool(lines) and lines[0] == "kind group level slot prime a count rows",
            "cuts.txt: invalid header")
    cuts = []
    for line_number, line in enumerate(lines[1:], 2):
        match = CUT_ROW.fullmatch(line)
        require(match is not None, f"cuts.txt line {line_number}: malformed row")
        kind, group, level, slot, prime, cut, count, rows = match.groups()
        count = int(count)
        require(rows == "-" if kind == "R" else len(rows) == count and rows != "-",
                f"cuts.txt line {line_number}: inconsistent row code")
        cuts.append(Cut(kind, int(group), int(level), int(slot), int(prime), int(cut), count, rows))
    return cuts


def read_regular(sources):
    previous = 527753
    for group, tag in enumerate(GROUPS, 1):
        for start in REGULAR_STARTS:
            filename = f"Regular{tag}{start:02}.lean"
            text = sources[filename].decode("ascii")
            names = [f"regular{tag}{i:02}" for i in range(start, start + 5)]
            require(DECLARATION.findall(text) == names, f"{filename}: unexpected declarations")
            declarations = list(REGULAR.finditer(text))
            require([m[1] for m in declarations] == names, f"{filename}: malformed declarations")
            for level, declaration in enumerate(declarations, start):
                name, size, low, high, body = declaration.groups()
                rows = tuple_values(PAIR, body, name)
                expected = 1 if level == 1 else 90
                require(int(size) == len(rows) == expected and int(low) == previous,
                        f"{name}: wrong size or lower prime boundary")
                for slot, (prime, cut) in enumerate(rows, 1):
                    location = f"{name}, slot {slot}"
                    require(previous < prime, f"{location}: regular primes are out of order")
                    count = child_count(prime, cut, 90, location)
                    yield Cut("R", group, level, slot, prime, cut, count, "-")
                    previous = prime
                require(int(high) == previous, f"{name}: wrong upper prime boundary")


def read_ends(sources):
    for group, tag in enumerate(GROUPS, 1):
        for start in END_STARTS:
            filename = f"End{tag}{start:02}.lean"
            text = sources[filename].decode("ascii")
            batch = f"end{tag}{start:02}"
            names = [f"{batch}part{i}" for i in range(10)]
            require(DECLARATION.findall(text) == [*names, batch],
                    f"{filename}: unexpected declarations")
            parts = list(END_PART.finditer(text))
            require([m[1] for m in parts] == names, f"{filename}: malformed parts")
            joined = names[0]
            for part in names[1:]:
                joined = f"({joined}.join {part})"
            require(END_JOIN.findall(text) == [(batch, "10", tag, joined)],
                    f"{filename}: wrong joined order or group")
            for slot, part in enumerate(parts, start + 1):
                name, size, base, offset, body = part.groups()
                rows = tuple_values(TRIPLE, body, name)
                require(size == "1" and len(rows) == 1 and base == tag and int(offset) == group - 1,
                        f"{name}: wrong declared size or group")
                prime, cut, code = rows[0]
                count = child_count(prime, cut, 160, name)
                yield Cut("E", group, 31, slot, prime, cut, count, decode_rows(code, count, name))


def compare_rows(cuts, sources):
    """Compare independently decoded data after format and arithmetic checks."""
    actual = read_cuts(cuts)
    regular = list(read_regular(sources))
    terminal = list(read_ends(sources))
    expected = regular + terminal
    require((len(regular), len(terminal), len(actual)) == (7833, 270, 8103),
            "wrong number of regular, terminal, or table rows")
    require(len({row.prime for row in expected}) == len(expected),
            "a prime is used at more than one position")
    for line, (table, lean) in enumerate(zip(actual, expected, strict=True), 2):
        if table != lean:
            field = next(name for name in Cut._fields if getattr(table, name) != getattr(lean, name))
            raise CheckError(f"cuts.txt line {line}: {field} differs from Lean")
    children = sum(row.children for row in expected)
    require(children == 573816, "wrong total number of children")
    return len(regular), len(terminal), children


def source_digest(sources):
    """Hash the sorted concatenation of each ASCII name, NUL, and binary SHA-256."""
    require(set(sources) == set(SOURCE_NAMES), "unexpected set of Lean data modules")
    digest = sha256()
    for name in SOURCE_NAMES:
        digest.update(name.encode("ascii") + b"\0" + sha256(sources[name]).digest())
    return digest.hexdigest()


def corruption_checks(cuts, sources):
    """Exercise a changed count, a changed final digit, and an overlong code in memory."""
    compare_rows(cuts, sources)

    def rejected(edited_cuts, edited_sources, expected):
        try:
            compare_rows(edited_cuts, edited_sources)
        except CheckError as error:
            require(expected in str(error), f"corruption test hit an unexpected check: {error}")
        else:
            raise CheckError(f"corruption was not detected: {expected}")

    require(decode_rows(8, 4, "zero-padding test") == "0100", "lost trailing zero digits")
    lines = cuts.splitlines(keepends=True)
    changed = lines.copy()
    fields = changed[1].split()
    fields[6] = str(int(fields[6]) + 2).encode("ascii")
    changed[1] = b" ".join(fields) + b"\n"
    rejected(b"".join(changed), sources, "children differs")

    changed = lines.copy()
    end = next(i for i, line in enumerate(changed) if line.startswith(b"E "))
    fields = changed[end].split()
    fields[7] = fields[7][:-1] + (b"0" if fields[7][-1:] != b"0" else b"1")
    changed[end] = b" ".join(fields) + b"\n"
    rejected(b"".join(changed), sources, "rows differs")

    edited = dict(sources)
    name = "EndA00.lean"
    text = edited[name].decode("ascii")
    match = TRIPLE.search(text)
    prime, cut, code = map(int, match.groups())
    count = child_count(prime, cut, 160, "overlong code test")
    start, end = match.span(3)
    text = text[:start] + str(code + (1 << (3 * count))) + text[end:]
    edited[name] = text.encode("ascii")
    rejected(cuts, edited, "row code exceeds the child count")


def main():
    try:
        require(len(sys.argv) == 1, "usage: python -I -B -S -X utf8 check_rows.py")
        found = {p.name for p in Path(".").iterdir() if SOURCE_NAME.fullmatch(p.name)}
        require(found == set(SOURCE_NAMES), "unexpected set of Lean data modules")
        cuts = Path("cuts.txt").read_bytes()
        cuts_hash = sha256(cuts).hexdigest()
        require(cuts_hash == CUTS_SHA256, "cuts.txt SHA-256 mismatch")
        sources = {name: Path(name).read_bytes() for name in SOURCE_NAMES}
        lean_hash = source_digest(sources)
        require(lean_hash == LEAN_SHA256, "Lean data modules SHA-256 mismatch")
        regular, terminal, children = compare_rows(cuts, sources)
        print(f"Verified {regular + terminal} rows ({regular} regular, {terminal} terminal), "
              f"{children} children. Table SHA-256 {cuts_hash}. Lean SHA-256 {lean_hash}")
    except (OSError, ValueError) as error:
        print(f"Verification failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
