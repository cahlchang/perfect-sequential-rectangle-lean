#!/usr/bin/python3 -I
"""Keep each published Lean invocation intact except for the RSS limit on Linux."""
from hashlib import sha256
import json
import os
from pathlib import Path
import sys

PIN = "d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490"


def adjusted(args):
    if args == ["--version"]:
        return args.copy()
    if (args[:5] != ["-j", "1", "-M", "2600", "-DwarningAsError=true"] or
            args.count("-M") != 1 or ("-o" in args) == ("--run" in args)):
        raise ValueError("unexpected original Lean arguments")
    return [*args[:3], "5300", *args[4:]]


def main():
    binary = Path(os.environ["PSR_COMPILER"]).resolve(strict=True)
    if sys.platform != "linux" or sha256(binary.read_bytes()).hexdigest() != PIN:
        raise ValueError("the official Linux binary is required")
    raw = sys.argv[1:]
    actual = adjusted(raw)
    with Path(os.environ["PSR_RECEIPT"]).open("a", encoding="utf-8") as out:
        print(json.dumps({"input": raw, "args": actual, "lean": str(binary),
                          "cwd": os.getcwd(), "sha256": PIN}), file=out)
    os.execv(binary, [str(binary), *actual])


if __name__ == "__main__":
    main()
