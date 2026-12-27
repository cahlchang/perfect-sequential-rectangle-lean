# PSR-68　実際に担当が変わる交換

## 検査する命題

[Effective.lean](Effective.lean) の `PSR.rectangle_with_effective_transfers` が最終定理です。

$$
m=2^{1\,000\,000},\quad n=3m^2,\quad W=m(n+1),\quad 2H=m(2n+1).
$$

辺長1から $n$ までの正方形を各1枚、一つの長方形に敷き詰めます。各正方形の左下は整数座標です。全て枠内に収まり、内部は互いに交わらず、境界を含む実数の長方形全体が被覆されます。

同じ配置について、全ての交換指示をその出現ごとに検査します。交換の前後で担当が入れ替わった単位マスを、順方向と逆方向で別々に数えます。

- 二方向の差は要求された符号付き面積と一致します。正なら順方向、負なら逆方向に少なくとも1マスの移動があります。
- 差が0の指示では、両側の矩形の座標リストを元のまま残します。実際に担当の変わるマスがあることと、要求された差が0でないことが同値です。
- 全ての指示と両方向を合わせて、一つのマスが数えられるのは高々1回です。隣接する段の間に正の交換が少なくとも1件あります。任意の部分集合の交換が完了した時点で、正の寸法の各片は枠内にあり、重なりも穴もありません。

`Base` が元の証明一式です。追加証明は、内訳の個々の補助項にまで正の面積差を要求しません。判定の単位は二つの担当の間の交換指示です。元の存在証明の選択結果との座標ごとの一致も、全座標の列挙も要求しません。

## ローカルでの再検査

ZIP を新しい空のフォルダーに展開し、その直下で Python 3.10 以降と Lean 4.37.1 を使います。`--lean` の引数には Lean 本体の絶対パスを指定してください。外部通信も追加ライブラリも不要です。検査用のファイルを `Base/objects` と `extra-objects` に作成します。

```text
python -I -B -S -X utf8 verify_all.py --sources
python -I -B -S -X utf8 verify_all.py --lean /absolute/path/to/lean
```

最初のコマンドは数表とハッシュの検査だけです。二つ目は、元の201ファイルを再構築してカーネルで再検査した後、その環境に追加定理をコンパイルし、新しい宣言もカーネルへ送り直します。終了コード0、元の `ReplayOK files=201 goals=12` と `kernelReplay=True`、続く `ReplayOK files=1 goals=3` と末尾の `Verified extension` を確認してください。検査には同じ Lean のカーネルを使います。

## The tiling with effective transfers

Start with `PSR.rectangle_with_effective_transfers` in [Effective.lean](Effective.lean). It includes the same dimensions, full coverage by closed squares and disjoint interiors as the theorem in [Base/RealRectangle.lean](Base/RealRectangle.lean). The coordinate functions are fixed before quantifying over real points. In addition, for every order of signed area $z$, some unit cell changes sides if and only if $z\ne0$. An order of value zero keeps the original lists of rectangles on both sides. Signs specify the direction of net movement. Across all orders, each cell changes sides at most once. At least one exchange between adjacent levels has positive signed area. A bookkeeping list can still contain zero entries, and intermediate arithmetic terms can vanish.

Use the commands above in a fresh directory with the absolute path of the official Lean 4.37.1 executable. The first command checks source integrity and numerical input only. The second rebuilds and replays the base, then compiles and replays the extension. Look for both replay counts and the final `Verified extension` with exit code zero. The base and extension use the same Lean kernel. See [the base notes](Base/About.md) for the logical assumptions, data sources and scope. This proves the existence of a tiling. It makes no claim of minimality, external review, priority or prize acceptance.
