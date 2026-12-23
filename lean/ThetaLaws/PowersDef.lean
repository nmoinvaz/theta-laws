/-!
# Law (180): definitions of the finite checks

The recipe of a line `(n', m, v, A₀, w)`, the tables `t177`, `t178`, `t158`, `t19` and `t182`, the tests `lineOk`,
`line183Ok` and `membersOk`, and their sums over the lines. `Powers.lean` states the checks; they are in the files
named there and in `docs/lean-2.md`.
-/

namespace ThetaLaws.Powers

/-- the first `x < k` with `p x`, or `k` -/
def first (k : Nat) (p : Nat → Bool) : Nat := ((List.range k).find? p).getD k

/-- `n'`, `m`, `v`, `A₀ = r + cm·k` with `k < m` and `A₀v + B(u) ≡ 0 (mod m)`, and `w ≡ v⁻¹ (mod m)` -/
def recipe (N cm r : Nat) (B : Nat → Int) (u : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let n' := Nat.gcd (u - 1) N
  let m := N / n'
  let v := (u - 1) / n'
  let a := r + cm * first m fun k => (((r + cm * k) * v : Int) + B u) % m == 0
  let w := first m fun w => (v * w) % m == 1 % m
  (n', m, v, a, w)

/-- the recipe's hypotheses and the congruence `key` at the line of `u` -/
def lineOk (N cm r : Nat) (B : Nat → Int) (key : Nat → Nat → Nat → Nat → Int) (u : Nat) : Bool :=
  let (n', m, v, a, w) := recipe N cm r B u
  n' * m == N && n' * v + 1 == u && a < r + cm * m && Nat.gcd v m == 1 && (v * w) % m == 1 % m && key n' m a w % m == 0

/-- `lineOk` at every unit `u` mod `N` -/
def allLines (N cm r : Nat) (B : Nat → Int) (key : Nat → Nat → Nat → Nat → Int) : Bool :=
  (List.range N).all fun u => Nat.gcd (u + 1) N != 1 || lineOk N cm r B key (u + 1)

/-- `allLines` at the unit `i + 1` -/
def lineAt (N cm r : Nat) (B : Nat → Int) (key : Nat → Nat → Nat → Nat → Int) (i : Nat) : Bool :=
  Nat.gcd (i + 1) N != 1 || lineOk N cm r B key (i + 1)

theorem allLines_of {N cm r : Nat} {B : Nat → Int} {key : Nat → Nat → Nat → Nat → Int}
    (h : ∀ i, i < N → lineAt N cm r B key i = true) : allLines N cm r B key = true := by
  unfold allLines
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  exact h i hi

/-- `(d, N, b)` over the inert fields, `b` odd with `b² ≡ -d (mod 4N²)` -/
def t177 : List (Nat × Nat × Nat) := [(11, 9, 31), (11, 27, 1003), (11, 25, 817), (19, 25, 691), (19, 49, 325),
  (43, 121, 23695)]

/-- `(D, N, b)` over `ℚ(i)` (`D = 1`, `b` of both parities) and `ℚ(√-2)` (`D = 2`), `b² ≡ -D (mod N²)` -/
def t178 : List (Nat × Nat) := [(25, 807), (25, 182), (125, 14557), (125, 30182), (169, 239), (169, 28800)]
def t158 : List (Nat × Nat) := [(9, 103), (27, 1237), (81, 2695), (121, 1917)]

/-- `(N, b, y)` over `ℚ(√-3)`, `b` odd with `b² ≡ -3 (mod 4N²)` and `y = (b - 1)/2 mod N` -/
def t19 : List (Nat × Nat × Nat) := [(49, 2095, 18), (169, 15255, 22), (343, 165363, 18)]

/-- `(N, b, b₃)` over `ℚ(√-3)` for (182): `b₃ ≡ 3 (mod 6)`, `b₃ ≡ b (mod N²)`, `ℓ = b₃/3` odd with
`3ℓ² + 1 ≡ 0 (mod 4N²)` -/
def t182 : List (Int × Int × Int) := [(49, 2095, 6897), (169, 15255, 15255), (343, 165363, 165363)]

/-- the hypotheses of `class183`, `phase183` and `phase183v` at the line of `u`, with `A₉ ≡ A₀ (mod m)` and
`A₉ ≡ 5n' (mod 9)` -/
def line183Ok (N b y : Nat) (u : Nat) : Bool :=
  let (n', m, v, a, w) := recipe N 3 2 (fun u => (u * y : Int) - y * y) u
  let a9 := a + m * first 9 fun k => ((a + m * k : Int) - 5 * n') % 9 == 0
  let h : Int := 2 * w + n'
  n' * m == N && n' * v + 1 == u && a < 2 + 3 * m && Nat.gcd v m == 1 && (v * w) % m == 1 % m &&
    m % 6 == 1 && n' % 6 == 1 && a % 3 == 2 && a9 < a + 9 * m &&
    (h * b - (2 * a - n')) % m == 0 && ((2 * a9 : Int) - n') % 9 == 0 && (h * b - (2 * a9 - n')) % m == 0

/-- at `N`, `b' ≡ 3 (mod 6)` with `b'² ≡ -3 (mod 4N²)`, `W = (b' - 1)/2 mod N`, `y = W² mod N`, and `line183Ok` at
every line -/
def ok183 (N b W y : Nat) : Bool :=
  b % 6 == 3 && (b * b + 3) % (4 * N * N) == 0 && W == (b - 1) / 2 % N && (W * W + W + 1) % N == 0 &&
    y == W * W % N && (List.range N).all fun u => Nat.gcd (u + 1) N != 1 || line183Ok N b y (u + 1)

/-- `ok183` at the unit `i + 1` -/
def line183At (N b y i : Nat) : Bool := Nat.gcd (i + 1) N != 1 || line183Ok N b y (i + 1)

theorem ok183_of {N b W y : Nat}
    (hp : (b % 6 == 3 && (b * b + 3) % (4 * N * N) == 0 && W == (b - 1) / 2 % N && (W * W + W + 1) % N == 0 &&
      y == W * W % N) = true)
    (h : ∀ i, i < N → line183At N b y i = true) : ok183 N b W y = true := by
  unfold ok183
  rw [hp, Bool.true_and, List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  exact h i hi

/-- the line set `{a + cθ : a(1 - u) ≡ cB(u) (mod N)}` and the lattice `mℤ + (A₀ + n'θ)ℤ` agree over a period -/
def membersOk (N cm r : Nat) (B : Nat → Int) (u : Nat) : Bool :=
  let (n', m, _, a₀, _) := recipe N cm r B u
  (List.range N).all fun a => (List.range N).all fun c =>
    (((a : Int) * (1 - u) - c * B u) % N == 0) ==
      (c % n' == 0 && ((a : Int) - (c / n' : Nat) * a₀) % m == 0)

end ThetaLaws.Powers
