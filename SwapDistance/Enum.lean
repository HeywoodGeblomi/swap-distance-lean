/-
Reusable finite enumerations for exhaustive tests (`Test/GateDiff.lean`).

Everything here is computable plain data: rankings and keys are `Array ℕ`, 0-indexed, in
one-line notation.

* `permsLex n`: every ranking of `n` items, in lexicographic order of the one-line array
  (`#[0, 1, …, n-1]` first, `#[n-1, …, 0]` last); `n!` arrays.
* `weakOrders n B`: every key `f : Fin n → ℕ` onto `{0, …, k-1}` with `1 ≤ k ≤ B` blocks
  (for `n = 0`, just the empty key). A gate only reads `f` through the comparisons
  `f i < f j`, `f i = f j`, and each such comparison pattern (a weak order, i.e. an ordered
  set partition) has exactly one onto representative, so `weakOrders n n` lists every
  weak order once, `Fubini n` many. Order: by number of blocks `k`, then lexicographic.
* `toPerm? n a`: the `Equiv.Perm (Fin n)` with `σ i = a[i]`, if `a` is a ranking.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Inv
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace SwapDistance.Enum

/-- Rankings of the items in `l` (ascending), lexicographically; `fuel` is `l.length`. -/
def lexPermsAux : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, l => l.flatMap fun x => (lexPermsAux k (l.erase x)).map (x :: ·)

/-- All `n!` one-line rankings of `0, …, n-1`, in lexicographic order. -/
def permsLex (n : ℕ) : Array (Array ℕ) :=
  ((lexPermsAux n (List.range n)).map List.toArray).toArray

/-- Sequences of length `fuel + |acc|` over `0..k-1` that use every value, lexicographic;
the branch is dropped as soon as the remaining positions cannot cover the missing values. -/
def ontoAux (k : ℕ) : ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, mask, acc => if (List.range k).all (mask.testBit ·) then [acc.reverse] else []
  | m + 1, mask, acc =>
    (List.range k).flatMap fun v =>
      let mask' := mask ||| (1 <<< v)
      if k - (List.range k).countP (mask'.testBit ·) ≤ m then ontoAux k m mask' (v :: acc)
      else []

/-- Keys of length `n` onto exactly `{0, …, k-1}`, lexicographically. -/
def ontoKeys (n k : ℕ) : Array (Array ℕ) :=
  ((ontoAux k n 0 []).map List.toArray).toArray

/-- Every weak order on `n` items with at most `B` blocks, as its onto key (see above). -/
def weakOrders (n B : ℕ) : Array (Array ℕ) :=
  if n = 0 then #[#[]]
  else ((List.range (min n B)).map fun k => ontoKeys n (k + 1)).foldl (· ++ ·) #[]

/-- `[a(0), …, a(n)]` for the ordered Bell (Fubini) numbers, by the recurrence
`a(m) = Σ_{k=1}^m C(m,k) a(m-k)`; an independent count of `weakOrders n n`. -/
def fubiniList : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let l := fubiniList n
    l ++ [((List.range (n + 1)).map fun i => Nat.choose (n + 1) (i + 1) * l[n - i]!).sum]

/-- The ordered Bell number `a(n)`: the number of weak orders on `n` items. -/
def fubini (n : ℕ) : ℕ := (fubiniList n).getD n 0

/-- The ranking `σ` with `σ i = a[i]`, when `a` is a one-line ranking of `0, …, n-1`.
The inverse is read off an inverse array, so `σ.symm` is a table lookup (the generic
`Fintype.bijInv` inverse is a search and makes exhaustive tests several times slower); the two
inverse laws are checked by `decide`, and a malformed array gives `none`. -/
def toPerm? (n : ℕ) (a : Array ℕ) : Option (Equiv.Perm (Fin n)) :=
  let f : Fin n → Fin n := fun i => if h : a[i.val]! < n then ⟨a[i.val]!, h⟩ else i
  let inv : Array ℕ := (List.range n).toArray.map fun j => ((List.range n).find? fun i => a[i]! == j).getD 0
  let g : Fin n → Fin n := fun j => if h : inv[j.val]! < n then ⟨inv[j.val]!, h⟩ else j
  if h1 : Function.LeftInverse g f then
    if h2 : Function.RightInverse g f then some ⟨f, g, h1, h2⟩ else none
  else none

end SwapDistance.Enum
