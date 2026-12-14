/-
Exhaustive differential test of `SwapDistance.gate` against an independent specification,
for every number of items `n ≤ 8`.

    lake exe gate_diff_test                 -- run all checks (exit code 1 on any mismatch)
    lake exe gate_diff_test --max-n 6       -- the same, for n ≤ 6 only
    lake exe gate_diff_test --fixtures      -- print the same cases with Lean's answers, one per line
    lake exe gate_diff_test --fixtures --shard s/k   -- only rankings number i with i % k = s

Encoding: a ranking is `σ : Equiv.Perm (Fin n)`, 0-indexed, one-line notation (position `i`
holds item `σ i`); `gate f σ = σ * Tuple.sort (f ∘ σ)` and `d(σ, T_f) = |crossInv f σ|`
(`SwapDistance/Gated.lean`). Rankings are enumerated in lexicographic order
(`SwapDistance.Enum.permsLex`).

## Independent specification (plain `Array ℕ`, no Mathlib sorting)

For a ranking `σ` and key `k` (item ↦ block), `specGate σ k` lists, for each key value in
increasing order, the items of `σ` with that key *in σ's order* (a bucket pass, not a comparison
sort). `specCross σ k` counts position pairs `i < j` with `k σ[j] < k σ[i]`. Every case is
checked for
 1. `gate f σ` equals `specGate σ k` (as a one-line array);
 2. the result is a ranking, `k`-monotone, and stable (ties keep σ's order);
 3. `kdist σ (gate f σ) = |crossInv f σ| = specCross σ k`, and the Kendall distance recounted
    directly between the two arrays equals it.
For `n ≤ 5`, additionally, by brute force over all `n!` targets: the monotone rankings nearest
to σ in Kendall distance (= adjacent-swap distance, `kdist_swapDistance`) are exactly
`{gate f σ}`, at distance `|crossInv f σ|`; and a second order type (`ℤ`, keys `3k - 7`)
gives the same gate.

## Key family and why it is enough

`gate f σ` and `crossInv f σ` read `f` only through the comparisons `f i < f j`, `f i = f j`.
Each comparison pattern is a weak order, and each weak order has exactly one *onto* key
`f : Fin n → Fin k`, so "all onto keys" = "all weak orders" = every behaviour of `gate`.
Their number is the Fubini number (1, 1, 3, 13, 75, 541, 4683, 47293, 545835), checked here
against an independent recurrence. The product with all `n!` rankings is too large for
`n = 7, 8` (2.4e8, 2.2e10 pairs), so:

* group A: every ranking × every weak order with at most `B(n)` blocks, `B(n) = n` for
  `n ≤ 6` (so *everything* for `n ≤ 6`), `B(7) = 3`, `B(8) = 2`. The few-block keys are the
  tie-heavy ones (large blocks, where stability matters), and they are crossed with all
  rankings, so all `40320` rankings meet every two-block key at `n = 8`;
* group B (`n = 7, 8`): every weak order (any number of blocks, including all `n!` strict
  keys) × 8 rankings spread over the lexicographic order (ranks `t(n!-1)/7`, `t = 0..7`,
  so the identity and the reverse included).
-/

import SwapDistance.Gated
import SwapDistance.Enum

open SwapDistance SwapDistance.Enum

/-! ### Independent specification -/

/-- Stable bucket pass: for each key value ascending, the items of `σ` with that key. -/
def specGate (σ k : Array ℕ) : Array ℕ :=
  let vals := (k.toList.eraseDups.mergeSort (· ≤ ·))
  (vals.flatMap fun v => σ.toList.filter fun x => k[x]! == v).toArray

/-- Position pairs `i < j` of `σ` with `k σ[j] < k σ[i]`. -/
def specCross (σ k : Array ℕ) : ℕ := Id.run do
  let mut c := 0
  for i in [0:σ.size] do
    for j in [i+1:σ.size] do
      if k[σ[j]!]! < k[σ[i]!]! then c := c + 1
  return c

/-- Kendall distance recounted from positions: item pairs ordered differently. -/
def specKendall (σ τ : Array ℕ) : ℕ := Id.run do
  let n := σ.size
  let mut ps : Array ℕ := Array.replicate n 0
  let mut pt : Array ℕ := Array.replicate n 0
  for i in [0:n] do
    ps := ps.set! σ[i]! i
    pt := pt.set! τ[i]! i
  let mut c := 0
  for u in [0:n] do
    for v in [u+1:n] do
      if (ps[u]! < ps[v]!) != (pt[u]! < pt[v]!) then c := c + 1
  return c

def isMonotone (τ k : Array ℕ) : Bool :=
  (List.range (τ.size - 1)).all fun i => k[τ[i]!]! ≤ k[τ[i+1]!]!

/-- Ties keep `σ`'s order: equal-key items appear in the same relative order in `σ` and `τ`. -/
def isStable (σ τ k : Array ℕ) : Bool := Id.run do
  let n := σ.size
  let mut ps : Array ℕ := Array.replicate n 0
  for i in [0:n] do ps := ps.set! σ[i]! i
  for i in [0:n] do
    for j in [i+1:n] do
      if k[τ[i]!]! == k[τ[j]!]! && ps[τ[j]!]! < ps[τ[i]!]! then return false
  return true

def isRanking (n : ℕ) (τ : Array ℕ) : Bool :=
  τ.size == n && (List.range n).all fun x => τ.contains x

/-! ### The family -/

def maxBlocks (n : ℕ) : ℕ := if n ≤ 6 then n else if n = 7 then 3 else 2

def sampleRanks (total : ℕ) : List ℕ :=
  ((List.range 8).map fun t => t * (total - 1) / 7).eraseDups

/-- The `(rankings, keys)` blocks that make up the family for `n` items. -/
def groups (n : ℕ) : List (Array (Array ℕ) × Array (Array ℕ)) :=
  let perms := permsLex n
  let a := (perms, weakOrders n (maxBlocks n))
  if n ≤ 6 then [a]
  else [a, (((sampleRanks perms.size).map fun r => perms[r]!).toArray, weakOrders n n)]

def mkPerm (n : ℕ) (sa : Array ℕ) : IO (Equiv.Perm (Fin n)) :=
  match toPerm? n sa with
  | some σ => pure σ
  | none => throw (IO.userError s!"not a ranking: {sa}")

/-- Run `body` on every case of the family, spread over the available cores in tasks of about
`20000` cases. The first failure is rethrown. -/
def forEachCase (n : ℕ) (body : Array ℕ → Equiv.Perm (Fin n) → Array ℕ → IO Unit) : IO Unit := do
  let unit := 20000
  let mut tasks : Array (Task (Except IO.Error Unit)) := #[]
  for (sigs, keys) in groups n do
    let kc := max 1 (min keys.size unit)
    let sc := max 1 (unit / kc)
    for c in [0:(sigs.size + sc - 1) / sc] do
      let part := sigs.extract (c * sc) ((c + 1) * sc)
      for d in [0:(keys.size + kc - 1) / kc] do
        let kpart := keys.extract (d * kc) ((d + 1) * kc)
        tasks := tasks.push (← IO.asTask do
          for sa in part do
            let σ ← mkPerm n sa
            for ka in kpart do body sa σ ka)
  for t in tasks do
    match ← IO.wait t with
    | .ok _ => pure ()
    | .error e => throw e

/-- Serial walk of one shard (`σ` number `i` in each block, `i % k = s`), for fixtures. -/
def forEachCaseShard (n s k : ℕ) (body : Array ℕ → Equiv.Perm (Fin n) → Array ℕ → IO Unit) :
    IO Unit := do
  for (sigs, keys) in groups n do
    for i in [0:sigs.size] do
      if i % k == s then
        let sa := sigs[i]!
        let σ ← mkPerm n sa
        for ka in keys do body sa σ ka

/-! ### Lean side of one case -/

def leanKey (n : ℕ) (ka : Array ℕ) : Fin n → ℕ := fun i => ka[i.val]!

def leanGate (n : ℕ) (σ : Equiv.Perm (Fin n)) (ka : Array ℕ) : Array ℕ :=
  let g := gate (leanKey n ka) σ
  (List.finRange n).toArray.map fun i => (g i).val

def leanCross (n : ℕ) (σ : Equiv.Perm (Fin n)) (ka : Array ℕ) : ℕ :=
  (crossInv (leanKey n ka) σ).card

def leanKdist (n : ℕ) (σ : Equiv.Perm (Fin n)) (ka : Array ℕ) : ℕ :=
  kdist σ (gate (leanKey n ka) σ)

def fail {α} (msg : String) : IO α := throw (IO.userError msg)

def checkCase (n : ℕ) (sa : Array ℕ) (σ : Equiv.Perm (Fin n)) (ka : Array ℕ) : IO Unit := do
  let ctx := s!"n={n} σ={sa} key={ka}"
  let out := leanGate n σ ka
  let cross := leanCross n σ ka
  unless out == specGate sa ka do fail s!"{ctx}: gate {out} ≠ spec {specGate sa ka}"
  unless isRanking n out do fail s!"{ctx}: gate {out} is not a ranking"
  unless isMonotone out ka do fail s!"{ctx}: gate {out} is not monotone"
  unless isStable sa out ka do fail s!"{ctx}: gate {out} is not stable"
  unless cross == specCross sa ka do fail s!"{ctx}: |crossInv| {cross} ≠ spec {specCross sa ka}"
  unless leanKdist n σ ka == cross do fail s!"{ctx}: kdist {leanKdist n σ ka} ≠ |crossInv| {cross}"
  unless specKendall sa out == cross do fail s!"{ctx}: recounted Kendall ≠ |crossInv| {cross}"

/-- For small `n`: brute force over all targets, and a second order type. -/
def checkBrute (n : ℕ) (all : Array (Array ℕ)) (sa : Array ℕ) (σ : Equiv.Perm (Fin n))
    (ka : Array ℕ) : IO Unit := do
  let ctx := s!"n={n} σ={sa} key={ka}"
  let out := leanGate n σ ka
  let mut best := n * n
  let mut argmins : List (Array ℕ) := []
  for τ in all do
    if isMonotone τ ka then
      let d := specKendall sa τ
      if d < best then best := d; argmins := [τ]
      else if d == best then argmins := τ :: argmins
  unless argmins == [out] do fail s!"{ctx}: nearest monotone rankings {argmins} ≠ [{out}]"
  unless best == leanCross n σ ka do fail s!"{ctx}: min distance {best} ≠ |crossInv|"
  let fz : Fin n → ℤ := fun i => 3 * (ka[i.val]! : ℤ) - 7
  let outZ := (List.finRange n).toArray.map fun i => (gate fz σ i).val
  unless outZ == out do fail s!"{ctx}: gate with ℤ keys {outZ} ≠ {out}"
  unless (crossInv fz σ).card == leanCross n σ ka do fail s!"{ctx}: ℤ-key crossInv differs"

def digits (a : Array ℕ) : String := String.join (a.toList.map toString)

/-- One fixture line: `n;σ;key;gate;crossInv`, arrays as digit strings (all entries < 10). -/
def fixtureLine (n : ℕ) (sa : Array ℕ) (σ : Equiv.Perm (Fin n)) (ka : Array ℕ) : String :=
  s!"{n};{digits sa};{digits ka};{digits (leanGate n σ ka)};{leanCross n σ ka}\n"

def casesIn (n : ℕ) : ℕ := (groups n).foldl (fun s (p, k) => s + p.size * k.size) 0

/-- The checks themselves must reject wrong answers: a tie-reversing "sort" and an off-by-one. -/
def negativeControls : IO Unit := do
  let σ := #[0, 1, 2]
  let k := #[0, 0, 0]
  unless specGate σ k == #[0, 1, 2] do fail "control: spec gate of an all-tie key must be σ"
  unless isMonotone #[2, 1, 0] k && !isStable σ #[2, 1, 0] k do
    fail "control: a tie-reversing output must be monotone but not stable"
  unless !isMonotone #[1, 0, 2] #[0, 1, 0] do fail "control: #[1,0,2] is not monotone for key 010"
  unless specGate #[2, 0, 1] #[1, 0, 1] == #[1, 2, 0] do fail "control: spec gate 201 / 101"
  unless specCross #[2, 0, 1] #[1, 0, 1] == 2 do fail "control: spec cross 201 / 101"
  unless specKendall #[2, 0, 1] #[1, 2, 0] == 2 do fail "control: Kendall 201 vs 120"
  unless !isRanking 3 #[0, 0, 2] && toPerm? 3 #[0, 0, 2] == none do fail "control: non-ranking"

def runChecks (maxN : ℕ) : IO Unit := do
  negativeControls
  let t0 ← IO.monoMsNow
  let mut total := 0
  let fub := (List.range 9).map fubini
  unless fub == [1, 1, 3, 13, 75, 541, 4683, 47293, 545835] do fail s!"Fubini numbers {fub}"
  for n in [0:maxN+1] do
    let t1 ← IO.monoMsNow
    let perms := permsLex n
    unless perms.size == n.factorial do fail s!"n={n}: {perms.size} rankings ≠ {n}!"
    unless (List.range (perms.size - 1)).all (fun i => compare perms[i]!.toList perms[i+1]!.toList == .lt) do
      fail s!"n={n}: rankings are not strictly increasing in lexicographic order"
    unless perms.all (isRanking n) do fail s!"n={n}: a listed array is not a ranking"
    unless (weakOrders n n).size == fubini n do
      fail s!"n={n}: {(weakOrders n n).size} weak orders ≠ Fubini {fubini n}"
    let mut cnt := 0
    forEachCase n fun sa σ ka => do
      checkCase n sa σ ka
    cnt := casesIn n
    if n ≤ 5 then
      let all := permsLex n
      forEachCase n fun sa σ ka => checkBrute n all sa σ ka
    total := total + cnt
    let t2 ← IO.monoMsNow
    IO.println s!"n={n}: {perms.size} rankings, {(weakOrders n n).size} weak orders, \
      {cnt} (ranking, key) cases{if n ≤ 5 then " + brute-force nearest-target check" else ""} OK \
      ({t2 - t1} ms)"
    (← IO.getStdout).flush
  let t3 ← IO.monoMsNow
  IO.println s!"gate_diff_test: {total} cases, all passed ({t3 - t0} ms)"

def emitFixtures (s k : ℕ) : IO Unit := do
  let out ← IO.getStdout
  for n in [0:9] do
    forEachCaseShard n s k fun sa σ ka => out.putStr (fixtureLine n sa σ ka)
  out.flush

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--fixtures"] => emitFixtures 0 1
    | ["--fixtures", "--shard", sk] =>
      match sk.splitOn "/" with
      | [s, k] => emitFixtures s.toNat! k.toNat!
      | _ => fail "usage: --fixtures --shard s/k"
    | ["--max-n", k] => runChecks k.toNat!
    | _ => runChecks 8
    pure 0
  catch e =>
    IO.eprintln s!"FAILED: {e}"
    pure 1
