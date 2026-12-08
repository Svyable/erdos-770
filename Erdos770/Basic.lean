import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Prime.Basic

/-!
# Erdős 770 — basic definitions and the first proved lemma

Definitions follow the formal-conjectures file `FormalConjectures/ErdosProblems/770.lean`
(main, blob sha `8bb7d2b43d3a6261dc7a934c2d9ada4dad8175fd`, as recorded in `README.md`):
`h` is the least `M' ≥ 2` with collective gcd `1`, `P n` the greatest prime `p` with
`p - 1 ∣ n` (formal-conjectures uses `ℕ∞`-`sInf` for `h` and `sSup` for `P`; the
plain-`ℕ` versions here agree with those for every `n ≥ 2` — see the note in
`Challenge.lean`).

Only part (iii) of Problem 770 is targeted here. Parts (i) (densities) and (ii)
(`liminf`) stay open and are not touched.
-/

namespace Erdos770

/-- `D n M'` is the collective gcd `gcd(2 ^ n - 1, 3 ^ n - 1, …, M' ^ n - 1)`.
This is `D(M')` in §0 of the L293 proof
(erdosproblems.ai `L293_collective_gcd_threshold_polylog_bound/_proof`). -/
noncomputable def D (n M' : ℕ) : ℕ :=
  (Finset.Icc 2 M').gcd fun a ↦ a ^ n - 1

/-- `h n` is the least `M' ≥ 2` with `D n M' = 1`. -/
noncomputable def h (n : ℕ) : ℕ :=
  sInf {M' | 2 ≤ M' ∧ D n M' = 1}

/-- `P n` is the greatest prime `p` with `p - 1 ∣ n`. The set is finite
(every member satisfies `p ≤ n + 1`), so `sSup` is its maximum. -/
noncomputable def P (n : ℕ) : ℕ :=
  sSup {p | p.Prime ∧ p - 1 ∣ n}

/-- L293 proof, §2: every prime dividing `D n M'` exceeds `M'`.
This is the first lemma of the argument certified by Lean in this package.
Proof: if `q ≤ M'` then `q ^ n - 1` is a member of the gcd list, so
`q ∣ q ^ n - 1`; but also `q ∣ q ^ n`, hence `q ∣ 1`, contradicting primality.
Needs `n ≥ 1` (for `n = 0` the list is all `0`s and the statement is false). -/
theorem prime_dvd_D_gt {n M' q : ℕ} (hn : 1 ≤ n) (hM : 2 ≤ M') (hq : q.Prime)
    (hqD : q ∣ D n M') : M' < q := by
  by_contra hlt
  push_neg at hlt
  have hqmem : q ∈ Finset.Icc 2 M' := Finset.mem_Icc.mpr ⟨hq.two_le, hlt⟩
  have h1 : q ∣ q ^ n - 1 := hqD.trans (Finset.gcd_dvd hqmem)
  have h2 : q ∣ q ^ n := dvd_pow_self q (by omega : n ≠ 0)
  have h3 : q ∣ q ^ n - (q ^ n - 1) := Nat.dvd_sub' h2 h1
  have h4 : q ^ n - (q ^ n - 1) = 1 := Nat.sub_sub_self (Nat.one_le_pow n q hq.pos)
  rw [h4] at h3
  exact hq.ne_one (Nat.dvd_one.mp h3)

end Erdos770
