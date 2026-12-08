import Erdos770.Basic

/-!
# Comparator challenge — Erdős 770, part (iii) only

Statement only; see `Solution.lean` for the proof skeleton and `STATUS.md` for
what is and is not proved.

## Agreement with formal-conjectures

`FormalConjectures/ErdosProblems/770.lean` (main, blob sha
`8bb7d2b43d3a6261dc7a934c2d9ada4dad8175fd`, all six theorems `sorry` as of
2026-12-08) defines `h` via `ℕ∞` (`ENat`) as an `sInf` over `m > 2` with
collective gcd `= 1`, and `P n` via `sSup`. The definitions in
`Erdos770/Basic.lean` are the plain-`ℕ` versions of the same objects:
for every `n ≥ 2` the `ENat`-`sInf` equals the `ℕ`-`sInf` (the defining set is
nonempty — L293 §3 shows `D n (n + 1) = 1`, so `h n ≤ n + 1` — and bounded
above), and the `sSup` defining `P n` is a maximum of a finite set in both
formulations. A byte-for-byte match against the formal-conjectures statement
is a TODO for the PR stage (see `STATUS.md`); the mathematical content —
collective gcd, `P n` as greatest prime with `p - 1 ∣ n`, the `ε`-question
for all large `n` — is identical.

The `∀ ε > 0, ∃ N, ∀ n ≥ N, …` form below is the "for every fixed `ε > 0` and
all sufficiently large `n`" reading of the third question (the formulation as
literally written fails at `n = 3` and `n = 86`; see `README.md` §1).

Parts (i) (densities `δ_p`) and (ii) (`liminf h(n) = ∞`?) are NOT stated here
and stay open.
-/

namespace Erdos770
namespace erdos_770
namespace parts

/-- Erdős 770, part (iii): for every fixed `ε > 0` and all large `n`,
`P n > n ^ ε` implies `h n = P n`. -/
theorem iii : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (n : ℝ) ^ ε < (P n : ℝ) → h n = P n := by
  sorry

end parts
end erdos_770
end Erdos770
