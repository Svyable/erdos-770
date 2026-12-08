# Erdős 770 — GRH-conditional target

Grounded 2026-12-08. No repo, no PR, no push, no submissions. No Lean builds run (cell loaded).

## 1. Problem statement (one line)

Let `h(n)` be minimal such that `2^n − 1, 3^n − 1, …, h(n)^n − 1` are collectively coprime
(`gcd = 1`); with `P(n)` the greatest prime `p` with `p − 1 ∣ n`: do the densities
`δ_p` of `{n : h(n) = p}` exist for every prime `p`? Is `liminf h(n) = ∞`? And is it true
that for every fixed `ε > 0` and all large `n`, `P(n) > n^ε` implies `h(n) = P(n)`?

Source: <https://erdosproblems.com/770> (page last edited 24 September 2025).
Original source: Erdős 1974, printed pp. 199–200.

**Status: OPEN.** erdosproblems.com lists one proof claim (partial): Jeffrey Zeng,
24 July 2026, `h(n) ≤ max{P(n), ⌊√(4n)⌋+1}`, which settles the third question only for
`ε > 1/2`; density, liminf, and general `ε > 0` remain unresolved there. erdosproblems.ai
(Problem 770 page) records seven partial claims, all pending, all addressing only the
third question; the first two questions are open everywhere. Erdős expected `h(n) = 3`
infinitely often, which would give a *negative* answer to the liminf question — itself
unresolved.

Reading caution (erdosproblems.ai): erdosproblems.com's "mutually coprime" is a
mistranscription of Erdős's "relatively prime" (collective gcd). The pairwise reading
makes `h(n) = 2` for all `n` and is trivially wrong; the collective-gcd reading is the
intended one, and the third question needs "for every `ε > 0` and all sufficiently large
`n`" (it fails at `n = 3` and `n = 86` as literally written). The formal-conjectures
file uses the collective gcd and agrees with this reading for `n ≥ 2`.

## 2. The conditional result (what was proved, under what hypothesis)

There are two Plasma AI–related conditional claims; keep them distinct.

### (a) Plasma AI's text of 12 October 2026 — the flagged claim

Source: erdosproblems.ai claim page
`wiki/problems/integer_sequences/E0770/claims/2026_10_12_plasma_ai`
(Plasma AI, addition to the Problem 770 page of plasma-ai/erdos, pushed 12 Oct 2026,
merged 13 Oct 2026).

**What was proved conditionally:** assuming the Dirichlet part of Theorem 1.1 of
OpenAI's manuscript *The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane Re(s) > 7/8*
(30 September 2026) — i.e. **QRH: no Dirichlet `L`-function vanishes in `Re s > 7/8`,
uniformly over all moduli and characters** — there is an absolute constant `C` such that
for all sufficiently large `n`,
`P(n) ≤ h(n) ≤ max{P(n), ⌈C (log n)^8⌉}`,
and hence the third question holds for every fixed `ε > 0`. Without the assumption the
same text gets the third question only for `ε > 1/(4√e)` via Pollack's bound for prime
character nonresidues (arXiv:1508.05035v2).

**Standing of the claim itself:** an observation with a sketch, not a written proof —
the analytic step (a prime `ℓ ≤ C₀(log r)^8` outside a proper subgroup, from the
half-plane via the smoothed explicit formula) is one sentence citing "the standard
least-nonresidue argument" and is not written out; the product count is asserted without
the computation. Author-recorded, neither independently reviewed nor formalized.
The hypothesis is **QRH (Re s > 7/8), not full GRH and not RH alone** — though the
Dr Vengy Zenodo note of 24 October 2026 (doi:10.5281/zenodo.23608373) states the same
bound under the same half-plane for `ζ` and all nonprincipal Dirichlet `L`-functions.

### (b) The stronger route: Korsky → Gupta note → Plasma AI native claim L293

- Samuel Korsky's notes on his erdosproblems.com proof-claim post (5 August 2026,
  on his unrefereed manuscript for Problem 769): under **GRH for Dirichlet
  `L`-functions**, `h(n) ≤ max{P(n), C (log n)^2}`; unconditionally
  `h(n) ≤ max{P(n), n^{1/(4√e)+ε}}`.
- Manan Gupta's erdos-notes note `results/0770` (first public 23 November 2026):
  `h(n) ≤ max{P(n), ⌊A (log n)^2⌋}` for **every `A > 4`** and all large `n`, under RH +
  GRH for Dirichlet `L`-functions; credits the deduction to Korsky.
- Plasma AI's native claim **L293** (tier 1, erdosproblems.ai
  `wiki/theory/integer_sequences/L293_collective_gcd_threshold_polylog_bound`): proves
  the note's bound from the **refereed** Theorem 1.1, part (2), of Lamzouri, Li and
  Soundararajan (Math. Comp. 2015), proved under GRH, following the note's argument.
  It has a whole-claim review record. Like all the others it leaves questions (i)
  and (ii) open.

## 3. Exactly what the import discharges

Verified live 2026-12-08 in `lsernau/grh-lean`, `grh-compact/src/Main.lean`
(raw file read; toolchain `leanprover/lean4:v4.35.0`, Mathlib rev
`56a005855ea17e0b0958f73ec801ae140b0a1679`):

```lean
theorem LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf := New.grh
theorem LFunction_eq_zero_re : DirichletLZerosOnLine := New.zeros_on_line New.grh
theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh
```

where `DirichletLNonvanishingRightOfHalf := ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
(s : ℂ), 1/2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0`.

- **Claim (a) — discharge is EXACT, with slack.** The hypothesis (no Dirichlet
  `L`-zero in `Re s > 7/8`, uniform in conductor) is strictly weaker than the theorem
  (no zero in `Re s > 1/2`, for every modulus `N`, every character `χ`, every `s`).
  Since `(7/8, ∞) ⊂ (1/2, ∞)`, the theorem implies the hypothesis immediately; the
  `∀ N, ∀ χ` quantification is the required uniformity. `ζ` is covered too, via the
  principal character and via `riemannHypothesis`.
- **Claim (b) — discharge is EXACT via the companion theorem.** The Lamzouri–Li–
  Soundararajan input is proved under full GRH (zero location), which is
  `LFunction_eq_zero_re` (every zero with `0 < Re s < 1` lies on `Re s = 1/2`) plus
  `riemannHypothesis` — exactly the pair L293's proof cites. `LFunction_ne_zero_of_half_lt_re`
  alone would also suffice mathematically (nonvanishing right of `1/2` + functional
  equation forces zeros onto the line), but the direct form is `LFunction_eq_zero_re`,
  and both are in the import.
- **Scope is sufficient.** The only `L`-functions in either argument are Dirichlet
  `L`-functions (and `ζ` as the principal-character case). No Dedekind/Hecke/automorphic
  hypothesis is used. The development's unaccepted inner statements (`linnik`,
  `siegel_walfisz`) are **not** needed for 770 — do not touch them.

## 4. Formal-conjectures state

File `FormalConjectures/ErdosProblems/770.lean` in `google-deepmind/formal-conjectures`
(main, fetched 2026-12-08; blob sha `8bb7d2b43d3a6261dc7a934c2d9ada4dad8175fd`).
**All six theorems are `sorry` / open:** `Nat.Prime.h_eq_add_one` and
`erdos_770.variants.odd_h_unbounded` (textbook lemmas), `erdos_770.parts.i` (density),
`erdos_770.parts.ii` (liminf), `erdos_770.parts.iii` (the `ε`-question), and
`erdos_770.variants.three` (`h(n) = 3` infinitely often). The statement defines `h`
via `ℕ∞` (`ENat`) as an `sInf` over `m > 2` with collective gcd `= 1`, and `parts.iii`
uses `sSup` for `P(n)` — matches the collective-gcd reading for `n ≥ 2`.

Toolchain note: formal-conjectures pins `leanprover/lean4:v4.33.1`; grh-compact pins
`v4.35.0`. Importing the grh-compact theorems into a formal-conjectures PR therefore
needs a toolchain decision (the *original* Alpöge archive commit `40e56bab` is pinned
to `v4.33.1`, matching fc — a possible alignment path, unverified here). No build
was attempted.

## 5. Prior art — is the unconditional version already known/published?

**No refereed publication proves 770(iii) (or any part of 770) unconditionally.**
The unconditional answer to the third question is claimed only in unrefereed venues,
all dated after the GRH proof's release or explicitly conditional before it:

- Korsky's manuscript + post notes (5 Aug 2026) — unrefereed.
- Gupta's erdos-notes note (23 Nov 2026) — AI-assisted, unrefereed collection.
- Dillon MacKenzie, Zenodo preprint (21 Nov 2026, doi record 24409350) — "an expository
  proof of 770(iii)" via the least prime primitive root under GRH; unrefereed, proof
  not checked by erdosproblems.ai.
- Steven Enamakel's GitHub repo `erdos-770` (public from 24 Nov 2026) — states in Lean
  `h(n) ≤ max{P(n), ⌈420 (log n)^2⌉}` for every `n ≥ 2` and the third question, in three
  forms, including an **unconditional form importing the riemann-hypothesis repo and
  applying `LFunction_ne_zero_of_half_lt_re`**; not built by erdosproblems.ai, and by
  its own README/`#print axioms` report the unconditional theorems carry **eight
  `native_decide` axioms** from the author's other repo. Closest competitor for
  "first Lean proof", but it is a standalone repo, not a formal-conjectures PR, and its
  unconditional form is axiom-laden and unverified.
- Plasma AI L293 (tier-1 native claim, whole-claim review record) — proves the
  `(log n)^2` bound; no claim page of its own, no formal-conjectures PR.

Erdős's 1974 paper proves only the elementary lemmas (`h(n) ≤ n + 1`, `h(n) = n + 1`
iff `n + 1` prime, unboundedness on odd `n`). Zeng's July 2026 claim is the only
refereed-adjacent partial result and covers only `ε > 1/2`. Parts (i) and (ii) are
open in all sources; erdosproblems.ai's Nov 2026 search found no separate claim
manuscript, publication, or formal certificate for the full problem.

## 6. What remains to formalize

Skeleton (third question only; the L293 route is the stronger target, the Plasma
`(log n)^8` route the easier analytic input): suppose a prime `r` divides every
`a^n − 1` for `2 ≤ a ≤ M` where `M = max{P(n), ⌊A (log n)^2⌋}`. Then `r > M` and
`1, …, M` lie in the proper subgroup `T = {x ∈ F_r^× : x^n = 1}` of order `gcd(n, r−1)
≤ n`. Counting products of distinct small primes inside `T` forces `r ≤ n^2`, while
the GRH input (Lamzouri–Li–Soundararajan Thm 1.1(2), or the smoothed-explicit-formula
least-nonresidue argument for the `(log n)^8` route) produces a prime outside `T`
below `M` — contradiction; Fermat gives `P(n) ≤ h(n)`.

Missing ingredient: the analytic input is **not in Mathlib** — Lamzouri–Li–
Soundararajan Theorem 1.1(2) (least prime nonresidue / least prime outside a subgroup
under GRH) would itself have to be formalized from the GRH import (explicit formula +
zero counting), or, for the weaker route, the smoothed explicit formula argument
(Montgomery–Vaughan Thm 13.12 type) deriving a prime `ℓ ≪ (log r)^8` on which a
character trivial on `T` is nontrivial. The counting/subgroup steps are elementary
but also unformalized. Either way the real work is analytic number theory in Lean,
not the GRH import itself — the import is the easy part.

## 7. Verdict

**PROCEED — narrow target: `erdos_770.parts.iii` only, via the L293 (`(log n)^2`,
every `A > 4`) route if the Lamzouri input is formalizable, else the Plasma AI
(`(log n)^8`) route.**

- The hypothesis is discharged exactly by the import (Section 3); scope fits
  (Dirichlet `L`-functions only); the formal-conjectures statement is all-`sorry`.
- Honesty caveats: (1) the *mathematical* result is already claimed unrefereed by
  Korsky/Gupta/MacKenzie/Enamakel/L293 — the win is the **first machine-checked,
  sorry-free proof in formal-conjectures**, not the first claim; Enamakel's repo is
  the direct race competitor. (2) The missing analytic input (Section 6) is the bulk
  of the work and may itself be BLOCKED-level hard; if Lamzouri Thm 1.1(2) cannot be
  formalized at reasonable cost, fall back to the `(log n)^8` route, whose analytic
  step is also unformalized but weaker. (3) Toolchain: fc `v4.33.1` vs grh-compact
  `v4.35.0` must be resolved before any PR. (4) Parts (i) and (ii) stay open — do
  not claim the problem, only part (iii).
- NOT "NOT NOVEL": no refereed publication and no sorry-free formal proof of
  770(iii) exists as of 2026-12-08.

## Sources

- erdosproblems.com/770 (statement, OPEN, Zeng partial claim)
- erdosproblems.ai Problem 770 page; claim pages 2026_10_12_plasma_ai (Plasma AI
  `(log n)^8` bound), 2026_10_24_dr_vengy, 2026_11_24_enamakel; L293 card
  (`L293_collective_gcd_threshold_polylog_bound`); Alpöge card "Bears on" Problem 770
  row (incl. Korsky notes, Gupta note, MacKenzie preprint)
- `lsernau/grh-lean`, `grh-compact/src/Main.lean` (theorems read verbatim, 2026-12-08)
- `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/770.lean`
  (main, 2026-12-08; 6 × `sorry`)
- Lamzouri, Li, Soundararajan, Math. Comp. 2015, Theorem 1.1 (refereed GRH input)
- OpenAI, *The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane Re(s) > 7/8*,
  30 Sep 2026, Theorem 1.1 (QRH hypothesis source; unrefereed)
- MacKenzie, *The large-prime threshold in Erdős Problem 770(iii)*, Zenodo, 21 Nov 2026
