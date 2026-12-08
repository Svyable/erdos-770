# Erdős 770(iii) — burner 3GR-P770 status

Date: 2026-12-07 (evening). Package: `~/workspace/erdos-cook/grh-conditional/erdos-770/`.
No repo, no PR, no push, no submissions. Toolchain `v4.35.0-rc2`.

## Addendum — Burner 3H7 (2026-12-08)

**Repo note:** `Svyable/erdos-770` now EXISTS (created 2026-12-08, description
"Erdos 770 (iii): unconditional h(n) bound via verified Dirichlet GRH - first
machine-checked proof in progress"; scaffold files pushed, sorry-marked TODOs).
This burner still worked locally only, per its brief — nothing pushed from here.
The local package and the repo scaffold are the same content; keep them in sync
before any CI use.

**Attempt 3 — `prime_dvd_D_gt` elaboration (this session):**
`LE AN_PATH=$(cat /tmp/leanpath_770.txt) ~/.elan/bin/lean Erdos770/Basic.lean`,
launched with a 1500s timeout. After ~5 min wall the process had accumulated
~5s CPU (~2% of one core) and produced no output; cell load 9.79 on 4 cores
with ~10 concurrent Lean jobs from other burners (514 Hall, 1168 fc port, 291,
985, 1046, …). Same starvation rate as attempts 1–2. **Killed deliberately;
the lemma remains written, NOT Lean-checked.** Retry on a quiet cell or via CI
(the repo now exists, so CI is available — needs a PR, which needs Sven's tap).

**Written work this session (all written-only, in `Solution.lean`):** full proof
sketches added to the docstrings of `P_le_h`, `subgroup_card_le`,
`choose_lower_pow`, `log_q_gt_sqrt`; new lemma `D_n_add_one`
(`D n (n + 1) = 1`, the nonemptiness step for `P_le_h`) stated with a complete
sketch. New file `research/ExplicitFormulaGap.md` — precise specification of
the analytic core as a standalone project.

**Hard-gap verdict — LLS feasible / fallback / blocked:**
BLOCKED-level hard, and **do NOT pivot to the fallback**. Both routes need the
explicit formula for `ψ(x, χ)` under GRH, which is not in Mathlib (no explicit
formula, no zero counting `N(T, χ)`, no Perron). The `(log n)^8` fallback
saves only the LLS §§2–3.2 refinement (maybe 20–30% of the analytic work);
the explicit-formula core — the blocker — is identical. The fallback is
easier mathematics but the same missing foundation. If the explicit formula
is ever formalized, do the LLS route first (stronger bound, refereed input).
The honest shippable milestone now is `erdos_770_iii_of_lls`: part (iii)
proved from the precisely stated LLS hypothesis, all other steps Lean-checked
— labeled conditional, not unconditional. The explicit-formula project also
unblocks #985, #695, #462: one foundation, four targets.

**Novelty re-check (live, 2026-12-08):** still PROCEED.
- erdosproblems.com/770 (crawled 2026-11-28): OPEN, 1 proof claim (Zeng,
  `ε > 1/2` only), 0 proof expositions. No refereed unconditional proof.
- formal-conjectures `770.lean` at main `599cfdf`: still 6 × `sorry`.
- LLS paper confirmed: arXiv:1309.3595, Lamzouri–Li–Soundararajan,
  "Conditional bounds for the least quadratic non-residue and related
  problems", Math. Comp. 84 (2015), v3 Dec 2016.
- Race competitor: `senamakel/erdos-770` (updated 2026-11-26), 8–15
  `native_decide` axioms on its unconditional theorems — it has not
  formalized the analytic input either; no competitor has the explicit
  formula. First sorry-free, axiom-clean proof still requires it, for everyone.
Grounding: `README.md` (coordinator, 2026-12-08) + L293 proof read in full this session.

## What was Lean-checked

**Nothing is Lean-checked yet in this session — see the attempt log below.**
One lemma is WRITTEN with a complete proof, in `Erdos770/Basic.lean`:

- **`Erdos770.prime_dvd_D_gt`** (L293 §2): for `1 ≤ n`, `2 ≤ M'`, `q` prime,
  `q ∣ D n M'` implies `M' < q`, where
  `D n M' = (Finset.Icc 2 M').gcd (fun a ↦ a ^ n - 1)`.
  Proof: `q ∣ q ^ n - 1` by `Finset.gcd_dvd`, `q ∣ q ^ n`, so `q ∣ 1`.

### Attempt log (honest)

- Attempt 1: `lake env lean Erdos770/Basic.lean` — ran 11.5 min wall, accumulated
  ~1s CPU; the `lake` wrapper never spawned `lean` (cell load 15–25, other
  burners running full builds). Killed.
- Attempt 2: direct `lean Erdos770/Basic.lean` with explicit `LEAN_PATH` over
  the reused Mathlib oleans (bypassing Lake) — ran ~21 min wall, accumulated
  only ~27s CPU and read ~7.2G of oleans (cell load 12–25; the process got
  ~2% of a CPU and was still deserializing imports when killed). It produced
  no errors and no output (silence is expected until completion), but it did
  NOT finish, so the lemma is NOT Lean-checked yet. Killed deliberately to
  free the saturated cell.
- Re-run when the cell is quiet (exact command; `LEAN_PATH` is the
  colon-joined `<pkg>/.lake/build/lib/lean` dirs under
  `.lake/packages/{mathlib,batteries,Qq,aesop,proofwidgets,LeanSearchClient,plausible,importGraph,Cli}`):
  `cd ~/workspace/erdos-cook/grh-conditional/erdos-770 && LEAN_PATH=$(cat /tmp/leanpath_770.txt) ~/.elan/bin/lean Erdos770/Basic.lean`
  (or `~/.elan/bin/lake env lean Erdos770/Basic.lean`). Success = exit 0 with
  no output. No full `lake build` was run, per instructions.

Everything else in the package is scaffold / sorry-marked skeleton. Nothing
else is claimed proved.

## What is scaffolded

- `Challenge.lean` — `Erdos770.erdos_770.parts.iii` (the `ε`-question, `∃ N`
  form). Plain-`ℕ` defs in `Erdos770/Basic.lean` (`D`, `h` via `sInf`,
  `P` via `sSup`) agree with fc 770.lean's `ℕ∞`/`sSup` defs for `n ≥ 2`;
  byte-for-byte fc match is a TODO for the PR stage.
- `Erdos770/GRHImport.lean` — the two GRH hypothesis `Prop`s
  (`DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine`) copied with
  provenance from `lsernau/grh-lean` `grh-compact/src/Main.lean`. These are
  HYPOTHESES, not theorems, in this package.
- `Solution.lean` — full L293 §1–§7 skeleton: `P_le_h`, `subgroup_card_le`,
  `LLS_Thm_1_1_part2` (hypothesis def), `log_q_gt_sqrt`, `choose_lower_pow`,
  `counting_forces_full`, `h_le_max`, `iii_of_bound`,
  `erdos_770_iii_of_lls`, `erdos_770_iii_of_GRH`,
  `erdos_770_iii_unconditional` — all `sorry`, each with its gap stated.
- `lakefile.toml`, `lean-toolchain` (`v4.35.0-rc2`), `lake-manifest.json`
  (copied from sibling `erdos-514`, same Mathlib rev), `formalization.yaml`
  (v0.4). `.lake/packages` reused from `erdos-514` (7.5G copy; ownership
  warnings only, content verified complete).

## Remaining gaps (precise, with sources)

1. **THE hard gap — LLS Thm 1.1(2) from GRH.** Formalize Lamzouri–Li–
   Soundararajan §2–§3.2: the explicit formula for `ψ(x, χ)` / smoothed
   character sums under GRH (Lemmas 2.1–2.4), zero counting, and the deduction
   that a prime `ℓ ≤ (log q)²` lies outside a proper subgroup `H ≤ (ZMod q)ˣ`
   when no prime below `(log q)²` divides `q`. Source: Math. Comp. 84 (2015),
   2391–2412; arXiv:1309.3595v1/v3. This is the bulk of the work and may
   itself be BLOCKED-level hard. Fallback: the weaker Plasma AI / Dr Vengy
   `(log n)^8` route — its analytic step (smoothed explicit formula à la
   Martin Lemma 6, arXiv:math/9807104) is also unformalized but weaker.
2. **`P_le_h`** (L293 §1, Fermat). Elementary; Mathlib input exists.
3. **`subgroup_card_le`** (L293 §3.1, `|ker(x ↦ x^n)| = gcd(n, q-1) ≤ n`).
   Elementary; needs cyclic-group counting in `(ZMod q)ˣ`.
4. **`choose_lower_pow`** (L293 §5, `(N/r)^r ≤ C(N,r)`). Elementary product
   argument; no named Mathlib lemma.
5. **`counting_forces_full` + `h_le_max`** (L293 §5–§6). Assembly + conditions
   (C1)–(C4); (C2) `π(M) ≥ M/(2 log M)` derivable from Mathlib's
   `Chebyshev.pi_ge`, (C4) is real-analysis limit work.
6. **`iii_of_bound`** (L293 §7). Real analysis: `(log n)²/n^ε → 0`.
7. **grh-lean import wiring.** Add `lsernau/grh-lean` as a dependency and
   replace the three hypothesis arguments of `erdos_770_iii_of_GRH` by
   `LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re`,
   `riemannHypothesis`. Toolchain question: grh-compact pins `v4.35.0`, this
   package pins `v4.35.0-rc2`.

## First certifiable lemma

`Erdos770.prime_dvd_D_gt` — written with a complete proof; Lean check
attempted but not yet completed this session (see attempt log above).
Next easiest certifiable lemmas after it, in order: `P_le_h` (Fermat, §1),
`choose_lower_pow` (elementary binomial bound), then `subgroup_card_le`.

## Mathlib inventory (checked against the sibling's Mathlib rev v4.35.0-rc2)

| Item | Status | Location |
|---|---|---|
| `DirichletCharacter.LFunction` (def) | EXISTS | `Mathlib/NumberTheory/LSeries/DirichletContinuation.lean:61` |
| `RiemannHypothesis` (def) | EXISTS | `Mathlib/NumberTheory/LSeries/RiemannZeta.lean:185` |
| Nonvanishing on `Re s = 1` / `≥ 1` | EXISTS | `Mathlib/NumberTheory/LSeries/Nonvanishing.lean:387–408` (`LFunction_ne_zero_of_re_eq_one`, `LFunction_ne_zero_of_one_le_re`) |
| `Finset.gcd_dvd` | EXISTS | `Mathlib/Algebra/GCDMonoid/Finset.lean:141` |
| Fermat for `ZMod p` (`ZMod.pow_card_sub_one_eq_one`) | EXISTS | `Mathlib/FieldTheory/Finite/Basic.lean:611` |
| `IsCyclic (ZMod q)ˣ` / generator for finite fields | EXISTS | `Mathlib/FieldTheory/Finite/Basic.lean:278` (uses `IsCyclic.exists_generator (α := Kˣ)`) |
| Chebyshev `ψ`, `θ` defs + bounds | EXISTS | `Mathlib/NumberTheory/Chebyshev.lean:73–111`, `:293–302`, `:799–817` |
| `Chebyshev.pi_ge` (explicit `π` lower bound) | EXISTS | `Mathlib/NumberTheory/Chebyshev.lean:809` |
| `Chebyshev.eventually_primeCounting_le` (asymptotic `π` upper bound) | EXISTS | `Mathlib/NumberTheory/Chebyshev.lean:799` |
| `Nat.primeCounting` | EXISTS | `Mathlib/NumberTheory/PrimeCounting.lean:57` |
| Full PNT (`π(x) ~ x/log x`) | MISSING | `PrimeCounting.lean` has only `tendsto_primeCounting` (`π → ∞`, :97–102); no `IsEquivalent`/log statement. (Not needed: Chebyshev bounds suffice for (C2).) |
| Explicit formula for `ψ(x, χ)` / `L`-functions | MISSING | No such file; "explicit formula" hits elsewhere are false positives. |
| Least prime in AP / least prime outside a subgroup (LLS Thm 1.1) | MISSING | No "least prime" hits anywhere in Mathlib. |
| Least prime in AP, Cor. 1.2 (`≤ (φ(q) log q)²`) | MISSING | Same. |
| `(N/r)^r ≤ C(N,r)` lower bound | MISSING | Only monotonicity (`choose_le_choose`, `Choose/Basic.lean:351`); `choose_le_pow` is an upper bound. |
| Linnik's theorem | MISSING | (Not needed for this route.) |

## Novelty re-check (2026-12-07)

Still PROCEED / not "NOT NOVEL": no refereed publication and no sorry-free
formal proof of 770(iii) exists.

- **Correction to an apparent new claim:** the David Turturean claim found in
  this session ("unconditional answers to all three questions: no, no, and
  yes", submitted 2026-09-23, erdosproblems.com forum thread 456) is about
  **Problem #456, not #770** (thread 456 is 456's proof-claims thread; its
  "uniqueness prime" is 456's notion). It is not a 770 competitor.
- Closest race competitor unchanged: Steven Enamakel's `erdos-770` repo
  (public 24 Nov 2026; tracked in ChatAndBuild/conjectures as tier U with
  `h(n) ≤ max{P(n), ⌈200 (log n)²⌉}`): its unconditional theorems carry
  8–15 `native_decide` axioms (from his `ankeny-grh` / `lls-grh` finite
  checks); its GRH-conditional theorems are axiom-clean (propext /
  Classical.choice / Quot.sound only). The win available here is the first
  **axiom-clean, sorry-free** machine-checked proof, ideally as a
  formal-conjectures PR — not the first claim.
- No other new 770 claim surfaced in this session's searches.

## Honesty caveats (carried from README)

- The mathematical result is already claimed unrefereed (Korsky notes 5 Aug
  2026; Gupta note 23 Nov 2026; MacKenzie Zenodo preprint 21 Nov 2026;
  Enamakel repo 24 Nov 2026; Plasma AI L293 native claim with whole-claim
  review). The claim here is the formalization only.
- Parts (i) and (ii) stay open everywhere; do not claim the problem, only
  part (iii).
- The LLS §3.2 formalization (gap 1) is the bulk of the work and may be
  BLOCKED-level hard; the `(log n)^8` fallback has the same shape of gap.
