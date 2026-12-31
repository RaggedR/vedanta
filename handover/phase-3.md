# Handover — Phase 3 (§5.1–5.4 Epistemic Layer + Object Language)

**Date:** 2027-01-01. **Status:** `lake build` green, zero warnings, `sorry`-free,
committed. Self-reviewed against the `lean-review` rubric (clean; the constructive
`exists_disagree_entity` avoids classical `not_forall` — a deliberate choice).

## 1. What was formalised — `Vedanta/Epistemic/Language.lean`
- `Form 𝒳` — Def 13, the object language `ℒ_ρ` (`atom i x` / `neg` / `conj`).
- `eval (r : 𝒳 → Nat) : Form 𝒳 → Bool` — Def 14/15 semantics, one function.
- `eval_congr` — Thm 5 `⟹` (structural induction).
- `rank_eq_of_atom_agree` — Thm 5 `⟸` on atoms (up-set reflection).
- `exists_disagree_entity` — Cor 4 `⟸`, **constructive** structural extraction.
- `EpistemicModel` — Def 9: `extends OntoModel` + `𝒮` + `ρ̂` (`rhoHat`).
- `EpistemicModel.err` (`δ`, `Int`), `.Ehat` (Def 12), `.Ignorant` (Def 11).
- `err_pos_iff` / `err_neg_iff` / `err_zero_iff` — **Prop 5** (Eq 39/40/41).
- `ignorant_iff_err` — Def 11 ⟺ Eq 36.
- `EpistemicModel.v` / `.vHat` — Def 14/15.
- `rank_agree_iff_truth_agree` — **Theorem 5**.
- `ignorant_iff_formula` — **Corollary 4**.

## 2. FAITHFULNESS entries added
F3.1–F3.6. Headline: F3.1 the `Form` inductive (the plan-§7 design choice, kept
minimal); F3.3 one `eval` for both valuations; F3.5 Thm 4 (magnitude sum) out of
scope; F3.6 `δ : Int`.

## 3. New bare-core facts banked
- `ℕ`-notation still absent → `Nat`; `Int` **is** in core and `omega` handles
  `Int`/`Nat` casts and `¬(A ↔ B)` goals directly.
- Useful core lemmas confirmed: `decide_eq_decide : (decide p = decide q) ↔ (p ↔ q)`,
  `of_decide_eq_true`, `Nat.lt_or_ge`.
- **`rw [decide_eq_decide]` can't reach the `=` inside a `≠`** (which is
  `¬ (· = ·)`): first `rw [ne_eq, decide_eq_decide]`, then `omega`.
- `by_cases` on a decidable `Bool` equality (`eval r₁ φ = eval r₂ φ`) is fine in
  core and gives constructive case-splits (no classical needed).
- Structural recursion on `Form … → Bool` and equation-style theorems over `Form`
  (`| .atom .. => …`) work cleanly.

## 4. Next phase + first concrete step
**Phase 4 — §5.5–5.7 cognition and the knowledge operator** (PDF pp. 34–44; I've
read p. 34, the start of §5.5). Create `Vedanta/Epistemic/Cognition.lean`,
`import Vedanta.Epistemic.Language`, add to `Vedanta.lean`.
Read §5.5–5.7 in full first. Expected content:
- §5.5 **possible ontologies** (an individual's uncertainty = a *set* of possible
  (ρ, D) assignments, not a single ρ̂); truth-in-a-possible-ontology; epistemic
  possibility sets.
- §5.6 **two modes of cognition** (conceptual acceptance vs direct realization);
  the **knowledge operator `K`**; the link attributed-rank ↔ conceptual acceptance.
- §5.7 mathematical properties: **factivity**, inclusion/consistency of cognition,
  nec&suff conditions for factivity (the §5.7 Thms/Props).

**Design caution:** §5.5 moves from a single ρ̂ to a *set* of possible ontologies.
Decide the representation (a predicate over ontologies? a `Set`/predicate of
`(ρ, D)` pairs? recall F1.2 — sets are predicates in bare core). This feeds §6
directly (indiscernibility/identity), so choose carefully and **log it**. `K` is
likely "true in all epistemically-possible ontologies" (a box modality). Keep
only what §6 (Ātman = Brahman) needs — scope still stops at §6.

Then: `lake build` green + zero warnings, no `sorry`, self-review, commit, write
`handover/phase-4.md`. **Phase 5 (§6) is the summit** — one more after Phase 4.
