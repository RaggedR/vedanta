# FAITHFULNESS.md — paper ↔ formalisation divergences

The theorems we prove are theorems **about Ghojogh's axioms**, not about Brahman.
Every place Lean forces a modeling choice the paper left informal is logged here,
with its justification. These are the *findings*, not nuisances (see
`implementation-plan.md` §4).

Format: one entry per choice, newest at the bottom of its phase block. Each entry
names the paper location, the Lean choice, and *why* it is faithful (or where it
knowingly departs, flagged **DEPARTURE**).

---

## Phase 0 — scaffold

- **F0.1 Toolchain: Mathlib-free (Lean core only).** The paper's own framing is
  "relatively elementary mathematical tools — set theory, functions, relations,
  propositional logic." Nothing in §3–§6 (our scope) needs Mathlib's deep theory;
  the finite-set and order facts required are small and will be proved in-tree.
  *Faithfulness impact:* none — if anything it sharpens the audit, since we cannot
  silently lean on a large library to discharge a step the paper would have had to
  argue. Risk: we re-derive a few `Finset`/`max`-style lemmas by hand. Accepted.
- **F0.2 Scope: §3–§6 (through Ātman = Brahman).** Phases 7–8 (§7 Māyā/liberation
  is Phase 6 — *in* scope; §8 revision and §9 inexpressibility) are deferred. This
  is a scope decision, not a faithfulness claim: the §6 summit (uniqueness of
  Brahman, Ātman = Brahman) is self-contained and does not depend on §7–§9.

  *Correction to self:* the scope is Phases 0–5, i.e. §3, §4, §5.1–5.7, §6. §7
  (Māyā) is Phase 6 and is **out** of the current scope. If the §6 summit lands
  well and Robin wants to continue, §7–§9 resume from the plan's phase table.

---

## Phase 1 — §3 Hierarchical Ontology (`Vedanta/Ontology/Ranks.lean`)

- **F1.1 `ℛ_n = {0,…,n}` as bounded `Nat`.** Def 1's hierarchy is represented as
  `Nat` with a carried `≤ n` bound (`RankFun.rank_le`), rather than `Fin (n+1)`.
  Reality-set families (`NestedFam`) are indexed over all `Nat` with a
  boundedness field (`bdd : mem i x → i ≤ n`) encoding `𝒳ᵢ = ∅` for `i > n`, so
  the paper's finite sequence `𝒳₀,…,𝒳_n` is the restriction to `{0,…,n}`.
  Canonically isomorphic to `Fin (n+1)`; bounded-`Nat` chosen because every §3
  argument (`≥`, the Eq 13 `max`, transitivity) is cleanest on `Nat` in Lean
  core. *No semantic divergence.*
- **F1.2 Sets as predicates.** A reality set `𝒳ᵢ ⊆ 𝒳` (Def 4) is its membership
  predicate `𝒳 → Prop`; `⊆` and `=` are pointwise implication / `Iff`. The paper
  uses sets only extensionally. *No loss.*
- **F1.3 `Eᵢ` / Prop 1 stated for all `i : Nat`.** The paper restricts the
  existence predicate (Def 3) and monotonicity (Prop 1) to `i ∈ {1,…,n}`; we state
  them for all `i`. For `i = 0` the content is the trivial `E₀ ≡ True`. This is a
  harmless *widening* of a true statement — not a smuggled or weakened hypothesis.
  The convention `𝒳₀ = 𝒳` then falls out as a theorem (`mem_realitySet_zero`),
  *forced* rather than imposed.
- **F1.4 Backward map is `noncomputable`.** Eq 13's `ρ(x) = max{i | x ∈ 𝒳ᵢ}` is
  realised by `maxIdx`, a downward search; over an *abstract* (not-decidable)
  membership predicate it needs classical decidability. Theorem 1 is a
  metatheorem, so noncomputability is costless.
- **F1.5 Bare-core substitutions.** Lean core without Mathlib has neither the `ℕ`
  notation (→ use `Nat`) nor a classical `DecidablePred`/`Classical.decPred` (→
  `maxIdx` is made classical internally via `open Classical` + the core primitive
  `Classical.propDecidable`). Finite `max` is hand-rolled (`maxIdx`) with no
  `Finset`/`Fintype`. These are toolchain facts, not modeling choices.

**Theorem 1 as rendered.** "One-to-one correspondence" (paper) is a bespoke
`Corr` bundle (`fwd`/`bwd` + both round-trips) — the Mathlib-free stand-in for
`≃`. Both round-trips factor through the single bi-implication `le_maxIdx_iff`
(the paper's Eq 14), which is therefore the honest mathematical core of §3.
