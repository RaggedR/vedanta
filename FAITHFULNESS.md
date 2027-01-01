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

---

## Phase 2 — §4 Ontological Dependence (`Vedanta/Ontology/Dependence.lean`)

Bundle: `OntoModel` = a `RankFun` (via `extends`) + dependence `D` + Axioms 1–4
as fields. Every §4 theorem is a statement about this bundle.

- **F2.1 `D` as a two-place predicate.** Def 5's `D ⊆ 𝒳 × 𝒳` is
  `D : 𝒳 → 𝒳 → Prop` (extensional relation; cf. F1.2). No loss.
- **F2.2 `n ≥ 1` is a theorem, not an axiom.** The paper's Def 1 assumes `n ≥ 1`;
  we drop it. Axiom 1 (`ax_pos`, `∃ x, 0 < ρ(x)`) with `ρ(x) ≤ n` already gives
  `n ≥ 1` — proved as `OntoModel.pos_dim`. *Finding:* the stated axiom set is
  one assumption leaner than the prose. (Used in Thm 3's `⟸` direction, where
  `E_n(x) ⟹ E₁(x)` needs `n ≥ 1`.)
- **F2.3 Thm 2 via a measure, not an explicit chain.** The paper builds a `Chain`
  (Def 6), bounds its length (Prop 4: `k ≤ n − ρ(x₀)`), and rules out infinite
  chains (Cor 1) to prove Thm 2. We instead prove one climbing lemma
  (`OntoModel.climb`) by induction on the fuel `k = n − ρ(x)`, which *is* Prop 4's
  bound read as the induction measure. **Def 6 / Prop 4 / Cor 1 are therefore not
  separately formalised** — the content is fully present inside `climb`, and both
  Thm 2 (`exists_top`) and Cor 2 (`exists_top_ground`) are derived from it. A
  faithful alternative proof, logged as a deliberate depth-reduction.
- **F2.4 Non-emptiness as existence.** `𝒳_n ≠ ∅` (Thm 2), `𝒳_J ≠ ∅` (Cor 3) are
  rendered `∃ b, …` — the extensional reading. `𝒳_J = 𝒳_n` (Eq 30) is exactly
  `J_iff_top`.

**Finiteness (risk register §7, resolved).** `𝒳` is **not** required finite. The
key results need only finiteness of the *rank hierarchy* (`ρ(x) ≤ n`), which the
`RankFun` bound already provides. `𝒳` may be infinite — matching the paper's own
remark after Cor 1. No `[Fintype 𝒳]` anywhere.

**Scope note.** Example 9 is formalised as `exampleModel9 : OntoModel 3 Ent9`
with all four axioms discharged by `decide`; the non-uniqueness payoff (two
distinct ultimate entities) and `J` of both are checked. This motivates §6.

---

## Phase 3 — §5.1–5.4 Epistemic layer (`Vedanta/Epistemic/Language.lean`)

Bundle: `EpistemicModel` = `OntoModel` (via `extends`) + state space `𝒮` +
attributed rank `ρ̂ : 𝒮 → 𝒳 → Nat` (bounded).

- **F3.1 The object language is `inductive Form 𝒳`** (atoms `Eᵢ(x)` = `atom i x`,
  closed under `neg`/`conj`). This is exactly Def 13's "smallest set closed under
  `¬, ∧`" — the free `{¬,∧}`-algebra / initial algebra on the atoms. `∨, →, ↔`
  are *derived*, matching the paper. Atom index `i : Nat` (all of it; cf. F1.3).
  **This is the one design choice flagged in plan §7; kept minimal, since scope
  stops at §6.**
- **F3.2 Truth values in `Bool`**, not `{0,1} ⊆ ℤ`. `𝕀[ρ(x) ≥ i] = decide (i ≤ r x)`,
  `¬ = !`, `∧ = &&`. Faithful two-valued type.
- **F3.3 One `eval`, two inputs.** `v = eval ρ` (Def 14), `v̂_s = eval ρ̂(s)`
  (Def 15). "Actual vs attributed truth" is one semantics applied to two rank
  functions — not two separate semantic definitions.
- **F3.4 Theorem 5 `⟹` via structural induction.** `eval_congr` inducts on the
  formula, exactly as the paper. (`funext` would also close it, since the
  hypothesis makes the two rank functions literally equal; the structural
  induction is kept as the faithful rendering and is reusable.)
- **F3.5 Theorem 4 not formalised (scope).** §5.2's error-*magnitude* result
  `|δ| = Σᵢ 𝕀[…]` needs a hand-rolled finite sum and is a
  metaphysical-interpretation statement unused downstream (scope stops at §6).
  **Prop 5** (the three sign characterisations, `err_pos/neg/zero_iff`) *is*
  formalised — `err_zero_iff` (Eq 41) is the atom-level content Theorem 5 reuses.
- **F3.6 `δ` (Def 10) is `Int`.** The error `ρ̂ − ρ` can be negative; `omega`
  discharges all the `Int`/`Nat`-cast arithmetic. Ignorance `I(s)` (Def 11) is
  stated as `∃ x, ρ̂(s,x) ≠ ρ(x)` and shown equivalent to `∃ x, δ(s,x) ≠ 0`.

**Theorem 5 / Corollary 4 as rendered.** Thm 5 (`rank_agree_iff_truth_agree`):
ranks agree on all entities ⟺ truth values agree on all formulas. Cor 4
(`ignorant_iff_formula`): ignorance ⟺ some formula's attributed truth differs.
The `⟸` of Cor 4 is a **constructive** structural extraction
(`exists_disagree_entity`) — a differing conjunction has a differing conjunct —
so no classical `not_forall` is needed.

---

## Phase 4 — §5.5–5.7 Cognition (`Vedanta/Epistemic/Cognition.lean`)

Bundle: `CognitionModel` = `OntoModel` + mode-dependent possibility sets
`poss : Bool → 𝒮 → Onto → Prop` + Axioms 5, 6.

- **F4.1 Possible ontology `ω = (f, d)`** (Def 16) is `Onto` (bounded `f`,
  relation `d`). `Ω` is the type `Onto n 𝒳`. Possible ontologies need **not**
  satisfy the §4 axioms (the whole point — misunderstanding is representable).
- **F4.2 Extended language `ℒ_{ρ,D}`** (Def 17) is `Formula 𝒳` with two atom
  kinds, `eatom i x` (`Eᵢ(x)`) and `datom x y` (`D(x,y)`). Distinct from Phase 3's
  `Form` (= `ℒ_ρ`, rank atoms only); the inclusion `ℒ_ρ ⊆ ℒ_{ρ,D}` is the paper's
  Def 17 remark, left as an informal embedding (not needed downstream).
- **F4.3 `Prop`-valued semantics for `ℒ_{ρ,D}`.** A possible ontology's `d` is an
  *arbitrary* relation, so `valu ω : Formula → Prop` is `Prop`-valued (`¬`=`¬`,
  `∧`=`∧`), unlike Phase 3's `Bool` `eval`. "`v_ω(φ) = 1`" reads "`valu ω φ`
  holds". This is the natural choice and makes `K` (a `∀`) compose directly.
- **F4.4 Possibility sets as predicates** (F1.2 again): `𝒫_ℓ(s) = poss ℓ s`,
  nonemptiness a witness field. Mode `ℓ : Bool` (`false` = conceptual acceptance,
  `true` = direct realization).
- **F4.5 `K` as box modality** (Def 21): `K(φ;ℓ) = ∀ ω, poss ℓ s ω → valu ω φ`.
  Actual truth `v(φ) = v_{ω_*}(φ)` is `valu actualOnto φ`, `actualOnto = (ρ, D)`.
- **F4.6 Theorem 6 scoped out (necessity half).** Factivity-characterisation's
  hard direction needs the characteristic formula `χ_ω` (a conjunction over *all*
  atoms) hence `[Fintype 𝒳]`. The **sufficiency** half (`factive_of_mem`:
  `ω_* ∈ 𝒫_ℓ(s) ⟹ factive`) is kept — the half Prop 7 / §6 use. Also **Prop 7's
  second half** (conceptual acceptance not necessarily factive) is a concrete
  counterexample (believed-snake-is-really-rope); the witness `CognitionModel` is
  not built (out of scope), noted in-file.
- **F4.7 `⊨ φ→ψ`** is the semantic entailment `∀ ω, valu ω φ → valu ω ψ` — i.e.
  the implication formula is valid (true in every possible ontology, Def 23).

**Results rendered.** Prop 6 (`prop6`): under certainty, `K(Eᵢ(x);0) ⟺ i ≤ k`.
Prop 7 (`factive_realization`): direct realization is factive. Prop 8
(`incl` / `consistent` / `preservation` / `distrib_conj`): the four cognition
laws, each a one-liner from the `∀`-definition of `K`. `ρ̂` (Phase 3) and `𝒫`
(Phase 4) are alternative representations of belief; Prop 6 is the bridge, stated
here in `𝒫`-terms (certainty = all possible ontologies agree) so no `ρ̂`/`𝒫`
compatibility axiom is needed.

---

## Phase 5 — §6 Non-Duality, the summit (`Vedanta/NonDuality/Identity.lean`)

Carrier: `SelfModel` = `OntoModel` + empirical individuals `Emp` (`𝒜`) + true-Self
function `alpha` (`α`). The limiting qualifications `L` and **Axioms 7–9** are
*theorem parameters*, not fields (F5.1).

- **F5.1 `L` and Axioms 7–9 as hypotheses, not structure fields.** The `SelfModel`
  bundles only §6.1's additions; `L : 𝒳 → 𝒬 → Prop` and `Ax7/Ax8/Ax9` (defs on
  `SelfModel`) are passed to each theorem. This is minimal *and* lets Theorem 9
  quantify over `L` — the whole point of the characterisation — with no second
  structure and no proof duplication (the core lemmas `indiscernible_unique` /
  `top_unique` / `alpha_eq_top` are shared by Thm 7, 8 and both directions of 9).
- **F5.2 `L(x) = ∅`** is `Unlimited L x := ∀ q, ¬ L x q`; `L(x) ∪ L(y) ≠ ∅` is
  `∃ q, L x q ∨ L y q` (sets as predicates, F1.2).
- **F5.3 Axiom 7 in Eq-89 form** `ρ(x) = n ⟹ Unlimited L x` (equivalent to the
  `J(x) ⟹ …` form by Theorem 3 / `J_iff_top`; the paper uses Eq 89).
- **F5.4 `𝒳₁`** carried as `0 < ρ(x)` premises, not a subtype.
- **F5.5 Example 16** (two valid `α`s without the axioms — motivating their
  necessity) not formalised; the positive content (Axioms ⟹ identity) is.
- **F5.6 `∃!` is not bare-core notation** — unfolded to
  `∃ b, P b ∧ ∀ b', P b' → b' = b`. `by_contra` likewise absent (Phase 2);
  `indiscernible_unique` uses `Classical.em` for the identity-of-indiscernibles.

**The crown jewels, as rendered** (verified signatures):
- `brahman_unique` — **Theorem 7**: `Ax9 → Ax7 → ∃ b, ρ(b)=n ∧ ∀ b', ρ(b')=n → b'=b`.
  Brahman is the unique ultimate reality.
- `atman_eq_brahman` — **Theorem 8**: `Ax7 → Ax8 → Ax9 → ∃ b, ρ(b)=n ∧ ∀ a, Emp a → α(a)=b`.
  **Ātman = Brahman**: every individual's true Self is the one Brahman.
- `nonDual_iff` — **Theorem 9**: `NonDual ↔ ∃ L, Ax7 L ∧ Ax8 L ∧ Ax9 L` (given a
  qualification `q₀`). The *upādhi* axioms exactly characterise non-duality;
  the `⟹` direction constructs `L` (Eq 105, `L x := x ≠ b`).
- plus Cor 5 (`indep_iff_brahman`), Cor 6 (`dep_brahman_iff`), Cor 7
  (`true_selves_equal`), Cor 8 (`dep_own_self`: `α(a)=b` yet `ρ(a)<ρ(α(a))=n` —
  the individual is not Brahman, their Self is).

Every theorem's hypotheses are in exact correspondence with the paper's axioms in
force (plan §4): the kernel confirms Theorems 7–9 follow from Axioms 1–9 and
nothing more.

---

## Phase 6 — §7 Māyā & Liberation (`Vedanta/Maya/Liberation.lean`)

Carrier: `MayaModel` = `SelfModel` (§6) + a finiteness enumeration + the §5
possibility layer re-stated over *extended* ontologies. The non-duality axioms
(Ax7–9) are **theorem parameters** (F5.1 spirit), carried only by `eq114_actual`.

- **F6.1 Finiteness as an explicit enumeration.** §7.1.1 assumes `𝒳` finite "so
  that statements about all entities are finite conjunctions". Bare Lean core has
  no `Fintype`/`Finset`, so finiteness is the pair `elems : List 𝒳` +
  `complete : ∀ x, x ∈ elems`. The big conjunction `⋀_{y∈𝒳}` is a fold over
  `elems`; completeness is what turns `∀ y ∈ elems` back into `∀ y` in every
  unfolding lemma (`evalu_Jf`, `evalu_Ubf`). This is the faithful bare-core
  rendering of the paper's finiteness assumption — the assumption is *named and
  load-bearing*, not smuggled in via a library `Fintype` instance.
- **F6.2 Extended ontology `ω = (f, d, h)`** (Eq 108) is `EOnto`, extending §5's
  `Onto` with a possible true-Self function `h : 𝒳 → 𝒳`. The actual extended
  ontology `ω_* = (ρ, D, α)` (Eq 109) is `MayaModel.eActual`.
- **F6.3 Extended language `ℒ_{ρ,D,α}`** (Eq 107) is `EFormula`, extending §5's
  `Formula` with the atom `salf a x` (`α(a) = x`, Eq 110). Two-valued `Prop`
  semantics `evalu` (F4.3). `J(x)`, `Uᵦ`, `Uₐ,ᵦ` (Eqs 106/112/113) are built as
  genuine formulas of this language — not shortcut as semantic predicates —
  because §9 (the jewel) is *about* expressibility, so the syntactic layer is
  load-bearing for the whole §7–§9 arc, not decoration. `⋀_{x≠b}` (Eq 112) uses
  `[DecidableEq 𝒳]` to drop the `x = b` conjunct (core `if`, driven by `split`,
  never the deprecated `if_pos`/`if_neg` — zero-warning).
- **F6.4 `MayaModel` is minimal — the load-bearing observation.** Tracing the
  proofs shows Prop 10, Thm 10, Thm 11 and Prop 11's necessity never use the
  upādhi axioms: they turn on the *syntactic shape* of `Uₐ,ᵦ` (it pins `b` as the
  unique independent entity and the Self to `b`), on `a ≠ b` (empirical rank
  `< n = ρ(b)`), and on the epistemic axioms (inclusion Eq 76, consistency
  Prop 8(2), nonemptiness). So the model carries no non-duality fields; Ax7–9 are
  parameters of `eq114_actual` alone — the one result asserting `Uₐ,ᵦ` is *true in
  reality* (Eq 114), which is exactly where Thm 7/8 (uniqueness of Brahman,
  Ātman = Brahman) are needed. The two `K`-facts §7 uses (inclusion, consistency)
  are re-proved here in three lines each over `EOnto`/`EFormula`, since §5's are
  stated over the un-extended `Onto`/`Formula`; a deliberate, tiny duplication
  mirroring the paper's own "we now extend ω to a triple".
- **F6.5 Scope cut — witness-model results.** Prop 11's *non*-sufficiency
  (Eq 129, "conceptual acceptance ⇏ liberation"), §7.5 (Prop 12 + Cor 10: Māyā is
  epistemic, not ontological), and Examples 18–19 each require a concrete witness
  `MayaModel` with explicit possibility sets `𝒫_ℓ(s) = {ω_*, ω'}` — i.e. equality
  of the arbitrary function-type components `f`/`d`/`h` of an `EOnto`. Same
  counterexample-construction cost scoped out for Prop 7 (§5) and Example 16 (§6).
  The *positive* line is formalised in full, and Prop 11's **necessity** half
  (`lib_imp_accept`, Eq 128) is proved. The witnesses are a bounded, self-contained
  addition if wanted.

**The results, as rendered** (verified signatures, all `sorry`-free; axioms =
the standard classical trio, matching §6):
- `maya_iff_concealment` — **Theorem 10**: `Emp a → ρ(b)=n → (Maya s a b ↔ MC s a b)`.
  Māyā is *exactly* concealment — the single proposition `Uₐ,ᵦ` not directly
  realised. (Depends on `propext` only: a pure disjunction-collapse.)
- `maya_iff_exists` — **Corollary 9**: Māyā ↔ some `ω ∈ 𝒫_1(s)` falsifies `Uₐ,ᵦ`.
- `lib_iff_realization` — **Theorem 11**: `Lib s a b ↔ NR s a b`. Liberation is
  direct realisation of `Uₐ,ᵦ` — *realising* an identity that already holds, not
  becoming Brahman.
- `lib_imp_accept` — **Proposition 11** (necessity, Eq 128): liberation requires
  conceptual acceptance `K(Uₐ,ᵦ;0)`.
- `eq114_actual` — **Eq 114**: in reality `Uₐ,ᵦ` is true for every empirical
  individual (the only §7 result using Ax7–9, via Thm 7/8).

---

## Phase 7 — §8 Revision & Attainability (`Vedanta/Revision/Stability.lean`)

Carrier: `EpiState` = the pair of possibility-set predicates `(P0, P1)` — the
paper's `(𝒫₀(s), 𝒫₁(s))`. §8 works at this level (the paper identifies a state
with its sets) and bridges to §7's `MayaModel.Lib` via `ofMaya` / `lib_bridge`.

- **F7.1 A state is its possibility sets.** `EpiState (P0 P1 : EOnto n 𝒳 → Prop)`;
  `Valid` records the epistemic axioms (∅≠𝒫₀⊆𝒫₁, ω\_\* ∈ 𝒫₁). Sidesteps positing a
  closure operation on an abstract state space `𝒮`; faithful because the paper's
  whole §8 is phrased in terms of `𝒫₀(s)`, `𝒫₁(s)`.
- **F7.2 Revision (Def 37) is a total operation `revise`.** `𝒫₁ ↦ 𝒫₁ ∩ T(φ)`
  (Eq 135); `𝒫₀` follows the paper's two cases written *`if`-free* as a disjunction
  — `(𝒫₀∩T(φ)) ∨ ((𝒫₀∩T(φ)=∅) ∧ 𝒫₁∩T(φ))` — so bare core needs no
  `Decidable (∃ ω, …)`. Equivalent to Def 37 by `Classical.em` on the emptiness test.
- **F7.3 Knowledge is a superset predicate.** `Knows e φ := ∀ ω, e.P1 ω → v_ω(φ)`
  (= `𝒫₁ ⊆ T(φ)`). It is both `K(·;1)` and, at `φ = Uₐ,ᵦ`, *liberation* (Eq 149 /
  Thm 11). Thm 12/13 and Cor 11 are proved for arbitrary `φ`; liberation is the
  instance, so **Thm 13 is literally Thm 12 at `Uₐ,ᵦ`** (`lib_stable` = `knows_revise`).
- **F7.4 FINDING (strength divergence) — stability needs no truthfulness.** The
  paper states Thm 13 (Eq 142) for a *truthful* revision, but neither proof uses
  `v_ω\_\*(φ)=1`: shrinking `𝒫₁` preserves any knowledge. The audit confirms it —
  `knows_revise` and `lib_stable` depend on **no axioms at all** (fully
  constructive). Truthfulness is used *only* by `revise_valid` (Prop 13), to keep
  `ω\_\*∈𝒫₁`. So liberation is stable under *any* revision; the paper's hypothesis
  is stronger than the theorem needs.
- **F7.5 `B(s₀,a)` finiteness as an explicit list.** §8.4's "Ω is finite" becomes
  `Blist : List (EOnto n 𝒳)` enumerating the obstructions `B = {ω∈𝒫₁ | v_ω(Uₐ,ᵦ)=0}`
  (hypothesis `hB`), mirroring F6.1. Thm 14's `⇐` picks one evidence proposition
  per element of `Blist` via `Classical.choose` over `Blist.attach`.
- **F7.6 VERDICT — Thm 15 is "cute, not deep"** (the risk register's open question).
  The minimum-set-cover reading is a *restatement*: `liberates_iff_covers` proves
  "revising by `φs` liberates ⟺ `{C_φ:φ∈φs}` covers `B`", immediate from
  `reviseList_P1`. The min-equality `minLib_iff_minCover` then follows purely
  because the two predicates coincide pointwise — no optimisation content. The
  set-cover *structure* is the shape of the covering condition, not forced by
  deeper mathematics. (List length vs set cardinality: a repeated proposition
  eliminates nothing extra, captured by `Covers` ignoring multiplicity.)

**The results, as rendered** (verified signatures, all `sorry`-free):
- `knows_revise` — **Theorem 12** (Eq 139): `Knows ψ → Knows (revise φ) ψ`;
  `knows_revise_self` (Eq 140). *No axioms.*
- `lib_stable` — **Theorem 13** (Eq 142): liberation preserved by any revision.
  *No axioms.* `lib_irreversible` — **Corollary 11** (Eq 144), over sequences.
- `revise_valid` — **Proposition 13** (Eqs 137–138): truthful revision preserves
  the epistemic axioms.
- `attainable_iff` — **Theorem 14** (Eq 150): liberation attainable ⟺ every
  obstruction is ruled out by some available true proposition. `attainable_bound`
  — **Corollary 12** (≤ |B(s₀,a)| revisions).
- `liberates_iff_covers` / `minLib_iff_minCover` — **Theorem 15** (Eq 153): min
  revisions = min set cover.
- `lib_bridge` — grounds state-level `Knows (Uₐ,ᵦ)` in §7's `MayaModel.Lib s a b`.

---

## Phase 8 — §9 Inexpressibility, THE JEWEL (`Vedanta/Expressiveness/Inexpressible.lean`)

The capstone: the restricted language `ℒ_{ρ,D}` expresses all *structure* but
**cannot express the identity of the true Self** (Thm 16, the formal *neti-neti*),
so complete ontological knowledge is insufficient for liberation (Thm 18 / Cor 14).

- **F8.1 Two languages, one reduct.** `ℒ_{ρ,D}` = §5's `Epistemic.Formula`/`valu`;
  `ℒ_{ρ,D,α}` = §7's `EFormula`/`evalu`. The restricted language is interpreted on
  an extended ontology via `embed : Formula ↪ EFormula` and the **reduct lemma**
  `evalu_embed : evalu ω (embed φ) ↔ valu ω.toOnto φ` (structural induction — the
  paper's Lemma 1 machinery). *The invariance is almost a typing fact*: `valu`
  takes an `Onto`, which has no Self-component, so the restricted valuation
  provably factors through `ω.toOnto` and cannot see `h`.
- **F8.2 Expressibility / indistinguishability** (Defs 40/41) are `Expressible` and
  `Indist`, both quantifying over `ω : EOnto n 𝒳` (the class `Ω`).
- **F8.3 Exact-rank formula `Rf`** (Eq 155) — `if`-based, proved for *all* `i`
  (`valu_Rf`); recovers `f` in Thm 17's `⇒` direction.
- **F8.4 Thm 16 witnesses** are constant Self-functions `⟨o, fun _ => b⟩`,
  `⟨o, fun _ => a⟩` sharing a base `o : Onto` — `toOnto` equal by `rfl`, no
  `DecidableEq`. `a ≠ b` from `a` empirical (`ρ(a) < n`), `ρ(b) = n`.
- **F8.5 Thm 18 / Cor 14 are CONSTRUCTED** (not scoped). Unlike the §7 witness
  models (F6.5), these need only a bare `EpiState` (two predicates) with the
  obstruction `ω' = ⟨ω_*.toOnto, fun _ => a⟩`, not a full `MayaModel` with
  possibility axioms. So the intro's question — *can complete ontological knowledge
  suffice?* — gets a fully realised negative answer.
- **F8.6 Scope cut — Thm 19 / Cor 15** (attainability via distinguishability over
  an arbitrary negation-closed language `L`). These generalise Theorem 14 (§8) with
  extra language-abstraction plumbing (a sublanguage predicate, `E_L`, closure
  under `¬`). The *load-bearing instance* — `ℒ_{ρ,D}` is too weak — is Thm 18,
  proved here. The generalisation is bounded; noted, not built. §9.6 (Thm 20 /
  Cor 16 / 17) IS built.

**The results, as rendered** (verified signatures, all `sorry`-free):
- `evalu_embed` — the reduct / Lemma 1 engine.
- `invariance` — **Lemma 1** (Eq 157): same structure ⟹ same `ℒ_{ρ,D}` truth values.
- `not_expressible_self` — **Theorem 16** (Eq 158): `α(a)=b` not expressible in
  `ℒ_{ρ,D}`. The formal *neti-neti*. (**`propext` only** — essentially constructive.)
- `exists_inexpressible` — **Corollary 13**: `ℒ_{ρ,D,α}` strictly more expressive.
- `indist_iff` — **Theorem 17** (Eq 160): `ℒ_{ρ,D}`-indistinguishable ⟺ equal
  rank & dependence.
- `no_lib_by_structure` — **Theorem 18** (Eq 163): no structural revision liberates
  past a wrong-Self look-alike. (**`propext` only**.)
- `complete_knowledge_insufficient` — **Corollary 14**: complete ontological
  knowledge ∧ still under Māyā. The intro's question, answered negatively.
- `uab_iff_ub_ha` — **Theorem 20** (Eq 171): `Uₐ,ᵦ ≡ Uᵦ ∧ Hₐ`. With `Haf` (Eq 170,
  a De-Morgan disjunction). Underwrites Cor 16/17: you reach the Self by knowing its
  *independence* + the *uniqueness* of Brahman, never by naming it — the via negativa.

**§3–§9 COMPLETE.** Eight phases, one handover chain, Lean kernel as auditor. From
the axioms: Brahman exists and is unique, Ātman = Brahman, Māyā is concealment,
liberation is stable and attainable — and the identity at the heart of it all is
*inexpressible in the language of structure alone*. *Neti, neti.*
