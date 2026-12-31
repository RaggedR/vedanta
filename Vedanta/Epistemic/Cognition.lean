import Vedanta.Epistemic.Language

/-!
# §5.5–5.7 — Possible Ontologies, Cognition, and the Knowledge Operator

Formalises §5.5–§5.7 of Ghojogh (arXiv 2612.47808): possible ontologies `ω=(f,d)`,
the extended language `ℒ_{ρ,D}`, epistemic possibility sets, the two modes of
cognition, the knowledge operator `K`, and its properties (factivity, inclusion,
consistency, preservation, distribution). Mathlib-free.

Design notes (`FAITHFULNESS.md`):

- **F4.1 Possible ontology `ω = (f, d)`** (Def 16) is `Onto`: a bounded rank
  function `f` and a dependence relation `d : 𝒳 → 𝒳 → Prop`. The set `Ω` of all
  possible ontologies is just the type `Onto n 𝒳`. Possible ontologies need *not*
  satisfy the §4 axioms — that is the point (an individual may misunderstand).
- **F4.2 Extended language `ℒ_{ρ,D}`** (Def 17) is `Formula 𝒳`, with **two** atom
  kinds — `eatom i x` (`Eᵢ(x)`) and `datom x y` (`D(x,y)`) — closed under `¬,∧`.
- **F4.3 `Prop`-valued semantics.** Since a possible ontology's `d` is an
  *arbitrary* relation (not decidable), the valuation `valu ω : Formula → Prop`
  is `Prop`-valued (`¬` = `¬`, `∧` = `∧`), not `Bool`. `v_ω(φ) = 1` reads as
  "`valu ω φ` holds". (Phase 3's `ℒ_ρ` kept a `Bool` `eval` for its decidable
  rank-only atoms; here that is impossible and unnecessary.)
- **F4.4 Possibility sets as predicates.** `𝒫_ℓ(s) ⊆ Ω` (Def 19/20) is the
  predicate `poss ℓ s : Onto → Prop`; nonemptiness `𝒫_ℓ(s) ≠ ∅` is a witness
  field. The mode `ℓ ∈ {0,1}` is `Bool`: `false` = conceptual acceptance,
  `true` = direct realization.
- **F4.5 `K` is a box modality.** `s ⊨ K(φ;ℓ) ⟺ ∀ ω ∈ 𝒫_ℓ(s), v_ω(φ) = 1`
  (Def 21) is `∀ ω, poss ℓ s ω → valu ω φ`. "Actual truth" `v(φ) = v_{ω_*}(φ)` is
  `valu actualOnto φ`, where `actualOnto = (ρ, D)` (Eq 58).
- **F4.6 Theorem 6 (characterisation of factivity) is scoped out.** Its hard
  (necessity) direction needs the *characteristic formula* `χ_ω` — a conjunction
  over *all* atoms, hence `[Fintype 𝒳]` and a finite-conjunction construction.
  The **sufficiency** direction (`ω_* ∈ 𝒫_ℓ(s) ⟹ factive`, `factive_of_mem`) is
  kept; it is the half Prop 7 and §6 actually use.
- **F4.7 `⊨ φ→ψ`** (Def 23 validity of the implication) is rendered as the
  semantic entailment `∀ ω, valu ω φ → valu ω ψ` — exactly "the implication
  formula is true in every possible ontology".
-/

namespace Vedanta
namespace Epistemic

open Ontology

universe u v

variable {𝒳 : Type u} {n : Nat} {𝒮 : Type v}

/-! ## Def 16 — possible ontologies, and Def 17/18 — the extended language -/

/-- **Paper Def 16** (Possible ontology `ω = (f, d)`): a bounded rank function and
a dependence relation. The type of all of these is the paper's `Ω` (Eq 57). -/
structure Onto (n : Nat) (𝒳 : Type u) where
  /-- A possible ontological rank function. -/
  f : 𝒳 → Nat
  /-- `f(x) ∈ ℛ_n`. -/
  f_le : ∀ x, f x ≤ n
  /-- A possible ontological dependence relation. -/
  d : 𝒳 → 𝒳 → Prop

/-- **Paper Def 17** (Extended language `ℒ_{ρ,D}`): formulas over existence atoms
`Eᵢ(x)` **and** dependence atoms `D(x,y)`, closed under `¬, ∧`. -/
inductive Formula (𝒳 : Type u) : Type u where
  /-- `Eᵢ(x)`. -/
  | eatom : Nat → 𝒳 → Formula 𝒳
  /-- `D(x,y)`. -/
  | datom : 𝒳 → 𝒳 → Formula 𝒳
  /-- `¬φ`. -/
  | neg : Formula 𝒳 → Formula 𝒳
  /-- `φ ∧ ψ`. -/
  | conj : Formula 𝒳 → Formula 𝒳 → Formula 𝒳

/-- **Paper Def 18** (Truth valuation in a possible ontology): `Prop`-valued
(F4.3). `v_ω(Eᵢ(x)) = [f x ≥ i]`, `v_ω(D(x,y)) = [(x,y) ∈ d]`. -/
def valu (ω : Onto n 𝒳) : Formula 𝒳 → Prop
  | .eatom i x => i ≤ ω.f x
  | .datom x y => ω.d x y
  | .neg φ => ¬ valu ω φ
  | .conj φ ψ => valu ω φ ∧ valu ω ψ

/-! ## Def 19–21 — the cognition model and the knowledge operator -/

/-- **Paper Def 19/20** (epistemic possibility sets) + **Axioms 5, 6**. A
`CognitionModel` is an `OntoModel` (giving the actual `ω_* = (ρ, D)`) with, for
each cognition mode `ℓ : Bool` and state `s`, a nonempty possibility set
`𝒫_ℓ(s) = poss ℓ s`. `ℓ = false` is conceptual acceptance, `ℓ = true` direct
realization. -/
structure CognitionModel (n : Nat) (𝒳 : Type u) (𝒮 : Type v) extends OntoModel n 𝒳 where
  /-- `𝒫_ℓ(s)`, the ontologies considered possible in mode `ℓ`, state `s`. -/
  poss : Bool → 𝒮 → Onto n 𝒳 → Prop
  /-- `𝒫_ℓ(s) ≠ ∅` (Def 19/20). -/
  poss_ne : ∀ ℓ s, ∃ ω, poss ℓ s ω
  /-- **Axiom 5** (reliability of direct realization): `ω_* ∈ 𝒫_1(s)`. -/
  ax_reliable : ∀ s, poss true s ⟨rank, rank_le, D⟩
  /-- **Axiom 6** (inclusion): `𝒫_0(s) ⊆ 𝒫_1(s)`. -/
  ax_incl : ∀ s ω, poss false s ω → poss true s ω

/-- The actual ontology `ω_* = (ρ, D)` (Eq 58). -/
def CognitionModel.actualOnto (M : CognitionModel n 𝒳 𝒮) : Onto n 𝒳 :=
  ⟨M.rank, M.rank_le, M.D⟩

/-- **Paper Def 21** (Knowledge operator): `s ⊨ K(φ;ℓ)` iff `φ` is true in every
ontology the individual considers possible in mode `ℓ`. A box modality. -/
def CognitionModel.K (M : CognitionModel n 𝒳 𝒮) (s : 𝒮) (ℓ : Bool) (φ : Formula 𝒳) :
    Prop :=
  ∀ ω, M.poss ℓ s ω → valu ω φ

/-! ## §5.7 — properties of cognition -/

/-- **Paper Prop 7** (first half, factivity of direct realization): what is
*directly realized* is actually true. Uses Axiom 5. -/
theorem CognitionModel.factive_realization (M : CognitionModel n 𝒳 𝒮) (s : 𝒮)
    (φ : Formula 𝒳) : M.K s true φ → valu M.actualOnto φ :=
  fun h => h M.actualOnto (M.ax_reliable s)

-- Prop 7 (second half): `K(·;0)` (conceptual acceptance) is *not* necessarily
-- factive — the individual may accept a false proposition. This is a
-- counterexample claim (Example 14/15: a believed snake that is really a rope);
-- formalising a concrete `CognitionModel` witness is out of scope for this phase.

/-- **Paper Prop 8(1)** (Inclusion): direct realization implies conceptual
acceptance. Uses Axiom 6. -/
theorem CognitionModel.incl (M : CognitionModel n 𝒳 𝒮) (s : 𝒮) (φ : Formula 𝒳) :
    M.K s true φ → M.K s false φ :=
  fun h ω hω => h ω (M.ax_incl s ω hω)

/-- **Paper Prop 8(2)** (Consistency): one cannot accept both a proposition and
its negation in the same mode. Uses nonemptiness of `𝒫_ℓ(s)`. -/
theorem CognitionModel.consistent (M : CognitionModel n 𝒳 𝒮) (s : 𝒮) (ℓ : Bool)
    (φ : Formula 𝒳) : M.K s ℓ φ → ¬ M.K s ℓ (.neg φ) := by
  intro hk hkn
  obtain ⟨ω, hω⟩ := M.poss_ne ℓ s
  exact hkn ω hω (hk ω hω)

/-- **Paper Prop 8(3)** (Preservation of logical implication): if `φ ⊨ ψ` in every
possible ontology, then accepting `φ` forces accepting `ψ`. -/
theorem CognitionModel.preservation (M : CognitionModel n 𝒳 𝒮) (s : 𝒮) (ℓ : Bool)
    (φ ψ : Formula 𝒳) (h : ∀ ω : Onto n 𝒳, valu ω φ → valu ω ψ) :
    M.K s ℓ φ → M.K s ℓ ψ :=
  fun hk ω hω => h ω (hk ω hω)

/-- **Paper Prop 8(4)** (Distribution over conjunction). -/
theorem CognitionModel.distrib_conj (M : CognitionModel n 𝒳 𝒮) (s : 𝒮) (ℓ : Bool)
    (φ ψ : Formula 𝒳) : M.K s ℓ (.conj φ ψ) ↔ M.K s ℓ φ ∧ M.K s ℓ ψ := by
  constructor
  · intro h
    exact ⟨fun ω hω => (h ω hω).1, fun ω hω => (h ω hω).2⟩
  · rintro ⟨h1, h2⟩ ω hω
    exact ⟨h1 ω hω, h2 ω hω⟩

/-! ## Prop 6 + factivity sufficiency -/

/-- **Paper Prop 6** (Attributed existence and conceptual acceptance): when the
individual is *certain* of `x`'s rank (every conceptually-possible ontology
assigns it the same `k`), conceptual acceptance of `Eᵢ(x)` is exactly `i ≤ k` —
i.e. the attributed existence predicate `Êᵢ(s,x)`. -/
theorem CognitionModel.prop6 (M : CognitionModel n 𝒳 𝒮) (s : 𝒮) (x : 𝒳) (k i : Nat)
    (hcert : ∀ ω, M.poss false s ω → ω.f x = k) :
    M.K s false (.eatom i x) ↔ i ≤ k := by
  unfold CognitionModel.K
  constructor
  · intro h
    obtain ⟨ω, hω⟩ := M.poss_ne false s
    have hv : valu ω (.eatom i x) := h ω hω
    simp only [valu] at hv
    rw [hcert ω hω] at hv
    exact hv
  · intro hik ω hω
    simp only [valu]
    rw [hcert ω hω]
    exact hik

/-- **Paper Theorem 6** (sufficiency direction, F4.6): if the actual ontology is
among those considered possible in mode `ℓ`, then `K(·;ℓ)` is factive in `s`. The
converse (necessity) needs the characteristic formula and `Fintype 𝒳`, and is out
of scope. -/
theorem CognitionModel.factive_of_mem (M : CognitionModel n 𝒳 𝒮) (s : 𝒮) (ℓ : Bool)
    (hmem : M.poss ℓ s M.actualOnto) (φ : Formula 𝒳) :
    M.K s ℓ φ → valu M.actualOnto φ :=
  fun h => h M.actualOnto hmem

end Epistemic
end Vedanta
