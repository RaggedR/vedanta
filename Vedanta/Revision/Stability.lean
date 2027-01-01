import Vedanta.Maya.Liberation

/-!
# §8 — Epistemic Revision and the Attainability of Liberation

Formalises §8 of Ghojogh (arXiv 2612.47808): transitions *between* epistemic
states. An individual acquires a true proposition φ and *revises* — eliminating
the possible ontologies inconsistent with φ (Advaita *sublation*, Bādha). The
results: established knowledge is preserved (Thm 12), liberation once attained is
never lost (Thm 13, Cor 11), liberation is attainable iff the available evidence
rules out every obstruction (Thm 14), and the minimum number of revisions is a
minimum set cover (Thm 15). Mathlib-free.

**The single cut (traced from the proofs).** Revision only ever *shrinks* `𝒫₁`:
`𝒫₁(s') = 𝒫₁(s) ∩ T(φ)` (Eq 135). Every §8.2–8.3 result is then monotonicity of
`⊆` under shrinking — knowledge is a superset condition `𝒫₁ ⊆ T(ψ)`, preserved
when `𝒫₁` shrinks. So we model an epistemic state by its two possibility-set
*predicates* (the paper identifies `s` with `(𝒫₀(s), 𝒫₁(s))`), and "knows ψ in
mode 1" is the single predicate `𝒫₁ ⊆ T(ψ)`. Liberation is that predicate at
`ψ = Uₐ,ᵦ` (Eq 149 / Thm 11), so **Thm 13 is literally Thm 12 instantiated at
`Uₐ,ᵦ`**.

Faithfulness (`FAITHFULNESS.md`):

- **F7.1 A state is its possibility sets.** `EpiState` is the pair of predicates
  `(P0, P1) : (EOnto n 𝒳 → Prop)²` — the paper's `(𝒫₀(s), 𝒫₁(s))`. `Valid`
  records the epistemic axioms (∅≠𝒫₀⊆𝒫₁, ω\_\* ∈ 𝒫₁). §8 works at this level and
  **bridges to §7** via `ofMaya` / `lib_bridge`; this is faithful (the paper
  identifies a state with its sets) and sidesteps positing a closure operation on
  an abstract state space `𝒮`.
- **F7.2 Revision (Def 37) is a total operation `revise`.** `𝒫₁` shrinks to
  `𝒫₁ ∩ T(φ)`; `𝒫₀` follows the paper's two cases, written `if`-free as a
  disjunction (the first case when `𝒫₀ ∩ T(φ) ≠ ∅`, else `𝒫₁(s')`) so no
  `Decidable (∃ ω, …)` is needed in bare core.
- **F7.3 Knowledge is a superset predicate.** `Knows e φ := ∀ ω, e.P1 ω →
  v_ω(φ)`. It is both `K(·;1)` and — at `φ = Uₐ,ᵦ` — liberation (Eq 149). Thm 12,
  13 and Cor 11 are stated for arbitrary `φ`; liberation is the instance.
- **F7.4 FINDING — Thm 13 does not need truthfulness.** The paper states stability
  (Eq 142) for a *truthful* revision, but neither its proof nor ours uses
  `v_ω\_\*(φ)=1`: shrinking `𝒫₁` alone preserves any knowledge. Truthfulness is
  needed only by Prop 13 (that revision preserves `ω\_\* ∈ 𝒫₁`, i.e. *validity*).
  So liberation is stable under *any* revision; the hypothesis is stronger than the
  theorem requires. Logged as a genuine paper↔formalisation divergence in strength.
- **F7.5 Finiteness of the obstruction set `B(s₀,a)`** (§8.4: "Ω is finite") is an
  explicit `Blist : List (EOnto n 𝒳)` enumerating `B = {ω ∈ 𝒫₁ | v_ω(Uₐ,ᵦ)=0}`
  (`hB`), mirroring F6.1. Thm 14's `⇐` picks one evidence proposition per element
  of `Blist` (via `Classical.choose`).
- **F7.6 VERDICT — Thm 15 is "cute, not deep" (risk register).** The minimum-set-
  cover reading is a *restatement*: `thm15_liberates_iff_covers` shows revising by
  `φs` liberates **iff** `{C_φ : φ ∈ φs}` covers `B`. The whole content is this
  equivalence (immediate from `reviseList_P1`); the min-equality `MinLib k ↔
  MinCover k` then follows because the two predicates coincide pointwise. The
  set-cover structure is not forced by deeper mathematics — it is the shape of the
  covering condition. Recorded as the answer the plan asked for.
-/

namespace Vedanta
namespace Revision

open Ontology Epistemic NonDuality Maya

universe u v w

variable {n : Nat} {𝒳 : Type u}

/-! ## Def 36–37 — truth sets, epistemic states, and revision -/

/-- **Paper Def 36** (truth set, Eq 132): `T(φ) = {ω | v_ω(φ)=1}`. Rendered as its
membership predicate `fun ω => evalu ω φ`; `ω ∈ T(φ)` is `evalu ω φ`. -/
abbrev TruthSet (φ : EFormula 𝒳) : EOnto n 𝒳 → Prop := fun ω => evalu ω φ

/-- **Paper §8.1** — an epistemic state *is* its two possibility-set predicates
`(𝒫₀(s), 𝒫₁(s))` (F7.1). -/
structure EpiState (n : Nat) (𝒳 : Type u) where
  /-- `𝒫₀(s)`, ontologies possible under conceptual acceptance. -/
  P0 : EOnto n 𝒳 → Prop
  /-- `𝒫₁(s)`, ontologies possible under direct realization. -/
  P1 : EOnto n 𝒳 → Prop

/-- The epistemic axioms at a state (Def 19/20 + Axioms 5/6), relative to the
actual ontology `ω_*`: `∅ ≠ 𝒫₀ ⊆ 𝒫₁` and `ω_* ∈ 𝒫₁`. -/
structure EpiState.Valid (e : EpiState n 𝒳) (ωstar : EOnto n 𝒳) : Prop where
  /-- `𝒫₀(s) ≠ ∅`. -/
  p0_ne : ∃ ω, e.P0 ω
  /-- **Axiom 6**: `𝒫₀(s) ⊆ 𝒫₁(s)`. -/
  incl : ∀ ω, e.P0 ω → e.P1 ω
  /-- **Axiom 5**: `ω_* ∈ 𝒫₁(s)`. -/
  reliable : e.P1 ωstar

/-- **Paper Def 37** (epistemic revision, Eqs 135–136). `𝒫₁` shrinks to
`𝒫₁ ∩ T(φ)`. `𝒫₀` is `𝒫₀ ∩ T(φ)` when that is nonempty, else `𝒫₁(s')` — written
`if`-free (F7.2). -/
def EpiState.revise (e : EpiState n 𝒳) (φ : EFormula 𝒳) : EpiState n 𝒳 where
  P1 := fun ω => e.P1 ω ∧ evalu ω φ
  P0 := fun ω =>
    (e.P0 ω ∧ evalu ω φ) ∨
      ((¬ ∃ ω₀, e.P0 ω₀ ∧ evalu ω₀ φ) ∧ e.P1 ω ∧ evalu ω φ)

/-- `𝒫₁(s')` is exactly `𝒫₁(s) ∩ T(φ)` (Eq 135), definitionally. -/
theorem EpiState.revise_P1 (e : EpiState n 𝒳) (φ : EFormula 𝒳) (ω : EOnto n 𝒳) :
    (e.revise φ).P1 ω ↔ e.P1 ω ∧ evalu ω φ := Iff.rfl

/-- Revision over a finite sequence of propositions (left fold). -/
def EpiState.reviseList (e : EpiState n 𝒳) (φs : List (EFormula 𝒳)) : EpiState n 𝒳 :=
  φs.foldl (fun acc φ => acc.revise φ) e

/-- **Paper Eq 151**: `𝒫₁(sₖ) = 𝒫₁(s₀) ∩ ⋂ᵢ T(φᵢ)`. -/
theorem EpiState.reviseList_P1 (e : EpiState n 𝒳) :
    ∀ (φs : List (EFormula 𝒳)) (ω : EOnto n 𝒳),
      (e.reviseList φs).P1 ω ↔ e.P1 ω ∧ ∀ φ ∈ φs, evalu ω φ := by
  intro φs
  induction φs generalizing e with
  | nil => intro ω; exact ⟨fun h => ⟨h, by intro φ hφ; nomatch hφ⟩, fun h => h.1⟩
  | cons φ φs ih =>
    intro ω
    rw [EpiState.reviseList, List.foldl_cons]
    show (EpiState.reviseList (e.revise φ) φs).P1 ω ↔ _
    rw [ih]
    constructor
    · rintro ⟨⟨h1, hφ⟩, hrest⟩
      exact ⟨h1, fun ψ hψ => (List.mem_cons.mp hψ).elim (fun h => h ▸ hφ) (hrest ψ)⟩
    · rintro ⟨h1, hall⟩
      exact ⟨⟨h1, hall φ (List.mem_cons.mpr (Or.inl rfl))⟩,
        fun ψ hψ => hall ψ (List.mem_cons.mpr (Or.inr hψ))⟩

/-! ## §8.2 — preservation of the axioms and of established knowledge -/

/-- **Paper Prop 13** (preservation of the epistemic axioms, Eqs 137–138): a
*truthful* revision of a valid state is valid. Truthfulness `v_ω\_\*(φ)=1` is used
exactly here — to keep `ω_*` in `𝒫₁(s')`. -/
theorem EpiState.revise_valid (e : EpiState n 𝒳) {ωstar : EOnto n 𝒳}
    (hv : e.Valid ωstar) (φ : EFormula 𝒳) (htrue : evalu ωstar φ) :
    (e.revise φ).Valid ωstar where
  p0_ne := by
    rcases Classical.em (∃ ω₀, e.P0 ω₀ ∧ evalu ω₀ φ) with h | h
    · obtain ⟨ω₀, hω₀⟩ := h
      exact ⟨ω₀, Or.inl hω₀⟩
    · exact ⟨ωstar, Or.inr ⟨h, hv.reliable, htrue⟩⟩
  incl := by
    intro ω hω
    rcases hω with ⟨h0, hφ⟩ | ⟨_, h1, hφ⟩
    · exact ⟨hv.incl ω h0, hφ⟩
    · exact ⟨h1, hφ⟩
  reliable := ⟨hv.reliable, htrue⟩

/-- **Knowledge in mode 1** at a state: `s ⊨ K(φ;1)`, i.e. `𝒫₁(s) ⊆ T(φ)`. -/
def EpiState.Knows (e : EpiState n 𝒳) (φ : EFormula 𝒳) : Prop :=
  ∀ ω, e.P1 ω → evalu ω φ

/-- **Paper Theorem 12** (preservation of established knowledge, Eq 139): whatever
is known in mode 1 stays known after revision — `𝒫₁` only shrinks. No truthfulness
needed (F7.4). -/
theorem EpiState.knows_revise (e : EpiState n 𝒳) {ψ : EFormula 𝒳} (h : e.Knows ψ)
    (φ : EFormula 𝒳) : (e.revise φ).Knows ψ :=
  fun ω hω => h ω hω.1

/-- **Paper Theorem 12** (Eq 140): the newly established proposition is known at the
revised state. -/
theorem EpiState.knows_revise_self (e : EpiState n 𝒳) (φ : EFormula 𝒳) :
    (e.revise φ).Knows φ :=
  fun _ hω => hω.2

/-! ## §8.3 — stability and irreversibility of liberation

Liberation is `Knows Uₐ,ᵦ` (Eq 149 / Thm 11). We keep the target proposition
abstract as `U`, so these are general knowledge-preservation facts; liberation is
the instance `U = Uabf elems a b` (see the bridge at the end). -/

/-- **Paper Theorem 13** (Stability of Liberation, Eq 142): liberation — `Knows U` —
is preserved by *any* revision. This is `knows_revise` at `ψ = U`; the paper's
truthfulness hypothesis is not needed (F7.4). -/
theorem EpiState.lib_stable (e : EpiState n 𝒳) {U : EFormula 𝒳} (hlib : e.Knows U)
    (φ : EFormula 𝒳) : (e.revise φ).Knows U :=
  e.knows_revise hlib φ

/-- **Paper Corollary 11** (Irreversibility of Liberation, Eq 144): once liberated,
liberated after every finite sequence of revisions. -/
theorem EpiState.lib_irreversible (e : EpiState n 𝒳) {U : EFormula 𝒳} (hlib : e.Knows U)
    (φs : List (EFormula 𝒳)) : (e.reviseList φs).Knows U := by
  intro ω hω
  exact hlib ω ((e.reviseList_P1 φs ω).mp hω).1

/-! ## §8.4 — attainability of liberation

`B(s,a) = {ω ∈ 𝒫₁(s) | v_ω(Uₐ,ᵦ)=0}` (Eq 148), the obstructions. Liberation ⟺
`B = ∅` (Eq 149). Available evidence is a predicate `Ev : EFormula 𝒳 → Prop`
(`E ⊆ ℒ_{ρ,D,α}`). -/

/-- **Paper Eq 148** — the obstruction set `B(s,a)`: ontologies in `𝒫₁(s)`
falsifying the target `U`. -/
def EpiState.Obstr (e : EpiState n 𝒳) (U : EFormula 𝒳) (ω : EOnto n 𝒳) : Prop :=
  e.P1 ω ∧ ¬ evalu ω U

/-- **Paper Eq 149**: liberation (`Knows U`) iff there is no obstruction. -/
theorem EpiState.knows_iff_no_obstr (e : EpiState n 𝒳) (U : EFormula 𝒳) :
    e.Knows U ↔ ∀ ω, ¬ e.Obstr U ω := by
  constructor
  · intro h ω hob; exact hob.2 (h ω hob.1)
  · intro h ω hω
    rcases Classical.em (evalu ω U) with he | he
    · exact he
    · exact absurd ⟨hω, he⟩ (h ω)

/-- **Paper Theorem 14** (Attainability of Liberation, Eq 150): with `B(s₀,a)`
enumerated by `Blist` (F7.5), liberation is attainable from `e` using evidence `Ev`
**iff** every obstruction is ruled out by some available proposition. -/
theorem EpiState.attainable_iff (e : EpiState n 𝒳) (U : EFormula 𝒳)
    (Ev : EFormula 𝒳 → Prop) (Blist : List (EOnto n 𝒳))
    (hB : ∀ ω, e.Obstr U ω ↔ ω ∈ Blist) :
    (∀ ω, e.Obstr U ω → ∃ φ, Ev φ ∧ ¬ evalu ω φ)
      ↔ ∃ φs, (∀ φ ∈ φs, Ev φ) ∧ (e.reviseList φs).Knows U := by
  constructor
  · -- (⇐ of paper): build one eliminating proposition per obstruction.
    intro hcov
    -- choose, for each ω ∈ Blist, an evidence φ with ¬ v_ω(φ).
    let pick : (ω : EOnto n 𝒳) → ω ∈ Blist → EFormula 𝒳 :=
      fun ω hω => Classical.choose (hcov ω ((hB ω).mpr hω))
    have pick_ev : ∀ ω (hω : ω ∈ Blist), Ev (pick ω hω) :=
      fun ω hω => (Classical.choose_spec (hcov ω ((hB ω).mpr hω))).1
    have pick_kill : ∀ ω (hω : ω ∈ Blist), ¬ evalu ω (pick ω hω) :=
      fun ω hω => (Classical.choose_spec (hcov ω ((hB ω).mpr hω))).2
    refine ⟨Blist.attach.map (fun p => pick p.1 p.2), ?_, ?_⟩
    · intro φ hφ
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hφ
      exact pick_ev p.1 p.2
    · intro ω hω
      have hω1 : e.P1 ω ∧ ∀ φ ∈ Blist.attach.map (fun p => pick p.1 p.2), evalu ω φ :=
        (e.reviseList_P1 _ ω).mp hω
      rcases Classical.em (evalu ω U) with he | he
      · exact he
      · -- ω is an obstruction, so ω ∈ Blist, so its own `pick` kills it — contradiction.
        have hob : e.Obstr U ω := ⟨hω1.1, he⟩
        have hωB : ω ∈ Blist := (hB ω).mp hob
        have : evalu ω (pick ω hωB) :=
          hω1.2 (pick ω hωB) (List.mem_map.mpr ⟨⟨ω, hωB⟩, List.mem_attach _ _, rfl⟩)
        exact absurd this (pick_kill ω hωB)
  · -- (⇒ of paper): any liberating sequence witnesses the covering condition.
    rintro ⟨φs, hEv, hlib⟩ ω hob
    rcases Classical.em (∃ φ, Ev φ ∧ ¬ evalu ω φ) with h | h
    · exact h
    · -- else ω satisfies every available φ, hence survives into 𝒫₁(sₖ) and U holds — contra.
      exfalso
      have hall : ∀ φ ∈ φs, evalu ω φ := by
        intro φ hφ
        rcases Classical.em (evalu ω φ) with he | he
        · exact he
        · exact absurd ⟨φ, hEv φ hφ, he⟩ h
      have : (e.reviseList φs).P1 ω := (e.reviseList_P1 φs ω).mpr ⟨hob.1, hall⟩
      exact hob.2 (hlib ω this)

/-- **Paper Corollary 12** (upper bound): if attainable, at most `|B(s₀,a)|`
revisions suffice — the witness sequence built above has length `|Blist|`. -/
theorem EpiState.attainable_bound (e : EpiState n 𝒳) (U : EFormula 𝒳)
    (Ev : EFormula 𝒳 → Prop) (Blist : List (EOnto n 𝒳))
    (hB : ∀ ω, e.Obstr U ω ↔ ω ∈ Blist)
    (hcov : ∀ ω, e.Obstr U ω → ∃ φ, Ev φ ∧ ¬ evalu ω φ) :
    ∃ φs, φs.length ≤ Blist.length ∧ (∀ φ ∈ φs, Ev φ) ∧ (e.reviseList φs).Knows U := by
  let pick : (ω : EOnto n 𝒳) → ω ∈ Blist → EFormula 𝒳 :=
    fun ω hω => Classical.choose (hcov ω ((hB ω).mpr hω))
  refine ⟨Blist.attach.map (fun p => pick p.1 p.2), ?_, ?_, ?_⟩
  · have hlen : (Blist.attach.map (fun p => pick p.1 p.2)).length = Blist.length := by
      rw [List.length_map, List.length_attach]
    omega
  · intro φ hφ
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hφ
    exact (Classical.choose_spec (hcov p.1 ((hB p.1).mpr p.2))).1
  · intro ω hω
    have hω1 := (e.reviseList_P1 _ ω).mp hω
    rcases Classical.em (evalu ω U) with he | he
    · exact he
    · have hωB : ω ∈ Blist := (hB ω).mp ⟨hω1.1, he⟩
      have hkill : ¬ evalu ω (pick ω hωB) :=
        (Classical.choose_spec (hcov ω ((hB ω).mpr hωB))).2
      exact absurd (hω1.2 (pick ω hωB)
        (List.mem_map.mpr ⟨⟨ω, hωB⟩, List.mem_attach _ _, rfl⟩)) hkill

/-! ## §8.5 — minimum revisions = minimum set cover

`C_φ = B(s₀,a) \ T(φ)` (Eq 152): the obstructions eliminated by `φ`. A set of
propositions *covers* `B` iff every obstruction is eliminated by one of them. The
whole content of Thm 15 is that revising-by-`φs` liberates ⟺ `φs` covers `B`. -/

/-- A sequence `φs` *covers* the obstruction list `Blist`: every obstruction is
eliminated by some `φ ∈ φs` (i.e. `⋃_{φ∈φs} C_φ = B`). -/
def Covers (φs : List (EFormula 𝒳)) (Blist : List (EOnto n 𝒳)) : Prop :=
  ∀ ω ∈ Blist, ∃ φ ∈ φs, ¬ evalu ω φ

/-- **The core of Paper Theorem 15**: revising by `φs` liberates **iff** `φs`
covers `B`. Everything in §8.5 (including the set-cover reading) is this
equivalence — immediate from `reviseList_P1` (F7.6). -/
theorem EpiState.liberates_iff_covers (e : EpiState n 𝒳) (U : EFormula 𝒳)
    (Blist : List (EOnto n 𝒳)) (hB : ∀ ω, e.Obstr U ω ↔ ω ∈ Blist)
    (φs : List (EFormula 𝒳)) :
    (e.reviseList φs).Knows U ↔ Covers φs Blist := by
  constructor
  · intro hlib ω hωB
    have hob : e.Obstr U ω := (hB ω).mpr hωB
    rcases Classical.em (∃ φ ∈ φs, ¬ evalu ω φ) with h | h
    · exact h
    · -- else ω satisfies all of φs, survives, U holds — contradicts obstruction.
      exfalso
      have hall : ∀ φ ∈ φs, evalu ω φ := by
        intro φ hφ
        rcases Classical.em (evalu ω φ) with he | he
        · exact he
        · exact absurd ⟨φ, hφ, he⟩ h
      exact hob.2 (hlib ω ((e.reviseList_P1 φs ω).mpr ⟨hob.1, hall⟩))
  · intro hcov ω hω
    have hω1 := (e.reviseList_P1 φs ω).mp hω
    rcases Classical.em (evalu ω U) with he | he
    · exact he
    · obtain ⟨φ, hφs, hkill⟩ := hcov ω ((hB ω).mp ⟨hω1.1, he⟩)
      exact absurd (hω1.2 φ hφs) hkill

/-- `k` is the minimum number of revisions for liberation: achievable by a
length-`k` evidence sequence, and no shorter one works. -/
def MinLib (e : EpiState n 𝒳) (U : EFormula 𝒳) (Ev : EFormula 𝒳 → Prop) (k : Nat) : Prop :=
  (∃ φs, φs.length = k ∧ (∀ φ ∈ φs, Ev φ) ∧ (e.reviseList φs).Knows U) ∧
    (∀ φs, (∀ φ ∈ φs, Ev φ) → (e.reviseList φs).Knows U → k ≤ φs.length)

/-- `k` is the minimum set-cover size: a length-`k` cover of `Blist` exists from
`Ev`, and none is shorter. -/
def MinCover (Ev : EFormula 𝒳 → Prop) (Blist : List (EOnto n 𝒳)) (k : Nat) : Prop :=
  (∃ φs, φs.length = k ∧ (∀ φ ∈ φs, Ev φ) ∧ Covers φs Blist) ∧
    (∀ φs, (∀ φ ∈ φs, Ev φ) → Covers φs Blist → k ≤ φs.length)

/-- **Paper Theorem 15** (Eq 153): the minimum number of epistemic revisions for
liberation *equals* the minimum set cover of `B(s₀,a)`. A direct consequence of
`liberates_iff_covers` (the two minimands coincide pointwise). -/
theorem EpiState.minLib_iff_minCover (e : EpiState n 𝒳) (U : EFormula 𝒳)
    (Ev : EFormula 𝒳 → Prop) (Blist : List (EOnto n 𝒳))
    (hB : ∀ ω, e.Obstr U ω ↔ ω ∈ Blist) (k : Nat) :
    MinLib e U Ev k ↔ MinCover Ev Blist k := by
  have hEq := fun φs => e.liberates_iff_covers U Blist hB φs
  constructor
  · rintro ⟨⟨φs, hlen, hEv, hlib⟩, hmin⟩
    exact ⟨⟨φs, hlen, hEv, (hEq φs).mp hlib⟩,
      fun ψs hEvψ hcov => hmin ψs hEvψ ((hEq ψs).mpr hcov)⟩
  · rintro ⟨⟨φs, hlen, hEv, hcov⟩, hmin⟩
    exact ⟨⟨φs, hlen, hEv, (hEq φs).mpr hcov⟩,
      fun ψs hEvψ hlib => hmin ψs hEvψ ((hEq ψs).mp hlib)⟩

/-! ## Bridge to §7 — grounding `EpiState` in a `MayaModel`

The state arising from a `MayaModel` at `s` is its pair of possibility predicates;
it is valid, and its `Knows (Uₐ,ᵦ)` is exactly §7's liberation `Lib s a b`. -/

variable {𝒮 : Type v}

/-- The epistemic state of a `MayaModel` at state `s`. -/
def ofMaya (M : MayaModel n 𝒳 𝒮) (s : 𝒮) : EpiState n 𝒳 :=
  ⟨M.poss false s, M.poss true s⟩

/-- States arising from a `MayaModel` satisfy the epistemic axioms. -/
theorem ofMaya_valid (M : MayaModel n 𝒳 𝒮) (s : 𝒮) : (ofMaya M s).Valid M.eActual :=
  { p0_ne := M.poss_ne false s
    incl := M.ax_incl s
    reliable := M.ax_reliable s }

/-- **The bridge**: §8's state-level liberation `Knows (Uₐ,ᵦ)` is exactly §7's
`MayaModel.Lib s a b`. So Thm 12–15 apply to genuine Māyā/liberation. -/
theorem lib_bridge [DecidableEq 𝒳] (M : MayaModel n 𝒳 𝒮) (s : 𝒮) {a b : 𝒳} (ha : M.Emp a)
    (hb : M.rank b = n) :
    (ofMaya M s).Knows (Uabf M.elems a b) ↔ M.Lib s a b := by
  rw [M.lib_iff_realization s ha hb]
  exact Iff.rfl

end Revision
end Vedanta
