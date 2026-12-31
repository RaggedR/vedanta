import Vedanta.Ontology.Dependence

/-!
# §5.1–5.4 — The Epistemic Layer and the Object Language

Formalises §5.1–§5.4 of Ghojogh (arXiv 2612.47808): attributed ontological ranks
`ρ̂`, ontological error and ignorance, the object **language** `ℒ_ρ` (syntax +
two-valued semantics), and the equivalence of ontological and logical correctness
(Theorem 5). Mathlib-free.

Design decision (the one load-bearing choice of the build, plan §7):

- **F3.1** The object language `ℒ_ρ` (Def 13) is the `inductive Form 𝒳`: atoms
  `Eᵢ(x)` (constructor `atom i x`, `i : Nat`), closed under `neg` and `conj`.
  This is literally "the smallest set containing the atoms and closed under
  `¬, ∧`" — the free algebra on those operations, i.e. the initial object the
  paper's Def 13 describes. `∨, →, ↔` are *derived* (not primitive), matching the
  paper. Atom index `i` ranges over all `Nat` (cf. F1.3); `i = 0` / `i > n` give
  trivially true / false atoms.
- **F3.2** Truth values live in `Bool`, not `{0,1} ⊆ ℤ`. `𝕀[ρ(x) ≥ i]` is
  `decide (i ≤ r x)`; `¬` is `!`, `∧` is `&&`. The faithful two-valued Lean-core
  type.
- **F3.3** `v` (Def 14) and `v̂_s` (Def 15) are **one** function `eval` fed two
  rank assignments: `v = eval ρ`, `v̂_s = eval ρ̂(s)`. "Actual vs attributed
  truth" is one semantics, two inputs.
- **F3.4** Theorem 5's `⟹` (ranks agree ⟹ truth agrees) is the congruence
  `eval_congr`, proved by structural induction on the formula exactly as the paper
  does. (Function extensionality would also close it in one line, since the
  hypothesis makes the two rank functions equal; we keep the structural induction
  as the faithful rendering.)
- **F3.5 Scope.** §5.2's Theorem 4 (error magnitude as a *count* of predicate
  disagreements) needs a finite sum `Σᵢ 𝕀[…]`; it is a metaphysical-interpretation
  result not used downstream (scope stops at §6) and is **not** formalised. Prop 5
  (the sign characterisation) *is* formalised — it is the natural home of the
  atom-level agreement lemma Theorem 5 needs.
-/

namespace Vedanta
namespace Epistemic

open Ontology

universe u v

/-! ## Def 13 — the object language `ℒ_ρ`, and its semantics -/

/-- **Paper Def 13** (Ontological language `ℒ_ρ`): formulas over atoms `Eᵢ(x)`,
closed under negation and conjunction. The free `{¬, ∧}`-algebra on the atoms. -/
inductive Form (𝒳 : Type u) : Type u where
  /-- The atom `Eᵢ(x)` ("`x` exists to level `i`"). -/
  | atom : Nat → 𝒳 → Form 𝒳
  /-- Negation `¬φ`. -/
  | neg : Form 𝒳 → Form 𝒳
  /-- Conjunction `φ ∧ ψ`. -/
  | conj : Form 𝒳 → Form 𝒳 → Form 𝒳

variable {𝒳 : Type u}

/-- **Paper Def 14/15** (truth valuation): evaluate a formula under a rank
assignment `r`. `v(Eᵢ(x)) = 𝕀[r x ≥ i]`, `v(¬φ) = ¬v(φ)`, `v(φ∧ψ) = v(φ)∧v(ψ)`.
The *actual* valuation is `eval ρ`, the *attributed* one `eval ρ̂(s)` (F3.3). -/
def eval (r : 𝒳 → Nat) : Form 𝒳 → Bool
  | .atom i x => decide (i ≤ r x)
  | .neg φ => !(eval r φ)
  | .conj φ ψ => eval r φ && eval r ψ

/-- **Congruence** (Theorem 5, `⟹` direction): rank assignments that agree on
every entity induce equal truth values on every formula. Structural induction on
the formula (F3.4). -/
theorem eval_congr {r₁ r₂ : 𝒳 → Nat} (h : ∀ x, r₁ x = r₂ x) :
    ∀ φ : Form 𝒳, eval r₁ φ = eval r₂ φ
  | .atom i x => by simp only [eval, h x]
  | .neg φ => by simp only [eval, eval_congr h φ]
  | .conj φ ψ => by simp only [eval, eval_congr h φ, eval_congr h ψ]

/-- **Atom reflection** (Theorem 5, `⟸` on atoms): if two rank assignments give
the same truth value to every *atom*, they agree on every entity — two naturals
with the same up-set `{i : i ≤ ·}` are equal. -/
theorem rank_eq_of_atom_agree {r₁ r₂ : 𝒳 → Nat}
    (h : ∀ i x, eval r₁ (.atom i x) = eval r₂ (.atom i x)) : ∀ x, r₁ x = r₂ x := by
  intro x
  apply Nat.le_antisymm
  · have h1 := h (r₁ x) x
    simp only [eval] at h1
    rw [decide_eq_decide] at h1
    exact h1.mp (Nat.le_refl _)
  · have h2 := h (r₂ x) x
    simp only [eval] at h2
    rw [decide_eq_decide] at h2
    exact h2.mpr (Nat.le_refl _)

/-- **Disagreement witness** (Corollary 4, `⟸`, constructive): from any formula
whose two valuations differ, extract an entity on which the rank assignments
differ — by structural recursion (a conjunction that differs has a differing
conjunct; etc.). No classical logic needed. -/
theorem exists_disagree_entity {r₁ r₂ : 𝒳 → Nat} :
    ∀ φ : Form 𝒳, eval r₁ φ ≠ eval r₂ φ → ∃ x, r₁ x ≠ r₂ x
  | .atom _ x, h => ⟨x, fun he => h (by simp only [eval, he])⟩
  | .neg φ, h => exists_disagree_entity φ (fun he => h (by simp only [eval, he]))
  | .conj φ ψ, h => by
    by_cases hφ : eval r₁ φ = eval r₂ φ
    · exact exists_disagree_entity ψ (fun he => h (by simp only [eval, hφ, he]))
    · exact exists_disagree_entity φ hφ

/-! ## Def 9 — the epistemic model

An `EpistemicModel` is an `OntoModel` (§4) together with an epistemic state space
`𝒮` and an attributed rank function `ρ̂ : 𝒮 → 𝒳 → ℛ_n` (Def 9). The actual rank
`ρ` is state-independent; `ρ̂(s, ·)` is the individual's belief in state `s`. -/

/-- **Paper Def 9** (Attributed ontological rank function `ρ̂`), bundled onto the
ontological model. -/
structure EpistemicModel (n : Nat) (𝒳 : Type u) (𝒮 : Type v) extends OntoModel n 𝒳 where
  /-- `ρ̂(s, x)`, the rank attributed to `x` by an individual in state `s`. -/
  rhoHat : 𝒮 → 𝒳 → Nat
  /-- `ρ̂(s, x) ∈ ℛ_n`. -/
  rhoHat_le : ∀ s x, rhoHat s x ≤ n

variable {n : Nat} {𝒮 : Type v}

/-- **Paper Def 10** (Ontological error): `δ(s,x) := ρ̂(s,x) − ρ(x)`, an integer
(the attribution may under- or over-estimate). -/
def EpistemicModel.err (M : EpistemicModel n 𝒳 𝒮) (s : 𝒮) (x : 𝒳) : Int :=
  (M.rhoHat s x : Int) - (M.rank x : Int)

/-- **Paper Def 12** (Attributed existence predicate): `Êᵢ(s,x) ⟺ ρ̂(s,x) ≥ i`. -/
def EpistemicModel.Ehat (M : EpistemicModel n 𝒳 𝒮) (s : 𝒮) (i : Nat) (x : 𝒳) : Prop :=
  i ≤ M.rhoHat s x

/-- **Paper Def 11** (Ontological ignorance): the individual misjudges some
entity's rank. -/
def EpistemicModel.Ignorant (M : EpistemicModel n 𝒳 𝒮) (s : 𝒮) : Prop :=
  ∃ x, M.rhoHat s x ≠ M.rank x

/-! ## Prop 5 — characterisation of ontological error -/

/-- `a < b` iff some index sits strictly above `a` but not above `b` — the shape
of the Prop 5 equivalences. -/
theorem lt_iff_exists_between {a b : Nat} : a < b ↔ ∃ i, i ≤ b ∧ ¬ i ≤ a :=
  ⟨fun h => ⟨a + 1, h, by omega⟩, fun ⟨_, hb, ha⟩ => by omega⟩

/-- **Paper Prop 5** (Eq 39, overestimation): `δ(s,x) > 0 ⟺ ∃ i, Êᵢ(s,x) ∧ ¬Eᵢ(x)`. -/
theorem EpistemicModel.err_pos_iff (M : EpistemicModel n 𝒳 𝒮) (s : 𝒮) (x : 𝒳) :
    0 < M.err s x ↔ ∃ i, M.Ehat s i x ∧ ¬ i ≤ M.rank x := by
  have h1 : 0 < M.err s x ↔ M.rank x < M.rhoHat s x := by
    unfold EpistemicModel.err; omega
  rw [h1]; simp only [EpistemicModel.Ehat]; exact lt_iff_exists_between

/-- **Paper Prop 5** (Eq 40, underestimation): `δ(s,x) < 0 ⟺ ∃ i, Eᵢ(x) ∧ ¬Êᵢ(s,x)`. -/
theorem EpistemicModel.err_neg_iff (M : EpistemicModel n 𝒳 𝒮) (s : 𝒮) (x : 𝒳) :
    M.err s x < 0 ↔ ∃ i, i ≤ M.rank x ∧ ¬ M.Ehat s i x := by
  have h1 : M.err s x < 0 ↔ M.rhoHat s x < M.rank x := by
    unfold EpistemicModel.err; omega
  rw [h1]; simp only [EpistemicModel.Ehat]; exact lt_iff_exists_between

/-- **Paper Prop 5** (Eq 41, correctness): `δ(s,x) = 0 ⟺ ∀ i, (Eᵢ(x) ⟺ Êᵢ(s,x))`.
The atom-level content of Theorem 5. -/
theorem EpistemicModel.err_zero_iff (M : EpistemicModel n 𝒳 𝒮) (s : 𝒮) (x : 𝒳) :
    M.err s x = 0 ↔ ∀ i, (i ≤ M.rank x ↔ M.Ehat s i x) := by
  simp only [EpistemicModel.Ehat]
  constructor
  · intro h i
    have heq : M.rhoHat s x = M.rank x := by unfold EpistemicModel.err at h; omega
    rw [heq]
  · intro h
    have hle1 : M.rhoHat s x ≤ M.rank x := (h (M.rhoHat s x)).mpr (Nat.le_refl _)
    have hle2 : M.rank x ≤ M.rhoHat s x := (h (M.rank x)).mp (Nat.le_refl _)
    unfold EpistemicModel.err; omega

/-- Ignorance in terms of nonzero error (Def 11 ⟺ Eq 36). -/
theorem EpistemicModel.ignorant_iff_err (M : EpistemicModel n 𝒳 𝒮) (s : 𝒮) :
    M.Ignorant s ↔ ∃ x, M.err s x ≠ 0 := by
  unfold EpistemicModel.Ignorant
  refine ⟨fun ⟨x, hx⟩ => ⟨x, ?_⟩, fun ⟨x, hx⟩ => ⟨x, ?_⟩⟩
  · unfold EpistemicModel.err; omega
  · unfold EpistemicModel.err at hx; omega

/-! ## Def 14/15 + Theorem 5 + Corollary 4 — ontological ⟺ logical correctness -/

/-- **Paper Def 14** (actual ontological valuation `v = eval ρ`). -/
def EpistemicModel.v (M : EpistemicModel n 𝒳 𝒮) : Form 𝒳 → Bool := eval M.rank

/-- **Paper Def 15** (attributed truth valuation `v̂_s = eval ρ̂(s)`). -/
def EpistemicModel.vHat (M : EpistemicModel n 𝒳 𝒮) (s : 𝒮) : Form 𝒳 → Bool :=
  eval (M.rhoHat s)

/-- **Paper Theorem 5** (Equivalence of ontological and logical correctness): for
each epistemic state, the attributed ranks match the actual ranks on every entity
**iff** the attributed truth values match the actual truth values on every
formula. -/
theorem EpistemicModel.rank_agree_iff_truth_agree (M : EpistemicModel n 𝒳 𝒮) (s : 𝒮) :
    (∀ x, M.rhoHat s x = M.rank x) ↔ (∀ φ, M.vHat s φ = M.v φ) := by
  constructor
  · intro h φ
    exact eval_congr h φ
  · intro h
    exact rank_eq_of_atom_agree (fun i x => h (.atom i x))

/-- **Paper Corollary 4** (Logical characterisation of ignorance): an individual
is ontologically ignorant iff some formula's attributed truth value differs from
its actual one. -/
theorem EpistemicModel.ignorant_iff_formula (M : EpistemicModel n 𝒳 𝒮) (s : 𝒮) :
    M.Ignorant s ↔ ∃ φ, M.vHat s φ ≠ M.v φ := by
  unfold EpistemicModel.Ignorant
  constructor
  · rintro ⟨x, hx⟩
    rcases Nat.lt_or_ge (M.rhoHat s x) (M.rank x) with h | h
    · refine ⟨.atom (M.rhoHat s x + 1) x, ?_⟩
      simp only [EpistemicModel.vHat, EpistemicModel.v, eval]
      rw [ne_eq, decide_eq_decide]; omega
    · refine ⟨.atom (M.rank x + 1) x, ?_⟩
      simp only [EpistemicModel.vHat, EpistemicModel.v, eval]
      rw [ne_eq, decide_eq_decide]; omega
  · rintro ⟨φ, hφ⟩
    exact exists_disagree_entity φ hφ

end Epistemic
end Vedanta
