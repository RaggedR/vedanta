-- ========================================
--  PART IV.  LEMMAS
--
--  The supporting machinery, grouped by section. Statements only.
-- ========================================

-- ---------- §3–§4  the climb and the correspondence cut ----------

/-- **Eq 14** (the cut driving Theorem 1): for a down-closed `P` with `P 0`, the
    finite max characterises membership below the bound. -/
theorem le_maxIdx_iff (P : Nat → Prop) (dc : ∀ i j, i ≤ j → P j → P i) (h0 : P 0)
    {i m : Nat} (hi : i ≤ m) : i ≤ maxIdx P m ↔ P i

/-- **The climb** (engine of Theorem 2 / Cor 2): from any positive, non-top entity,
    finitely many steps up the dependence order reach an ultimate ground. -/
theorem OntoModel.climb (M : OntoModel n X) :
    ∀ (k : Nat) (x : X), 0 < M.rank x → M.rank x < n → n - M.rank x ≤ k →
      ∃ b, M.rank b = n ∧ M.D x b

-- ---------- §5  language congruence ----------

/-- **Theorem 5, `⟹`**: rank assignments agreeing on every entity give equal truth
    to every formula (structural induction). -/
theorem eval_congr {r₁ r₂ : X → Nat} (h : ∀ x, r₁ x = r₂ x) :
    ∀ φ : Form X, eval r₁ φ = eval r₂ φ

/-- **Theorem 5, `⟸` on atoms**: agreement on every atom forces equal ranks. -/
theorem rank_eq_of_atom_agree {r₁ r₂ : X → Nat}
    (h : ∀ i x, eval r₁ (.atom i x) = eval r₂ (.atom i x)) : ∀ x, r₁ x = r₂ x

-- ---------- §6  the identity-of-indiscernibles engine ----------

/-- **Eq 93** (contrapositive of Axiom 9): two unlimited positive-rank entities are
    equal. The one lemma every §6 result turns on. -/
theorem SelfModel.indiscernible_unique (M : SelfModel n X) (L : X → Q → Prop)
    (h9 : M.Ax9 L) {x y : X} (hx : 0 < M.rank x) (hy : 0 < M.rank y)
    (hux : Unlimited L x) (huy : Unlimited L y) : x = y

-- ---------- §7  the finite-conjunction unfoldings ----------

/-- `J(x)` evaluates to independence (completeness collapses `∀y∈elems` to `∀y`). -/
theorem evalu_Jf (ω : EOnto n X) (elems : List X) (complete : ∀ z, z ∈ elems)
    (x : X) : evalu ω (Jf elems x) ↔ ω.Indep x
/-- `Uᵦ`: `b` is independent and nothing else is. -/
theorem evalu_Ubf [DecidableEq X] (ω : EOnto n X) (elems : List X)
    (complete : ∀ z, z ∈ elems) (b : X) :
    evalu ω (Ubf elems b) ↔ ω.Indep b ∧ ∀ z, z ≠ b → ¬ ω.Indep z
/-- `Uₐ,ᵦ`: `b` is the unique independent, and `ω`'s Self of `a` is `b`. -/
theorem evalu_Uabf [DecidableEq X] (ω : EOnto n X) (elems : List X)
    (complete : ∀ z, z ∈ elems) (a b : X) :
    evalu ω (Uabf elems a b) ↔ (ω.Indep b ∧ ∀ z, z ≠ b → ¬ ω.Indep z) ∧ ω.h a = b

/-- **Prop 10** projection / erroneous-self-id each force concealment. -/
theorem MayaModel.MP_imp_MC [DecidableEq X] (M : MayaModel n X S) (s : S) (a : X)
    {b : X} (hb : M.rank b = n) (hmp : M.MP s) : M.MC s a b
theorem MayaModel.MS_imp_MC [DecidableEq X] (M : MayaModel n X S) (s : S) {a b : X}
    (ha : M.Emp a) (hb : M.rank b = n) (hms : M.MS s a) : M.MC s a b
/-- **Eq 114** `Uₐ,ᵦ` is true in reality (the only §7 result using Axioms 7–9). -/
theorem MayaModel.eq114_actual [DecidableEq X] (M : MayaModel n X S) (L : X → Q → Prop)
    (h7 : M.Ax7 L) (h8 : M.Ax8 L) (h9 : M.Ax9 L) {b : X} (hb : M.rank b = n)
    {a : X} (ha : M.Emp a) : evalu M.eActual (Uabf M.elems a b)

-- ---------- §8  the shrinking of P₁ ----------

/-- **Eq 151** `P₁(sₖ) = P₁(s₀) ∩ ⋂ᵢ T(φᵢ)`. -/
theorem EpiState.reviseList_P1 (e : EpiState n X) :
    ∀ (φs : List (EFormula X)) (ω : EOnto n X),
      (e.reviseList φs).P1 ω ↔ e.P1 ω ∧ ∀ φ ∈ φs, evalu ω φ
/-- **Prop 13** a truthful revision of a valid state is valid. -/
theorem EpiState.revise_valid (e : EpiState n X) {ωstar : EOnto n X}
    (hv : e.Valid ωstar) (φ : EFormula X) (htrue : evalu ωstar φ) :
    (e.revise φ).Valid ωstar
/-- **Eq 149** liberation iff no obstruction remains. -/
theorem EpiState.knows_iff_no_obstr (e : EpiState n X) (U : EFormula X) :
    e.Knows U ↔ ∀ ω, ¬ e.Obstr U ω
/-- The core of Theorem 15: revising by `φs` liberates iff `φs` covers the
    obstructions. -/
theorem EpiState.liberates_iff_covers (e : EpiState n X) (U : EFormula X)
    (Blist : List (EOnto n X)) (hB : ∀ ω, e.Obstr U ω ↔ ω ∈ Blist)
    (φs : List (EFormula X)) :
    (e.reviseList φs).Knows U ↔ Covers φs Blist

-- ---------- §9  the reduct, and the exact-rank formula ----------

/-- **The reduct lemma** (Lemma 1 engine): an embedded `ℒ_{ρ,D}` formula read over
    an extended ontology `ω` is read over its structural reduct `ω.toOnto`, which
    discards the Self-component `h`. -/
theorem evalu_embed (ω : EOnto n X) (φ : Formula X) :
    evalu ω (embed φ) ↔ valu ω.toOnto φ
/-- **Lemma 1** (Invariance, Eq 157): same structure ⟹ same `ℒ_{ρ,D}` truth. -/
theorem invariance {ω₁ ω₂ : EOnto n X} (h : ω₁.toOnto = ω₂.toOnto)
    (φ : Formula X) : evalu ω₁ (embed φ) ↔ evalu ω₂ (embed φ)
/-- **Eq 155** the exact-rank formula: `v_ω(Rᵢ(x)) ⟺ f(x) = i`. -/
theorem valu_Rf (o : Onto n X) (i : Nat) (x : X) (hfx : o.f x ≤ n) :
    valu o (Rf n i x) ↔ o.f x = i
/-- `valu` reads only `f` and `d` (used for Theorem 17 `⟸`). -/
theorem valu_congr (o₁ o₂ : Onto n X) (hf : o₁.f = o₂.f) (hd : o₁.d = o₂.d)
    (φ : Formula X) : valu o₁ φ ↔ valu o₂ φ
/-- `Hₐ` evaluates to "`ω`'s Self of `a` is some independent entity". -/
theorem evalu_Haf (ω : EOnto n X) (elems : List X) (a : X) :
    evalu ω (Haf elems a) ↔ ∃ x ∈ elems, ω.h a = x ∧ evalu ω (Jf elems x)
