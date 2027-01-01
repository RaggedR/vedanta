-- ========================================
--  PART III.  THEOREMS
--
--  The headline results, in dependency order (§3 → §9), as STATEMENTS only.
--  Proofs omitted by design. Each is `sorry`-free; the strongest axiom used
--  anywhere is the classical trio, and several need only `propext` (noted).
-- ========================================

/-- **Theorem 1** (Equivalent representations): rank functions and nested
    reality-set sequences are in one-to-one correspondence. -/
noncomputable def rankFamilyCorr (n : Nat) (X : Type u) :
    Corr (RankFun n X) (NestedFam n X)

/-- **Theorem 2** (Existence of ultimate reality — Brahman exists). -/
theorem OntoModel.exists_top (M : OntoModel n X) : ∃ b, M.rank b = n

/-- **Theorem 3** (Independence ≡ ultimacy): `J(x) ⟺ ρ(x) = n`. -/
theorem OntoModel.J_iff_top (M : OntoModel n X) (x : X) : M.J x ↔ M.rank x = n

/-- **Theorem 5** (Ontological ⟺ logical correctness): attributed ranks match
    actual ranks on every entity iff attributed truth matches actual truth on
    every formula. -/
theorem EpistemicModel.rank_agree_iff_truth_agree (M : EpistemicModel n X S) (s : S) :
    (∀ x, M.rhoHat s x = M.rank x) ↔ (∀ φ, M.vHat s φ = M.v φ)

/-- **Prop 8** (properties of the knowledge operator): inclusion (realization ⟹
    acceptance), consistency (not both `φ` and `¬φ`), preservation of entailment,
    distribution over `∧`. -/
theorem CognitionModel.incl (M : CognitionModel n X S) (s : S) (φ : Formula X) :
    M.K s true φ → M.K s false φ
theorem CognitionModel.consistent (M : CognitionModel n X S) (s : S) (ℓ : Bool)
    (φ : Formula X) : M.K s ℓ φ → ¬ M.K s ℓ (.neg φ)

/-- **Theorem 7** (Uniqueness of Brahman): there is a UNIQUE entity of ultimate
    rank. (Uses Axioms 7, 9.) -/
theorem SelfModel.brahman_unique (M : SelfModel n X) (L : X → Q → Prop)
    (h9 : M.Ax9 L) (h7 : M.Ax7 L) : ∃ b, M.rank b = n ∧ ∀ b', M.rank b' = n → b' = b

/-- **Theorem 8** (Ātman = Brahman): the true Self of EVERY empirical individual is
    the one Brahman. (Uses Axioms 7, 8, 9.) -/
theorem SelfModel.atman_eq_brahman (M : SelfModel n X) (L : X → Q → Prop)
    (h7 : M.Ax7 L) (h8 : M.Ax8 L) (h9 : M.Ax9 L) :
    ∃ b, M.rank b = n ∧ ∀ a, M.Emp a → M.alpha a = b

/-- **Theorem 9** (Characterisation of non-duality): a world is non-dual iff some
    limiting-qualification function satisfies Axioms 7, 8, 9. -/
theorem SelfModel.nonDual_iff (M : SelfModel n X) (q₀ : Q) :
    M.NonDual ↔ ∃ L : X → Q → Prop, M.Ax7 L ∧ M.Ax8 L ∧ M.Ax9 L

/-- **Theorem 10** (Characterisation of Māyā): an individual is under Māyā iff the
    truth `Uₐ,ᵦ` is concealed (not directly realized). -/
theorem MayaModel.maya_iff_concealment [DecidableEq X] (M : MayaModel n X S) (s : S)
    {a b : X} (ha : M.Emp a) (hb : M.rank b = n) : M.Maya s a b ↔ M.MC s a b

/-- **Theorem 11** (Characterisation of Liberation): liberated iff non-dual
    realization of `Uₐ,ᵦ` attained. -/
theorem MayaModel.lib_iff_realization [DecidableEq X] (M : MayaModel n X S) (s : S)
    {a b : X} (ha : M.Emp a) (hb : M.rank b = n) : M.Lib s a b ↔ M.NR s a b

/-- **Theorem 12** (Preservation of established knowledge): what is known in mode 1
    stays known after any revision. `sorry`-free, NO axioms. -/
theorem EpiState.knows_revise (e : EpiState n X) {ψ : EFormula X} (h : e.Knows ψ)
    (φ : EFormula X) : (e.revise φ).Knows ψ

/-- **Theorem 13** (Stability of Liberation): liberation is preserved by ANY
    revision (no truthfulness needed). NO axioms. -/
theorem EpiState.lib_stable (e : EpiState n X) {U : EFormula X} (hlib : e.Knows U)
    (φ : EFormula X) : (e.revise φ).Knows U

/-- **Theorem 14** (Attainability of Liberation): attainable iff every obstruction
    is ruled out by some available true proposition. -/
theorem EpiState.attainable_iff (e : EpiState n X) (U : EFormula X)
    (Ev : EFormula X → Prop) (Blist : List (EOnto n X))
    (hB : ∀ ω, e.Obstr U ω ↔ ω ∈ Blist) :
    (∀ ω, e.Obstr U ω → ∃ φ, Ev φ ∧ ¬ evalu ω φ)
      ↔ ∃ φs, (∀ φ ∈ φs, Ev φ) ∧ (e.reviseList φs).Knows U

/-- **Theorem 15** (Minimum revisions = minimum set cover). -/
theorem EpiState.minLib_iff_minCover (e : EpiState n X) (U : EFormula X)
    (Ev : EFormula X → Prop) (Blist : List (EOnto n X))
    (hB : ∀ ω, e.Obstr U ω ↔ ω ∈ Blist) (k : Nat) :
    MinLib e U Ev k ↔ MinCover Ev Blist k

/-- **Theorem 16** (Inexpressibility of Ātman = Brahman — THE JEWEL, the formal
    *neti-neti*): `α(a)=b` is NOT expressible in the structure-language `ℒ_{ρ,D}`.
    Depends on `propext` ALONE. -/
theorem not_expressible_self (M : SelfModel n X) {a b : X} (ha : M.Emp a)
    (hb : M.rank b = n) : ¬ Expressible (n := n) (EFormula.salf a b)

/-- **Theorem 17** (Characterisation of indistinguishability): `ω₁ ≡ ω₂` over
    `ℒ_{ρ,D}` iff they have the same rank function and dependence relation. -/
theorem indist_iff (ω₁ ω₂ : EOnto n X) :
    Indist ω₁ ω₂ ↔ (ω₁.f = ω₂.f ∧ ω₁.d = ω₂.d)

/-- **Theorem 18** (Impossibility of self-realization through structure alone): if
    some look-alike shares reality's structure but has the wrong Self, NO sequence
    of `ℒ_{ρ,D}`-revisions liberates. Depends on `propext` alone. -/
theorem no_lib_by_structure [DecidableEq X] (M : MayaModel n X S) (e : EpiState n X)
    {a b : X} {ω' : EOnto n X} (hmem : e.P1 ω') (hstruct : ω'.toOnto = M.eActual.toOnto)
    (hself : ¬ ω'.h a = b) :
    ¬ ∃ φs : List (EFormula X),
        (∀ ψ ∈ φs, EvRD M.eActual ψ) ∧ (e.reviseList φs).Knows (Uabf M.elems a b)

/-- **Corollary 14** (Insufficiency of complete ontological knowledge): one can
    know every true `ℒ_{ρ,D}` proposition and still not be liberated. -/
theorem complete_knowledge_insufficient [DecidableEq X] (M : MayaModel n X S)
    {a b : X} (ha : M.Emp a) (hb : M.rank b = n) :
    ∃ e : EpiState n X,
      (∀ φ : Formula X, evalu M.eActual (embed φ) → e.Knows (embed φ)) ∧
      ¬ e.Knows (Uabf M.elems a b)

/-- **Theorem 20** (Non-dual identity via independence): `Uₐ,ᵦ ≡ Uᵦ ∧ Hₐ` — knowing
    "my Self is Brahman" = knowing "Brahman is the unique independent" AND "my Self
    is some independent entity". -/
theorem uab_iff_ub_ha [DecidableEq X] (elems : List X) (complete : ∀ z, z ∈ elems)
    (a b : X) (ω : EOnto n X) :
    evalu ω (Uabf elems a b) ↔ evalu ω (Ubf elems b) ∧ evalu ω (Haf elems a)
