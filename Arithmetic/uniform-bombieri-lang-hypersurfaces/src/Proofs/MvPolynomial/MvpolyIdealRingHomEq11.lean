import Proofs.General.AuxLemmas941

noncomputable section

open Set

namespace aux_sym_5167.aux_sym_7962.aux_sym_279

variable {k K ι : Type} [Field k] [Field K] [Algebra k K]

private lemma aux_eq_lem_4290 [Algebra k ℂ] {A : Subalgebra k K} (φ : aux_sym_7939 A) {s : K} (hs : s ∈ A) :
    φ.val s = (show A →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp [aux_sym_7939.val, hs]

private lemma eq_zero_of_subalgebra_complex_lem [Algebra k ℂ] {A : Subalgebra k K} (φ : aux_sym_7939 A) {s : K} (hs : s ∉ A) :
    φ.val s = 0 := by
  simp [aux_sym_7939.val, hs]

private def aux_sym_29 (x : ι → K) : MvPolynomial ι k →ₐ[k] Algebra.adjoin k (range x) :=
  MvPolynomial.aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

private lemma mvpoly_aeval_eq_lem_79 (x : ι → K) (h : MvPolynomial ι k) :
    (aux_sym_29 x h : K) = MvPolynomial.aeval x h := by
  rw [aux_sym_29, ← Subalgebra.val_apply, MvPolynomial.comp_aeval_apply]
  rfl

private lemma aux_surjective_lem_31 (x : ι → K) : Function.Surjective (aux_sym_29 (k := k) x) := by
  intro y
  have hy : (y : K) ∈ (MvPolynomial.aeval x : MvPolynomial ι k →ₐ[k] K).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact y.2
  obtain ⟨h, hh⟩ := hy
  exact ⟨h, Subtype.ext ((mvpoly_aeval_eq_lem_79 x h).trans hh)⟩

private lemma aux_sym_10227 [Algebra k ℂ] (x : ι → K) (φ : aux_sym_7939 (Algebra.adjoin k (range x))) (h : MvPolynomial ι k) :
    φ.val (MvPolynomial.aeval x h) = MvPolynomial.aeval (aux_sym_7939.aux_sym_317 x φ) h := by
  have hm : MvPolynomial.aeval x h ∈ Algebra.adjoin k (range x) := by
    rw [← mvpoly_aeval_eq_lem_79]; exact (aux_sym_29 x h).2
  rw [aux_eq_lem_4290 φ hm]
  have : (⟨MvPolynomial.aeval x h, hm⟩ : Algebra.adjoin k (range x)) = aux_sym_29 x h :=
    Subtype.ext (mvpoly_aeval_eq_lem_79 x h).symm
  rw [this, aux_sym_29, MvPolynomial.comp_aeval_apply]
  exact congrArg (fun f => MvPolynomial.aeval f h) (funext fun i => (aux_eq_lem_4290 φ _).symm)

private lemma mvpoly_complex_lem [Algebra k ℂ] (h : MvPolynomial ι k) :
    Continuous fun v : ι → ℂ => MvPolynomial.aeval v h := by
  have : (fun v : ι → ℂ => MvPolynomial.aeval v h) =
      fun v => MvPolynomial.eval v (MvPolynomial.map (algebraMap k ℂ) h) := by
    funext v; rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  rw [this]; exact MvPolynomial.continuous_eval _

theorem aux_lem_1172 : mvpolySubalgebraComplexDef_3 := by
  intro k K ι _ _ _ _ A x hA
  subst hA
  classical
  let pre : K → MvPolynomial ι k := fun s =>
    if hs : s ∈ Algebra.adjoin k (range x) then (aux_surjective_lem_31 (k := k) x ⟨s, hs⟩).choose else 0
  let G : (ι → ℂ) → K → ℂ := fun v s =>
    if s ∈ Algebra.adjoin k (range x) then MvPolynomial.aeval v (pre s) else 0
  have hG : Continuous G := by
    refine continuous_pi fun s => ?_
    by_cases hs : s ∈ Algebra.adjoin k (range x)
    · simp only [G, hs, ite_true]; exact mvpoly_complex_lem _
    · simp only [G, hs, ite_false]; exact continuous_const
  have h_step_22868 : ∀ φ : aux_sym_7939 (Algebra.adjoin k (range x)), G (aux_sym_7939.aux_sym_317 x φ) = fun s => φ.val s := by
    intro φ; funext s
    by_cases hs : s ∈ Algebra.adjoin k (range x)
    · simp only [G, hs, ite_true]
      rw [← aux_sym_10227]
      congr 1
      have := (aux_surjective_lem_31 (k := k) x ⟨s, hs⟩).choose_spec
      simp only [pre, hs, ↓reduceDIte]
      rw [← mvpoly_aeval_eq_lem_79, this]
    · simp only [G, hs, ite_false]; exact (eq_zero_of_subalgebra_complex_lem φ hs).symm
  have hind : Topology.IsInducing (fun φ : aux_sym_7939 (Algebra.adjoin k (range x)) => fun s => φ.val s) :=
    ⟨rfl⟩
  have hcont : Continuous (aux_sym_7939.aux_sym_317 x : aux_sym_7939 (Algebra.adjoin k (range x)) → ι → ℂ) :=
    continuous_pi fun i => (continuous_apply (x i)).comp hind.continuous
  have hinj : Function.Injective (aux_sym_7939.aux_sym_317 x : aux_sym_7939 (Algebra.adjoin k (range x)) → ι → ℂ) := by
    intro φ ψ e
    have aux_sym_6589 := congrArg G e
    rw [h_step_22868, h_step_22868] at aux_sym_6589
    refine AlgHom.ext fun y => ?_
    have := congrFun aux_sym_6589 y
    rwa [aux_eq_lem_4290 φ y.2, aux_eq_lem_4290 ψ y.2] at this
  have hrange : range (aux_sym_7939.aux_sym_317 x : aux_sym_7939 (Algebra.adjoin k (range x)) → ι → ℂ) =
      {v | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0} := by
    ext v
    constructor
    · rintro ⟨φ, rfl⟩ h hh
      rw [← aux_sym_10227, hh, aux_eq_lem_4290 φ (Subalgebra.zero_mem _)]
      exact map_zero (show Algebra.adjoin k (range x) →ₐ[k] ℂ from φ)
    · intro aux_sym_6589
      have aux_sym_5181 : ∀ h ∈ RingHom.ker (aux_sym_29 (k := k) x), MvPolynomial.aeval v h = 0 := by
        intro h hh
        apply aux_sym_6589
        rw [← mvpoly_aeval_eq_lem_79, RingHom.mem_ker.mp hh]; rfl
      let φ : aux_sym_7939 (Algebra.adjoin k (range x)) :=
        (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v) aux_sym_5181).comp
          (Ideal.quotientKerAlgEquivOfSurjective (aux_surjective_lem_31 (k := k) x)).symm.toAlgHom
      refine ⟨φ, funext fun i => ?_⟩
      have hx : (⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (range x)) =
          aux_sym_29 x (MvPolynomial.X i) := by
        rw [aux_sym_29, MvPolynomial.aeval_X]
      simp only [aux_sym_7939.aux_sym_317]
      rw [aux_eq_lem_4290 φ (Algebra.subset_adjoin ⟨i, rfl⟩), hx]
      simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.quotientKerAlgEquivOfSurjective_symm_apply, Ideal.Quotient.liftₐ_apply]
      exact MvPolynomial.aeval_X v i
  have hclosed : IsClosed (range (aux_sym_7939.aux_sym_317 x : aux_sym_7939 (Algebra.adjoin k (range x)) → ι → ℂ)) := by
    rw [hrange]
    have : {v : ι → ℂ | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0} =
        ⋂ h : MvPolynomial ι k, ⋂ _ : MvPolynomial.aeval x h = 0, {v | MvPolynomial.aeval v h = 0} := by
      ext v; simp
    rw [this]
    exact isClosed_iInter fun h => isClosed_iInter fun _ =>
      isClosed_eq (mvpoly_complex_lem h) continuous_const
  have h_step_44115 : Topology.IsInducing (aux_sym_7939.aux_sym_317 x : aux_sym_7939 (Algebra.adjoin k (range x)) → ι → ℂ) :=
    Topology.IsInducing.of_comp hcont hG (by
      have : G ∘ aux_sym_7939.aux_sym_317 x = fun φ : aux_sym_7939 (Algebra.adjoin k (range x)) => fun s => φ.val s :=
        funext h_step_22868
      rw [this]; exact hind)
  exact ⟨⟨⟨h_step_44115, hinj⟩, hclosed⟩, hrange⟩

end aux_sym_5167.aux_sym_7962.aux_sym_279
