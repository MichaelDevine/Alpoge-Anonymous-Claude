import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3

noncomputable section

open Set

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

variable {k K ι : Type} [Field k] [Field K] [Algebra k K]

private lemma val_eq_of_prime_spectrum_ideal_lem_4 [Algebra k ℂ] {A : Subalgebra k K} (φ : PolynomialRingsNs1702 A) {s : K} (hs : s ∈ A) :
    φ.val s = (show A →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp [PolynomialRingsNs1702.val, hs]

private lemma polynomial_rings_eq_zero_lem_68 [Algebra k ℂ] {A : Subalgebra k K} (φ : PolynomialRingsNs1702 A) {s : K} (hs : s ∉ A) :
    φ.val s = 0 := by
  simp [PolynomialRingsNs1702.val, hs]

private def mvpolyPolyDef_4 (x : ι → K) : MvPolynomial ι k →ₐ[k] Algebra.adjoin k (range x) :=
  MvPolynomial.aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

private lemma mvpoly_poly_eq_lem_1446 (x : ι → K) (h : MvPolynomial ι k) :
    (mvpolyPolyDef_4 x h : K) = MvPolynomial.aeval x h := by
  rw [mvpolyPolyDef_4, ← Subalgebra.val_apply, MvPolynomial.comp_aeval_apply]
  rfl

private lemma mvpoly_poly_surj_mem_lem (x : ι → K) : Function.Surjective (mvpolyPolyDef_4 (k := k) x) := by
  intro y
  have hy : (y : K) ∈ (MvPolynomial.aeval x : MvPolynomial ι k →ₐ[k] K).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact y.2
  obtain ⟨h, hh⟩ := hy
  exact ⟨h, Subtype.ext ((mvpoly_poly_eq_lem_1446 x h).trans hh)⟩

private lemma mvpoly_poly_mem_lem_304 [Algebra k ℂ] (x : ι → K) (φ : PolynomialRingsNs1702 (Algebra.adjoin k (range x))) (h : MvPolynomial ι k) :
    φ.val (MvPolynomial.aeval x h) = MvPolynomial.aeval (PolynomialRingsNs1702.suppCoeffDef x φ) h := by
  have hm : MvPolynomial.aeval x h ∈ Algebra.adjoin k (range x) := by
    rw [← mvpoly_poly_eq_lem_1446]; exact (mvpolyPolyDef_4 x h).2
  rw [val_eq_of_prime_spectrum_ideal_lem_4 φ hm]
  have : (⟨MvPolynomial.aeval x h, hm⟩ : Algebra.adjoin k (range x)) = mvpolyPolyDef_4 x h :=
    Subtype.ext (mvpoly_poly_eq_lem_1446 x h).symm
  rw [this, mvpolyPolyDef_4, MvPolynomial.comp_aeval_apply]
  exact congrArg (fun f => MvPolynomial.aeval f h) (funext fun i => (val_eq_of_prime_spectrum_ideal_lem_4 φ _).symm)

private lemma mvpoly_poly_eq_lem_8 [Algebra k ℂ] (h : MvPolynomial ι k) :
    Continuous fun v : ι → ℂ => MvPolynomial.aeval v h := by
  have : (fun v : ι → ℂ => MvPolynomial.aeval v h) =
      fun v => MvPolynomial.eval v (MvPolynomial.map (algebraMap k ℂ) h) := by
    funext v; rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  rw [this]; exact MvPolynomial.continuous_eval _

theorem mvpoly_poly_eq_lem_84 : MvpolyPolyClosedStruct := by
  intro k K ι _ _ _ _ A x hA
  subst hA
  classical
  let pre : K → MvPolynomial ι k := fun s =>
    if hs : s ∈ Algebra.adjoin k (range x) then (mvpoly_poly_surj_mem_lem (k := k) x ⟨s, hs⟩).choose else 0
  let G : (ι → ℂ) → K → ℂ := fun v s =>
    if s ∈ Algebra.adjoin k (range x) then MvPolynomial.aeval v (pre s) else 0
  have hG : Continuous G := by
    refine continuous_pi fun s => ?_
    by_cases hs : s ∈ Algebra.adjoin k (range x)
    · simp only [G, hs, ite_true]; exact mvpoly_poly_eq_lem_8 _
    · simp only [G, hs, ite_false]; exact continuous_const
  have h_step_hyp_25874 : ∀ φ : PolynomialRingsNs1702 (Algebra.adjoin k (range x)), G (PolynomialRingsNs1702.suppCoeffDef x φ) = fun s => φ.val s := by
    intro φ; funext s
    by_cases hs : s ∈ Algebra.adjoin k (range x)
    · simp only [G, hs, ite_true]
      rw [← mvpoly_poly_mem_lem_304]
      congr 1
      have := (mvpoly_poly_surj_mem_lem (k := k) x ⟨s, hs⟩).choose_spec
      simp only [pre, hs, ↓reduceDIte]
      rw [← mvpoly_poly_eq_lem_1446, this]
    · simp only [G, hs, ite_false]; exact (polynomial_rings_eq_zero_lem_68 φ hs).symm
  have hind : Topology.IsInducing (fun φ : PolynomialRingsNs1702 (Algebra.adjoin k (range x)) => fun s => φ.val s) :=
    ⟨rfl⟩
  have hcont : Continuous (PolynomialRingsNs1702.suppCoeffDef x : PolynomialRingsNs1702 (Algebra.adjoin k (range x)) → ι → ℂ) :=
    continuous_pi fun i => (continuous_apply (x i)).comp hind.continuous
  have hinj : Function.Injective (PolynomialRingsNs1702.suppCoeffDef x : PolynomialRingsNs1702 (Algebra.adjoin k (range x)) → ι → ℂ) := by
    intro φ ψ e
    have core_arithmetic_eq_lem_15176 := congrArg G e
    rw [h_step_hyp_25874, h_step_hyp_25874] at core_arithmetic_eq_lem_15176
    refine AlgHom.ext fun y => ?_
    have := congrFun core_arithmetic_eq_lem_15176 y
    rwa [val_eq_of_prime_spectrum_ideal_lem_4 φ y.2, val_eq_of_prime_spectrum_ideal_lem_4 ψ y.2] at this
  have hrange : range (PolynomialRingsNs1702.suppCoeffDef x : PolynomialRingsNs1702 (Algebra.adjoin k (range x)) → ι → ℂ) =
      {v | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0} := by
    ext v
    constructor
    · rintro ⟨φ, rfl⟩ h hh
      rw [← mvpoly_poly_mem_lem_304, hh, val_eq_of_prime_spectrum_ideal_lem_4 φ (Subalgebra.zero_mem _)]
      exact map_zero (show Algebra.adjoin k (range x) →ₐ[k] ℂ from φ)
    · intro core_arithmetic_eq_lem_15176
      have det_exists_lem_30 : ∀ h ∈ RingHom.ker (mvpolyPolyDef_4 (k := k) x), MvPolynomial.aeval v h = 0 := by
        intro h hh
        apply core_arithmetic_eq_lem_15176
        rw [← mvpoly_poly_eq_lem_1446, RingHom.mem_ker.mp hh]; rfl
      let φ : PolynomialRingsNs1702 (Algebra.adjoin k (range x)) :=
        (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v) det_exists_lem_30).comp
          (Ideal.quotientKerAlgEquivOfSurjective (mvpoly_poly_surj_mem_lem (k := k) x)).symm.toAlgHom
      refine ⟨φ, funext fun i => ?_⟩
      have hx : (⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (range x)) =
          mvpolyPolyDef_4 x (MvPolynomial.X i) := by
        rw [mvpolyPolyDef_4, MvPolynomial.aeval_X]
      simp only [PolynomialRingsNs1702.suppCoeffDef]
      rw [val_eq_of_prime_spectrum_ideal_lem_4 φ (Algebra.subset_adjoin ⟨i, rfl⟩), hx]
      simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.quotientKerAlgEquivOfSurjective_symm_apply, Ideal.Quotient.liftₐ_apply]
      exact MvPolynomial.aeval_X v i
  have hclosed : IsClosed (range (PolynomialRingsNs1702.suppCoeffDef x : PolynomialRingsNs1702 (Algebra.adjoin k (range x)) → ι → ℂ)) := by
    rw [hrange]
    have : {v : ι → ℂ | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0} =
        ⋂ h : MvPolynomial ι k, ⋂ _ : MvPolynomial.aeval x h = 0, {v | MvPolynomial.aeval v h = 0} := by
      ext v; simp
    rw [this]
    exact isClosed_iInter fun h => isClosed_iInter fun _ =>
      isClosed_eq (mvpoly_poly_eq_lem_8 h) continuous_const
  have h_step_hyp_49842 : Topology.IsInducing (PolynomialRingsNs1702.suppCoeffDef x : PolynomialRingsNs1702 (Algebra.adjoin k (range x)) → ι → ℂ) :=
    Topology.IsInducing.of_comp hcont hG (by
      have : G ∘ PolynomialRingsNs1702.suppCoeffDef x = fun φ : PolynomialRingsNs1702 (Algebra.adjoin k (range x)) => fun s => φ.val s :=
        funext h_step_hyp_25874
      rw [this]; exact hind)
  exact ⟨⟨⟨h_step_hyp_49842, hinj⟩, hclosed⟩, hrange⟩

end Arithmetic2.MilnorWood.MatrixLinearNs110
