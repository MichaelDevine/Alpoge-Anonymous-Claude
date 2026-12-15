module

public import Proofs.CoreArithmetic.PolynomialRingsNs28CoreArithmeticStruct70

@[expose] public section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs28

open TensorProduct

variable {D : Type} [CommRing D]

private lemma core_arithmetic_exists_lem_76 {K M : Type} [Field K] [Algebra D K]
    [IsFractionRing D K] [AddCommGroup M] [Module D M] {x : M} (h : (1 : K) ⊗ₜ[D] x = 0) :
    ∃ s ∈ nonZeroDivisors D, s • x = 0 := by
  obtain ⟨⟨s, hs⟩, hsx⟩ :=
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors D) (TensorProduct.mk D K M 1)).mp h
  exact ⟨s, hs, hsx⟩

private lemma core_arithmetic_mem_lem_806 {K A : Type} [Field K] [Algebra D K]
    [IsFractionRing D K] [CommRing A] [Algebra D A] [Module.IsTorsionFree D A] {a : A}
    (ha : IsSMulRegular (K ⊗[D] A) ((1 : K) ⊗ₜ[D] a)) : a ∈ nonZeroDivisors A := by
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ ?_
  have h : (1 : K) ⊗ₜ[D] x = 0 := ha.right_eq_zero_of_smul <| by
    rw [smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm, hx, tmul_zero]
  obtain ⟨s, hs, hsx⟩ := core_arithmetic_exists_lem_76 h
  exact (Module.IsTorsionFree.isSMulRegular (isRegular_iff_mem_nonZeroDivisors.mpr hs))
    |>.right_eq_zero_of_smul hsx

private lemma core_arithmetic_iff_lem_260 {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (c : R) : IsSMulRegular S (e c) ↔ IsSMulRegular R c := by
  constructor
  · intro h x y hxy
    apply e.injective
    apply h
    simpa only [smul_eq_mul, map_mul] using congrArg e hxy
  · intro h x y hxy
    apply e.symm.injective
    apply h
    apply e.injective
    simpa only [smul_eq_mul, map_mul, RingEquiv.apply_symm_apply] using hxy

private lemma ideal_iff_lem_114 {A F : Type} [CommRing A] [Algebra D A] [CommRing F]
    [Algebra D F] (a b : A) :
    IsSMulRegular ((F ⊗[D] A) ⧸ Ideal.span {(1 : F) ⊗ₜ[D] a}) ((1 : F) ⊗ₜ[D] b) ↔
      IsSMulRegular (F ⊗[D] (A ⧸ Ideal.span {a}))
        ((1 : F) ⊗ₜ[D] Ideal.Quotient.mk (Ideal.span {a}) b) := by
  have h_mem_hyp_2074 : (Ideal.span {a}).map (Algebra.TensorProduct.includeRight (R := D) (A := F)) =
      Ideal.span {(1 : F) ⊗ₜ[D] a} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let e := (Algebra.TensorProduct.tensorQuotientEquiv (R := D) F A F (Ideal.span {a})).trans
    (Ideal.quotientEquivAlgOfEq F h_mem_hyp_2074)
  rw [← core_arithmetic_iff_lem_260 e.toRingEquiv]
  exact (isSMulRegular_algebraMap_iff ((F ⊗[D] A) ⧸ Ideal.span {(1 : F) ⊗ₜ[D] a})).symm

private lemma inj_prop_lem_248 {R F : Type} [CommRing R] [Algebra D R]
    [CommRing F] [Algebra D F] {s : D} (hs : IsUnit (algebraMap D F s)) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id D F)
      (IsScalarTower.toAlgHom D R (Localization.Away (algebraMap D R s)))) := by
  let L := Localization.Away (algebraMap D R s)
  have : IsLocalization (Algebra.algebraMapSubmonoid R (Submonoid.powers s)) L := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    infer_instance
  let g := (IsScalarTower.toAlgHom D R L).toLinearMap
  have hcomm : (AlgebraTensorModule.rTensor D F g).comp (TensorProduct.comm D F R).toLinearMap =
      (TensorProduct.comm D F L).toLinearMap.comp (Algebra.TensorProduct.map (AlgHom.id D F)
        (IsScalarTower.toAlgHom D R L)).toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ rfl
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hx' := LinearMap.congr_fun hcomm x
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    AlgHom.toLinearMap_apply] at hx'
  rw [hx, map_zero] at hx'
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers s)
    (AlgebraTensorModule.rTensor D F g)).mp hx'
  have hsx : s ^ n • x = 0 := by
    apply (TensorProduct.comm D F R).injective
    rw [map_smul, map_zero]
    exact hn
  rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply] at hsx
  have hu : IsUnit (algebraMap D F (s ^ n) ⊗ₜ[D] (1 : R)) :=
    (map_pow (algebraMap D F) s n ▸ hs.pow n).map Algebra.TensorProduct.includeLeftRingHom
  exact hu.mul_right_eq_zero.mp hsx

private lemma core_arithmetic_mem_lem_914 {K R : Type} [Field K] [Algebra D K]
    [IsFractionRing D K] [CommRing R] [Algebra D R] {s : D}
    [Module.Flat D (Localization.Away (algebraMap D R s))] {c : R}
    (hc : IsSMulRegular (K ⊗[D] R) ((1 : K) ⊗ₜ[D] c)) :
    algebraMap R (Localization.Away (algebraMap D R s)) c ∈
      nonZeroDivisors (Localization.Away (algebraMap D R s)) := by
  let L := Localization.Away (algebraMap D R s)
  refine mem_nonZeroDivisors_iff_right.mpr fun y hy ↦ ?_
  obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (algebraMap D R s)) y
  dsimp only at hy ⊢
  rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff] at hy
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := hy
  have h_step_hyp_41694 : c * (algebraMap D R s ^ k * r) = 0 := by linear_combination hk
  have h : (1 : K) ⊗ₜ[D] (algebraMap D R s ^ k * r) = 0 := hc.right_eq_zero_of_smul <| by
    rw [smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, h_step_hyp_41694, tmul_zero]
  obtain ⟨d, hd, hdr⟩ := core_arithmetic_exists_lem_76 h
  have hL : d • algebraMap R L (algebraMap D R s ^ k * r) = 0 := by
    rw [← IsScalarTower.toAlgHom_apply D R L, ← map_smul, hdr, map_zero]
  have hr := (Module.IsTorsionFree.isSMulRegular (isRegular_iff_mem_nonZeroDivisors.mpr hd))
    |>.right_eq_zero_of_smul hL
  have hu : IsUnit (algebraMap R L (algebraMap D R s ^ k)) :=
    IsLocalization.map_units L (⟨_, k, rfl⟩ : Submonoid.powers (algebraMap D R s))
  rw [map_mul, hu.mul_right_eq_zero] at hr
  rw [IsLocalization.mk'_eq_mul_mk'_one, hr, zero_mul]

theorem core_arithmetic_eq_lem_24778 : IsCoreArithmeticEqPred578 := by
  intro matrix_linear_exists_of_mvpoly_poly_lem_80 hnzd _ D K A _ _ _ _ _ _ _ _ _ _ a b ha hb hab
  obtain ⟨fa, matrix_eq_lem_2288, hFa⟩ := hnzd D A a (core_arithmetic_mem_lem_806 ha)
  obtain ⟨fb, hfb, h_step_hyp_11026⟩ := hnzd D A b (core_arithmetic_mem_lem_806 hb)
  obtain ⟨s, hs, _⟩ := matrix_linear_exists_of_mvpoly_poly_lem_80 D (A ⧸ Ideal.span {a})
  obtain ⟨linear_recurrence_eq_zero_of_submodule_matrix_lem_4, hfc, hFc⟩ := hnzd D (Localization.Away (algebraMap D (A ⧸ Ideal.span {a}) s)) _
    (core_arithmetic_mem_lem_914 ((ideal_iff_lem_114 a b).mp hab))
  refine ⟨fa * fb * s * linear_recurrence_eq_zero_of_submodule_matrix_lem_4, by simp [matrix_eq_lem_2288, hfb, hs, hfc], fun F _ _ hF ↦ ?_⟩
  simp only [map_mul, IsUnit.mul_iff] at hF
  obtain ⟨⟨⟨h_eq_hyp_2042, h_step_hyp_44244⟩, hFs⟩, h_cont_hyp_14⟩ := hF
  refine ⟨(isRegular_iff_mem_nonZeroDivisors.mpr (hFa F h_eq_hyp_2042)).left,
    (isRegular_iff_mem_nonZeroDivisors.mpr (h_step_hyp_11026 F h_step_hyp_44244)).left, ?_⟩
  rw [ideal_iff_lem_114]
  intro x y hxy
  apply inj_prop_lem_248 hFs
  apply (isRegular_iff_mem_nonZeroDivisors.mpr (hFc F h_cont_hyp_14)).left
  have h := congrArg (Algebra.TensorProduct.map (AlgHom.id D F) (IsScalarTower.toAlgHom D
    (A ⧸ Ideal.span {a}) (Localization.Away (algebraMap D (A ⧸ Ideal.span {a}) s)))) hxy
  simp only [smul_eq_mul, map_mul] at h
  exact h

end Arithmetic2.AbelianHeights.PolynomialRingsNs28
