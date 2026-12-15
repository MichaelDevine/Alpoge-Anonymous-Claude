import Proofs.CoreArithmetic.MatrixLinearNs86SumMem1014
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical NNReal

theorem core_arithmetic_eq_lem_2544 : IsMatrixLinearEqPred448 := by
  intro cl ad artin_galois_le_lem_818 polynomial_rings_eq_lem_4466 L Ω F _ _ _ _ _ _ t ht hg X b S M hM
  refine ⟨fun c => ⟨(ad.mean L Ω t ht).residue b c, fun ⟨_, h⟩ => h.le⟩, fun _ _ _ => MatrixLinearExpansionNs.convex_measure_mem_lem_14,
    fun _ _ _ _ h h' => ⟨h.add h', h.mul h'⟩, fun _ _ _ _ => matrix_linear_eq_lem_886 hM, fun i f g n hf hg => ?_,
    fun i _ s f h => (hM.toCoreArithmeticNs1792.sum_eq_lem_1344 s f h).symm, fun β n q => ?_, core_arithmetic_lt_lem_8 M, core_arithmetic_eq_lem_24638 M, fun D₀ => ?_⟩
  · rw [hM.zmod_le_lem_74 i _ _ hf (by simp [hg]), hM.toCoreArithmeticNs1792.abs_eq_lem_188 hg]
  · obtain ⟨h1, -, h0⟩ := artin_galois_le_lem_818.vertex L Ω F t ht X b S M hM.pre β.1
    have h2 := (h1 _ (hM.par β).1.2.1 fun c hc => by
      have := (hM.par β).2.1
      by_cases c0 : c = 0
      · simp [hc, c0, β.2.artin_galois_eq_zero_lem_4] at this
      · simp [hc, cl.val_fld_270 L _ β.2 c c0] at this).2
    have h3 : M.v β.1 (X.D (M.par β) / X.D (M.z β.1)) = 1 := by
      rw [map_div₀, h2, div_self (by simpa using h0)]
    have h4 : q / X.D (M.par β) ^ n = q / X.D (M.z β.1) ^ n / (X.D (M.par β) / X.D (M.z β.1)) ^ n := by
      rw [div_zpow, div_div_div_cancel_right₀ (zpow_ne_zero _ h0)]
    have h5 := (polynomial_rings_eq_lem_4466 L Ω F t ht hg X b S M hM).1 β.1 _ (hM.par β).1.2.1
    rw [ComplexAnalyticNs64.norm_le_lem_972, zpow_one] at h5
    rw [h4]
    refine ⟨by rw [map_div₀, map_zpow₀, h3, one_zpow, div_one, ComplexAnalyticNs64.val_le_lem_110], fun hq => ?_⟩
    rw [hM.toCoreArithmeticNs1792.core_arithmetic_eq_lem_23342 hq (by rw [map_zpow₀, h3, one_zpow]), hM.toCoreArithmeticNs1792.abs_eq_lem_188 h3, h5]
    rfl
  · have : ∀ i, ∃ x, (M.sp x).1 = i ∧ M.sp x ∉ S.convexMeasureDef_14 ∧ x ∉ D₀ := fun i => by
      obtain ⟨P, hP, hP'⟩ := (S.abs_prop_lem_68 cl.val_fld_5518 i).exists_notMem_finite
        ((D₀.image M.sp).finite_toSet.preimage (sigma_mk_injective (β := fun i => Place L (S.K i)) (i := i)).injOn)
      obtain ⟨x, hx⟩ := hM.core_arithmetic_le_of_exp_norm_lem ⟨i, P⟩
      have hx : M.sp x = ⟨i, P⟩ := hx.elim id fun h => h.trans (S.core_arithmetic_iff_lem_156.1 hP)
      exact ⟨x, by rw [hx], hx ▸ hP, fun h => hP' (Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, h, hx⟩))⟩
    choose y h1 h2 h3 using this
    refine ⟨Finset.univ.image y, ⟨?_, by simpa using h2, fun i => ⟨y i, by simp, h1 i⟩⟩,
      Finset.disjoint_right.2 (by simpa using h3)⟩
    intro x hx x' hx' h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx'
    rw [← h1 i, h, h1 j]

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
