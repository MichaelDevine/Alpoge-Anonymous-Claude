import Proofs.MatrixLinear.CoreArithmeticNs2568SubmoduleEqZero
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix
open L (MatrixLinearNs2814)
section val_fld_5210
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K]
variable [CharZero K]
end val_fld_5210
section h_step_hyp_41948
variable {R : Type} [Ring R]
end h_step_hyp_41948
section h_step_hyp_31758
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)
end h_step_hyp_31758
section val_fld_162
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {v : Val K}
end val_fld_162
section h_step_hyp_21744
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)
end h_step_hyp_21744
section h_step_hyp_55568
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K]
end h_step_hyp_55568
section h_step_hyp_4298
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)
end h_step_hyp_4298
section h_step_hyp_10240
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)
end h_step_hyp_10240
section h_step_hyp_45234
variable {R : Type} [Ring R]
end h_step_hyp_45234
section h_step_hyp_50446
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)
end h_step_hyp_50446
section h_step_hyp_21200
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)
end h_step_hyp_21200
section h_step_hyp_48462
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)
end h_step_hyp_48462
theorem matrix_linear_eq_lem_13890 [PureShimuraBounds.T.Sc] (h_step_hyp_48964 : PureShimura.CoreArithmeticNs2568.T.IsFinrankExistsPred178) (hU : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred586) (hE : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred356) (hG : PureShimura.CoreArithmeticNs2568.T.IsFinrankEqPred26) : PureShimura.CoreArithmeticNs2568.T.IsMatrixExistsPred16 := by
  intro c
  obtain ⟨polynomialRingsDef_1176, hCF⟩ := h_step_hyp_48964 c
  obtain ⟨MatrixLinearFramesNs, h_step_hyp_49010⟩ := hU c
  obtain ⟨polynomialRingsDef_178, hCE⟩ := hE c
  obtain ⟨IsLogSumLePred8, h_step_hyp_55322⟩ := hG c
  refine ⟨2 * (polynomialRingsDef_178 + IsLogSumLePred8 + polynomialRingsDef_1176 + MatrixLinearFramesNs + 4), fun C hC => ⟨0, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hF := hCF n L ℚ_[l] (polynomialRingsDef_1212 l) _ d.ok.1
  have hU' := h_step_hyp_49010 n L ℚ_[l] (polynomialRingsDef_1212 l) _ d.ok.1
  have h_exp_le_hyp_114 := hCE n L ℚ_[l] (polynomialRingsDef_1212 l) _ d.ok.1
  have hg : IsPrimeExistsPred114 L l β IsLogSumLePred8 c := h_step_hyp_55322 n L ℚ_[l] (polynomialRingsDef_1212 l) _ d.ok.1
  intro k hk
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have h_le_hyp_9356 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := prime_le_lem_4 β
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have h_le_hyp_15196 : (0 : ℝ) < (l : ℝ) ^ (C * β) := pow_pos h_ne_zero_hyp_608 _
  obtain ⟨h_le_hyp_5810, h_step_hyp_58530, -, h_step_hyp_5532, h_step_hyp_43524⟩ := matrix_linear_mem_lem_2750 d hk
  obtain ⟨h_step_hyp_642, schemes_curves_mem_lem_272, hki⟩ := matrix_linear_mem_lem_2330 h_le_hyp_5810
  obtain ⟨h_abs_hyp_2, h_step_hyp_45932⟩ := abs_eq_lem_1364 h_le_hyp_5810
  obtain ⟨⟨h_step_hyp_7586, h_step_hyp_32176⟩, h_cont_hyp_248, h_step_hyp_33748⟩ := matrix_linear_mem_lem_2432 h_step_hyp_642
  have hce := matrix_linear_mem_lem_1008 h_step_hyp_58530
  have h_step_hyp_60938 : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have h_le_hyp_5788 : w.1 * k.1 = k.1 * w.1 := hce.1 _ (by simp)
  have h_tendsto_hyp_68 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) ((l : ℝ) ^ β) d.h := d.IsMvpolyPolyCardExistsPred10.1 d.h (by simp)
  have h_le_hyp_3440 : d.h ∈ LinearMap.range d.e.mulVecLin := (matrix_iff_lem_82 d).2 d.ty.1.mem.1
  have hz := d.ty.1.sum_prop_of_coeff_lem.1
  have h_finrank_hyp : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 h_le_hyp_15196)
  have hz2 : MatrixLinearNs2588 L c (k⁻¹.1 *ᵥ d.h) := matrix_linear_le_lem_324 (g := k⁻¹) h_step_hyp_32176 hz
  have h_mem_hyp_2598 : k⁻¹.1 *ᵥ d.h ∈ LinearMap.range d.e.mulVecLin := (matrix_iff_lem_82 d).2 (by
    rw [mulVec_mulVec, h_step_hyp_60938, ← mulVec_mulVec, d.ty.1.mem.1])
  have h_le_hyp_916 : k.1 *ᵥ (k⁻¹.1 *ᵥ d.h) = d.h := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have h_step_hyp_62280 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) (k⁻¹.1 *ᵥ d.h - d.h) := by
    have := h_step_hyp_45932.suppCoeffDef h_tendsto_hyp_68 (abs_nonneg _) polynomial_rings_eq_lem_496
    rw [h_finrank_hyp, sub_mulVec, one_mulVec] at this; exact this
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hrs : ((l : ℝ) ^ (a + C * β))⁻¹ ≤ ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β :=
    (inv_anti₀ h_le_hyp_15196 (pow_le_pow_right₀ prime_le_lem_102 (by omega))).trans (le_mul_of_one_le_right (by positivity) hb1)
  have finrank_le_lem_260 : ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ (l : ℝ) ^ β :=
    mul_le_of_le_one_left polynomial_rings_eq_lem_496 (inv_le_one_of_one_le₀ (one_le_pow₀ prime_le_lem_102))
  have h_le_hyp_5106 : ((l : ℝ) ^ β) ^ polynomialRingsDef_1176 ≤ (l : ℝ) ^ (C * β) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ prime_le_lem_102 (by rw [mul_comm C β]; exact Nat.mul_le_mul_left β (by omega))
  have h_step_hyp_47926 : ((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * ((l : ℝ) ^ (a + C * β))⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ (pow_pos h_ne_zero_hyp_608 _), one_mul]
    exact h_le_hyp_5106.trans_lt (pow_lt_pow_right₀ h_le_hyp_9356 (by have := d.ok.2; omega))
  have h_eq_hyp_9768 : ∀ i, MatrixLinearExpansionNs (polynomialRingsDef_1212 l) ((l : ℝ) ^ (a + C * β))⁻¹
      (LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) (lo L d.h i) ∧
      Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L d.h i) ≤
        Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) := fun i => by
    refine ⟨fun x hx s hs hxs => ?_, ?_⟩
    · have hkx : k.1 *ᵥ x ∈ lo L d.h i := by
        have := matrix_linear_mem_lem_2316 h_step_hyp_7586 (Submodule.mem_inf.1 hx).2; rwa [h_le_hyp_916] at this
      obtain ⟨y, hy, core_arithmetic_eq_lem_9086, h_step_hyp_28484⟩ := abs_exists_lem_242 (inv_mem h_step_hyp_5532) i _ hkx s hs (by simpa using schemes_curves_mem_lem_272.suppCoeffDef hxs zero_le_one hs)
      refine ⟨y, hy, core_arithmetic_eq_lem_9086, ?_⟩
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec, abs_of_nonneg hr0] at h_step_hyp_28484; exact h_step_hyp_28484
    · have hinj : Function.Injective k⁻¹.1.mulVecLin := fun u v huv => by
        have := congrArg k.1.mulVecLin huv
        simpa [mulVec_mulVec] using this
      have hle : (LinearMap.range d.e.mulVecLin ⊓ lo L d.h i).map k⁻¹.1.mulVecLin ≤
          LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
        refine Submodule.mem_inf.2 ⟨(matrix_iff_lem_82 d).2 ?_, matrix_linear_mem_lem_2316 h_step_hyp_32176 hx2⟩
        simp only [Matrix.mulVecLin_apply]
        rw [mulVec_mulVec, h_step_hyp_60938, ← mulVec_mulVec, (matrix_iff_lem_82 d).1 hx1]
      rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)]
      exact Submodule.finrank_mono hle
  obtain ⟨u, u', hu, hu', h_log_height_hyp⟩ := (hF _ d.h (k⁻¹.1 *ᵥ d.h) _ _ hz h_tendsto_hyp_68 (matrix_linear_eq_zero_lem_1358 d) h_le_hyp_3440 hr0 hrs finrank_le_lem_260).1
    (matrix_linear_eq_zero_lem_1044 d) hz2 h_mem_hyp_2598 h_step_hyp_62280 h_step_hyp_47926 h_eq_hyp_9768

  have h_le_hyp_14350 : ((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * ((l : ℝ) ^ (a + C * β))⁻¹ ≤ (l : ℝ) ^ β := h_step_hyp_47926.le.trans hb1
  have h_le_hyp_8432 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have h_le_hyp_11752 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) := by positivity
  have h_step_hyp_19440 : ((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ (l : ℝ) ^ β := by
    rw [← mul_assoc]; exact mul_le_of_le_one_left polynomial_rings_eq_lem_496 (by rw [mul_inv_le_iff₀ h_le_hyp_15196, one_mul]; exact h_le_hyp_5106)
  have h_step_hyp_5192 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) ((l : ℝ) ^ β) (-d.h) := fun i => by simpa using h_tendsto_hyp_68 i
  have h_eq_hyp_734 := (hU' _ d.h _ hz h_tendsto_hyp_68 (matrix_linear_eq_zero_lem_1358 d) h_le_hyp_3440 h_le_hyp_8432 h_le_hyp_14350).2 u hu
  have h_eq_hyp_2110 := (hU' _ (-d.h) _ (matrix_linear_mem_lem_190 hz) h_step_hyp_5192 (matrix_linear_eq_zero_lem_1358 d) (neg_mem h_le_hyp_3440) h_le_hyp_11752 h_step_hyp_19440).2 u' hu'
  have h_eq_hyp_7664 := (hU' _ d.h _ hz h_tendsto_hyp_68 (matrix_linear_eq_zero_lem_1358 d) h_le_hyp_3440 h_le_hyp_8432 h_le_hyp_14350).2 u⁻¹ h_eq_hyp_734.2.2.1
  have h_eq_hyp_3294 := (hU' _ (-d.h) _ (matrix_linear_mem_lem_190 hz) h_step_hyp_5192 (matrix_linear_eq_zero_lem_1358 d) (neg_mem h_le_hyp_3440) h_le_hyp_11752 h_step_hyp_19440).2 u'⁻¹ h_eq_hyp_2110.2.2.1
  have huG : u ∈ G L ℚ_[l] := h_exp_le_hyp_114.1 h_eq_hyp_734.1
  have h_mem_hyp_4002 : u' ∈ G L ℚ_[l] := h_exp_le_hyp_114.1 h_eq_hyp_2110.1
  have h_le_hyp_13138 : k * u * u' ∈ G L ℚ_[l] := mul_mem (mul_mem h_step_hyp_642 huG) h_mem_hyp_4002
  have hgh : (k * u * u').1 *ᵥ d.h = d.h := by
    rw [mul_assoc, Units.val_mul, ← mulVec_mulVec, ← h_log_height_hyp, h_le_hyp_916]
  have hwk : w * k = k * w := Units.ext (by simpa using h_le_hyp_5788)
  have e1 : w * (k * u * u') = k * (w * u) * u' := by
    rw [show w * (k * u * u') = (w * k) * u * u' by group, hwk]; group
  have e2 : k * (w * u) * u' = k * u * (w * u') := by rw [matrix_linear_eq_lem_260 d h_exp_le_hyp_114.2.1 hu]; group
  have matrix_linear_eq_lem_9940 : k * u * (w * u') = k * u * u' * w := by rw [matrix_linear_eq_lem_260 d h_exp_le_hyp_114.2.1 hu']; group
  have h_step_hyp_46626 : w * (k * u * u') = (k * u * u') * w := e1.trans (e2.trans matrix_linear_eq_lem_9940)
  have h_lt_hyp_750 : ((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    have := norm_le_lem_498 d (MatrixLinearFramesNs + polynomialRingsDef_1176 + 2) C (by omega)
    rw [div_eq_mul_inv] at this
    exact le_trans (le_of_eq (by ring)) this
  have hε0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by positivity
  have h_step_hyp_59882 : ((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 :=
    (le_mul_of_one_le_right hε0 hb1).trans (h_lt_hyp_750.trans (norm_le_lem_998 (l := l)).2)
  have prop_fld_734 : ((l : ℝ) ^ β) ^ MatrixLinearFramesNs * (((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * ((l : ℝ) ^ (a + C * β))⁻¹) ≤
      ((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    calc _ ≤ ((l : ℝ) ^ β) ^ MatrixLinearFramesNs * (((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * ((l : ℝ) ^ (C * β))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (inv_anti₀ h_le_hyp_15196 (pow_le_pow_right₀ prime_le_lem_102 (by omega))) (by positivity)) (by positivity)
      _ ≤ _ := by
          rw [show ((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹ =
            ((l : ℝ) ^ β) ^ MatrixLinearFramesNs * (((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * ((l : ℝ) ^ (C * β))⁻¹) * (l : ℝ) ^ β by ring]
          exact le_mul_of_one_le_right (by positivity) hb1
  have hε2 : ((l : ℝ) ^ β) ^ MatrixLinearFramesNs * (((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β)) =
      ((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
  have h_le_hyp_3184 : |((l : ℝ) ^ (C * β))⁻¹| ≤ ((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [h_finrank_hyp]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb1)
  have hu1 := matrix_linear_le_of_matrix_lem_22 h_eq_hyp_734.2.1 prop_fld_734
  have h_lt_hyp_1928 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'.1 - 1) := by
    have := h_eq_hyp_2110.2.1; rw [hε2] at this; exact this
  have h_le_hyp_3308 := matrix_linear_le_of_matrix_lem_22 h_abs_hyp_2 h_le_hyp_3184
  have hku : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u).1 - 1) := by
    rw [Units.val_mul]; simpa using matrix_linear_prop_lem_1368 schemes_curves_mem_lem_272 hu1 h_le_hyp_3308 hε0 hε0
  have hg1 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u').1 - 1) := by
    rw [Units.val_mul (k * u) u']; simpa using matrix_linear_prop_lem_1368 (matrix_linear_eq_lem_12356 hku h_step_hyp_59882) h_lt_hyp_1928 hku hε0 hε0
  have hv1 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'⁻¹.1 - 1) := by
    have := h_eq_hyp_3294.2.1; rw [hε2] at this; exact this
  have matrix_linear_eq_lem_4296 := matrix_linear_le_of_matrix_lem_22 h_eq_hyp_7664.2.1 prop_fld_734
  have h_log_le_hyp_782 := matrix_linear_le_of_matrix_lem_22 h_step_hyp_45932 h_le_hyp_3184
  have hvu : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((u'⁻¹ * u⁻¹).1 - 1) := by
    rw [Units.val_mul]; simpa using matrix_linear_prop_lem_1368 (matrix_linear_eq_lem_12356 hv1 h_step_hyp_59882) matrix_linear_eq_lem_4296 hv1 hε0 hε0
  have h_step_hyp_20064 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u')⁻¹.1 - 1) := by
    rw [show (k * u * u')⁻¹ = (u'⁻¹ * u⁻¹) * k⁻¹ by group, Units.val_mul]
    simpa using matrix_linear_prop_lem_1368 (matrix_linear_eq_lem_12356 hvu h_step_hyp_59882) h_log_le_hyp_782 hvu hε0 hε0
  obtain ⟨m₁, hm₁, h_step_hyp_57560⟩ := matrix_linear_mem_of_norm_lem_4 d h_le_hyp_13138 hgh h_step_hyp_46626 hε0 hg1 h_step_hyp_20064 h_lt_hyp_750
  have h_le_hyp_14524 : ((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ ((l : ℝ) ^ (C / 2 * β))⁻¹ := by
    have hh : C / 2 + (polynomialRingsDef_1176 + 1) ≤ C := by omega
    have key : (l : ℝ) ^ (C / 2 * β) * ((l : ℝ) ^ β) ^ (polynomialRingsDef_1176 + 1) ≤ (l : ℝ) ^ (C * β) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ prime_le_lem_102 (by
        calc C / 2 * β + β * (polynomialRingsDef_1176 + 1) = (C / 2 + (polynomialRingsDef_1176 + 1)) * β := by ring
          _ ≤ C * β := Nat.mul_le_mul_right β hh)
    calc _ = ((l : ℝ) ^ β) ^ (polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
      _ ≤ _ := by rw [mul_inv_le_iff₀ h_le_hyp_15196, le_inv_mul_iff₀ (pow_pos h_ne_zero_hyp_608 _)]; exact key
  have h_ideal_norm_ideal_hyp_2 := matrix_linear_prop_of_submodule_lem_38 h_eq_hyp_2110.2.2.1 h_le_hyp_14524

  obtain ⟨h_le_hyp_7066, -⟩ := matrix_linear_mem_lem_134 d
  have matrix_linear_mem_lem_2216 := (matrix_linear_mem_lem_2432 h_le_hyp_13138).2.1
  have h_le_hyp_464 : (1 - d.e₁) * k.1 = k.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, h_cont_hyp_248 _ d.cut.1]
  have h_eq_hyp_5850 : (1 - d.e₁) * k⁻¹.1 = k⁻¹.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, h_step_hyp_33748 _ d.cut.1]
  have h_step_hyp_57612 := (matrix_linear_eq_lem_12626 d hu).2
  have h_step_hyp_32250 := matrix_linear_eq_lem_12626 d hu'
  have h_le_hyp_1616 : (1 - d.e₁) * (k * u * u').1 = (1 - d.e₁) * k.1 := by
    rw [Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, h_le_hyp_464, mul_assoc k.1, h_step_hyp_57612, mul_assoc, h_step_hyp_32250.2]
  obtain ⟨k₂, h_step_hyp_28304, h_step_hyp_7582⟩ : ∃ k₂ : PolynomialRingsNs2040 n l, k₂.1 = d.e₁ + (1 - d.e₁) * k.1 ∧ k₂⁻¹.1 = d.e₁ + (1 - d.e₁) * k⁻¹.1 :=
    ⟨⟨_, _, matrix_linear_eq_lem_956 (Units.mul_inv k) (h_cont_hyp_248 _ d.cut.1) d.cut.2.1, matrix_linear_eq_lem_956 (Units.inv_mul k) (h_step_hyp_33748 _ d.cut.1) d.cut.2.1⟩,
      rfl, rfl⟩
  have h_le_hyp_3980 : m₁⁻¹ * (k * u * u') = k₂ := Units.ext (by
    rw [Units.val_mul, h_step_hyp_57560, h_step_hyp_28304]; exact matrix_linear_eq_lem_1034 (Units.inv_mul _) (matrix_linear_mem_lem_2216 _ d.cut.1) h_le_hyp_1616)
  have h_step_hyp_20512 : k₂ * u' = u' * k₂ := Units.ext (by
    rw [Units.val_mul, Units.val_mul, h_step_hyp_28304]
    exact matrix_linear_eq_lem_7494 ((matrix_linear_mem_lem_2432 h_mem_hyp_4002).2.1 _ d.cut.1) h_le_hyp_464 h_step_hyp_32250.2 h_step_hyp_32250.1)
  have hX : (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = (t⁻¹ * k₂ * t) * (t⁻¹ * u⁻¹ * t) := by
    have h1 : k = (k * u * u') * u'⁻¹ * u⁻¹ := by group
    calc (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = t⁻¹ * (u' * (m₁⁻¹ * (k * u * u')) * u'⁻¹) * u⁻¹ * t := by
          conv_lhs => rw [h1]
          group
      _ = t⁻¹ * k₂ * u⁻¹ * t := by rw [h_le_hyp_3980, ← h_step_hyp_20512, mul_inv_cancel_right]
      _ = _ := by group
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have abs_mem_lem_204 := (matrix_linear_prop_lem_1244 d (d.cut.1 d.x)).1
  have h_ne_zero_hyp_1558 := (matrix_linear_mem_lem_1046 d).1
  have h_le_hyp_7238 : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := ((Commute.one_left _).sub_left abs_mem_lem_204.symm).eq.trans h_ne_zero_hyp_1558
  have h_step_hyp_34404 : ∀ κ : CoreArithmeticNs1920 n ℚ_[l], (1 - d.e₁) * κ = κ * (1 - d.e₁) →
      (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀.1 * (d.t₀⁻¹ * t).1) =
        (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀⁻¹ * t).1 := fun κ h_step_hyp_33898 => by
    have l1 : d.t₀.1 * (d.e₁ + (1 - d.e₁) * κ) = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [mul_add, ← mul_assoc, abs_mem_lem_204.eq, h_ne_zero_hyp_1558]
    have sqrtNormIntegralDef : (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [add_mul, h_step_hyp_33898, mul_assoc, h_le_hyp_7238]
    have h_step_hyp_47022 : d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ + (1 - d.e₁) * κ := by
      rw [mul_assoc, sqrtNormIntegralDef, ← l1, ← mul_assoc, Units.inv_mul, one_mul]
    calc _ = (d.t₀⁻¹ * t)⁻¹.1 * (d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1) * (d.t₀⁻¹ * t).1 := by
          simp only [mul_assoc]
      _ = _ := by rw [h_step_hyp_47022]
  have core_arithmetic_eq_lem_15176 : (t⁻¹ * k₂ * t).1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k.1) * (d.t₀⁻¹ * t).1 := by
    rw [Units.val_mul, Units.val_mul, ht, hti, h_step_hyp_28304]; exact h_step_hyp_34404 _ h_le_hyp_464
  have h_eq_hyp_7176 : (t⁻¹ * k₂ * t)⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k⁻¹.1) * (d.t₀⁻¹ * t).1 := by
    rw [show (t⁻¹ * k₂ * t)⁻¹ = t⁻¹ * k₂⁻¹ * t by group, Units.val_mul, Units.val_mul, ht, hti, h_step_hyp_7582]
    exact h_step_hyp_34404 _ h_eq_hyp_5850
  have A1 := norm_abs_exists_lem_10 d (C := C) (by omega) h_step_hyp_43524 h_abs_hyp_2 core_arithmetic_eq_lem_15176
  have A2 := norm_abs_exists_lem_10 d (C := C) (by omega) (κ := k⁻¹) (inv_mem h_step_hyp_43524) h_step_hyp_45932 h_eq_hyp_7176
  have h_le_hyp_12004 : m₁ ∈ G L ℚ_[l] := (matrix_linear_mem_lem_2330 (Subgroup.mem_inf.1 hm₁).1).1
  have h_mem_hyp_946 : k₂ ∈ G L ℚ_[l] := h_le_hyp_3980 ▸ mul_mem (inv_mem h_le_hyp_12004) h_le_hyp_13138
  have hA : t⁻¹ * k₂ * t ∈ d.K' := Subgroup.mem_inf.2
    ⟨show _ ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ‖(3 : ℚ_[l])‖ from
      matrix_linear_mem_of_abs_lem_12 (mul_mem (mul_mem (inv_mem h_le_hyp_7066) h_mem_hyp_946) h_le_hyp_7066) A1.1 A2.1 (by rw [abs_of_nonneg (norm_nonneg _)] at A1 ⊢; exact A1.2.1)
        (by rw [abs_of_nonneg (norm_nonneg _)] at A2 ⊢; exact A2.2.1),
     matrix_linear_mem_of_abs_lem_2 A1.1 A2.1 A1.2.2 A2.2.2⟩
  have hB : t⁻¹ * u⁻¹ * t ∈ d.K' := by
    obtain ⟨s, -, hs, h_le_hyp_13608⟩ := h_eq_hyp_734.2.2.1
    rw [hs, submodule_abs_le_lem_28]
    refine d.K'.list_prod_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy, hyr, hex⟩ := h_le_hyp_13608 q hq
    exact matrix_linear_prop_lem_250 d (by omega) hg h_exp_le_hyp_114.1 h_exp_le_hyp_114.2.1 h_exp_le_hyp_114.2.2 (Submodule.mem_inf.1 hy).1 (Submodule.mem_inf.1 hy).2 hyr hex
  refine ⟨m₁, hm₁, u'⁻¹, h_ideal_norm_ideal_hyp_2, ?_⟩
  rw [hX]; exact mul_mem hA hB
end PureShimura.CoreArithmeticNs2568
