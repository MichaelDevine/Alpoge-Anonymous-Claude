import Proofs.MatrixLinear.CoreArithmeticNs2568StrMatrixLinearIff
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix
section h_step_hyp_28912
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K]
section str
variable {X Y : CoreArithmeticNs1920 n K} {u0 u1 core_arithmetic_eq_lem_20322 : IsPolynomialRingsEqPred490 n K}
end str
section det_eq_lem_342
variable {x E F : IsPolynomialRingsEqPred490 n K} (IsConvexMeasureExistsPred82 : MatrixLinearNs2588 L 2 x) (hE : E ∈ wt L x 2) (hF : F ∈ wt L x (-2))
  (hEF : ad L K E *ᵥ F = x)
end det_eq_lem_342
end h_step_hyp_28912
theorem core_arithmetic_eq_lem_9926 [PureShimuraBounds.T.Sc] (core_arithmetic_exists_lem_338 : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred356) : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred396 := by
  intro c
  obtain ⟨C, hC⟩ := core_arithmetic_exists_lem_338 c
  refine ⟨0, fun _ _ => ⟨0, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB
  obtain ⟨h_det_hyp_70, -, hex⟩ := hC n L ℚ_[l] (polynomialRingsDef_1212 l) (l ^ β) d.ok.1
  have ty := d.ty.1
  obtain ⟨-, val_fld_1674, val_fld_2760, hEF, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, h_ideal_hyp_78, h_eq_hyp_198⟩ := ty.sum_prop_of_coeff_lem
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨μ, h_step_hyp_50600⟩ : ∃ μ : ℚ_[l], μ = (l : ℚ_[l]) ^ a := ⟨_, rfl⟩
  have hμ : μ ≠ 0 := by rw [h_step_hyp_50600]; exact pow_ne_zero _ hl
  have PolynomialRingsNs606 := matrix_linear_eq_zero_lem_1092 hZ2 val_fld_1674
  have PolynomialRingsNs2176 := matrix_linear_eq_zero_lem_1460 hZ2 val_fld_2760
  have mvpolyPolyDef_420 : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = matrixLinearDef_230 (ad L ℚ_[l] d.E) c ∧ WittSubspaceNs304 L (c • d.E) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.E)) := ⟨3, by rw [PureShimura.L.matrix_linear_eq_zero_lem_1314, smul_pow, PolynomialRingsNs606, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, PureShimura.L.matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_864 PolynomialRingsNs606], hg⟩
  have diffOnDiffProdDef : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = matrixLinearDef_230 (ad L ℚ_[l] d.F) c ∧ WittSubspaceNs304 L (c • d.F) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.F)) := ⟨3, by rw [PureShimura.L.matrix_linear_eq_zero_lem_1314, smul_pow, PolynomialRingsNs2176, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, PureShimura.L.matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_864 PolynomialRingsNs2176], hg⟩
  choose h_step_hyp_31630 h_step_hyp_12802 using mvpolyPolyDef_420
  choose h_step_hyp_27296 h_step_hyp_10740 using diffOnDiffProdDef
  have zmodDef_278 : ∀ c, (h_step_hyp_31630 c).1 = matrixLinearDef_230 (ad L ℚ_[l] d.E) c := fun c => (h_step_hyp_12802 c).1
  have zmodDef_286 : ∀ c, (h_step_hyp_27296 c).1 = matrixLinearDef_230 (ad L ℚ_[l] d.F) c := fun c => (h_step_hyp_10740 c).1
  have core_arithmetic_eq_lem_15772 : ∀ c, h_step_hyp_31630 c ∈ IsSubmoduleAbsExistsPred80 L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (h_step_hyp_12802 c).2⟩
  have mF : ∀ c, h_step_hyp_27296 c ∈ IsSubmoduleAbsExistsPred80 L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (h_step_hyp_10740 c).2⟩
  have hT : d.t₀ = h_step_hyp_31630 μ * h_step_hyp_27296 (-μ⁻¹) * h_step_hyp_31630 μ * h_step_hyp_31630 (-1) * h_step_hyp_27296 1 * h_step_hyp_31630 (-1) := by
    refine Units.ext ?_
    simp only [Units.val_mul, zmodDef_278, zmodDef_286]
    refine matrix_linear_eq_lem_7420 hZ2 fun i hi y hy => ?_
    rw [d.tt.2.2 i y hy]
    change _ = matrixLinearDef_1096 (ad L _ d.E) (ad L _ d.F) μ *ᵥ y
    rw [matrix_linear_eq_lem_11416 hZ2 val_fld_1674 val_fld_2760 hEF hμ hi hy, h_step_hyp_50600, ← _root_.zpow_natCast, ← _root_.zpow_mul]
  have h_mem_hyp_3334 : t ∈ IsSubmoduleAbsExistsPred80 L ℚ_[l] := by
    rw [d.tt.2.1 hB, hT]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (core_arithmetic_eq_lem_15772 _) (mF _)) (core_arithmetic_eq_lem_15772 _)) (core_arithmetic_eq_lem_15772 _)) (mF _)) (core_arithmetic_eq_lem_15772 _)
  obtain ⟨s, hs⟩ : ∃ s, s = h_step_hyp_31630 1 * h_step_hyp_27296 (-1) * h_step_hyp_31630 1 := ⟨_, rfl⟩
  have hsG : s ∈ G L ℚ_[l] := h_det_hyp_70 (by rw [hs]; exact mul_mem (mul_mem (core_arithmetic_eq_lem_15772 _) (mF _)) (core_arithmetic_eq_lem_15772 _))
  have h_step_hyp_12892 : s.1 = matrixLinearDef_230 (ad L ℚ_[l] d.E) 1 * matrixLinearDef_230 (ad L ℚ_[l] d.F) (-1) * matrixLinearDef_230 (ad L ℚ_[l] d.E) 1 := by
    rw [hs]; simp only [Units.val_mul, zmodDef_278, zmodDef_286]
  have h_step_hyp_31624 : ad L ℚ_[l] d.E *ᵥ d.x = -((2 : ℚ_[l]) • d.E) := by
    rw [PureShimura.L.matrix_eq_lem_1910, matrix_linear_iff_lem_282.1 val_fld_1674]; norm_num
  have hXE : ad L ℚ_[l] d.E *ᵥ d.E = 0 := PureShimura.L.matrix_linear_eq_zero_lem_986 _
  have h_step_hyp_6890 : ad L ℚ_[l] d.F *ᵥ d.x = (2 : ℚ_[l]) • d.F := by
    rw [PureShimura.L.matrix_eq_lem_1910, matrix_linear_iff_lem_282.1 val_fld_2760]; norm_num
  have hYE : ad L ℚ_[l] d.F *ᵥ d.E = -d.x := by rw [PureShimura.L.matrix_eq_lem_1910, hEF]
  have h_step_hyp_59144 : ad L ℚ_[l] d.F *ᵥ d.F = 0 := PureShimura.L.matrix_linear_eq_zero_lem_986 _
  have hsx : s.1 *ᵥ d.x = -d.x := by
    have s1 : matrixLinearDef_230 (ad L ℚ_[l] d.E) 1 *ᵥ d.x = d.x - (2 : ℚ_[l]) • d.E := by
      rw [matrix_linear_eq_lem_10764]; simp only [h_step_hyp_31624, hXE, mulVec_neg, mulVec_smul, smul_zero, neg_zero]; module
    have s2 : matrixLinearDef_230 (ad L ℚ_[l] d.F) (-1) *ᵥ (d.x - (2 : ℚ_[l]) • d.E) = -d.x - (2 : ℚ_[l]) • d.E := by
      rw [matrix_linear_eq_lem_10764]; simp only [mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, h_step_hyp_6890, hYE, h_step_hyp_59144, smul_zero]; module
    have witt_subspace_eq_lem_2272 : matrixLinearDef_230 (ad L ℚ_[l] d.E) 1 *ᵥ (-d.x - (2 : ℚ_[l]) • d.E) = -d.x := by
      rw [matrix_linear_eq_lem_10764]; simp only [mulVec_sub, mulVec_neg, mulVec_smul, h_step_hyp_31624, hXE, smul_zero, neg_zero, sub_zero]; module
    rw [h_step_hyp_12892, ← mulVec_mulVec, ← mulVec_mulVec, s1, s2, witt_subspace_eq_lem_2272]
  have hHs : PureShimura.L.MatrixLinearNs2814 L s.1 := hsG.1.1
  have h_step_hyp_14074 : ∀ {i : ℤ} {y : IsPolynomialRingsEqPred490 n ℚ_[l]}, y ∈ wt L d.x i → s.1 *ᵥ y ∈ wt L d.x (-i) := fun {i y} hy => by
    have e := congrArg (· *ᵥ y) (hHs d.x)
    simp only [← mulVec_mulVec, hsx, PureShimura.L.matrix_linear_eq_lem_11984, neg_mulVec, matrix_linear_iff_lem_282.1 hy, mulVec_smul] at e
    rw [matrix_linear_iff_lem_282, Int.cast_neg, neg_smul, e, neg_neg]
  have h_step_hyp_25070 : ad L ℚ_[l] d.E *ᵥ d.h = 0 := by rw [PureShimura.L.matrix_eq_lem_1910, matrix_linear_iff_lem_282.1 h_ideal_hyp_78]; simp
  have h_log_height_hyp_42 : ad L ℚ_[l] d.F *ᵥ d.h = 0 := by rw [PureShimura.L.matrix_eq_lem_1910, matrix_linear_iff_lem_282.1 h_eq_hyp_198]; simp
  have h_coeff_eq_hyp_48 : s.1 *ᵥ d.h = d.h := by
    rw [h_step_hyp_12892, ← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_zero_lem_414 h_step_hyp_25070, matrix_linear_eq_zero_lem_414 h_log_height_hyp_42, matrix_linear_eq_zero_lem_414 h_step_hyp_25070]
  have h_mem_hyp_2604 : s ∈ abs_exists_lem d.h := ⟨h_coeff_eq_hyp_48, by
    change (s⁻¹).1 *ᵥ d.h = d.h
    conv_lhs => rw [← h_coeff_eq_hyp_48]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]⟩
  have h_step_hyp_56904 : d.e₁ *ᵥ d.E = d.E := by
    rw [← ty.mem.2.1, mulVec_mulVec, d.cut.2.2.1]
  have h_step_hyp_15794 : d.e₁ *ᵥ d.F = d.F := by
    rw [← ty.mem.2.2.1, mulVec_mulVec, d.cut.2.2.1]
  have hXe : ad L ℚ_[l] d.E * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, matrix_linear_eq_lem_2266 d.cut.1 h_step_hyp_56904, sub_self]
  have h_diff_on_diff_hyp_14 : ad L ℚ_[l] d.F * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, matrix_linear_eq_lem_2266 d.cut.1 h_step_hyp_15794, sub_self]
  have h_step_hyp_13346 : s.1 * (1 - d.e₁) = 1 - d.e₁ := by
    rw [h_step_hyp_12892, mul_assoc, mul_assoc, matrix_linear_eq_lem_12864 hXe, matrix_linear_eq_lem_12864 h_diff_on_diff_hyp_14, matrix_linear_eq_lem_12864 hXe]
  have hsδ : s ∈ sum_iff_lem {δ.1} := (d.ww.2.2 s hsG).1 h_step_hyp_13346 h_mem_hyp_2604
  have h_step_hyp_10776 : PureShimura.L.MatrixLinearNs2814 L w.1 := d.ww.1.1.1
  have h_val_hyp_36 : w.1 *ᵥ d.E = d.E := by rw [← ty.mem.2.1, mulVec_mulVec, d.ww.2.1]
  have h_step_hyp_40286 : w.1 *ᵥ d.F = d.F := by rw [← ty.mem.2.2.1, mulVec_mulVec, d.ww.2.1]
  have h_ideal_mem_hyp_12 : Commute w.1 (ad L ℚ_[l] d.E) := by
    show w.1 * ad L ℚ_[l] d.E = ad L ℚ_[l] d.E * w.1
    rw [h_step_hyp_10776 d.E, h_val_hyp_36]
  have h_step_hyp_24250 : Commute w.1 (ad L ℚ_[l] d.F) := by
    show w.1 * ad L ℚ_[l] d.F = ad L ℚ_[l] d.F * w.1
    rw [h_step_hyp_10776 d.F, h_step_hyp_40286]
  have hws : Commute w.1 s.1 := by
    rw [h_step_hyp_12892]; exact ((matrix_linear_eq_zero_lem_1594 h_ideal_mem_hyp_12 1).mul_right (matrix_linear_eq_zero_lem_1594 h_step_hyp_24250 (-1))).mul_right (matrix_linear_eq_zero_lem_1594 h_ideal_mem_hyp_12 1)
  have h_mem_hyp_722 : s ∈ sum_iff_lem {δ.1, w.1} := by
    obtain ⟨h1, h2⟩ := hsδ
    have h_eq_hyp_8490 : (s : CoreArithmeticNs1920 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h1
    have h2' : ((s⁻¹ : GL (Fin n) ℚ_[l]) : CoreArithmeticNs1920 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h2
    refine ⟨show (s : CoreArithmeticNs1920 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_,
      show ((s⁻¹ : GL (Fin n) ℚ_[l]) : CoreArithmeticNs1920 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_⟩
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h_eq_hyp_8490 _ (Set.mem_singleton _)
      · exact hws.eq
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h2' _ (Set.mem_singleton _)
      · exact hws.units_inv_right.eq
  refine ⟨h_mem_hyp_3334, s, ⟨hsG, h_mem_hyp_722⟩, ?_⟩
  rw [d.tt.2.1 hB, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  refine Units.ext ?_
  simp only [Units.val_mul]
  refine matrix_linear_eq_lem_7420 hZ2 fun i _ y hy => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, d.tt.2.2 i y hy, mulVec_smul, mulVec_smul, d.tt.2.2 (-i) _ (h_step_hyp_14074 hy),
    smul_smul, ← _root_.zpow_add₀ hl, show (a : ℤ) * i + a * -i = 0 by ring, _root_.zpow_zero, one_smul]
end PureShimura.CoreArithmeticNs2568
