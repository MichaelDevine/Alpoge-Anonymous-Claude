import Proofs.MatrixLinear.CoreArithmeticNs2568MatrixLinearLe
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix
section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] (v : Val K)
end
section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K]
variable [CharZero K]
end
section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)
variable (c : ℕ) (V : Submodule K (IsPolynomialRingsEqPred490 n K)) (H : IsPolynomialRingsEqPred490 n K)
variable {c V H}
end
section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
instance [PureShimuraBounds.T.Sc] {S : PureShimuraBounds.T.CoreArithmeticNs2664} {i : ℕ} (c g k : ℕ) [PureShimuraBounds.T.AbelianHeightsNs314 S (PureShimuraBounds.T.CoreArithmeticNs3798 ((3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k)) i] :
    PureShimuraBounds.T.AbelianHeightsNs314 S (PureShimuraBounds.T.CoreArithmeticNs3798 (IsSubmoduleExistsPred6 c g k)) i := artin_galois_eq_lem_7634 (b := (3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k) (by
  clear * -
  induction k with
  | zero => exact Nat.zero_le _
  | succ k h =>
    rw [IsSubmoduleExistsPred6, Function.iterate_succ_apply', ← IsSubmoduleExistsPred6, matrixLinearDef_938, pow_succ]
    have : 1 ≤ (3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_right (2 * c + 3) h, Nat.mul_le_mul_right (3 + (2 + g) * (2 * c + 1) + g) this])
theorem matrix_linear_eq_lem_12300 [PureShimuraBounds.T.Sc] (hG : PureShimura.CoreArithmeticNs2568.T.IsFinrankEqPred26) (hE : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred356) : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred586 := by
  intro c
  obtain ⟨IsLogSumLePred8, h_step_hyp_55322⟩ := hG c
  obtain ⟨polynomialRingsDef_178, hCE⟩ := hE c
  refine ⟨max (1 + IsLogSumLePred8 + IsSubmoduleExistsPred6 c IsLogSumLePred8 c) ((2 * c + 3) * c), ?_⟩
  intro n L K _ _ v b h_step_hyp_7150 V h r hz hh hV h_le_hyp_3440 h0 hr
  have hb := matrix_linear_le_lem_2060 L v h_step_hyp_7150
  have hz' := matrix_linear_eq_lem_7674 L hz
  have val_fld_5230 : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V := fun x hx => by
    rw [PureShimura.L.matrix_linear_eq_lem_11984, Matrix.neg_mulVec]; exact V.neg_mem (hV h h_le_hyp_3440 x hx)
  have h_step_hyp_30096 := h_step_hyp_55322 n L K v b h_step_hyp_7150 (-h) hz' (matrix_linear_eq_lem_7106 v hh)
  obtain ⟨h_det_hyp_70, -, -⟩ := hCE n L K v b h_step_hyp_7150
  refine ⟨fun m hm h_le_hyp_10594 => ?_, fun u hu => ?_⟩
  · obtain ⟨s, hs1, det_eq_lem_132, h_le_hyp_13608⟩ := matrix_linear_eq_of_submodule_lem_140 L v h_step_hyp_7150 hV hz' val_fld_5230 h_step_hyp_30096 h0 hr hm h_le_hyp_10594
    exact ⟨s.prod, ⟨s, hs1.le, rfl, matrix_linear_prop_of_submodule_lem_60 L v det_eq_lem_132
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (le_max_left _ _)) h0)⟩, h_le_hyp_13608⟩
  obtain ⟨s, hs1, rfl, det_eq_lem_132⟩ := hu
  have h_step_hyp_5602 : IsMatrixLinearExistsPred264 L v V (-h) r s := det_eq_lem_132
  have hinv : IsMatrixLinearExistsPred264 L v V (-h) r (s.map (·⁻¹)).reverse := matrix_linear_prop_lem_482 L v h_step_hyp_5602
  have hpi : s.prod⁻¹ = ((s.map (·⁻¹)).reverse).prod := List.prod_inv_reverse s
  refine ⟨matrix_linear_mem_lem_1600 L v h_step_hyp_5602, ?_, ⟨(s.map (·⁻¹)).reverse, by simpa using hs1, hpi, hinv⟩, ?_,
    fun i y hy => matrix_linear_mem_lem_2570 L v hz' h_step_hyp_5602 hy, ?_⟩
  · refine matrix_linear_le_of_matrix_lem_60 v (matrix_linear_prop_lem_780 L v hz' h_step_hyp_7150 h0 hr h_step_hyp_5602) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb ((Nat.mul_le_mul_left _ hs1).trans (le_max_right _ _))) h0)
  · refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => matrix_linear_mem_lem_354 L v hV hz' h_step_hyp_5602 hx) fun x hx => ?_
    refine Submodule.mem_map.2 ⟨(s.prod⁻¹).1 *ᵥ x, ?_, ?_⟩
    · rw [hpi]; exact matrix_linear_mem_lem_354 L v hV hz' hinv hx
    · rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  · intro r' u' hu' he
    obtain ⟨s', -, rfl, hs'⟩ := hu'
    have hs'' : IsMatrixLinearExistsPred264 L v V (-h) r' s' := hs'
    have hw : s.prod⁻¹ * s'.prod = 1 := by
      have hmem : s.prod⁻¹ * s'.prod ∈ IsSubmoduleAbsExistsPred80 L K :=
        (IsSubmoduleAbsExistsPred80 L K).mul_mem ((IsSubmoduleAbsExistsPred80 L K).inv_mem (matrix_linear_mem_lem_1600 L v h_step_hyp_5602)) (matrix_linear_mem_lem_1600 L v hs'')
      have hm : PureShimura.L.MatrixLinearNs2814 L (s.prod⁻¹ * s'.prod).1 := ((Submonoid.mem_units_iff _ _).1 (h_det_hyp_70 hmem).1).1
      refine matrix_linear_eq_lem_1784 L hz' hm ?_ ?_
      · rw [Matrix.mulVec_neg, Units.val_mul, ← mulVec_mulVec, ← he, mulVec_mulVec, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mulVec]
      · intro i x hx
        have h1 := matrix_linear_mem_lem_2570 L v hz' hs'' hx
        have h2 : (s.prod⁻¹).1 *ᵥ x - x ∈ lo L (-h) (i - 1) := by rw [hpi]; exact matrix_linear_mem_lem_2570 L v hz' hinv hx
        have h3 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1) := by
          have h4 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) - (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1 - 1) := by
            rw [hpi]; exact matrix_linear_mem_lem_2570 L v hz' hinv h1
          have := (lo L (-h) (i - 1)).add_mem h1 (matrix_linear_le_lem_1916 L (-h) (by omega) h4)
          simpa using this
        have e : (s.prod⁻¹ * s'.prod).1 *ᵥ x - x = (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) + ((s.prod⁻¹).1 *ᵥ x - x) := by
          rw [Units.val_mul, ← mulVec_mulVec, mulVec_sub]; abel
        rw [e]
        exact (lo L (-h) (i - 1)).add_mem h3 h2
    exact (inv_mul_eq_one.1 hw)
end PureShimura.CoreArithmeticNs2568
