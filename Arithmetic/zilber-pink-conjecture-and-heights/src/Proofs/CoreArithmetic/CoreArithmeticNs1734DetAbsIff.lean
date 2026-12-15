import Proofs.MatrixLinear.CoreArithmeticNs1734MatrixLinearNs1434
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs2564Rel
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix Polynomial PureShimura.L
section
variable {n : ℕ} {Lt : MatrixMatrixSumStruct n} {F : Type} [Field F] [CharZero F] {h : IsPolynomialRingsEqPred490 n F}
theorem det_abs_iff_lem_4 (n : ℕ) : PureShimuraBounds.Y.WittSubspaceNs304 (PureShimuraBounds.Y.CoreArithmeticNs3798 n) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => ∀ w : Fin n → ℤ, ∃ w' : Fin n → ℤ, (∀ a, |w' a| ≤ c) ∧ ∀ a b d, w a + w b = w d ↔ w' a + w' b = w' d :=
  ⟨8 ^ 4 ^ n, PureShimuraBounds.CoreArithmeticNs2564.PolynomialRingsStruct202 n⟩
theorem det_abs_iff_lem_2 (n : ℕ) : PureShimuraBounds.Y.WittSubspaceNs304 (PureShimuraBounds.Y.CoreArithmeticNs3798 n) (PureShimuraBounds.Y.convex_measure_le_lem_54 2) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (Lt : MatrixMatrixSumStruct n) (F : Type) [Field F] [CharZero F] h, (matrix_linear_mem_lem_2370 Lt ℚ).det ≠ 0 → MatrixLinearNs1434 Lt h → ∃ h', MatrixLinearNs1434 Lt h' ∧
    (∀ (i : ℤ) x, x ≠ 0 → ad Lt F h' *ᵥ x = (i : F) • x → |i| ≤ c) ∧ ∀ x, ad Lt F h *ᵥ x = 0 ↔ ad Lt F h' *ᵥ x = 0 := by
  obtain ⟨c, hc⟩ := det_abs_iff_lem_4 n
  refine ⟨c, fun Lt F _ _ h u z => ?_⟩
  obtain ⟨P, w, h_le_hyp_10246, e⟩ := z.MatrixLinearStruct10
  obtain ⟨w', b, k⟩ := hc w
  obtain ⟨δ, e1⟩ : ∃ δ, δ * P = P * diagonal fun a => (w' a : F) := ⟨_ * P⁻¹, by rw [Matrix.mul_assoc, (matrix_det_eq_zero_lem_8 h_le_hyp_10246).2, Matrix.mul_one]⟩
  have e2 : ∀ a, δ *ᵥ P.col a = (w' a : F) • P.col a := fun a => funext fun i =>
    (congrFun (congrFun e1 i) a).trans (by rw [mul_diagonal, mul_comm]; rfl)
  have matrix_linear_eq_lem_9940 : ∀ a, ad Lt F (δ *ᵥ P.col a) = δ * ad Lt F (P.col a) - ad Lt F (P.col a) * δ := fun a => matrix_abs_iff_lem_16 h_le_hyp_10246 fun a' => by
    have := (matrix_linear_iff_lem_160 h_le_hyp_10246 e1 (w' a + w' a') _).2 fun d m => ((k a a' d).1 ((matrix_linear_iff_lem_160 h_le_hyp_10246 (matrix_eq_lem_2162 e) (w a + w a')
      (ad Lt F (P.col a) *ᵥ P.col a')).1 (by
        rw [L.matrix_linear_eq_lem_128, e, e, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, Int.cast_add, add_smul]) d m).symm).symm
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this, e2, e2, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, Int.cast_add, add_smul,
      add_sub_cancel_right]
  obtain ⟨h', rfl⟩ := MatrixLinearNs1452.MatrixLinearNs1444.tot_deg_ne_zero_lem_2 (L := Lt) (det_ne_zero_lem_172 u) (δ := δ) fun x => by
    obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 h_le_hyp_10246 x
    rw [show P *ᵥ x = ∑ a, x a • P.col a from funext fun i => by simp [mulVec, dotProduct, mul_comm]]
    simp only [mulVec_sum, mulVec_smul, sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_lem_9940, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
      Finset.sum_sub_distrib]
  refine ⟨h', ⟨Finset.univ.image w', matrix_abs_iff_lem_16 h_le_hyp_10246 fun a => ?_⟩, fun i x x0 a => ?_, fun x => ?_⟩
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_image_of_mem w' (Finset.mem_univ a)), map_mul, ← mulVec_mulVec, submodule_ne_zero_lem_6, e2, sub_self,
      mulVec_zero, zero_mulVec]
  · obtain ⟨d, m⟩ := Function.ne_iff.1 (show P⁻¹ *ᵥ x ≠ 0 from fun f => x0 (by
      rw [← one_mulVec x, ← (matrix_det_eq_zero_lem_8 h_le_hyp_10246).1, ← mulVec_mulVec, f, mulVec_zero]))
    exact (matrix_linear_iff_lem_160 h_le_hyp_10246 e1 i x).1 a d m ▸ b d
  · have t1 := matrix_linear_iff_lem_160 h_le_hyp_10246 (matrix_eq_lem_2162 e) 0 x
    have t2 := matrix_linear_iff_lem_160 h_le_hyp_10246 e1 0 x
    rw [Int.cast_zero, zero_smul] at t1 t2
    rw [t1, t2]
    exact forall₂_congr fun a _ => by have := k a a a; omega
end
section
variable {n l : ℕ} [hl : Fact l.Prime] {Lt : MatrixMatrixSumStruct n} {h : IsPolynomialRingsEqPred490 n ℚ_[l]}
variable {e : Fin n → ℤ} {v : IsPolynomialRingsEqPred490 n ℚ_[l]} {κ κ' : CoreArithmeticNs1920 n ℚ_[l]}
end
end PureShimura.CoreArithmeticNs1734
