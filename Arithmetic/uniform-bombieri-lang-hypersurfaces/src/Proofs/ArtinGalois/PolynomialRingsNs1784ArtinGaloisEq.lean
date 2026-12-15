module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs
public import Proofs.CoreArithmetic.MatrixLinearNs2526LocalCoreArithmeticEq

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1784
open AbcStatement

private theorem artin_galois_eq_zero_lem_660 {K : Type} [Field K] [CharZero K]
    (D : Derivation ℚ K K) {a : K} (ha : D a = 0) : D a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have h := Arithmetic2.V.MatrixLinearNs2526.core_arithmetic_eq_lem_8588 D ha0
  rw [ha, zero_div, neg_zero, div_eq_zero_iff] at h
  exact h.resolve_right (inv_ne_zero ha0)

private def constants_2 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) :
    IntermediateField ℚ K where
  carrier := {a | D a = 0}
  mul_mem' {a c} ha hc := by
    simp only [Set.mem_ofPred_eq] at ha hc ⊢
    rw [Derivation.leibniz, ha, hc, smul_zero, smul_zero, add_zero]
  add_mem' {a c} ha hc := by
    simp only [Set.mem_ofPred_eq] at ha hc ⊢
    rw [map_add, ha, hc, add_zero]
  algebraMap_mem' q := Derivation.map_algebraMap D q
  inv_mem' _ ha := artin_galois_eq_zero_lem_660 D ha

theorem artin_galois_eq_zero_lem_586 (P : Pair) (b : Fin (P.M + 1)) (D : Derivation ℚ P.K P.K)
    (hD : ∀ i, D (P.x i / P.x b) = 0) : D = 0 := by
  have hb : D (P.x b) = 0 := by
    have h := artin_galois_eq_zero_lem_660 D (hD 0)
    rwa [P.x_zero, one_div, inv_inv] at h
  have hx : ∀ i, D (P.x i) = 0 := fun i => by
    have h : P.x i = P.x i / P.x b * P.x b := (div_mul_cancel₀ _ (P.x_ne b)).symm
    rw [h, Derivation.leibniz, hD i, hb, smul_zero, smul_zero, add_zero]
  have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤ constants_2 D :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hx i)
  rw [P.adjoin_x] at hle
  ext a
  exact hle IntermediateField.mem_top

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1784
