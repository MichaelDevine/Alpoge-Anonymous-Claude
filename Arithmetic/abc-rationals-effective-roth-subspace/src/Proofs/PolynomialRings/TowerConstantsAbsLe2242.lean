import Proofs.PolynomialRings.TowerConstantsMvpolyPolyAbs
import Proofs.PolynomialRings.CountingFieldsBoundsWittSubspaceMvpoly
import Proofs.PolynomialRings.CountingFieldsBoundsSubmoduleMem284

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878 MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs878.MatrixLinearNs188
open Fintype (card)

namespace PolynomialRingsNs1354

theorem abs_le_lem_2242 (h : ℕ) :
    ∀ k : ℕ, 16 * (CountingFieldsBounds.MatrixLinearNs188.PolynomialRingsNs1646.submodule_mem_lem_284^[k] h + 1) ≤ (16 * (h + 1)) ^ 2 ^ k
  | 0 => by rw [Function.iterate_zero, id, pow_zero, pow_one]
  | k + 1 => by
    have ih := abs_le_lem_2242 h k
    rw [Function.iterate_succ_apply', pow_succ 2 k, pow_mul]
    generalize CountingFieldsBounds.MatrixLinearNs188.PolynomialRingsNs1646.submodule_mem_lem_284^[k] h = a at ih ⊢
    generalize (16 * (h + 1)) ^ 2 ^ k = P at ih ⊢
    unfold CountingFieldsBounds.MatrixLinearNs188.PolynomialRingsNs1646.submodule_mem_lem_284
    calc 16 * ((4 * a + 1) ^ 2 + 1) ≤ (16 * (a + 1)) ^ 2 := by nlinarith
      _ ≤ P ^ 2 := Nat.pow_le_pow_left ih 2

theorem polynomial_rings_le_lem_1730 {d g : ℕ} (hd : d ≤ g) :
    CountingFieldsBounds.MatrixLinearNs188.PolynomialRingsNs1646.submodule_mem_lem_284^[d] (2 * g + 1) ≤ mvpolyPolyDef_958 (2 * g + 1) := by
  have h₁ := abs_le_lem_2242 (2 * g + 1) d
  have h₂ : 16 * (2 * g + 1 + 1) ≤ (8 * (2 * g + 1 + 1)) ^ 2 := by nlinarith
  have h₃ : 2 ^ (d + 1) ≤ 2 ^ (2 * g + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold mvpolyPolyDef_958
  calc CountingFieldsBounds.MatrixLinearNs188.PolynomialRingsNs1646.submodule_mem_lem_284^[d] (2 * g + 1) ≤
        16 * (CountingFieldsBounds.MatrixLinearNs188.PolynomialRingsNs1646.submodule_mem_lem_284^[d] (2 * g + 1) + 1) := by omega
    _ ≤ (16 * (2 * g + 1 + 1)) ^ 2 ^ d := h₁
    _ ≤ ((8 * (2 * g + 1 + 1)) ^ 2) ^ 2 ^ d := Nat.pow_le_pow_left h₂ _
    _ = (8 * (2 * g + 1 + 1)) ^ 2 ^ (d + 1) := by
      rw [← pow_mul, pow_succ 2 d, Nat.mul_comm 2 (2 ^ d)]
    _ ≤ (8 * (2 * g + 1 + 1)) ^ 2 ^ (2 * g + 1) := Nat.pow_le_pow_right (by omega) h₃

end PolynomialRingsNs1354

theorem polynomial_rings_eq_lem_1630 : PolynomialRingsNs1354 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 roots g d σ _ x hd hx
  have hH : Bounded2 (2 * g + 1) (CountingFieldsBounds.MatrixLinearNs188.PolynomialRingsNs1132.mvpolyPolyDef_320 x) :=
    CountingFieldsBounds.MatrixLinearNs188.PolynomialRingsNs1132.witt_subspace_prop_of_mvpoly_poly_lem_190 witt_subspace_eq_of_mvpoly_poly_lem_350
        (by omega) (CountingFieldsBounds.MatrixLinearNs188.PolynomialRingsNs1132.polynomial_rings_prop_of_mvpoly_poly_lem_608 witt_subspace_eq_of_mvpoly_poly_lem_350 x hx)
  obtain ⟨R, hR, zmodDef_48⟩ := CountingFieldsBounds.MatrixLinearNs188.PolynomialRingsNs1646.polynomial_rings_prop_of_mvpoly_poly_lem_436 witt_subspace_eq_of_mvpoly_poly_lem_350 roots d (2 * g
      + 1) d
      (σ ⊕ Fin d)
    Sum.inr (CountingFieldsBounds.MatrixLinearNs188.PolynomialRingsNs1132.mvpolyPolyDef_320 x) (by omega) hH
  refine ⟨fun α => (sumAlgEquiv ℤ σ (Fin d) R).coeff α, fun α => ?_, fun A _ z α => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, matrix_linear_eq_lem_10524, -⟩ :=
      witt_subspace_eq_of_mvpoly_poly_lem_350 σ (Fin d) (CountingFieldsBounds.MatrixLinearNs188.PolynomialRingsNs1646.submodule_mem_lem_284^[d] (2 * g + 1)) 0 0 0
    exact CountingFieldsBounds.MatrixLinearNs188.PolynomialRingsNs1132.witt_subspace_prop_of_mvpoly_poly_lem_190 witt_subspace_eq_of_mvpoly_poly_lem_350 (PolynomialRingsNs1354.polynomial_rings_le_lem_1730
        (by omega))
        (matrix_linear_eq_lem_10524 R hR α)
  · have hy : (Sum.elim X (C ∘ coeffDef_2 z) : σ ⊕ Fin d → MvPolynomial σ A) ∘ Sum.inr =
        coeffDef_2 (C ∘ z) := by
      rw [CountingFieldsBounds.MatrixLinearNs188.PolynomialRingsNs1132.polynomial_rings_eq_lem_4686]; rfl
    have h := zmodDef_48 (MvPolynomial σ A) (C ∘ z) (Sum.elim X (C ∘ coeffDef_2 z)) hy
    rw [CountingFieldsBounds.MatrixLinearNs188.PolynomialRingsNs1132.mvpoly_poly_eq_lem_2306] at h
    simp only [CountingFieldsBounds.MatrixLinearNs188.PolynomialRingsNs1132.sum_eq_lem_678] at h
    rw [← h, coeff_map]
    rfl

end ExplicitBounds.CountingFieldsBounds.TowerConstants
