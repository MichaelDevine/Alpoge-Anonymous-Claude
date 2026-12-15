import Proofs.PolynomialRings.MatrixLinearNs136ArtinGalois50
import Proofs.WittSubspace.TensorLiouvilleTellNsPointArtinGaloisMem

noncomputable section

namespace Arithmetic2.MatrixLinearNs136
namespace PolynomialRingsNs130

open MvPolynomial Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24

theorem core_arithmetic_le_lem_6308 {ι F τ : Type} [Fintype ι] [Field F] [NumberField F] {Λ Λ' : ℝ} {x : ι → F} {u : τ → ι → F}
    (h : ConvexMeasurePermNs Λ x u) (hΛ : Λ ≤ Λ') : ConvexMeasurePermNs Λ' x u :=
  ⟨fun v a l => (h.1 v a l).trans (Real.exp_le_exp.2 hΛ), h.2⟩

theorem polynomial_rings_prop_lem_1920 {ι F : Type} [Fintype ι] [Field F] {g g' : ℕ} {x u : ι → F} (h : IsMatrixDerivSumEqZeroPred g' x u)
    (hg : g ≤ g') : IsMatrixDerivSumEqZeroPred g x u :=
  fun p hp hx => h p (MatrixLinearNs768.TensorLiouvilleTellNs.WittSubspacePointNs2.polynomial_rings_prop_of_mvpoly_poly_lem_240 hg hp) hx

theorem sum_eq_of_mvpoly_poly_lem_40 {ι τ F : Type} [Fintype ι] [Fintype τ] [Field F] (x : ι → F) (c : τ → F) (v : τ → ι → F)
    (p : MvPolynomial ι ℤ) : derivDef_6 x (fun l => ∑ b, c b * v b l) p = ∑ b, c b * derivDef_6 x (v b) p := by
  unfold derivDef_6
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

theorem sum_eq_lem_2436 {ι τ F : Type} [Fintype ι] [Fintype τ] [Field F] {g : ℕ} {x : ι → F} (c : τ → F)
    {v : τ → ι → F} (h : ∀ b, IsMatrixDerivSumEqZeroPred g x (v b)) : IsMatrixDerivSumEqZeroPred g x fun l => ∑ b, c b * v b l :=
  fun p hp hx => by
    rw [sum_eq_of_mvpoly_poly_lem_40]
    exact Finset.sum_eq_zero fun b _ => by rw [h b p hp hx, mul_zero]

theorem sum_eq_lem_1900 {ι τ σ F : Type} [Fintype ι] [Fintype σ] [Field F] {x : ι → F} {v : σ → ι → F}
    (M : τ → σ → ℚ) (core_arithmetic_eq_lem_15176 : ∀ (φ : F →+* F) l l', φ (x l) = x l' → ∀ b, φ (v b l) = v b l') :
    IsMvpolyPolyPropPred22 x fun a l => ∑ b, (M a b : F) * v b l := by
  intro φ l l' h a
  simp only [map_sum, map_mul, map_ratCast, core_arithmetic_eq_lem_15176 φ l l' h]


end PolynomialRingsNs130
end Arithmetic2.MatrixLinearNs136
