import Proofs.PolynomialRings.MatrixLinearNs136ArtinGalois50
import Proofs.WittSubspace.TensorLiouvilleTellNsPointArtinGaloisMem

noncomputable section

namespace Arithmetic2.MatrixLinearNs136
namespace PolynomialRingsNs130

open MvPolynomial Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24

theorem sum_eq_of_matrix_det_lem_16 {ι F : Type} [Fintype ι] [Field F] {n g g₀ e e₀ : ℕ} {x : ι → F}
    {v : Fin 0 ⊕ Fin n → ι → F} (M : Matrix (Fin n) (Fin n) F) (hM : M.det ≠ 0) (h : IsMvpolyPolySumExistsPred g₀ e₀ x v)
    (hg : g ≤ g₀) (he : e₀ ≤ e) : IsMvpolyPolySumExistsPred g e x fun a l => ∑ b, M a b * v (.inr b) l := by
  intro k hk T
  rcases h k (hk.trans hg) T with hE | hL
  · obtain ⟨H, hH, hb, hz⟩ := hE
    exact Or.inl ⟨H, hH, MatrixLinearNs768.TensorLiouvilleTellNs.WittSubspacePointNs2.polynomial_rings_prop_of_mvpoly_poly_lem_240 he hb, hz⟩
  right
  let f : (Fin 0 ⊕ Fin n → F) →ₗ[F] (Fin n → F) := M.mulVecLin ∘ₗ LinearMap.funLeft F F Sum.inr
  have hinj : Function.Injective f := by
    intro w w' hw
    have h0 : M *ᵥ (w ∘ Sum.inr - w' ∘ Sum.inr) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.2 hw
    have h1 : w ∘ Sum.inr - w' ∘ Sum.inr = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      exact hM (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, coeff_ne_zero_of_val_lem, h0⟩)
    funext i
    rcases i with i | i
    · exact i.elim0
    · exact sub_eq_zero.1 (congrFun h1 i)
  convert hL.map' f (LinearMap.ker_eq_bot.2 hinj) using 1
  funext t a
  simp [f, Matrix.mulVec, dotProduct, LinearMap.funLeft]


end PolynomialRingsNs130
end Arithmetic2.MatrixLinearNs136
