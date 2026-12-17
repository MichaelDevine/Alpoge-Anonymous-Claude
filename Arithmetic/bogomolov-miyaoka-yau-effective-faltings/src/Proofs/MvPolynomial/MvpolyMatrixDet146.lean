import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56
import Proofs.NumberField.NumberFieldPlaceDerivationEq3

noncomputable section

namespace aux_sym_5167.AuxNs436
namespace AuxNs509

open MvPolynomial Matrix aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57

theorem sum_of_matrix_det_lem_3 {ι F : Type} [Fintype ι] [Field F] {n g g₀ e e₀ : ℕ} {x : ι → F}
    {v : Fin 0 ⊕ Fin n → ι → F} (M : Matrix (Fin n) (Fin n) F) (hM : M.det ≠ 0) (h : aux_decl_392 g₀ e₀ x v)
    (hg : g ≤ g₀) (he : e₀ ≤ e) : aux_decl_392 g e x fun a l => ∑ b, M a b * v (.inr b) l := by
  intro k hk T
  rcases h k (hk.trans hg) T with hE | hL
  · obtain ⟨H, hH, hb, hz⟩ := hE
    exact Or.inl ⟨H, hH, AuxNs1934.aux_sym_340.AuxNs6852.aux_lem_6966 he hb, hz⟩
  right
  let f : (Fin 0 ⊕ Fin n → F) →ₗ[F] (Fin n → F) := M.mulVecLin ∘ₗ LinearMap.funLeft F F Sum.inr
  have hinj : Function.Injective f := by
    intro w w' hw
    have h0 : M *ᵥ (w ∘ Sum.inr - w' ∘ Sum.inr) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.2 hw
    have h1 : w ∘ Sum.inr - w' ∘ Sum.inr = 0 := by
      by_contra aux_sym_8036
      exact hM (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, aux_sym_8036, h0⟩)
    funext i
    rcases i with i | i
    · exact i.elim0
    · exact sub_eq_zero.1 (congrFun h1 i)
  convert hL.map' f (LinearMap.ker_eq_bot.2 hinj) using 1
  funext t a
  simp [f, Matrix.mulVec, dotProduct, LinearMap.funLeft]


end AuxNs509
end aux_sym_5167.AuxNs436
