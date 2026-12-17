module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEqZero

@[expose] public section

namespace AuxNs3019.AuxNs273

open AuxNs3019 aux_sym_4157 NumberField Module Matrix
open scoped MatrixGroups Classical

theorem of_weierstrass_matrix_lem {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve F} {e : (Fin 2 → ZMod p) →+ auxDef_4766 W} (he : weierstrassZmodDef_3 W p e)
    {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_6778 : J.trace = 0) (aux_sym_5952 : ∀ a : ZMod p, a ^ 2 + J.det ≠ 0)
    (h : ∀ g ∈ (aux_sym_10531 he).range, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * g ∨ (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * g)) :
    weierstrassDef_14 W p := by
  refine ⟨e, Jᵀ, he, ⟨by rw [trace_transpose]; exact aux_sym_6778, fun a => by rw [det_transpose]; exact aux_sym_5952 a⟩,
    fun σ => ?_⟩
  have key : ∀ a b, aux_sym_5431 W σ (e a) = e b →
      b = (aux_sym_10531 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ a := fun a b hab =>
    he.1 (hab.symm.trans (matrix_zmod_eq_of_alg_hom_lem_2 he σ a))
  rcases h _ (MonoidHom.mem_range.mpr ⟨σ, rfl⟩) with hc | hc
  · refine ⟨1, fun a b hab => ?_⟩
    rw [key a b hab, vecMul_transpose, vecMul_transpose, matrix_zmod_eq_of_alg_hom_lem_2 he, mulVec_mulVec, hc,
      ← mulVec_mulVec]
    simp
  · refine ⟨-1, fun a b hab => ?_⟩
    rw [key a b hab, vecMul_transpose, vecMul_transpose, matrix_zmod_eq_of_alg_hom_lem_2 he, mulVec_mulVec, hc,
      neg_mulVec, ← mulVec_mulVec, map_neg]
    simp

end AuxNs3019.AuxNs273
