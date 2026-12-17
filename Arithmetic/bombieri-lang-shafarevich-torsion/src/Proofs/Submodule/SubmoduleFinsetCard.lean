import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly44
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe11

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs1749
open GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Submodule Set

theorem aux_decl_200 (aux_sym_8626 : aux_sym_9017.auxDef_10968) (aux_sym_7269 : aux_sym_9017.auxDef_10264) : aux_sym_9017.auxDef_11663 := by
  classical
  intro Ω R _ _ _ _ fg κ _ _ y D aux_sym_4243 gt
  obtain ⟨Z₀, aux_sym_5944⟩ := id fg
  obtain ⟨m, m0, g, aux_sym_6713, hg⟩ := (aux_sym_7269 Ω R fg κ y D aux_sym_4243 Z₀ Subtype.val).1 gt
  have reg : ∀ j : Option Z₀, AuxStruct77 D m (fun _ => 1) (g * j.elim 1 Subtype.val) := by
    intro j O d
    obtain ⟨u, k, l⟩ := hg O d
    refine ⟨u, k, ?_⟩
    have a : O.valuation (j.elim 1 Subtype.val) ≤ ht (Subtype.val : Z₀ → R) O := by
      rcases j with _ | j
      · exact (map_one O.valuation).trans_le (le_max_left _ _)
      · exact (Finset.le_sup (f := fun i : Z₀ => O.valuation i.1) (Finset.mem_univ j)).trans (le_max_right _ _)
    have b : ht (Subtype.val : Z₀ → R) O ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
    rw [map_mul]
    exact (mul_le_mul' l a).trans_eq ((mul_right_comm _ _ _).trans (congrArg (· * O.valuation (aux_sym_7980 D u) ^ m) (inv_mul_cancel₀ b)))
  obtain ⟨M, x, θ, e, N, h1, h2, h3, h4, h5⟩ := aux_sym_216 (aux_sym_7980 D) (q := Fintype.card κ + 1) m0 (fun _ x => aux_sym_9497 Ω (D ·) x) (fun M x t u t0 r => by
    choose J aux_sym_5952 using r
    exact subset_span ⟨J, (congrArg (aux_decl_357 (D ·)) (funext aux_sym_5952)).trans (aux_eq_lem_6319 D t0 u)⟩) y aux_sym_5944 aux_sym_6713 fun j O o => aux_sym_8626 Ω R fg κ y D aux_sym_4243 m m0 _ (reg j) O o
  exact ⟨M, x, θ, e, N, h1, h2, h3, h4, h5⟩
end aux_sym_9017.AuxNs1749
