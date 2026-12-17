import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace23
set_option autoImplicit false

namespace AuxNs6005.G
open MvPolynomial aux_sym_10583 AuxNs
variable {ι τ : Type} [Fintype ι] [Fintype τ]

theorem aux_sym_10764 (a : τ → MvPolynomial ι aux_sym_7787) (h : ∀ j, (a j).IsHomogeneous 1) : ∃ C : ℝ, ∀ z, aux_decl_372 (fun j => aeval z (a j)) ≤ aux_decl_372 z + C := by
  simpa only [Nat.cast_one, one_mul] using AuxNs4500.aux_decl_70 a h
theorem aux_sym_8976 {I : Ideal (MvPolynomial ι aux_sym_7787)} (hom : Hom I) (e : τ → ι) (nd : ∀ x : ι → aux_sym_7787, I ≤ aux_sym_407 aux_sym_7787 x → x ∘ e = 0 → x = 0) :
    ∃ C : ℝ, ∀ x : ι → aux_sym_7787, I ≤ aux_sym_407 aux_sym_7787 x → aux_decl_372 x ≤ aux_decl_372 (x ∘ e) + C := by
  obtain ⟨t, G, h⟩ := AuxNs5267.aux_sym_22.aux_lem_435 hom (F := fun j => X (e j)) (δ := 1) (fun j => isHomogeneous_X aux_sym_7787 (e j)) fun x a b =>
    nd x (fun P p => a P p) (funext fun j => by simpa [AuxNs5267.aux_sym_22.AuxNs283] using congrFun b j)
  obtain ⟨C₁, h₁⟩ := AuxNs4500.aux_decl_70 (fun p : ι × τ => G p.1 p.2) fun p => (h p.1).2 p.2
  obtain ⟨C₂, h₂⟩ := aux_sym_10764 (fun i : ι => ∑ j, (X ((i, j), j) : MvPolynomial ((ι × τ) × τ) aux_sym_7787)) fun i =>
    .sum _ _ _ fun j _ => isHomogeneous_X _ _
  refine ⟨C₁ + C₂, fun x a => ?_⟩
  have b := h₂ fun p => aeval x (G p.1.1 p.1.2) * (x ∘ e) p.2
  have c := aux_eq_lem_15969 x (t + 1)
  rw [show (fun i => x i ^ (t + 1)) = fun i => ∑ j, aeval x (G i j) * (x ∘ e) j from funext fun i => by
    simpa only [map_sub, map_pow, map_sum, map_mul, aeval_X, sub_eq_zero, Function.comp_apply] using RingHom.mem_ker.1 (a (h i).1)] at c
  simp only [map_sum, aeval_X] at b
  push_cast at c
  linarith [h₁ x, AuxNs4500.aux_sym_22.aux_le_lem_3903 (fun p : ι × τ => aeval x (G p.1 p.2)) (x ∘ e)]

end AuxNs6005.G
