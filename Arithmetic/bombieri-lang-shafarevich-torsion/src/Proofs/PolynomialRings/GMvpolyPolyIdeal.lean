import Proofs.WittSubspace.MatrixLinearNs2554ComplexAnalyticNs58
set_option autoImplicit false

namespace MatrixLinearNs2554.G
open MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs
variable {ι τ : Type} [Fintype ι] [Fintype τ]

theorem mvpoly_poly_ideal_exists_lem_42 (a : τ → MvPolynomial ι ArtinGaloisStruct462) (h : ∀ j, (a j).IsHomogeneous 1) : ∃ C : ℝ, ∀ z, affineHeight (fun j => aeval z (a j)) ≤ affineHeight z + C := by
  simpa only [Nat.cast_one, one_mul] using AbelianHeightsNs384.complexAnalyticDef a h
theorem polynomial_rings_le_of_mvpoly_poly_lem_152 {I : Ideal (MvPolynomial ι ArtinGaloisStruct462)} (hom : Hom I) (e : τ → ι) (nd : ∀ x : ι → ArtinGaloisStruct462, I ≤ polyIdealPrimeDef ArtinGaloisStruct462 x → x ∘ e = 0 → x = 0) :
    ∃ C : ℝ, ∀ x : ι → ArtinGaloisStruct462, I ≤ polyIdealPrimeDef ArtinGaloisStruct462 x → affineHeight x ≤ affineHeight (x ∘ e) + C := by
  obtain ⟨t, G, h⟩ := MatrixLinearNs2160.PolynomialRingsNs6.mvpoly_poly_sum_exists_lem_2 hom (F := fun j => X (e j)) (δ := 1) (fun j => isHomogeneous_X ArtinGaloisStruct462 (e j)) fun x a b =>
    nd x (fun P p => a P p) (funext fun j => by simpa [MatrixLinearNs2160.PolynomialRingsNs6.MatrixLinearNs98] using congrFun b j)
  obtain ⟨C₁, h₁⟩ := AbelianHeightsNs384.complexAnalyticDef (fun p : ι × τ => G p.1 p.2) fun p => (h p.1).2 p.2
  obtain ⟨C₂, h₂⟩ := mvpoly_poly_ideal_exists_lem_42 (fun i : ι => ∑ j, (X ((i, j), j) : MvPolynomial ((ι × τ) × τ) ArtinGaloisStruct462)) fun i =>
    .sum _ _ _ fun j _ => isHomogeneous_X _ _
  refine ⟨C₁ + C₂, fun x a => ?_⟩
  have b := h₂ fun p => aeval x (G p.1.1 p.1.2) * (x ∘ e) p.2
  have c := witt_subspace_eq_lem_3438 x (t + 1)
  rw [show (fun i => x i ^ (t + 1)) = fun i => ∑ j, aeval x (G i j) * (x ∘ e) j from funext fun i => by
    simpa only [map_sub, map_pow, map_sum, map_mul, aeval_X, sub_eq_zero, Function.comp_apply] using RingHom.mem_ker.1 (a (h i).1)] at c
  simp only [map_sum, aeval_X] at b
  push_cast at c
  linarith [h₁ x, AbelianHeightsNs384.PolynomialRingsNs6.witt_subspace_le_lem_482 (fun p : ι × τ => aeval x (G p.1 p.2)) (x ∘ e)]

end MatrixLinearNs2554.G
