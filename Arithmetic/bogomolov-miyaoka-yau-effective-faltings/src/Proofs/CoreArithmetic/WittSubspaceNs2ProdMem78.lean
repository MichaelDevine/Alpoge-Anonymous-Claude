import Proofs.MatrixLinear.WittSubspaceNs2MatrixLinearPred22

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

namespace CoreArithmeticNs2916

theorem prod_mem_lem_78 {s : ℕ} (e : Fin s ≃ Fin s) (h : Fin s → ArtinGaloisStruct462) (i : Fin s) :
    ∏ j ∈ Finset.univ.erase i, h (e j) = ∏ j ∈ Finset.univ.erase (e i), h j := by
  have hm : (Finset.univ.erase i).map e.toEmbedding = Finset.univ.erase (e i) := by
    rw [Finset.map_erase, Finset.map_univ_equiv]; rfl
  rw [← hm, Finset.prod_map]; rfl

end CoreArithmeticNs2916

theorem core_arithmetic_eq_lem_19860 : CoreArithmeticNs2916 := by
  intro hp V hRT F K _ _ _ _ _ _ n C X s N b u hP hu η hη h_mem_hyp_2894
  have h_eq_hyp_1282 := hRT F K n C X s N b hP
  have h_step_hyp_56674 : C.WittSubspaceNs42 F (η * derivDef_8 X b) := fun γ h => by rw [map_mul, h_mem_hyp_2894 γ h, h_eq_hyp_1282.1 γ h]
  have hIs : IsArtinGaloisEqPred242 X (η * derivDef_8 X b) := (V.traceForm ArtinGaloisStruct462 K X s b hP.branch η hη).1
  apply (hp.plain F).2.2.1
  intro γ
  choose τ hτ using hP.points.schemes_curves_eq_lem_248 γ
  have hinj : Function.Injective τ := fun i j h => hP.points.inj (γ.injective (by rw [hτ, hτ, h]))
  let e : Fin s ≃ Fin s := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
  have mvpoly_poly_coeff_eq_lem_106 := h_eq_hyp_1282.2 _ h_step_hyp_56674 hIs γ
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ c, γ ((mvpoly_poly_eq_lem_4 X (η * derivDef_8 X b)).eval c) = (mvpoly_poly_eq_lem_4 X (η * derivDef_8 X b)).eval (γ c) := fun c => by
    conv_rhs => rw [← mvpoly_poly_coeff_eq_lem_106]
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (γ : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) c).symm
  have hu' : ∀ i, γ (u i) = u (τ i) := fun i => hu γ i (τ i) (hτ i)
  unfold mvpoly_poly_eq_lem_28
  rw [map_sum]
  simp only [map_div₀, map_mul, map_prod, map_sub, matrix_linear_eq_of_mvpoly_poly_lem_12, hτ, hu']
  refine Fintype.sum_bijective τ (Finite.injective_iff_bijective.1 hinj) _ _ (fun i => ?_)
  congr 1
  exact CoreArithmeticNs2916.prod_mem_lem_78 e (fun j => b (τ i) - b j) i

end Arithmetic2.Parshin.WittSubspaceNs2
