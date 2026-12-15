import Proofs.CoreArithmetic.CoreArithmeticNs862SumStruct104

noncomputable section

namespace Arithmetic2.CoreArithmeticNs862

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven
open Equiv

namespace ArtinGaloisNs2244
open Polynomial IntermediateField

theorem fin {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {α : K} {x y : F} (h : FinPlaceStruct8 D α x y) : FiniteDimensional K⟮x⟯ F := by
  let L := K⟮x⟯
  have hx : x ∈ L := IntermediateField.mem_adjoin_simple_self K x
  let abelianHeightsDef_238 : L := ⟨x, hx⟩
  let P : L[X] := X ^ 2 + C (algebraMap K L α * abelianHeightsDef_238 + 1) * X - C (abelianHeightsDef_238 ^ 3)
  have hP : P.Monic := by
    simp only [P]
    monicity!
  have hy : IsIntegral L y := by
    refine ⟨P, hP, ?_⟩
    simp only [P, eval₂_sub, eval₂_add, eval₂_mul, eval₂_C, eval₂_X,
      eval₂_pow]
    have e1 : algebraMap L F abelianHeightsDef_238 = x := rfl
    have e2 : algebraMap L F (algebraMap K L α) = algebraMap K F α := rfl
    simp only [map_add, map_mul, map_pow, map_one, e1, e2]
    linear_combination h.eq
  have htop : L⟮y⟯ = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := K),
      IntermediateField.adjoin_simple_adjoin_simple]
    exact h.gen
  have := IntermediateField.adjoin.finiteDimensional hy
  rw [htop] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem polynomial_rings_mem_of_has_deriv_deriv_lem {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} {α : K} {x y : F} (h : FinPlaceStruct8 D α x y) : MatrixLinearNs232 K F := by
  refine ⟨⟨x, h.free, fin h⟩, fun z hz => ?_⟩
  have hi : IsIntegral K z := hz.isIntegral
  have h1 : (minpoly K z).natDegree = 1 := by
    have := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
    exact natDegree_eq_of_degree_eq_some this
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h1
  exact ⟨c, hc⟩

end ArtinGaloisNs2244

theorem ArtinGaloisNs2244 : IsCoreArithmeticEqPred738 := by
  intro h_step_hyp_38948 h_step_hyp_54146 h_step_hyp_2300 h_step_hyp_55074 h_step_hyp_62030 h_step_hyp_58284 p _ k L _ _ _ _ e f t y hp3 hsq IsPolyCoeffNatDegLePred6 h_step_hyp_4156
  obtain ⟨F, h_step_hyp_48996, iA, D, j, κ, E, ⟨α, x, y', hT, hD⟩, hj, hκ, hDE, matrix_linear_eq_lem_8968⟩ :=
    h_step_hyp_54146 p k L e f t y hp3 hsq IsPolyCoeffNatDegLePred6 h_step_hyp_4156
  refine ⟨F, h_step_hyp_48996, iA, D, j, κ, E, fun hp2 => ?_, hj, hκ, hDE, matrix_linear_eq_lem_8968⟩
  have h_eq_hyp_3496 : α ^ 3 ≠ 27 := by
    rcases hT with ⟨_, h2⟩ | h1
    · intro h0
      rw [h0, sub_self, norm_zero] at h2
      exact zero_ne_one h2
    · intro h0
      have hn : ‖α‖ ^ 3 ≤ 1 := by
        rw [← norm_pow, h0]
        exact_mod_cast IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 27
      have : 1 < ‖α‖ ^ 3 := one_lt_pow₀ h1 (by norm_num)
      linarith
  have h_finite_hyp_214 : IsDerivNormExistsPred D := h_step_hyp_2300 p F D α x y' hD h_eq_hyp_3496
  have hC : MatrixLinearNs232 (PadicAlgCl p) F := ArtinGaloisNs2244.polynomial_rings_mem_of_has_deriv_deriv_lem hD
  obtain ⟨l, hl⟩ := h_step_hyp_38948 p
  obtain ⟨A, hA⟩ : ∃ A : MatrixLinearNs52 l D, A.ConvexMeasureNs1206 := by
    rcases hT with ⟨h1, h2⟩ | h1
    · exact h_step_hyp_55074 p F D l α x y' hl hD h1 h2
    · exact h_step_hyp_62030 p F D l α x y' hl hD h1
  exact ⟨h_finite_hyp_214, hC, h_step_hyp_58284 p F D hp2 l A hA h_finite_hyp_214⟩

end Arithmetic2.CoreArithmeticNs862
