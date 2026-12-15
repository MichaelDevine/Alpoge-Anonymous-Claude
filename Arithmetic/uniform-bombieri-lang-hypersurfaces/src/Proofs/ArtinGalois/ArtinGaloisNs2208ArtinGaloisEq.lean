import Proofs.MatrixLinear.UniformBoundsMvpolyPolyStruct118
import Proofs.PolynomialRings.ArtinGaloisNs2274MatrixLinearEq
import Proofs.ArtinGalois.ArtinGaloisNs2208AbelianHeights160

set_option autoImplicit false
namespace UniformBounds.ArtinGaloisNs2208
open IntermediateField GT Set ArtinGaloisNs2750
open DynamicalSetting (ArtinGaloisStruct462)

theorem artin_galois_eq_lem_516 : UniformBounds.IsMatrixLinearEqPred2024 := by
  intro _ down r k F L _ _ _ _ _ _ _ _ K _ _ j _ f fr W gt
  let _ : Algebra ArtinGaloisStruct462 k := (IsAlgClosed.lift (R := ℚ) (S := ArtinGaloisStruct462) (M := k)).toRingHom.toAlgebra
  obtain ⟨s, G, fs, mvpolyPolyAbsDef_50, -, tendstoDef_4, derivSumDef_2⟩ := ArtinGaloisNs2274.finrank_exists_of_card_abs_lem f finite_empty
  obtain ⟨s', g, norm_sum_ne_zero_of_deriv_lem, fg, -, tg, dg⟩ := ArtinGaloisNs2274.finrank_exists_of_card_abs_lem gt.1 finite_empty
  have h_step_hyp_60490 : adjoin F (j '' G) = ⊤ := by rw [← artin_galois_mem_lem_1370, tendstoDef_4, coe_top, image_univ, fr.1]
  choose t scheme_eq_lem_284 ht using fun w : W => abelianHeightsDef_160 (h_step_hyp_60490.ge (mem_top (x := w.1)))
  obtain ⟨S, IsCoreArithmeticEqPred1338, a, b⟩ : ∃ S : Set F, S.Finite ∧ s' ⊆ S ∧ ∀ w ∈ g, t w ⊆ S :=
    ⟨s' ∪ ⋃ w ∈ g, t w, norm_sum_ne_zero_of_deriv_lem.union (fg.biUnion fun w _ => scheme_eq_lem_284 w), subset_union_left, fun w m => (subset_biUnion_of_mem (u := t) m).trans subset_union_right⟩
  obtain ⟨M, k₀, hM, f₀, h₀⟩ := artin_galois_iff_lem_618 (k := k) ArtinGaloisStruct462 (((fs.image (algebraMap k L)).union (IsCoreArithmeticEqPred1338.image (algebraMap F L))).union (mvpolyPolyAbsDef_50.image j))
  have := submoduleDef_248 ArtinGaloisStruct462 k₀
  obtain ⟨j', hj⟩ : ∃ j' : adjoin k₀ G →ₐ[k₀] L, ∀ a, j' a = j a := ⟨(j.restrictScalars k₀).comp (adjoin k₀ G).val, fun _ => rfl⟩
  have coreArithmeticDef_1832 : j '' G ⊆ range j' := by
    rintro _ ⟨x, m, rfl⟩
    exact ⟨⟨x, subset_adjoin _ _ m⟩, hj _⟩
  have fr' : WittSubspaceNs64 F j' := ⟨top_unique (h_step_hyp_60490.ge.trans (adjoin.mono _ _ _ coreArithmeticDef_1832)), fr.2.trans (derivSumDef_2 k₀ fun x m => ⟨⟨x, (h₀ x).2 (hM (.inl (.inl ⟨x, m, rfl⟩)))⟩, rfl⟩)⟩
  have diffOnDiffProdDef : CoreArithmeticNs184 k₀ (adjoin k₀ S) := artin_galois_prop_lem_2034 (IsScalarTower.toAlgHom k F L) h₀ fun x m => hM (.inl (.inr ⟨x, m, rfl⟩))
  have convexMeasureDef_680 : CoreArithmeticNs184 k₀ (adjoin k₀ G) := artin_galois_prop_lem_2034 j h₀ fun x m => hM (.inr ⟨x, m, rfl⟩)
  obtain ⟨C, hC⟩ := artin_galois_eq_lem_10212 down j' (ArtinGaloisNs2274.polynomial_rings_eq_lem_5500 mvpolyPolyAbsDef_50) fr' (adjoin k₀ S) W gt fg tg (dg _ fun x m => ⟨⟨x, subset_adjoin _ _ (a m)⟩, rfl⟩)
    (fun w m => ht w (adjoin (adjoin k₀ S) (range j')).toSubfield
      (fun c n => IntermediateField.algebraMap_mem (adjoin (adjoin k₀ S) (range j')) (⟨c, subset_adjoin _ _ (b w m n)⟩ : adjoin k₀ S)) (coreArithmeticDef_1832.trans (subset_adjoin _ _)))
    fun L₀ j₀ h => r k₀ (adjoin k₀ S) L₀ (adjoin k₀ G) j₀ f₀ (ArtinGaloisNs2274.polynomial_rings_eq_lem_5500 IsCoreArithmeticEqPred1338) diffOnDiffProdDef (ArtinGaloisNs2274.polynomial_rings_eq_lem_5500 mvpolyPolyAbsDef_50) convexMeasureDef_680 h
  refine ⟨adjoin k (Subtype.val '' (C : Set (adjoin k₀ G))), ?_⟩
  rw [artin_galois_mem_lem_1370, image_image, hC]
  exact congrArg _ (image_congr fun x _ => hj x)
end UniformBounds.ArtinGaloisNs2208
