module
public import Proofs.WittSubspace.DivisorialModelsExistsPred56
public import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs768 Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390

theorem polynomial_rings_eq_lem_1702 : IsWittSubspaceEqPred310 := by
  classical
  intro G G' h_eq_hyp_4546 h_eq_hyp_746 hC h_step_hyp_29500 g P T h_le_hyp_15198 F _ y hy
  have hG := h_eq_hyp_4546.1
  let E : ArtinGaloisNs758 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_le_hyp_15198.2.1 }
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (h_le_hyp_15198.2.1.injective.of_comp)
  have hM : P.M ≤ g := le_trans (Nat.le_add_right _ _) h_le_hyp_15198.1
  have hcard : Fintype.card E.τ ≤ g + 1 := by
    show Fintype.card (Fin P.n) ≤ g + 1
    rw [Fintype.card_fin]; omega
  obtain ⟨hfin, h_step_hyp_39692⟩ := hC E (g + 1) hcard
  have h1 : g + 1 ≤ G^[1] g := hG.core_arithmetic_le_lem_36 g
  have h2 : G (g + 1) ≤ G^[2] g := hG.abelian_heights_le_lem_2 h1
  have h3 : G (G (g + 1)) ≤ G^[3] g := hG.abelian_heights_le_lem_2 h2
  have h4 : G (G (G (g + 1))) ≤ G^[4] g := hG.abelian_heights_le_lem_2 h3
  have hg1 : g + 1 ≤ G (g + 1) := (Nat.le_add_right _ 2).trans (hG.witt_subspace_le_lem_236 _)
  have matrix_linear_le_lem_2438 : E.ConvexMeasureNs1988 (G (g + 1)) P.x := by
    refine ⟨hcard.trans hg1, ?_, fun l => artin_galois_prop_lem_3028 (by omega) (h_le_hyp_15198.2.2.1 l)⟩
    rw [Fintype.card_fin]; omega
  have h_step_hyp_39190 : FewOptimal (G (g + 1)) E.y hfin.toFinset := by
    refine ⟨?_, fun x hx => artin_galois_prop_lem_3028 hg1 ((Set.Finite.mem_toFinset hfin).mp hx)⟩
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact h_step_hyp_39692
  obtain ⟨h, h_eq_hyp_6446, infPlaceFinPlaceDiscrDef, matrix_linear_exists_lem_288⟩ := h_step_hyp_29500 E _ (Fin (P.M + 1)) P.x hfin.toFinset matrix_linear_le_lem_2438 P.adjoin_x h_step_hyp_39190
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, h_ne_zero_hyp_280, h_le_hyp_3870, h_step_hyp_24646⟩ := h_eq_hyp_746.2.2.2.2.2.2.2.2.1 E (G (G (g + 1))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => artin_galois_prop_lem_3028 ((by omega : g ≤ g + 1).trans (hg1.trans ((Nat.le_add_right _ 2).trans
        (hG.witt_subspace_le_lem_236 _)))) (h_le_hyp_15198.2.2.1 l)) h_eq_hyp_6446 infPlaceFinPlaceDiscrDef
    exact Or.inl ⟨H, h_ne_zero_hyp_280, witt_subspace_prop_of_mvpoly_poly_lem_190 (h_eq_hyp_4546.le h4 (by norm_num)) h_le_hyp_3870, h_step_hyp_24646 F y hy hyh⟩
  · obtain ⟨z, h_step_hyp_56860, hzx⟩ := matrix_linear_exists_lem_288 F y hy hyh
    refine Or.inr ⟨z, fun f hf => h_step_hyp_56860 f ((Set.Finite.mem_toFinset hfin).mpr ?_), funext fun b => (hzx b).2⟩
    exact artin_galois_prop_lem_3028 (Nat.le_succ g) hf

end Arithmetic2.DivisorialModels
