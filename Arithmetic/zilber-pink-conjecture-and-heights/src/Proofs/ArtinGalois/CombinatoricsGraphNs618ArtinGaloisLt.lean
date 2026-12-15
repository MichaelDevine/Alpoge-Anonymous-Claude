module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumEq804
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal Kronecker
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace ArtinGaloisNs1730

section h_step_hyp_25920
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)

theorem artin_galois_lt_lem_282 {κ ι : Type} (f : κ → ι) : matrixDef_8 b (IsCoreArithmeticExistsPred526 L f) = IsCoreArithmeticExistsPred526 ℚ (Prod.map f id) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hi : i = f k <;> by_cases hc : c = a <;>
    simp [matrixDef_8, IsCoreArithmeticExistsPred526, hi, hc, Finsupp.single_apply]

theorem galois_card_lt_lem (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : matrixDef_274 R e = IsCoreArithmeticExistsPred526 R e.symm := by
  ext k i
  unfold matrixDef_274 IsCoreArithmeticExistsPred526
  by_cases hk : e i = k
  · rw [if_pos hk, if_pos (by rw [← hk, Equiv.symm_apply_apply])]
  · rw [if_neg hk, if_neg (fun h' => hk (by rw [h', Equiv.apply_symm_apply]))]

end h_step_hyp_25920

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem card_lt_lem : (0 : ℝ) < Fintype.card h.D := by
  haveI : Nonempty h.D := h.b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem matrix_linear_eq_lem_3066 (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.convex_measure_eq_lem_4092 S') =
      MatrixLinearNs110.combinatoricsGraphDef_24 (Equiv.sumProdDistrib κ κ' h.D).symm (MatrixLinearNs110.matrix_linear_prop_lem_1388 (h.e κ S) (h.e κ' S')) := by
  have primeSpectrumIdealPrimeDef : IsCoreArithmeticExistsPred526 ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D) * IsCoreArithmeticExistsPred526 ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm = 1 := by
    rw [matrix_eq_lem_2946, show (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ ⇑(Equiv.sumProdDistrib κ κ' h.D)) = id from
      funext (Equiv.sumProdDistrib κ κ' h.D).symm_apply_apply, matrix_eq_lem_1206]
  have hst : IsCoreArithmeticExistsPred526 ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm * IsCoreArithmeticExistsPred526 ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D) = 1 := by
    rw [matrix_eq_lem_2946, show (⇑(Equiv.sumProdDistrib κ κ' h.D) ∘ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm) = id from
      funext (Equiv.sumProdDistrib κ κ' h.D).apply_symm_apply, matrix_eq_lem_1206]
  have h1 : (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ (Sum.inl : κ × h.D → κ × h.D ⊕ κ' × h.D)) =
      Prod.map Sum.inl id := by
    funext x; rfl
  have h2 : (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ (Sum.inr : κ' × h.D → κ × h.D ⊕ κ' × h.D)) =
      Prod.map Sum.inr id := by
    funext x; rfl
  show _ = CoreArithmeticNs170.Sub.map (matrixDef_274 ℚ (Equiv.sumProdDistrib κ κ' h.D).symm) (CoreArithmeticNs170.Sub.convex_measure_eq_lem_4092 (h.e κ S) (h.e κ' S'))
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700 S S', map_inf, h.matrix_fld_14, h.matrix_fld_14, artin_galois_lt_lem_282, artin_galois_lt_lem_282, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700 (h.e κ S),
    galois_card_lt_lem, Equiv.symm_symm, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 primeSpectrumIdealPrimeDef hst, CoreArithmeticNs170.Sub.matrix_eq_lem_32, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
    CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, matrix_eq_lem_2946, matrix_eq_lem_2946, h1, h2]

end ArtinGaloisNs1730

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem artin_galois_le_lem_2254 (S : h.W.M.Sub κ) (hS : h.W.ConvexMeasureNs104 S) : h.sumDef_304 S ≤ 0 := by
  unfold sumDef_304
  exact div_nonpos_of_nonpos_of_nonneg (h.deg.nonpos _ (h.finrank_prop_lem_20 S hS)) (Nat.cast_nonneg _)

theorem artin_galois_eq_lem_3012 (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') (hS : h.W.ConvexMeasureNs104 S) (hS' : h.W.ConvexMeasureNs104 S') :
    h.sumDef_304 (S.convex_measure_eq_lem_4092 S') = h.sumDef_304 S + h.sumDef_304 S' := by
  unfold sumDef_304
  have hW := h.finrank_prop_lem_20 S hS
  have hW' := h.finrank_prop_lem_20 S' hS'
  rw [ArtinGaloisNs1730.matrix_linear_eq_lem_3066, h.deg.reindex _ _ (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 hW hW'), h.deg.convex_measure_eq_lem_4092 _ _ hW hW', add_div]

theorem artin_galois_eq_lem_8022 (σ : κ ≃ κ') (S : h.W.M.Sub κ) (hS : h.W.ConvexMeasureNs104 S) :
    h.sumDef_304 (S.map (matrixDef_274 L σ)) = h.sumDef_304 S := by
  unfold sumDef_304
  have hm : matrixDef_8 h.b (matrixDef_274 L σ) = matrixDef_274 ℚ (σ.prodCongr (Equiv.refl h.D)) := by
    rw [ArtinGaloisNs1730.galois_card_lt_lem, ArtinGaloisNs1730.galois_card_lt_lem, ArtinGaloisNs1730.artin_galois_lt_lem_282]
    rfl
  rw [h.e_map, hm]
  congr 1
  exact h.deg.reindex _ _ (h.finrank_prop_lem_20 S hS)

theorem artin_galois_eq_lem_8458 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (S : h.W.M.Sub κ) (hS : h.W.ConvexMeasureNs104 S) :
    h.sumDef_304 ((h.W.act.hom g).app κ S) = h.sumDef_304 S := by
  unfold sumDef_304
  rw [h.complex_analytic_mem_lem_154, h.deg.act g _ (h.finrank_prop_lem_20 S hS)]

end Ext

end AnalyticZeroFree.Field
