import Proofs.ArtinGalois.Data2SumProdStruct
import Proofs.ArtinGalois.Data2ArtinGaloisNe

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem artin_galois_eq_lem_6730 : IsMatrixLinearEqPred822 := by
  intro core_arithmetic_ne_zero_lem_632 _ core_arithmetic_eq_lem_16174 en no k K _ _ _ _ g n₀ n₁ m s r N L L' L₁ z X b e u hf hm hL' hL₁ f' f₁' h' h₁'
  have fin (L : ℕ) : (measurableDef_6 X b L).Finite := by
    obtain ⟨M, Q, hQ⟩ := en k K X s b hf.branch L
    exact hQ ▸ Set.finite_range Q
  let W : Set K := ({X.x} ∪ (Set.range f' ∪ Set.range f₁')) ∪
    ⋃ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, Set.range (e w) ∪ Set.range fun j => X.D (e w j)
  have hW : W.Finite := ((Set.finite_singleton _).union ((Set.finite_range _).union (Set.finite_range _))).union
    ((convex_measure_le_of_zmod_lem n₀ n₁).finite_toSet.biUnion fun w _ => (Set.finite_range _).union (Set.finite_range _))
  have IsConvexMeasureExistsPred82 := ((Set.finite_range b).union ((Set.finite_range fun x : Fin r × Fin s => u x.1 x.2).union
    (Set.finite_range fun x : Fin r × Fin (dim g 2) => mvpoly_poly_eq_lem_28 X b (u x.1) (e 2 x.2)))).union
    (((fin L).union ((fin L').union (fin L₁))).image2 (fun P φ => P.val φ) hW)
  refine ⟨IsConvexMeasureExistsPred82.toFinset, fun T hT A q c M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁ hq hc D hD h_eq_hyp_3968 => ?_⟩
  subst hD
  simp only [Set.Finite.mem_toFinset] at hT
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ : Set.range Q = measurableDef_6 X b L ∧ Set.range Q' = measurableDef_6 X b L' ∧ Set.range Q₁ = measurableDef_6 X b L₁ := h_eq_hyp_3968.measurableDef_6
  have v1 (j φ) (h : φ ∈ W) : (Q j).val φ ∈ T := hT _ (.inr ⟨_, .inl (g1 ▸ ⟨j, rfl⟩), φ, h, rfl⟩)
  have v2 (j φ) (h : φ ∈ W) : (Q' j).val φ ∈ T := hT _ (.inr ⟨_, .inr (.inl (g2 ▸ ⟨j, rfl⟩)), φ, h, rfl⟩)
  have v3 (j φ) (h : φ ∈ W) : (Q₁ j).val φ ∈ T := hT _ (.inr ⟨_, .inr (.inr (coreArithmeticDef_2204 ▸ ⟨j, rfl⟩)), φ, h, rfl⟩)
  have t1 (i j) : val_prod_le_lem Q' f' i j ∈ T := v2 j _ (.inl (.inr (.inl ⟨i, rfl⟩)))
  have t2 (i j) : val_prod_le_lem Q₁ f₁' i j ∈ T := v3 j _ (.inl (.inr (.inr ⟨i, rfl⟩)))
  have hx : X.x ∈ W := .inl (.inl rfl)
  have matrix_linear_le_lem_2088 (ν w) (hw : w ∈ convex_measure_le_of_zmod_lem n₀ n₁) (i j) : val_prod_le_lem Q (fun i => ∑ j, c ν w i j • e w j) i j ∈ T ∧
      val_prod_le_lem Q (fun i => X.D (∑ j, c ν w i j • e w j)) i j ∈ T := by
    have hp := artin_galois_le_lem_296 hf.low.2.1 hf.low.2.2 hw
    obtain ⟨p1, p2⟩ := (core_arithmetic_eq_lem_16174 k K X s b hf.branch L w M Q _ (e w) (by omega) (hf.coreArithmeticDef_826.1.mono hp.2) g1
      (LinearRecurrenceNs4.convex_measure_mem_lem_12 (hf.basis w hw).1)).2.1 _ (c ν w)
    rw [p1, p2, Matrix.mul_apply, Matrix.mul_apply]
    exact ⟨sum_mem fun l _ => mul_mem (hc ν w i l) (v1 j _ (.inr (Set.mem_biUnion hw (.inl ⟨l, rfl⟩)))),
      sum_mem fun l _ => mul_mem (hc ν w i l) (v1 j _ (.inr (Set.mem_biUnion hw (.inr ⟨l, rfl⟩))))⟩
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112⟩ := witt_subspace_le_lem_868 n₀ n₁
  refine ⟨⟨fun i => hT _ (.inl (.inl ⟨i, rfl⟩)), fun a i => hT _ (.inl (.inr (.inl ⟨(a, i), rfl⟩))),
    fun j => v1 j _ hx, fun j => v2 j _ hx, fun j => v3 j _ hx,
    ((no k K X s b hf.branch L' m M' Q' _ f' (by omega) hL' g2 (LinearRecurrenceNs4.convex_measure_mem_lem_12 h') h').2 σ' f h_eq_hyp_3968.basis.1
      h_eq_hyp_3968.unit.1).2.2 T t1,
    ((no k K X s b hf.branch L₁ 1 M₁ Q₁ _ f₁' one_pos hL₁ coreArithmeticDef_2204 (LinearRecurrenceNs4.convex_measure_mem_lem_12 h₁') h₁').2 σ₁ f₁ h_eq_hyp_3968.basis.2
      h_eq_hyp_3968.unit.2).2.2 T t2,
    fun ν => ⟨hq ν, fun i j => (matrix_linear_le_lem_2088 ν _ abelianHeightsDef_260 i j).1, matrix_linear_le_lem_2088 ν _ complexAnalyticDef_38, fun i j => (matrix_linear_le_lem_2088 ν _ complexAnalyticDef_128 i j).1,
      fun i j => (matrix_linear_le_lem_2088 ν _ complexAnalyticDef_66 i j).1, fun i j => (matrix_linear_le_lem_2088 ν _ h_le_hyp_11112 i j).1, fun a i => ?_⟩⟩, t1, t2⟩
  obtain ⟨ξ, hξ⟩ := (core_arithmetic_ne_zero_lem_632 k K X s b hf.branch).1 (u a)
  have hm (j) : e 2 j ∈ X.R 2 0 := LinearRecurrenceNs4.convex_measure_mem_lem_12 (hf.basis 2 abelianHeightsDef_260).1 j
  show mvpoly_poly_eq_lem_28 X b (u a) (∑ j, c ν 2 i j • e 2 j) ∈ T
  rw [← hξ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hm j)), map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_smul, hξ _ (hm j)]
  exact mul_mem (hc ν 2 i j) (hT _ (.inl (.inr (.inr ⟨(a, j), rfl⟩))))

end Arithmetic2.Parshin.Data2
