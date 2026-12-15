import Proofs.WittSubspace.MatrixLinearNs2646WittSubspace586

namespace Arithmetic2.Variants.PointBounds.MatrixLinearNs2646

open NumberField Module Polynomial IsDedekindDomain

private lemma ideal_val_iff_of_fin_place_lem_14 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : F) :
    w a ≤ 1 ↔ (FinitePlace.maximalIdeal w).valuation F a ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem witt_subspace_eq_lem_1404 : FinPlaceSumStruct := by
  intro F E _ _ _ _ _ _ w n m x ω e f he hf hω hx
  set v := (FinitePlace.maximalIdeal w).valuation F
  have hO : Valuation.Integers v v.integer := Valuation.integer.integers v
  have IsConvexMeasureExistsPred82 : ∀ {y : E}, IsIntegral ℤ y → IsIntegral v.integer y := fun hy => hy.tower_top
  have h_mem_hyp_1946 : ∀ k j, IsIntegral v.integer (algebraMap F E (f k j)) := fun k j => by
    have hmem : f k j ∈ v.integer := (ideal_val_iff_of_fin_place_lem_14 w _).1 (hf k j)
    have := isIntegral_algebraMap (R := v.integer) (A := E) (x := ⟨f k j, hmem⟩)
    rw [IsScalarTower.algebraMap_apply v.integer F E] at this
    exact this
  have hc : ∀ k, IsIntegral v.integer (∑ j, e k j * algebraMap F E (f k j)) := fun k =>
    IsIntegral.sum _ fun j _ => (IsConvexMeasureExistsPred82 (he k j)).mul (h_mem_hyp_1946 k j)
  have h_eq_hyp_5250 : IsIntegral v.integer x := by
    let c : Fin n → integralClosure v.integer E := fun k => ⟨_, hc k⟩
    have h_step_hyp_18768 : (X ^ n + ∑ k : Fin n, C (c k) * X ^ (k : ℕ)).Monic :=
      monic_X_pow_add (degree_sum_fin_lt _)
    have hxA : IsIntegral (integralClosure v.integer E) x :=
      ⟨_, h_step_hyp_18768, by simpa [eval₂_finsetSum, c] using hx⟩
    exact isIntegral_trans x hxA
  have matrix_linear_mem_lem_1702 := Algebra.isIntegral_trace (L := F) ((IsConvexMeasureExistsPred82 hω).mul h_eq_hyp_5250)
  exact (ideal_val_iff_of_fin_place_lem_14 w _).2 (hO.isIntegral_iff_v_le_one.1 matrix_linear_mem_lem_1702)

end Arithmetic2.Variants.PointBounds.MatrixLinearNs2646
