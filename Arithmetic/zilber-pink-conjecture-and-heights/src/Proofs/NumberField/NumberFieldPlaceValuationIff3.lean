import Proofs.NumberField.NumberFieldPlaceTrace4

namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6212

open NumberField Module Polynomial IsDedekindDomain

private lemma iff_of_place_lem_11 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : F) :
    w a ≤ 1 ↔ (FinitePlace.maximalIdeal w).valuation F a ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem aux_lem_13217 : numberFieldPlaceTraceDef := by
  intro F E _ _ _ _ _ _ w n m x ω e f he hf hω hx
  set v := (FinitePlace.maximalIdeal w).valuation F
  have hO : Valuation.Integers v v.integer := Valuation.integer.integers v
  have aux_sym_5944 : ∀ {y : E}, IsIntegral ℤ y → IsIntegral v.integer y := fun hy => hy.tower_top
  have h_step_24803 : ∀ k j, IsIntegral v.integer (algebraMap F E (f k j)) := fun k j => by
    have hmem : f k j ∈ v.integer := (iff_of_place_lem_11 w _).1 (hf k j)
    have := isIntegral_algebraMap (R := v.integer) (A := E) (x := ⟨f k j, hmem⟩)
    rw [IsScalarTower.algebraMap_apply v.integer F E] at this
    exact this
  have hc : ∀ k, IsIntegral v.integer (∑ j, e k j * algebraMap F E (f k j)) := fun k =>
    IsIntegral.sum _ fun j _ => (aux_sym_5944 (he k j)).mul (h_step_24803 k j)
  have h_step_30374 : IsIntegral v.integer x := by
    let c : Fin n → integralClosure v.integer E := fun k => ⟨_, hc k⟩
    have h_step_16576 : (X ^ n + ∑ k : Fin n, C (c k) * X ^ (k : ℕ)).Monic :=
      monic_X_pow_add (degree_sum_fin_lt _)
    have hxA : IsIntegral (integralClosure v.integer E) x :=
      ⟨_, h_step_16576, by simpa [eval₂_finsetSum, c] using hx⟩
    exact isIntegral_trans x hxA
  have aux_sym_6778 := Algebra.isIntegral_trace (L := F) ((aux_sym_5944 hω).mul h_step_30374)
  exact (iff_of_place_lem_11 w _).2 (hO.isIntegral_iff_v_le_one.1 aux_sym_6778)

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6212
