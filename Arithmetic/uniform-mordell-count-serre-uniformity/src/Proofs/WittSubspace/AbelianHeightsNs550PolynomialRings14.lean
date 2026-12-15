module
public import Proofs.AbelianHeights.AbelianHeightsNs550AbelianHeights798

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.AbelianHeightsNs550

open AbcStatement Real Module NumberField

namespace WittSubspaceNs690

noncomputable def polynomialRingsDef_14 (L : IntermediateField ℚ Algebraic2) : L →+* ℂ :=
  ((algebraicClosure ℚ ℂ).val.comp L.val).toRingHom

theorem witt_subspace_eq_lem_84 (L : IntermediateField ℚ Algebraic2) (x : L) :
    polynomialRingsDef_14 L x = ((x : Algebraic2) : ℂ) := rfl

theorem fin_place_log_height_le_of_inf_place_lem {K : Type} [Field K] [NumberField K] (w : InfinitePlace K) (x : K) :
    log⁺ (w x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace K, log⁺ (v x) := finsum_nonneg fun _ ↦ posLog_nonneg
  have hw : log⁺ (w x) ≤ (w.mult : ℝ) * log⁺ (w x) :=
    le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
  have hsum : (w.mult : ℝ) * log⁺ (w x) ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * log⁺ (v x))
      (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
  linarith

end WittSubspaceNs690

open WittSubspaceNs690 in
theorem finrank_ne_zero_lem_4 : WittSubspaceNs690 := by
  intro L _ x
  have hd : (finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have h_eq_hyp_7622 : (finrank ℚ L : ℝ) * ht x = Height.logHeight₁ x := by
    unfold ht
    field_simp
  rw [h_eq_hyp_7622, ← posLog_eq_log_max_one (norm_nonneg _), ← witt_subspace_eq_lem_84,
    ← InfinitePlace.apply (polynomialRingsDef_14 L) x]
  exact fin_place_log_height_le_of_inf_place_lem _ x

end Corollaries.CoreArithmeticNs3564.AbelianHeightsNs550
