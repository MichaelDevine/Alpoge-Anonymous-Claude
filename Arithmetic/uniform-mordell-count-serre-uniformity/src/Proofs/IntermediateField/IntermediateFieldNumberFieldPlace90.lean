module
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField13

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs6575

open aux_sym_4157 Real Module NumberField

namespace AuxNs4055

noncomputable def auxDef_91 (L : IntermediateField ℚ aux_sym_335) : L →+* ℂ :=
  ((algebraicClosure ℚ ℂ).val.comp L.val).toRingHom

theorem complex_eq_of_intermediate_field_lem (L : IntermediateField ℚ aux_sym_335) (x : L) :
    auxDef_91 L x = ((x : aux_sym_335) : ℂ) := rfl

theorem le_of_place_lem_95 {K : Type} [Field K] [NumberField K] (w : InfinitePlace K) (x : K) :
    log⁺ (w x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace K, log⁺ (v x) := finsum_nonneg fun _ ↦ posLog_nonneg
  have hw : log⁺ (w x) ≤ (w.mult : ℝ) * log⁺ (w x) :=
    le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
  have hsum : (w.mult : ℝ) * log⁺ (w x) ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * log⁺ (v x))
      (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
  linarith

end AuxNs4055

open AuxNs4055 in
theorem aux_lem_5607 : AuxNs4055 := by
  intro L _ x
  have hd : (finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have h_step_43670 : (finrank ℚ L : ℝ) * ht x = Height.logHeight₁ x := by
    unfold ht
    field_simp
  rw [h_step_43670, ← posLog_eq_log_max_one (norm_nonneg _), ← complex_eq_of_intermediate_field_lem,
    ← InfinitePlace.apply (auxDef_91 L) x]
  exact le_of_place_lem_95 _ x

end AuxNs3019.AuxNs6114.AuxNs6575
