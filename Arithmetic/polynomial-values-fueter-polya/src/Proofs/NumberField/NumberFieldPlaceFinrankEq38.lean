module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly84

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs4236

open Real Module NumberField aux_sym_4157

namespace AuxNs2211

variable {L : Type} [Field L] [NumberField L]

theorem finrank_lem_9 (x : L) : (finrank ℚ L : ℝ) * ht x = Height.logHeight₁ x := by
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
  rw [ht, mul_div_cancel₀ _ hpos.ne']

theorem log_le_of_place_lem_16 (w : InfinitePlace L) (x : L) :
    (w.mult : ℝ) * log⁺ (w x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace L, log⁺ (v x) :=
    finsum_nonneg fun _ => posLog_nonneg
  have hinf : (w.mult : ℝ) * log⁺ (w x) ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.single_le_sum (f := fun v : InfinitePlace L => (v.mult : ℝ) * log⁺ (v x))
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
  linarith

theorem norm_log_le_of_ring_hom_lem (σ : L →+* ℂ) (x : L) : log ‖σ x‖ ≤ Height.logHeight₁ x := by
  have h := log_le_of_place_lem_16 (InfinitePlace.mk σ) x
  rw [InfinitePlace.apply] at h
  have aux_sym_5417 : log ‖σ x‖ ≤ log⁺ ‖σ x‖ := by
    rw [posLog_apply]
    exact le_max_right _ _
  have h_step_5457 : log⁺ ‖σ x‖ ≤ ((InfinitePlace.mk σ).mult : ℝ) * log⁺ ‖σ x‖ :=
    le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
  linarith

end AuxNs2211

theorem aux_lem_28091 : AuxNs2211 := by
  intro L _ _ σ x
  rw [AuxNs2211.finrank_lem_9]
  exact AuxNs2211.norm_log_le_of_ring_hom_lem σ x

end aux_sym_5167.AuxNs4236
