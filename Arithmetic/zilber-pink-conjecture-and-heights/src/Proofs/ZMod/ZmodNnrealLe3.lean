module
public import Proofs.Measure.MeasurableMeasureZmod59
public import Proofs.Measure.MeasureZmodFilterLe30
public import Proofs.Measure.MeasurableMeasureFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem zmod_le_lem_22 {q : ℕ} [NeZero q] {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) {Δ : Type} {Z : aux_sym_1797 → Δ}
    (hXZ : Indep X Z) (aux_sym_6518 : Δ → ℤ) {b : ℝ} (hκ : ∀ c, |(aux_sym_6518 c : ℝ)| ≤ b) (m : ℕ) [NeZero m] :
    ∃ E : aux_sym_1797 → ZMod m, AuxNs2909 E ∧ Indep E Z ∧ aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m (aux_sym_1850 X) ω) ≤ (m : ℝ) / q ∧
      aux_sym_297 (fun ω => E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod m) ≠ aux_sym_4713 m (aux_sym_1850 (aux_sym_76 X (aux_sym_6518 ∘ Z))) ω) ≤ (m : ℝ) / q + b / q := by
  obtain ⟨E₀, h_step_35869⟩ := aux_lem_4050 (m := m) hX
  obtain ⟨E, h_step_50981, h_step_53596, h_step_25703⟩ := AuxNs1721.aux_lem_16378 (V := aux_sym_4713 m (aux_sym_1850 X)) hXZ
    (fun ω ω' h => by simp only [aux_sym_4713, aux_sym_1850, h]) h_step_35869.aux_sym_4795
  have h_step_26938 : Indep E Z := AuxNs325.aux_lem_28188 (Y := E) h_step_53596 (fun ω ω' h => congrArg Prod.fst h)
  have hE : aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m (aux_sym_1850 X) ω) ≤ (m : ℝ) / q := le_trans h_step_25703 h_step_35869.2
  refine ⟨E, h_step_50981, h_step_26938, hE, ?_⟩
  have hw := aux_sym_4249.aux_sym_1256.aux_le_lem_4354 hX (AuxNs325.aux_lem_22720 (Y := aux_sym_6518 ∘ Z) hXZ (fun ω ω' h => by simp only [Function.comp_apply, h]))
    (fun ω => hκ (Z ω))
  refine le_trans (AuxNs325.aux_le_lem_2945 (B := fun ω => E ω ≠ aux_sym_4713 m (aux_sym_1850 X) ω)
    (C := fun ω => aux_sym_1850 (aux_sym_76 X (aux_sym_6518 ∘ Z)) ω ≠ aux_sym_1850 X ω + (aux_sym_6518 ∘ Z) ω) ?_) (add_le_add hE hw)
  intro ω hB hC hA
  apply hA
  push_neg at hB hC
  simp only [aux_sym_4713] at hB ⊢
  rw [hB, hC, Int.cast_add, Function.comp_apply]

theorem zmod_le_lem_9 {q q' : ℕ} [NeZero q] [NeZero q'] {X : aux_sym_1797 → ZMod q} {Y' : aux_sym_1797 → ZMod q'}
    (hXY : AuxNs2909 (aux_sym_352 X Y')) (m : ℕ) [NeZero m] :
    ∃ E h_step_34624 : aux_sym_1797 → ZMod m, AuxNs2909 (aux_sym_352 E h_step_34624) ∧ aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m (aux_sym_1850 X) ω) ≤ (m : ℝ) / q ∧
      aux_sym_297 (fun ω => h_step_34624 ω ≠ aux_sym_4713 m (aux_sym_1850 Y') ω) ≤ (m : ℝ) / q' ∧
      aux_sym_297 (fun ω => E ω + h_step_34624 ω ≠ aux_sym_4713 m (aux_sym_1850 (aux_sym_76 X (aux_sym_1850 Y'))) ω) ≤ (m : ℝ) / q + (m : ℝ) / q' + (q' : ℝ) / q := by
  obtain ⟨hX, hY, h_step_103⟩ := aux_sym_3104.1 hXY
  obtain ⟨F₀, hF₀⟩ := aux_lem_4050 (m := m) hY
  obtain ⟨h_step_34624, h_step_30030, h_step_16308, h_step_20750⟩ := AuxNs1721.aux_lem_16378 (V := aux_sym_4713 m (aux_sym_1850 Y')) h_step_103.symm
    (fun ω ω' h => by simp only [aux_sym_4713, aux_sym_1850, h]) hF₀.aux_sym_4795
  obtain ⟨E₀, h_step_35869⟩ := aux_lem_4050 (m := m) hX
  obtain ⟨E, h_step_50981, h_step_53596, h_step_25703⟩ := AuxNs1721.aux_lem_16378 (V := aux_sym_4713 m (aux_sym_1850 X)) h_step_16308.symm
    (fun ω ω' h => by simp only [aux_sym_4713, aux_sym_1850, h]) h_step_35869.aux_sym_4795
  have hind : Indep E h_step_34624 :=
    AuxNs325.aux_lem_22720 (Y := h_step_34624) (AuxNs325.aux_lem_28188 (Y := E) h_step_53596 (fun ω ω' h => congrArg Prod.fst h))
      (fun ω ω' h => congrArg Prod.fst h)
  have hE : aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m (aux_sym_1850 X) ω) ≤ (m : ℝ) / q := le_trans h_step_25703 h_step_35869.2
  have h_step_38122 : aux_sym_297 (fun ω => h_step_34624 ω ≠ aux_sym_4713 m (aux_sym_1850 Y') ω) ≤ (m : ℝ) / q' := le_trans h_step_20750 hF₀.2
  refine ⟨E, h_step_34624, aux_sym_3104.2 ⟨h_step_50981, h_step_30030, hind⟩, hE, h_step_38122, ?_⟩
  have hw := aux_sym_4249.aux_sym_1256.aux_le_lem_4354 hX (AuxNs325.aux_lem_22720 (Y := aux_sym_1850 Y') h_step_103 (fun ω ω' h => by simp only [aux_sym_1850, h]))
    (fun ω => by rw [abs_of_nonneg (AuxNs1721.le_of_zmod_lem_53 Y' ω)]; exact AuxNs1721.le_of_zmod_lem_32 Y' ω)
  have h2 : aux_sym_297 (fun ω => h_step_34624 ω ≠ aux_sym_4713 m (aux_sym_1850 Y') ω ∨ aux_sym_1850 (aux_sym_76 X (aux_sym_1850 Y')) ω ≠ aux_sym_1850 X ω + aux_sym_1850 Y' ω) ≤
      (m : ℝ) / q' + (q' : ℝ) / q :=
    le_trans (AuxNs325.aux_le_lem_2945 (fun ω h1 h2 h => h.elim h1 h2)) (add_le_add h_step_38122 hw)
  refine le_trans (AuxNs325.aux_le_lem_2945 (B := fun ω => E ω ≠ aux_sym_4713 m (aux_sym_1850 X) ω)
    (C := fun ω => h_step_34624 ω ≠ aux_sym_4713 m (aux_sym_1850 Y') ω ∨ aux_sym_1850 (aux_sym_76 X (aux_sym_1850 Y')) ω ≠ aux_sym_1850 X ω + aux_sym_1850 Y' ω) ?_) ?_
  · intro ω hB hC hA
    apply hA
    push_neg at hB hC
    simp only [aux_sym_4713] at hB hC ⊢
    rw [hB, hC.1, hC.2, Int.cast_add]
  · linarith

end aux_sym_9833
