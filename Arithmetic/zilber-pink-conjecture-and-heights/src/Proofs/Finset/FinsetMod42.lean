import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixComplexNormLe5
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank15

set_option autoImplicit false
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 200000
set_option pp.maxSteps 200
noncomputable section
namespace aux_sym_4729.aux_sym_10314.aux_sym_9214
open aux_sym_9078.N
variable [Sc]
theorem aux_lem_20041 (g : ℕ) : aux_sym_6738 (aux_sym_10453 g) (aux_sym_10453 (aux_sym_27 g)) 9999 := by unfold aux_sym_27; infer_instance
theorem aux_sym_1979 (g : ℕ) : aux_sym_6738 (aux_sym_10453 g) (aux_sym_10453 (aux_sym_3620.aux_sym_5807 g)) (aux_sym_326 1) := by
  have b : aux_sym_6738 (aux_sym_10453 g) (aux_sym_10453 (g + 99)) 99 := inferInstance
  have : aux_sym_6738 (aux_sym_10453 g) (aux_sym_10453 (ack 5 (g + 99))) 100 := ⟨fun R s => (ack_le_ack (by omega) (b.le R s)).trans ((Sc.le _).trans_eq (aux_eq_lem_5506 1 99 R).symm)⟩
  unfold aux_sym_3620.aux_sym_5807
  generalize ack 5 (g + 99) = x at this
  infer_instance
theorem aux_lem_22084 (g n : ℕ) : aux_sym_6738 ((aux_sym_10453 g).aux_decl_400 (aux_sym_10453 n)) (aux_sym_10453 (aux_sym_649 g n)) (aux_sym_326 1) := by
  have r := aux_lem_20041 g
  unfold aux_sym_649 auxDef_13846 aux_decl_875 auxDef_3279 aux_sym_4895 auxDef_7779 auxDef_1896
  generalize aux_sym_27 g = x at r
  infer_instance
theorem aux_sym_27 (h : aux_sym_7693) : auxDef_12687 := fun g => .up (.intro (1 / aux_sym_9078.N.aux_sym_27 g : ℝ) (b := ⟨fun R s => show |(1 / (aux_sym_9078.N.aux_sym_27 g : ℝ))⁻¹| ≤ _ by
  rw [one_div, inv_inv, Nat.abs_cast]; exact Nat.cast_le.2 ((aux_lem_20041 g).le R s)⟩)
    ⟨one_div_pos.2 (Nat.cast_pos.2 (aux_lt_lem_743 g)), fun τ m => ((h g).1 τ m).imp fun _ => (h g).2 _⟩)
theorem aux_sym_363 (h : aux_sym_7775) : auxDef_369 := fun g c c0 => by
  have n0 : 0 < ⌈c⁻¹⌉₊ := Nat.ceil_pos.2 (inv_pos.2 c0)
  have l : (1 : ℝ) / ⌈c⁻¹⌉₊ ≤ c := (one_div _).trans_le (inv_le_of_inv_le₀ c0 (Nat.le_ceil _))
  refine .intro (aux_sym_649 g ⌈c⁻¹⌉₊) (b := ⟨fun R s => (aux_lem_22084 g _).le R ⟨s.1, Nat.ceil_le.2 ((le_abs_self _).trans s.2)⟩⟩) ⟨aux_lt_lem_1157 _ _, fun M m d => ?_⟩
  obtain ⟨a, b, -⟩ := h g _ M n0 m d
  exact ⟨a, _, { b with decay := b.decay.imp fun _ => .imp fun _ => .imp_right fun k τ r => k τ ⟨r.1, fun i => l.trans (r.2.1 i),
    fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (r.2.2.1 i j), fun v => (mul_le_mul_of_nonneg_right l
      (Finset.sum_nonneg fun i _ => mul_nonneg (c0.le.trans (r.2.1 i)) (sq_nonneg _))).trans (r.2.2.2.1 v), r.2.2.2.2⟩ }⟩
variable (h : AuxNs4685.aux_sym_3618)
include h
theorem aux_sym_4574 : auxDef_7294 := fun g => .intro _ (b := aux_sym_1979 g) ⟨Nat.factorial_pos _, fun M m d => (h g M m d).1.aux_sym_7594⟩
theorem aux_sym_5190 : auxDef_1590 := fun g => .intro _ (b := aux_sym_1979 g) ⟨Nat.factorial_pos _, fun M m d => ⟨_, (h g M m d).1.aux_sym_5190⟩⟩
theorem ht : aux_sym_6091 := fun g => .intro _ (b := aux_sym_1979 g) ⟨Nat.factorial_pos _, fun M m d => .up (j := 90) (.intro (aux_sym_3620.E 90 M)
  (b := ⟨fun _ s => (aux_sym_4729.H.aux_le_lem_9369 90 M).trans ((aux_sym_4136 90 M).trans (aux_lem_29977 le_rfl s.2))⟩) (h g M m d).2)⟩
end aux_sym_4729.aux_sym_10314.aux_sym_9214
