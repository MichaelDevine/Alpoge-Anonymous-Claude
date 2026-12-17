import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly79
import Proofs.General.AuxLemmas858
import Proofs.NumberField.NumberFieldMvpolyLog6
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation41

namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 NumberField Module aux_sym_5167.V aux_sym_5167.aux_sym_6159 aux_sym_5167.AuxNs890.aux_sym_7242

theorem aux_lem_17764 {P : Pair} {m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (h : AuxNs890.auxDef_5547 P m k u f) (i : Fin N) : aevalDef_11 P m k (f i) := fun O b hO hx =>
  have ⟨I, h₁, h₂, h₃⟩ := h O b (fun q => hO.1 q) hx
  ⟨u ∘ I, h₁, h₂ i, h₃⟩

theorem aux_lem_23257 {P : Pair} {m k : ℕ} {f : P.K} (h : P.prodDef_20 m k f) :
    aevalDef_11 P m k f :=
  have ⟨_, _, _, _, _, _, _, hu⟩ := AuxNs890.aux_lem_2811 P m k 1 (fun _ => f) fun _ => h
  aux_lem_17764 hu 0

theorem aux_lem_15015 {B : ℕ → ℕ}
    (h : intermediateFieldNumberFieldFinrankDef_44 (fun g _ => B g) fun g d L => logDef_58 (B g) d L) : aux_sym_956.auxDef_8873 := by
  refine aux_sym_956.aux_lem_23772 (fun b => ∑ g ∈ Finset.range (b + 1), B g * (b + 1) ^ B g) ?_
  have le : ∀ g b, g ≤ b → B g * (b + 1) ^ B g ≤ ∑ g ∈ Finset.range (b + 1), B g * (b + 1) ^ B g := fun g b hg =>
    Finset.single_le_sum (f := fun g => B g * (b + 1) ^ B g) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hg))
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_step_34892 F _ _ _ x hx hxb
  refine (h g k θ V b hb n m T f hθ hg ht hw hf h_step_34892 F x hx hxb).imp
    (aux_lem_7501 ((Nat.le_mul_of_pos_right _ (by positivity)).trans (le g g le_rfl))) fun h => h.trans ?_
  have hL := log_le_lem_384 F
  have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le g _ (Nat.le_add_right g _))) (by positivity))
  generalize finrank ℚ F = d at hd ⊢
  generalize Real.log |(discr F : ℝ)| = L at hL ⊢
  have hg₀ : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h₁ : (1 + Real.log d) ^ B g ≤ (g + d + 1 : ℝ) ^ B g :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hd))
      (by have := Real.log_le_self (zero_le_one.trans hd); linarith) _
  have h₂ : L / d ≤ (g + d + 1 : ℝ) ^ B g * L :=
    (div_le_self hL hd).trans (le_mul_of_one_le_left hL (one_le_pow₀ (by linarith)))
  simp only [logDef_58]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end aux_sym_5167.AuxNs5494
