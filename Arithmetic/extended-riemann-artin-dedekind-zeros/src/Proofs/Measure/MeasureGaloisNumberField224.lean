module
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs1393
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_20384 {E : AuxNs3964 L} {m r e : ℕ} (h0 : E.AuxNs421 m r (E.P ^ e))
    (h4 : E.AuxNs421 m r (E.P ^ e * E.Υ ^ 4)) : E.AuxNs421 m r (E.P ^ e * E.Υ ^ 2) := by
  obtain ⟨a1, a2, -⟩ := h0
  obtain ⟨-, -, a3⟩ := h4
  have h_step_2954 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hle : E.P ^ e ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos h_step_2954 2)
  refine ⟨a1.trans (by exact_mod_cast hle), a2.trans hle, Or.inl ?_⟩
  have h23 : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_step_2954 (by norm_num))
  rcases a3 with a3 | a3
  · exact h23.trans ((Nat.le_mul_of_pos_right _ h_step_2954).trans a3)
  · exact h23.trans a3.le

theorem aux_lem_8685 {E : AuxNs3964 L} {m q q' : ℕ} {a b : aux_sym_4209 L} (ha : E.AuxNs2627 m a q) (hb : E.AuxNs2627 m b q') :
    E.AuxNs2627 m a q' :=
  ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, hb.2.2.2.2⟩

theorem zmod_eq_lem_172 (E : AuxNs3964 L) (r : ℕ) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (o : aux_sym_1797) (j : E.w.D) :
    E.aux_sym_81 r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [AuxNs3964.aux_sym_81, zmodDef_268, aux_eq_lem_9834]
  push_cast
  rfl

theorem zmod_eq_lem_101 {n q : ℕ} [NeZero q] (h : n ∣ q) (x : ZMod q) :
    ((x.val : ℕ) : ZMod n) = ZMod.castHom h (ZMod n) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem zmod_eq_lem_137 (E : AuxNs3964 L) (r : ℕ) {q : ℕ} [NeZero q] (d : E.P ^ r ∣ q) (X : aux_sym_1797 → aux_sym_8728 E.w.D q)
    (o : aux_sym_1797) (j : E.w.D) : E.aux_sym_81 r X o j = ZMod.castHom d (ZMod (E.P ^ r)) (X o j) := by
  rw [zmod_eq_lem_172, zmod_eq_lem_101 d]

theorem aux_eq_lem_15371 (E : AuxNs3964 L) {r e : ℕ} (hr : r ≤ e) {q₂ h_step_55068 q₀ aux_sym_7115 : ℕ} [NeZero q₂] [NeZero h_step_55068]
    (h₂ : E.P ^ e ∣ q₂) (h₄ : E.P ^ e ∣ h_step_55068)
    (X : aux_sym_1797 → aux_sym_8728 E.w.D q₂) (Y : aux_sym_1797 → aux_sym_8728 E.w.D q₀) (H' : aux_sym_1797 → aux_sym_8728 E.w.D aux_sym_7115) :
    E.aux_sym_81 r (E.aux_sym_10502 (E.zmodDef_105 r (fun ω j => -X ω j) H' h_step_55068) (E.aux_sym_10502 X Y)) = E.aux_sym_81 r Y := by
  have h_step_50477 : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hr
  have d₂ : E.P ^ r ∣ q₂ := h_step_50477.trans h₂
  have h_step_25487 : E.P ^ r ∣ h_step_55068 := h_step_50477.trans h₄
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  funext o j
  rw [zmod_eq_lem_137 E r h_step_25487, zmod_eq_lem_172]
  simp only [AuxNs3964.aux_sym_10502, AuxNs3964.zmodDef_105, map_add, map_natCast]
  rw [zmod_eq_lem_101 d₂, map_add, map_natCast, zmod_eq_lem_137 E r d₂, map_neg]
  push_cast
  have hz : ((E.P : ZMod (E.P ^ r))) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [ZMod.natCast_zmod_val, hz, zero_mul, add_zero]
  abel

end aux_sym_10207.AuxNs3964.AuxNs1393

end
