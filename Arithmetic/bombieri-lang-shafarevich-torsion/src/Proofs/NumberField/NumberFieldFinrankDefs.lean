import Proofs.NumberField.NumberFieldMatrixFinrankDefs
set_option autoImplicit false

namespace aux_sym_3085.Poly
open Module

structure AuxNs5464 : Prop where
  aux_sym_4294 : auxDef_5343
  aux_sym_7594 : aux_sym_9716.AuxNs92
  den : finrankDef_55
  aux_sym_3750 : finrankDef_44
  aux_sym_8494 : finrankIdealLogDef_8
  aux_sym_5253 : auxDef_4409
  aux_sym_6961 : finsetDef_203
  aux_sym_9207 : auxDef_5270
  num : auxDef_7813
  can : auxDef_11640
  aux_sym_4293 : AuxNs539
  reg : auxDef_9754

variable (o : AuxNs5464)
include o

theorem aux_lem_28107 : auxDef_5817 := fun K _ A m c g t G => by
  obtain ⟨s⟩ := o.aux_sym_4294 K A m c
  obtain ⟨a1, J⟩ := o.den K A m c s g t G
  have d0 : 0 < 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  have n1 := (o.num A.dim).2 _ (finrank_pos (R := ℚ) (M := K))
  have aux_sym_6544 := Nat.pow_le_pow_right d0 (ack_mono_left A.dim (by norm_num : 11 ≤ 13))
  have aux_sym_1186 : aux_sym_13 A.dim (finrank ℚ K) 0 ≤ (2 * finrank ℚ K) ^ ack 11 A.dim := by
    rw [aux_sym_13, zero_add]; exact Nat.pow_le_pow_right d0 (ack_mono_left A.dim (by norm_num : 8 ≤ 11))
  rw [show (2 * finrank ℚ K : ℝ) ^ ack 11 A.dim = ((2 * finrank ℚ K) ^ ack 11 A.dim : ℕ) by push_cast; rfl] at a1 J
  generalize (2 * finrank ℚ K) ^ ack 11 A.dim = a' at *
  generalize (2 * finrank ℚ K) ^ ack 32 A.dim = B at *
  have n := (Nat.cast_le (α := ℝ)).2 ((Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left aux_sym_6544 3))
    (Nat.mul_le_mul_left _ aux_sym_6544)).trans n1)
  have a0 : (1 : ℝ) ≤ a' := by
    rcases a' with _ | a'
    · norm_num at a1
    · exact_mod_cast Nat.succ_pos a'
  have aux_sym_3389 : (0 : ℝ) ≤ (ack 31 A.dim : ℕ) := Nat.cast_nonneg _
  have t0 : 0 ≤ t := by
    by_contra h
    nlinarith [not_le.1 h]
  obtain ⟨S, g1, g2⟩ := o.aux_sym_8494 K A m c s g t _ t0 G J
  replace g2 := g2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 aux_sym_1186) (by positivity))
  have F := o.aux_sym_5253 K A m c s g _ J
  push_cast at n
  generalize (a' : ℝ) = a at *
  generalize ((ack 31 A.dim : ℕ) : ℝ) = b at *
  have k := mul_le_mul_of_nonneg_right n t0
  have u1 : t ≤ a * t := by nlinarith
  have aux_sym_8753 : a * t ≤ a * (a * t) := by nlinarith
  have aux_sym_10939 : a * (a * t) ≤ a * (a * (a * t)) := by nlinarith
  have u4 : b ≤ b * (a * t) := by nlinarith
  have h_step_45198 : a ≤ a * (a * t) := by nlinarith
  exact (o.aux_sym_6961 K A _ _).2 S (by nlinarith) g1 (by nlinarith) (by nlinarith) F

theorem aux_lem_10872 : auxDef_9592 := fun K _ A m c g P G => aux_lem_28107 o K A m c g _ <|
  o.aux_sym_9207 K A _ _ 1 one_ne_zero (fun P' h => by
    rw [one_smul, Set.mem_singleton_iff.1 h]; exact AddSubgroup.subset_closure (le_refl (c.aux_decl_273 P))) G

theorem aux_lem_9507 (K : aux_decl_563) [NumberField K] (A) (m) (c : AuxNs43 (K := K) A m) : aux_sym_5642 c.aux_decl_136 :=
  (o.aux_sym_4294 K A m c).elim fun s => (o.can K A m c s).1

theorem aux_lem_17576 : AuxNs4035 := fun K _ A m c => by
  have q := (aux_lem_9507 o K A m c).2
  obtain ⟨u, v⟩ := o.aux_sym_4293 _ c.aux_decl_273 _ q (o.aux_sym_3750 o.aux_sym_7594 K A m c)
  have n := (o.num A.dim).2 _ (finrank_pos (R := ℚ) (M := K))
  generalize (2 * finrank ℚ K) ^ ack 13 A.dim = a at *
  generalize (2 * finrank ℚ K) ^ ack 32 A.dim = B at *
  have a0 := Nat.le_self_pow three_ne_zero a
  refine ⟨fun P h => (u P h).trans (mul_le_mul_of_nonneg_right ?_ (q.1 P)), fun r T Γ h => (v r T Γ h).trans ?_⟩
  · exact_mod_cast (by omega : a ^ 3 ≤ _)
  · refine Nat.cast_le.2 (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.sqrt_le_sqrt ?_)) _))
    exact Nat.mul_le_mul_right _ (by omega)

theorem aux_lem_20783 : linIndepDef := fun K _ A m c r P l => by
  obtain ⟨u, t, N, n, b, h⟩ := o.reg _ c.aux_decl_273 _ r P (aux_lem_9507 o K A m c).2 (Nat.pow_pos (Nat.mul_pos two_pos finrank_pos)) (aux_lem_17576 o K A m c).1 l
  exact ⟨u, fun g G => (o.aux_sym_6961 K A _ _).1 b (aux_lem_28107 o K A m c g t
    (o.aux_sym_9207 K A _ _ N n (by rintro _ ⟨i, rfl⟩; exact h i) G))⟩

end aux_sym_3085.Poly
