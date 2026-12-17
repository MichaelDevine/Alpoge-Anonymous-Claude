module
public import Proofs.IntermediateField.IntermediateFieldDerivationAlgHomEq3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [aux_sym_6047 k L]

theorem aux_eq_lem_7588 {z : L} (hz : auxDef_12956 k z) (P : aux_sym_360 k L) :
    aux_sym_1376 k z P.u * aux_sym_1376 k P.u z = 1 := by
  have h := aux_eq_lem_9095 hz (aux_lem_28459 P) z
  rwa [aux_eq_lem_14274 hz, eq_comm] at h

theorem exp_eq_lem_26 {z : L} (hz : auxDef_12956 k z) (P : aux_sym_360 k L) :
    P.1 (aux_sym_1376 k z P.u) = WithZero.exp (aux_sym_10661 k z P) := by
  have h := aux_eq_lem_7588 hz P
  have h2 : aux_sym_1376 k P.u z ≠ 0 := right_ne_zero_of_mul_eq_one h
  rw [eq_inv_of_mul_eq_one_left h, map_inv₀, P.aux_eq_lem_12141 h2, aux_eq_lem_946 hz, auxDef_1521, WithZero.exp_neg,
    inv_inv]

theorem aux_mem_lem_1105 {z : L} (hz : auxDef_12956 k z) {E : aux_sym_4569 k L} (hE : 0 ≤ E) {f : L} (hf : f ∈ aux_sym_2217 E) :
    aux_sym_1376 k z f ∈ aux_sym_2217 (aux_sym_10661 k z + 2 • E) := by
  rw [exp_iff_lem_10]
  intro P
  rw [aux_eq_lem_9095 hz (aux_lem_28459 P) f, map_mul, exp_eq_lem_26 hz P, Finsupp.add_apply,
    WithZero.exp_add]
  gcongr
  rw [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have h_step_4308 : 0 ≤ E P := hE P
  by_cases h1 : P.1 f ≤ 1
  · refine (aux_le_lem_2068 P h1).trans ?_
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · have aux_sym_706 : f ≠ 0 := by
      rintro rfl
      simp at h1
    refine (exp_le_lem_306 P aux_sym_706).trans (WithZero.exp_le_exp.2 ?_)
    have h2 := (aux_iff_lem_1910 aux_sym_706).1 hf P
    have h3 : P.aux_sym_61 f < 0 := by
      rw [← not_le, aux_sym_360.aux_lem_29087]
      exact h1
    omega

theorem aux_ne_zero_lem_682 {z : L} (hz : auxDef_12956 k z) {P : aux_sym_360 k L} {f : L} (hf : P.aux_sym_61 f = 1) :
    aux_sym_1376 k z f ≠ 0 ∧ P.aux_sym_61 (aux_sym_1376 k z f) = -aux_sym_10661 k z P := by
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    simp [aux_sym_360.aux_sym_61] at hf
  obtain ⟨aux_sym_8036, h_step_26621⟩ := aux_ne_zero_lem_743 P aux_sym_706 (by rw [hf]; simp)
  have hu0 : aux_sym_1376 k z P.u ≠ 0 := left_ne_zero_of_mul_eq_one (aux_eq_lem_7588 hz P)
  rw [aux_eq_lem_9095 hz (aux_lem_28459 P) f]
  refine ⟨mul_ne_zero hu0 aux_sym_8036, ?_⟩
  rw [P.aux_lem_136 hu0 aux_sym_8036, h_step_26621, hf, sub_self, add_zero, aux_sym_360.aux_sym_61, exp_eq_lem_26 hz P,
    WithZero.log_exp]

theorem aux_iff_lem_1362 {x z : L} (hx : auxDef_12956 k x) (hz : auxDef_12956 k z) (n : ℕ) (h : L) :
    h ∈ submoduleDef_147 k x n ↔ h / aux_sym_1376 k x z ^ n ∈ submoduleDef_147 k z n := by
  have hw : aux_sym_1376 k x z ≠ 0 := (aux_iff_lem_1412 hx).1 hz
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hn : (aux_sym_1376 k x z ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hw)
  have hq : h / aux_sym_1376 k x z ^ n ≠ 0 := div_ne_zero hh (pow_ne_zero _ hw)
  have h_step_37899 : aux_sym_3308 k (h / aux_sym_1376 k x z ^ n) = aux_sym_3308 k h - (n : ℤ) • aux_sym_3308 k (aux_sym_1376 k x z) := by
    rw [div_eq_mul_inv, aux_lem_28156 hh hn, ← zpow_natCast, ← zpow_neg, aux_eq_lem_4976, neg_smul,
      ← sub_eq_add_neg]
  rw [submoduleDef_147, submoduleDef_147, aux_iff_lem_1617 hh, aux_iff_lem_1617 hq, aux_eq_lem_2051 hx hz, h_step_37899, smul_add]
  have e : aux_sym_3308 k h - (n : ℤ) • aux_sym_3308 k (aux_sym_1376 k x z) + ((n : ℤ) • aux_sym_10661 k x + (n : ℤ) • aux_sym_3308 k (aux_sym_1376 k x z)) =
      aux_sym_3308 k h + (n : ℤ) • aux_sym_10661 k x := by abel
  rw [e]

end aux_sym_5167.aux_sym_3096
