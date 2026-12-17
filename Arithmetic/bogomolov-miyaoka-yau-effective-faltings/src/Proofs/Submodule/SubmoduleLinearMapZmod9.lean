import Proofs.Derivation.DerivationMatrixDet29

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

theorem aux_lem_9888 : auxDef_5284 := by
  rintro hE L V _ _ _ _ ζ T o W h ⟨m, rfl⟩ ind hT
  have := h.fin
  have hη : (ζ ^ m) ^ (o + 2) = 1 := by rw [← pow_mul, mul_comm, h.prim.pow_eq_one]
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 ind.dfinsupp_lsum_injective)
  let Λ : End L V := DFinsupp.lsum ℕ (fun i => (ζ ^ m) ^ i.val • (W i).subtype) ∘ₗ g
  have hΛ : ∀ i, ∀ v ∈ W i, Λ v = (ζ ^ m) ^ i.val • v := fun i v aux_sym_6589 => by
    have : g v = DFinsupp.single i ⟨v, aux_sym_6589⟩ := by simpa using LinearMap.congr_fun hg (DFinsupp.single i ⟨v, aux_sym_6589⟩)
    simp [Λ, this]
  have key : ∀ v ∈ ⨆ i, W i, Λ v ∈ ⨆ i, W i ∧ Λ (T v) = ζ ^ m • T (Λ v) ∧ (Λ ^ (o + 2)) v = v := fun v aux_sym_6589 => by
    induction aux_sym_6589 using Submodule.iSup_induction' with
    | mem i v aux_sym_6589 =>
      refine ⟨hΛ i v aux_sym_6589 ▸ Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i aux_sym_6589), ?_, ?_⟩
      · rw [hΛ _ _ (hT i v aux_sym_6589), hΛ i v aux_sym_6589, map_smul, smul_smul, ZMod.val_add, ← pow_eq_pow_mod _ hη,
          show (1 : ZMod (o + 2)).val = 1 from rfl, pow_succ']
      · have : ∀ k : ℕ, (Λ ^ k) v = ((ζ ^ m) ^ i.val) ^ k • v := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ', End.mul_apply, ih, map_smul, hΛ i v aux_sym_6589, smul_smul, pow_succ]
        rw [this, pow_right_comm, hη, one_pow, one_smul]
    | zero => simp
    | add v w _ _ a b => simp only [map_add, smul_add, a.2, b.2, and_self, and_true, add_mem a.1 b.1]
  generalize ⨆ i, W i = U at *
  have step : ∀ j, aux_sym_199 ζ T U (j + m) ≤ aux_sym_199 ζ T U j := fun j =>
    LinearMap.finrank_le_finrank_of_injective (f := Λ.restrict fun v aux_sym_6589 => ⟨(key v aux_sym_6589.1).1,
      End.mem_eigenspace_iff.2 (smul_right_injective V (pow_ne_zero m (h.prim.ne_zero h.pos.ne')) (by
        simp only [← (key v aux_sym_6589.1).2.1, End.mem_eigenspace_iff.1 aux_sym_6589.2, map_smul, smul_smul, pow_add, mul_comm]))⟩)
      fun v w e => Subtype.ext (by
        rw [← (key _ v.2.1).2.2, ← (key _ w.2.1).2.2, pow_succ, End.mul_apply, End.mul_apply]
        exact congrArg _ (congrArg Subtype.val e))
  have steps : ∀ i j, aux_sym_199 ζ T U (i * m + j) ≤ aux_sym_199 ζ T U j := fun i j => by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.succ_mul, add_right_comm]; exact (step _).trans ih
  have aux_sym_5201 : ∀ i ∈ range (o + 2), ∀ j, aux_sym_199 ζ T U (i * m + j) = aux_sym_199 ζ T U j := fun i hi j =>
    (steps i j).antisymm (le_of_eq_of_le (by
      rw [← add_assoc, ← add_mul, Nat.sub_add_cancel (mem_range.1 hi).le, aux_sym_199, aux_sym_199, pow_add, h.prim.pow_eq_one,
        one_mul]) (steps (o + 2 - i) _))
  have cut : ∀ (f : ℕ → ℝ) n, ∑ j ∈ range (n * m), f j = ∑ i ∈ range n, ∑ a ∈ range m, f (i * m + a) := fun f n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_mul_pos_left h.pos)
  have low : ∑ i ∈ range (o + 2), (i : ℝ) * ((∑ a ∈ range m, (aux_sym_199 ζ T U a : ℝ)) / (o + 2)) ≤
      submoduleSumDef ((o + 2) * m) ζ T U := by
    rw [submoduleSumDef, cut]
    refine sum_le_sum fun i hi => ?_
    rw [sum_div, mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [aux_sym_5201 i hi, ← mul_div_assoc, mul_comm, mul_div_assoc, ← mul_div_mul_right _ _ m0.ne']
    push_cast
    gcongr
    exact le_add_of_nonneg_right (Nat.cast_nonneg a)
  have s1 := congrArg (Nat.cast (R := ℝ)) (sum_range_id_mul_two (o + 2))
  rw [← (hE L V _ ζ T U h).1, Nat.cast_sum, cut, sum_congr rfl fun i hi => sum_congr rfl fun a _ => by rw [aux_sym_5201 i hi],
    sum_const, card_range, nsmul_eq_mul]
  push_cast at s1 ⊢
  rw [← sum_mul, eq_div_of_mul_eq two_ne_zero s1] at low
  have s0 : 0 ≤ ∑ a ∈ range m, (aux_sym_199 ζ T U a : ℝ) := by positivity
  generalize ∑ a ∈ range m, (aux_sym_199 ζ T U a : ℝ) = S at *
  rw [show ((o : ℝ) + 2) * (o + 1) / 2 * (S / (o + 2)) = (o + 1) * S / 2 by field_simp] at low
  linarith [mul_nonneg (Nat.cast_nonneg o) s0]

end aux_sym_5167.AuxNs6291.AuxNs3879
