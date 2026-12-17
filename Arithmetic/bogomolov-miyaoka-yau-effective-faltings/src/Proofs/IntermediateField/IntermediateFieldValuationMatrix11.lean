import Proofs.IntermediateField.IntermediateFieldFinrankLinearMapExists

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

def AuxNs4922 {F : Type} [Field F] (g : F → ℝ) : Prop := ∀ a a', a ≠ 0 → a' ≠ 0 → g (a * a') = g a + g a'

namespace AuxNs4922

variable {F : Type} [Field F] {g : F → ℝ} (h : AuxNs4922 g)
include h

theorem aux_sym_62 : g 1 = 0 := by simpa using h 1 1 one_ne_zero one_ne_zero

theorem aux_decl_130 {a : F} (ha : a ≠ 0) : g a⁻¹ = -g a := by
  have := h a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, h.aux_sym_62] at this
  linarith

theorem aux_decl_448 {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) : g (a / a') = g a - g a' := by
  rw [div_eq_mul_inv, h _ _ ha (inv_ne_zero ha'), h.aux_decl_130 ha', sub_eq_add_neg]

theorem pow {a : F} (ha : a ≠ 0) (n : ℕ) : g (a ^ n) = n * g a := by
  induction n with
  | zero => simp [h.aux_sym_62]
  | succ n ih => rw [pow_succ, h _ _ (pow_ne_zero n ha) ha, ih]; push_cast; ring

theorem aux_lem_492 {a : F} (ha : a ≠ 0) (n : ℤ) : g (a ^ n) = n * g a := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp [h.pow ha]
  · simp [h.aux_decl_130 (pow_ne_zero n ha), h.pow ha]

theorem aux_decl_100 {J : Type} (s : Finset J) (a : J → F) (ha : ∀ j ∈ s, a j ≠ 0) : g (∏ j ∈ s, a j) = ∑ j ∈ s, g (a j) := by
  induction s using Finset.induction_on with
  | empty => simp [h.aux_sym_62]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, h _ _ (ha j (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.2 fun i hi => ha i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => ha i (Finset.mem_insert_of_mem hi)]

end AuxNs4922

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem of_valuation_nnreal_lem_12 (w : Valuation F ℝ≥0) : AuxNs4922 fun a => aux_sym_6360 (w a) := fun a a' ha ha' => by
  simp only [map_mul]
  exact aux_lem_10854 ((map_ne_zero w).2 ha) ((map_ne_zero w).2 ha')

def lead (b : Valuation Ω ℝ≥0) (x : aux_sym_9762 Ω F) (a : F) : ℝ := aux_sym_6360 (b (x.val (a / x.aux_sym_350 ^ x.aux_sym_61 a)))

theorem eq_of_valuation_nnreal_lem_15 (b : Valuation Ω ℝ≥0) {x : aux_sym_9762 Ω F} {a : F} (h : x.aux_sym_61 a = 0) :
    lead b x a = aux_sym_6360 (b (x.val a)) := by simp [lead, h]

variable [AuxNs699 Ω F]

theorem aux_ne_zero_lem_462 (hC : AuxNs2638) (x : aux_sym_9762 Ω F) {a : F} (ha : a ≠ 0) :
    a / x.aux_sym_350 ^ x.aux_sym_61 a ≠ 0 ∧ x.aux_sym_61 (a / x.aux_sym_350 ^ x.aux_sym_61 a) = 0 ∧ x.val (a / x.aux_sym_350 ^ x.aux_sym_61 a) ≠ 0 := by
  have hp := x.aux_ne_zero_lem_266 hC.fld_1474
  have h1 : a / x.aux_sym_350 ^ x.aux_sym_61 a ≠ 0 := div_ne_zero ha (zpow_ne_zero _ hp)
  have h2 : x.aux_sym_61 (a / x.aux_sym_350 ^ x.aux_sym_61 a) = 0 := by
    rw [x.aux_eq_lem_10546 hC.aux_sym_7194 ha (zpow_ne_zero _ hp), x.aux_eq_lem_11419 hC.aux_sym_7194 hp, x.aux_eq_lem_12895 hC.fld_1474]
    ring
  exact ⟨h1, h2, (x.aux_iff_lem_31 hC h1 (Or.inr h2.ge)).2 h2⟩

theorem of_valuation_nnreal_lem_14 (hC : AuxNs2638) (b : Valuation Ω ℝ≥0) (x : aux_sym_9762 Ω F) : AuxNs4922 (lead b x) := fun a a' ha ha' => by
  obtain ⟨-, h2, h3⟩ := aux_ne_zero_lem_462 hC x ha
  obtain ⟨-, h2', h_step_54981⟩ := aux_ne_zero_lem_462 hC x ha'
  have hp := x.aux_ne_zero_lem_266 hC.fld_1474
  unfold lead
  rw [hC.aux_sym_7194 Ω F x a a' ha ha', zpow_add₀ hp, mul_div_mul_comm,
    x.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (Or.inr h2.ge) (Or.inr h2'.ge), map_mul]
  exact aux_lem_10854 ((map_ne_zero b).2 h3) ((map_ne_zero b).2 h_step_54981)

end aux_sym_5167.AuxNs6225.Inter
