import Proofs.ArtinGalois.InterMono

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

def ArtinGaloisNs2252 {F : Type} [Field F] (g : F → ℝ) : Prop := ∀ a a', a ≠ 0 → a' ≠ 0 → g (a * a') = g a + g a'

namespace ArtinGaloisNs2252

variable {F : Type} [Field F] {g : F → ℝ} (h : ArtinGaloisNs2252 g)
include h

theorem mvpoly_poly_eq_lem : g 1 = 0 := by simpa using h 1 1 one_ne_zero one_ne_zero

theorem core_arithmetic_eq_lem_90 {a : F} (ha : a ≠ 0) : g a⁻¹ = -g a := by
  have := h a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, h.mvpoly_poly_eq_lem] at this
  linarith

theorem core_arithmetic_eq_lem_300 {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) : g (a / a') = g a - g a' := by
  rw [div_eq_mul_inv, h _ _ ha (inv_ne_zero ha'), h.core_arithmetic_eq_lem_90 ha', sub_eq_add_neg]

theorem pow {a : F} (ha : a ≠ 0) (n : ℕ) : g (a ^ n) = n * g a := by
  induction n with
  | zero => simp [h.mvpoly_poly_eq_lem]
  | succ n ih => rw [pow_succ, h _ _ (pow_ne_zero n ha) ha, ih]; push_cast; ring

theorem matrix_linear_eq_lem_194 {a : F} (ha : a ≠ 0) (n : ℤ) : g (a ^ n) = n * g a := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp [h.pow ha]
  · simp [h.core_arithmetic_eq_lem_90 (pow_ne_zero n ha), h.pow ha]

theorem sum_prod_mem_of_mvpoly_poly_lem {J : Type} (s : Finset J) (a : J → F) (ha : ∀ j ∈ s, a j ≠ 0) : g (∏ j ∈ s, a j) = ∑ j ∈ s, g (a j) := by
  induction s using Finset.induction_on with
  | empty => simp [h.mvpoly_poly_eq_lem]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, h _ _ (ha j (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.2 fun i hi => ha i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => ha i (Finset.mem_insert_of_mem hi)]

end ArtinGaloisNs2252

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem artin_galois_eq_lem_8772 (w : Valuation F ℝ≥0) : ArtinGaloisNs2252 fun a => matrixLinearDef_900 (w a) := fun a a' ha ha' => by
  simp only [map_mul]
  exact artin_galois_le_lem_1172 ((map_ne_zero w).2 ha) ((map_ne_zero w).2 ha')

def lead (b : Valuation Ω ℝ≥0) (x : Place Ω F) (a : F) : ℝ := matrixLinearDef_900 (b (x.val (a / x.polynomial_rings_exists_lem_18 ^ x.nat_deg_exists_lem a)))

theorem artin_galois_eq_lem_4442 (b : Valuation Ω ℝ≥0) {x : Place Ω F} {a : F} (h : x.nat_deg_exists_lem a = 0) :
    lead b x a = matrixLinearDef_900 (b (x.val a)) := by simp [lead, h]

variable [MatrixLinearNs232 Ω F]

theorem artin_galois_ne_zero_lem_326 (hC : LinearRecurrenceNs64) (x : Place Ω F) {a : F} (ha : a ≠ 0) :
    a / x.polynomial_rings_exists_lem_18 ^ x.nat_deg_exists_lem a ≠ 0 ∧ x.nat_deg_exists_lem (a / x.polynomial_rings_exists_lem_18 ^ x.nat_deg_exists_lem a) = 0 ∧ x.val (a / x.polynomial_rings_exists_lem_18 ^ x.nat_deg_exists_lem a) ≠ 0 := by
  have hp := x.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
  have h1 : a / x.polynomial_rings_exists_lem_18 ^ x.nat_deg_exists_lem a ≠ 0 := div_ne_zero ha (zpow_ne_zero _ hp)
  have h2 : x.nat_deg_exists_lem (a / x.polynomial_rings_exists_lem_18 ^ x.nat_deg_exists_lem a) = 0 := by
    rw [x.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 ha (zpow_ne_zero _ hp), x.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 hp, x.matrix_linear_exists_lem_1188 hC.val_fld_3306]
    ring
  exact ⟨h1, h2, (x.core_arithmetic_iff_lem_16 hC h1 (Or.inr h2.ge)).2 h2⟩

theorem artin_galois_eq_lem_9582 (hC : LinearRecurrenceNs64) (b : Valuation Ω ℝ≥0) (x : Place Ω F) : ArtinGaloisNs2252 (lead b x) := fun a a' ha ha' => by
  obtain ⟨-, h2, h3⟩ := artin_galois_ne_zero_lem_326 hC x ha
  obtain ⟨-, h2', h_eq_hyp_9622⟩ := artin_galois_ne_zero_lem_326 hC x ha'
  have hp := x.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
  unfold lead
  rw [hC.val_eq_lem_308 Ω F x a a' ha ha', zpow_add₀ hp, mul_div_mul_comm,
    x.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (Or.inr h2.ge) (Or.inr h2'.ge), map_mul]
  exact artin_galois_le_lem_1172 ((map_ne_zero b).2 h3) ((map_ne_zero b).2 h_eq_hyp_9622)

end Arithmetic2.Parshin.Inter
