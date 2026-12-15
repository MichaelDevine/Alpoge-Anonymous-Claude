import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart8

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical NNReal

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω} {b : ArtinGaloisDefsNs6 L t}
  {c c' : Ω} {l l' : L}

theorem core_arithmetic_eq_lem_21184 (l : L) : MatrixLinearExpansionNs b.1 (algebraMap L Ω l) l := by simp [MatrixLinearExpansionNs]

theorem core_arithmetic_le_lem_5498 (m : ℤ) : MatrixLinearExpansionNs b.1 (m : Ω) (m : L) := by simp [MatrixLinearExpansionNs]

theorem MatrixLinearExpansionNs.le (h : MatrixLinearExpansionNs b.1 c l) : b.1 c ≤ 1 := by
  simpa using b.1.map_add_le (le_of_lt h) (b.artin_galois_exists_lem_4 l)

theorem MatrixLinearExpansionNs.add (h : MatrixLinearExpansionNs b.1 c l) (h' : MatrixLinearExpansionNs b.1 c' l') : MatrixLinearExpansionNs b.1 (c + c') (l + l') := by
  convert b.1.map_add_lt h h' using 1
  rw [MatrixLinearExpansionNs, map_add, add_sub_add_comm]

theorem MatrixLinearExpansionNs.core_arithmetic_prop_lem_12 (h : MatrixLinearExpansionNs b.1 c l) (h' : MatrixLinearExpansionNs b.1 c' l') : MatrixLinearExpansionNs b.1 (c - c') (l - l') := by
  convert b.1.map_sub_lt h h' using 1
  rw [MatrixLinearExpansionNs, (algebraMap L Ω).map_sub, sub_sub_sub_comm]

theorem MatrixLinearExpansionNs.mul (h : MatrixLinearExpansionNs b.1 c l) (h' : MatrixLinearExpansionNs b.1 c' l') : MatrixLinearExpansionNs b.1 (c * c') (l * l') := by
  have e : c * c' - algebraMap L Ω (l * l') =
      c * (c' - algebraMap L Ω l') + algebraMap L Ω l' * (c - algebraMap L Ω l) := by
    rw [map_mul]
    ring
  rw [MatrixLinearExpansionNs, e]
  refine b.1.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact mul_lt_one_of_nonneg_of_lt_one_right h.le (by simp) h'
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.artin_galois_exists_lem_4 _) (by simp) h

theorem MatrixLinearExpansionNs.convex_measure_mem_lem_14 (h : MatrixLinearExpansionNs b.1 c l) (h' : MatrixLinearExpansionNs b.1 c l') : l = l' := by
  by_contra e
  have := h.core_arithmetic_prop_lem_12 h'
  rw [MatrixLinearExpansionNs, sub_self, zero_sub, Valuation.map_neg, b.core_arithmetic_le_lem_50 (sub_ne_zero.2 e)] at this
  exact lt_irrefl _ this

theorem MatrixLinearExpansionNs.schemes_curves_eq_of_matrix_lem (h : MatrixLinearExpansionNs b.1 c l) (hl : l ≠ 0) : b.1 c = 1 :=
  h.le.antisymm (not_lt.1 fun e => hl (h.convex_measure_mem_lem_14 (by simpa [MatrixLinearExpansionNs] using e)))

theorem sum_mem_lem_1656 {κ : Type} (s : Finset κ) {f : κ → Ω} {g : κ → L} (h : ∀ x ∈ s, MatrixLinearExpansionNs b.1 (f x) (g x)) :
    MatrixLinearExpansionNs b.1 (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  rw [MatrixLinearExpansionNs, map_sum, ← Finset.sum_sub_distrib]
  exact b.1.map_sum_lt one_ne_zero h

variable {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} {X : Frame Ω F} (hM : IsModel X b.1 M) {n : ℤ} {i : S.ι} {q q' : F}
include hM

theorem matrix_linear_eq_lem_886 {f : F} (h : MatrixLinearExpansionNs b.1 c l) (hf : M.v i f ≤ 1) :
    M.v i (c • f) ≤ 1 ∧ M.red i (c • f) = l • M.red i f := by
  refine ⟨by rw [hM.toCoreArithmeticNs1792.core_arithmetic_le_lem_834]; exact mul_le_one' h.le hf, ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, hM.zmod_le_lem_74 i _ _ (by rw [hM.ext]; exact h.le) hf,
    hM.toCoreArithmeticNs1792.core_arithmetic_eq_lem_18132 (b.artin_galois_exists_lem_4 l) h]

theorem core_arithmetic_le_lem_1430 (c : Ω) (q : F) : M.val_le_lem_110 X n i (c • q) = b.1 c * M.val_le_lem_110 X n i q := by
  rw [ComplexAnalyticNs64.val_le_lem_110, smul_div_assoc, hM.toCoreArithmeticNs1792.core_arithmetic_le_lem_834, ComplexAnalyticNs64.val_le_lem_110]

theorem core_arithmetic_le_lem_5266 (h : MatrixLinearExpansionNs b.1 c l) (hq : M.val_le_lem_110 X n i q ≤ 1) :
    M.val_le_lem_110 X n i (c • q) ≤ 1 ∧ M.norm_le_lem_972 X n (c • q) i = l • M.norm_le_lem_972 X n q i := by
  simpa only [ComplexAnalyticNs64.val_le_lem_110, ComplexAnalyticNs64.norm_le_lem_972, smul_div_assoc] using matrix_linear_eq_lem_886 hM h hq

theorem core_arithmetic_le_lem_5116 (hq : M.val_le_lem_110 X n i q ≤ 1) (hq' : M.val_le_lem_110 X n i q' ≤ 1) :
    M.val_le_lem_110 X n i (q + q') ≤ 1 ∧ M.norm_le_lem_972 X n (q + q') i = M.norm_le_lem_972 X n q i + M.norm_le_lem_972 X n q' i := by
  simp only [ComplexAnalyticNs64.val_le_lem_110, ComplexAnalyticNs64.norm_le_lem_972, add_div] at *
  exact ⟨(M.v i).map_add_le hq hq', hM.zmod_le_lem_42 i _ _ hq hq'⟩

theorem core_arithmetic_le_lem_6352 (hq : M.val_le_lem_110 X n i q ≤ 1) (hq' : M.val_le_lem_110 X n i q' ≤ 1) :
    M.val_le_lem_110 X n i (q - q') ≤ 1 ∧ M.norm_le_lem_972 X n (q - q') i = M.norm_le_lem_972 X n q i - M.norm_le_lem_972 X n q' i := by
  simp only [ComplexAnalyticNs64.val_le_lem_110, ComplexAnalyticNs64.norm_le_lem_972, sub_div] at *
  exact ⟨(M.v i).map_sub_le hq hq', hM.toCoreArithmeticNs1792.core_arithmetic_eq_lem_7778 hq hq'⟩

theorem sum_le_lem_716 {κ : Type} (s : Finset κ) {f : κ → F} {g : κ → S.K i}
    (h : ∀ x ∈ s, M.val_le_lem_110 X n i (f x) ≤ 1 ∧ M.norm_le_lem_972 X n (f x) i = g x) :
    M.val_le_lem_110 X n i (∑ x ∈ s, f x) ≤ 1 ∧ M.norm_le_lem_972 X n (∑ x ∈ s, f x) i = ∑ x ∈ s, g x := by
  simp only [ComplexAnalyticNs64.val_le_lem_110, ComplexAnalyticNs64.norm_le_lem_972, Finset.sum_div] at *
  have := hM.toCoreArithmeticNs1792.sum_eq_lem_1344 s _ fun x hx => (h x hx).1
  exact ⟨this.2, this.1.trans (Finset.sum_congr rfl fun x hx => (h x hx).2)⟩

omit hM in
theorem sum_le_lem_1456 {V : Type} [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    (h : MatrixLinearNs1310 b ν e) : (∀ j, ν (e j) = 1) ∧ ∀ (a : Fin r → Ω) j, b (a j) ≤ ν (∑ j, a j • e j) := by
  have h2 : ∀ (a : Fin r → Ω) j, b (a j) ≤ ν (∑ j, a j • e j) := fun a j => by
    rw [h a]
    exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j)
  refine ⟨fun j => le_antisymm ?_ (by simpa [Pi.single_apply] using h2 (Pi.single j 1) j), h2⟩
  have := h (Pi.single j 1)
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  rw [this]
  exact Finset.sup_le fun i _ => by split_ifs <;> simp

theorem matrix_linear_le_of_card_lem_8 [MatrixLinearNs232 Ω F] (polynomial_rings_eq_lem_4466 : WittSubspaceWeightsNs4) (ht : CoreArithmeticValuesNs L t) (hg : 2 ≤ genus Ω F) (hn : 1 ≤ n)
    (hq : q ∈ X.R n 0) (s : ℝ≥0) : IsAbsExistsPred188 X n b.1 q ≤ s ↔ ∀ i, M.val_le_lem_110 X n i q ≤ s := by
  simp [(polynomial_rings_eq_lem_4466 L Ω F t ht hg X b S M hM).2.2.2.1 n hn q hq]

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
