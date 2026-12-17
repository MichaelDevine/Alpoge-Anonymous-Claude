module
public import Proofs.Measure.MeasureGaloisNumberField141

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961.AuxNs5629

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_lem_25550 (y : h.W.M.F) {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R) (b : ℕ) : aux_sym_10033.AuxNs2652 (y.aux_decl_133 (b : ℝ≥0)) b := by
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [aux_sym_6440.aux_sym_7525, NNReal.coe_natCast]
    have hca : a ≤ ((⌈a⌉ : ℤ) : ℝ) := Int.le_ceil a
    by_cases h1 : a ≤ -(b : ℝ)
    · have h2 : ((⌈a⌉ : ℤ) : ℝ) ≤ -(b : ℝ) := by
        have : ⌈a⌉ ≤ -(b : ℤ) := Int.ceil_le.2 (by push_cast; exact h1)
        exact_mod_cast this
      simp [h1, h2]
    · have h4 : ¬ ((⌈a⌉ : ℤ) : ℝ) ≤ -(b : ℝ) := not_le.2 (by have := not_le.1 h1; linarith)
      by_cases h3 : a ≤ (b : ℝ)
      · have h5 : ((⌈a⌉ : ℤ) : ℝ) ≤ (b : ℝ) := by
          have : ⌈a⌉ ≤ (b : ℤ) := Int.ceil_le.2 (by push_cast; exact h3)
          exact_mod_cast this
        simp [h1, h3, h4, h5, hy.1 a]
      · have h5 : ¬ ((⌈a⌉ : ℤ) : ℝ) ≤ (b : ℝ) := not_le.2 (by have := not_le.1 h3; linarith)
        simp [h1, h3, h4, h5]
  · simp [aux_sym_6440.aux_sym_7525]
  · rw [aux_sym_6440.aux_sym_7525]
    simp only [NNReal.coe_natCast]
    rw [if_neg (not_le.2 (by linarith)), if_neg (not_le.2 (by linarith))]

theorem of_nnreal_lem_226 (y : h.W.M.F) (hy : h.AuxNs1526 y) (c : ℝ≥0) : h.AuxNs1526 (y.aux_decl_133 c) := by
  refine ⟨?_, fun a => ?_⟩
  · refine ((hy.1.insert ⊤).insert ⊥).subset ?_
    rintro _ ⟨a, rfl⟩
    rw [aux_sym_6440.aux_sym_7525]
    split_ifs
    · simp
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
    · simp
  · rw [aux_sym_6440.aux_sym_7525]
    split_ifs
    · exact AuxStruct26.AuxNs457.gen h.W.aux_mem_lem_1565
    · exact hy.2 a
    · exact AuxStruct26.AuxNs457.bot Unit

end aux_sym_10207.AuxNs214.aux_sym_7961.AuxNs5629
