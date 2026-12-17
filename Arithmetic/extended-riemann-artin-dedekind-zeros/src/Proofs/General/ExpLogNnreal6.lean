module

public import Proofs.Finset.ExpLogNnreal10
public import Proofs.Measure.MeasureExpLog2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1388.AuxNs1851

open aux_sym_10207.AuxNs5455

theorem aux_lem_24601 {f : ℤ → ℕ} {m : ℕ} {η : ℝ} (hη : 0 < η) (hf : ∀ k, f k ≤ m)
    (hw : ∀ k : ℤ, f k ≠ 0 → 0 ≤ k ∧ Real.exp ((k + 1) * η) ≤ 1.8) :
    (aux_sym_2427.aux_decl_583 f).AuxNs149 m 0 (logDef_54 η) := by
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · intro a b hab
    simp only [aux_sym_2427.aux_decl_583]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [aux_sym_2427.aux_decl_583]
    split_ifs <;> simp
  · simp only [aux_sym_2427.aux_decl_583]
    have := hf k
    split_ifs with h1
    · omega
    · rfl
  · have h_step_40333 : f k ≠ 0 := by
      intro h0
      apply aux_sym_8036
      simp [aux_sym_2427.aux_decl_583, h0]
    obtain ⟨aux_sym_6142, aux_sym_6640⟩ := hw k h_step_40333
    refine ⟨aux_sym_6142, ?_⟩
    have hl : ((k : ℝ) + 1) * η ≤ Real.log 1.8 := by
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
      exact aux_sym_6640
    have hq : (k : ℝ) + 1 ≤ Real.log 1.8 / η := by
      rw [le_div_iff₀ hη]; exact hl
    have hc : Real.log 1.8 / η ≤ (⌈Real.log 1.8 / η⌉ : ℝ) := Int.le_ceil _
    have : (k : ℝ) + 1 ≤ (⌈Real.log 1.8 / η⌉ : ℝ) := le_trans hq hc
    unfold logDef_54
    exact_mod_cast (show (k : ℝ) < (⌈Real.log 1.8 / η⌉ : ℝ) by linarith)

end aux_sym_10207.AuxNs259.AuxNs1388.AuxNs1851
