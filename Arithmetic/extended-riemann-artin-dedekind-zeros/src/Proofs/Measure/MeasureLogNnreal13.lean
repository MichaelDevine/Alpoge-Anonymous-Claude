module
public import Proofs.Measure.MeasureExpLog14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem aux_lem_27548 (hN : aux_sym_25 h η β r k₀) {ω : aux_sym_2427} {i : ℕ}
    (hst : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hle : ∀ j k, ω j k ≤ AuxNs259.auxDef_13334 r η k₀ i j k)
    (hoff : ∀ j k, ¬ AuxNs259.expDef_75 η k → ω j k = 0) : ω.AuxNs149 r k₀ (logDef_79 η) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast hN.fld_2639
  have hη := hN.fld_2681
  have h_step_22516 : ∀ j k, ω j k ≤ 1 := by
    intro j k
    refine (hle j k).trans ?_
    unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, h_step_22516, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · have h := hst j k
    have h0 : (0 : ℝ) ≤ ω j k := (ω j k).2
    have h1 : (0 : ℝ) ≤ ω (j + 1) k := (ω (j + 1) k).2
    have : (ω (j + 1) k : ℝ) ≤ ω j k := by nlinarith
    exact_mod_cast this
  · refine le_antisymm ((hle j k).trans (le_of_eq ?_)) (by positivity)
    have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have h_step_39101 : ¬ j < r := by omega
    unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
    split_ifs <;> simp_all
  · have hb : AuxNs259.expDef_75 η k := by
      by_contra hh
      exact aux_sym_8036 (hoff j k hh)
    obtain ⟨h1, h2⟩ := hb
    have h_step_17142 : (0 : ℝ) < k := by
      by_contra hh
      push_neg at hh
      have : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hh hη.le
      have := Real.exp_le_one_iff.mpr this
      linarith
    have aux_sym_6142 : (0 : ℤ) < k := by exact_mod_cast h_step_17142
    refine ⟨le_trans hN.fld_2185 aux_sym_6142.le, ?_⟩
    have h3 : ((k : ℝ) + 1) * η < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have : ((k : ℝ) + 1) * η = ((k + 1 : ℤ) : ℝ) * η := by push_cast; ring
      linarith
    have h4 : (k : ℝ) < Real.log 2 / η := by
      rw [lt_div_iff₀ hη]
      nlinarith
    unfold logDef_79
    exact Int.lt_ceil.mpr h4

end aux_sym_10207.AuxNs200
