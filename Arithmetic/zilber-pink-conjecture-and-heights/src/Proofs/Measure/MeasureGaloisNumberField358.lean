module
public import Proofs.Measure.MeasureIntegrableGalois3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field.AuxNs4978.AuxNs1161
open aux_sym_4249 aux_sym_10020 AuxNs355

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

def aux_decl_39 {k : ℕ} (E : h.AuxNs4061 k) (Hp : ℕ) : ℝ :=
  ∑ v, h.aux_decl_136 (E.z v) + ((E.aux_sym_5734 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1)) +
    ((E.aux_sym_5734 : ℝ) + 1) * Real.log Hp

def logSumDef_30 (c : ℝ) {k : ℕ} (E : h.AuxNs4061 k) (Hp : ℕ) : ℝ :=
  c * ((E.aux_sym_5734 : ℝ) + 1) * (∑ v, h.aux_decl_136 (E.z v) +
    ((E.aux_sym_5734 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1)) + ((E.aux_sym_5734 : ℝ) + 1) * Real.log Hp)

def logSumDef_3 (c : ℝ) {k : ℕ} (E : h.AuxNs4061 k) : ℝ :=
  ∑ v, h.aux_decl_136 (E.z v) + c * ((E.aux_sym_5734 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1))

theorem sum_le_lem_132 {k : ℕ} (E : h.AuxNs4061 k) : 0 ≤ ∑ v, h.aux_decl_136 (E.z v) :=
  Finset.sum_nonneg fun v _ => h.aux_sym_5700 (E.fin v)

theorem log_le_lem_551 {k : ℕ} (E : h.AuxNs4061 k) : 0 ≤ Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1)) := by
  apply Real.log_nonneg
  have h1 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (0 : ℝ) ≤ E.aux_sym_5734 := Nat.cast_nonneg _
  nlinarith

theorem aux_le_lem_6319 {k : ℕ} (E : h.AuxNs4061 k) {Hp : ℕ} (hHp : 1 ≤ Hp) : 0 ≤ aux_decl_39 h E Hp := by
  have h0 := sum_le_lem_132 h E
  have h1 := log_le_lem_551 h E
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.aux_sym_5734 := Nat.cast_nonneg _
  unfold aux_decl_39
  positivity

theorem aux_eq_lem_16254 (c : ℝ) {k : ℕ} (E : h.AuxNs4061 k) (Hp : ℕ) :
    logSumDef_30 h c E Hp = c * ((E.aux_sym_5734 : ℝ) + 1) * aux_decl_39 h E Hp := rfl

theorem aux_le_lem_2863 {c c' : ℝ} (hc : c ≤ c') {k : ℕ} (E : h.AuxNs4061 k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    logSumDef_30 h c E Hp ≤ logSumDef_30 h c' E Hp := by
  rw [aux_eq_lem_16254, aux_eq_lem_16254]
  have := aux_le_lem_6319 h E hHp
  have h3 : (0 : ℝ) ≤ E.aux_sym_5734 := Nat.cast_nonneg _
  have : 0 ≤ ((E.aux_sym_5734 : ℝ) + 1) * aux_decl_39 h E Hp := by positivity
  nlinarith

theorem aux_le_lem_828 {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (E : h.AuxNs4061 k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    logSumDef_30 h c E 1 ≤ logSumDef_30 h c E Hp := by
  rw [aux_eq_lem_16254, aux_eq_lem_16254]
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.aux_sym_5734 := Nat.cast_nonneg _
  have : aux_decl_39 h E 1 ≤ aux_decl_39 h E Hp := by
    unfold aux_decl_39
    simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
    nlinarith
  have : 0 ≤ c * ((E.aux_sym_5734 : ℝ) + 1) := by positivity
  exact mul_le_mul_of_nonneg_left ‹_› this

theorem aux_eq_lem_7990 (c c' : ℝ) {k : ℕ} (E : h.AuxNs4061 k) (Hp : ℕ) :
    logSumDef_30 h c E Hp + logSumDef_30 h c' E Hp = logSumDef_30 h (c + c') E Hp := by
  rw [aux_eq_lem_16254, aux_eq_lem_16254, aux_eq_lem_16254]; ring

theorem aux_le_lem_6570 {c : ℝ} {k : ℕ} (E : h.AuxNs4061 k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    (2 * (E.aux_sym_5734 : ℝ) + 1) * logSumDef_3 h c E ≤ logSumDef_30 h (2 * max 1 c) E Hp := by
  rw [aux_eq_lem_16254]
  have h0 := sum_le_lem_132 h E
  have h1 := log_le_lem_551 h E
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.aux_sym_5734 := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ max 1 c := le_max_left _ _
  have aux_sym_2239 : c ≤ max 1 c := le_max_right _ _
  have hg : logSumDef_3 h c E ≤ max 1 c * aux_decl_39 h E Hp := by
    unfold logSumDef_3 aux_decl_39
    have a1 : ∑ v, h.aux_decl_136 (E.z v) ≤ max 1 c * ∑ v, h.aux_decl_136 (E.z v) := by nlinarith
    have a2 : c * ((E.aux_sym_5734 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1)) ≤
        max 1 c * (((E.aux_sym_5734 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1))) := by
      have : 0 ≤ ((E.aux_sym_5734 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1)) := by positivity
      nlinarith
    have a3 : 0 ≤ max 1 c * (((E.aux_sym_5734 : ℝ) + 1) * Real.log Hp) := by positivity
    nlinarith
  have hb := aux_le_lem_6319 h E hHp
  have hg0 : 0 ≤ logSumDef_3 h c E ∨ logSumDef_3 h c E < 0 := le_or_gt _ _
  rcases hg0 with hg0 | hg0
  · calc (2 * (E.aux_sym_5734 : ℝ) + 1) * logSumDef_3 h c E ≤ (2 * ((E.aux_sym_5734 : ℝ) + 1)) * logSumDef_3 h c E := by nlinarith
      _ ≤ (2 * ((E.aux_sym_5734 : ℝ) + 1)) * (max 1 c * aux_decl_39 h E Hp) := by
          apply mul_le_mul_of_nonneg_left hg; positivity
      _ = 2 * max 1 c * ((E.aux_sym_5734 : ℝ) + 1) * aux_decl_39 h E Hp := by ring
  · have : 0 ≤ 2 * max 1 c * ((E.aux_sym_5734 : ℝ) + 1) * aux_decl_39 h E Hp := by positivity
    nlinarith

end aux_sym_9833.Field.AuxNs4978.AuxNs1161
