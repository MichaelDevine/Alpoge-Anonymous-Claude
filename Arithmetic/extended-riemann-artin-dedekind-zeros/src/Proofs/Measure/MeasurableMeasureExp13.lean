module

public import Proofs.Finset.ExpLogNnreal10
public import Proofs.Measure.MeasurableMeasureZmod34

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs5409

open aux_sym_9833

def expDef_68 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50) (k₀ k₁ : ℤ) : aux_sym_6503 :=
  ⟨h * Real.exp (k₀ * η), η, (k₁ - k₀).toNat, by positivity, hη, aux_sym_600⟩

theorem aux_iff_lem_577 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50) (k₀ k₁ : ℤ) (i : ℕ) (μ : ℝ) :
    μ ∈ (expDef_68 hh hη aux_sym_600 k₀ k₁).aux_sym_2084 i ↔ 0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 = k₀ + i := by
  simp only [aux_sym_6503.aux_sym_2084, expDef_68, Set.mem_Ioc]
  have e1 : h * Real.exp (k₀ * η) * Real.exp (i * η) = h * Real.exp (((k₀ + i : ℤ) : ℝ) * η) := by
    rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
  have e2 : h * Real.exp (k₀ * η) * Real.exp ((i + 1) * η) =
      h * Real.exp ((((k₀ + i : ℤ) : ℝ) + 1) * η) := by
    rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
  rw [e1, e2, sub_eq_iff_eq_add, Int.ceil_eq_iff]
  constructor
  · rintro ⟨hl, hr⟩
    have hμ : 0 < μ := lt_trans (by positivity) hl
    refine ⟨hμ, ?_, ?_⟩
    · have := Real.log_lt_log (by positivity) hl
      rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      rw [Real.log_div hμ.ne' hh.ne', lt_div_iff₀ hη]
      push_cast at this ⊢
      linarith
    · have := Real.log_le_log hμ hr
      rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      rw [Real.log_div hμ.ne' hh.ne', div_le_iff₀ hη]
      push_cast at this ⊢
      linarith
  · rintro ⟨hμ, hl, hr⟩
    rw [Real.log_div hμ.ne' hh.ne', lt_div_iff₀ hη] at hl
    rw [Real.log_div hμ.ne' hh.ne', div_le_iff₀ hη] at hr
    push_cast at hl hr
    constructor
    · rw [← Real.exp_log hμ, ← Real.exp_log hh, ← Real.exp_add]
      exact Real.exp_lt_exp.2 (by push_cast; linarith)
    · rw [← Real.exp_log hμ, ← Real.exp_log hh, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by push_cast; linarith)

theorem aux_ne_zero_lem_597 (P : aux_sym_2427) {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (aux_sym_600 : η ≤ 1 / 50) :
    AuxNs5949 m (P.aux_sym_3831 h η) ∧ (∀ j μ, P.aux_sym_3831 h η j μ ≤ 1) ∧
      (expDef_68 hh hη aux_sym_600 k₀ k₁).AuxNs4445 (P.aux_sym_3831 h η) ∧
      ∀ j μ, P.aux_sym_3831 h η j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + (expDef_68 hh hη aux_sym_600 k₀ k₁).K),
        μ ∈ (expDef_68 hh hη aux_sym_600 k₀ k₁).aux_sym_2084 i := by
  obtain ⟨hanti, hle, aux_sym_6647, hsupp⟩ := hP
  have hsup : ∀ j μ, P.aux_sym_3831 h η j μ ≠ 0 → ∃ i < (expDef_68 hh hη aux_sym_600 k₀ k₁).K,
      μ ∈ (expDef_68 hh hη aux_sym_600 k₀ k₁).aux_sym_2084 i := by
    intro j μ aux_sym_8036
    unfold aux_sym_2427.aux_sym_3831 at aux_sym_8036
    split_ifs at aux_sym_8036 with hμ
    · obtain ⟨aux_sym_6142, aux_sym_6640⟩ := hsupp j _ aux_sym_8036
      refine ⟨(⌈Real.log (μ / h) / η⌉ - 1 - k₀).toNat, ?_, ?_⟩
      · show _ < (k₁ - k₀).toNat
        omega
      · rw [aux_iff_lem_577]
        exact ⟨hμ, by omega⟩
    · exact absurd rfl aux_sym_8036
  have h_step_22516 : ∀ j μ, P.aux_sym_3831 h η j μ ≤ 1 := by
    intro j μ
    unfold aux_sym_2427.aux_sym_3831
    split_ifs
    · exact hle _ _
    · exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, h_step_22516⟩, fun j μ => ?_, fun j hj => ?_⟩, h_step_22516, ⟨?_, ?_⟩, ?_⟩
  · have hc : Measurable fun μ : ℝ => ⌈Real.log (μ / h) / η⌉ :=
      Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)
    unfold aux_sym_2427.aux_sym_3831
    exact Measurable.ite measurableSet_Ioi ((measurable_of_countable fun k : ℤ => P j (k - 1)).comp hc)
      measurable_const
  · unfold aux_sym_2427.aux_sym_3831
    split_ifs
    · exact hanti _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold aux_sym_2427.aux_sym_3831
    split_ifs
    · exact aux_sym_6647 _ _ hj
    · rfl
  · intro j i _ μ hμ μ' hμ'
    rw [aux_iff_lem_577] at hμ hμ'
    unfold aux_sym_2427.aux_sym_3831
    rw [if_pos hμ.1, if_pos hμ'.1, hμ.2, hμ'.2]
  · intro j μ hoff
    by_contra aux_sym_8036
    obtain ⟨i, hi, hμ⟩ := hsup j μ aux_sym_8036
    exact hoff i hi hμ
  · intro j μ aux_sym_8036
    obtain ⟨i, hi, hμ⟩ := hsup j μ aux_sym_8036
    exact ⟨i, Finset.mem_Ico.2 ⟨Nat.zero_le _, by simpa using hi⟩, hμ⟩

end aux_sym_10207.aux_sym_5838.AuxNs5409
