module
public import Proofs.Measure.MeasureGaloisNumberField308
public import Proofs.Measure.MeasureIntegralGaloisEq6
public import Proofs.Measure.MeasureIntegrableIntegralMem10
public import Proofs.Measure.MeasureGaloisNumberField328

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256

namespace AuxStruct6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_exists_lem_172 : ∃ c : ℝ, ∀ aux_sym_9065 ≥ c, h.numberFieldDistFinsetDef aux_sym_9065 := by
  obtain ⟨c1, hc1, h_step_21305⟩ := AuxNs4978.number_field_finset_ne_zero_lem_2 h
  refine ⟨2 * c1, fun aux_sym_9065 aux_sym_10160 => ?_⟩
  intro k E p Hp hp hHp h1 h2
  obtain ⟨ε, hε⟩ := h_step_21305 E p Hp hp hHp h1 h2
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h_step_12408 : (0 : ℝ) ≤ E.aux_sym_5734 := Nat.cast_nonneg _
  have h_step_54353 : 0 ≤ ∑ v, h.aux_decl_136 (E.z v) + ((E.aux_sym_5734 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1)) +
      ((E.aux_sym_5734 : ℝ) + 1) * Real.log Hp := by
    have a : 0 ≤ ∑ v, h.aux_decl_136 (E.z v) := Finset.sum_nonneg fun v _ => h.aux_sym_5700 (E.fin v)
    have b : 0 ≤ Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1)) := Real.log_nonneg (by nlinarith)
    have c : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
    have : 0 ≤ ((E.aux_sym_5734 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1)) := mul_nonneg (by positivity) b
    have : 0 ≤ ((E.aux_sym_5734 : ℝ) + 1) * Real.log Hp := mul_nonneg (by positivity) c
    linarith
  have h_step_2030 : ((2 * E.aux_sym_5734 : ℕ) : ℝ) * AuxNs4978.aux_sym_1745 h c1 E Hp ≤ h.logSumDef_4 aux_sym_9065 E Hp := by
    unfold AuxNs4978.aux_sym_1745 AuxStruct6.logSumDef_4
    set X := ∑ v, h.aux_decl_136 (E.z v) + ((E.aux_sym_5734 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1)) +
      ((E.aux_sym_5734 : ℝ) + 1) * Real.log Hp
    have hc : 2 * c1 ≤ aux_sym_9065 := aux_sym_10160
    have hn : (0 : ℝ) ≤ ((E.aux_sym_5734 : ℝ) + 1) ^ 2 * X := mul_nonneg (by positivity) h_step_54353
    have hcast : ((2 * E.aux_sym_5734 : ℕ) : ℝ) = 2 * (E.aux_sym_5734 : ℝ) := by push_cast; ring
    rw [hcast]
    have h3 : 2 * (E.aux_sym_5734 : ℝ) * (c1 * ((E.aux_sym_5734 : ℝ) + 1) * X) ≤ 2 * c1 * (((E.aux_sym_5734 : ℝ) + 1) ^ 2 * X) := by
      have := mul_nonneg (mul_nonneg hc1 (by positivity : (0 : ℝ) ≤ (E.aux_sym_5734 : ℝ) + 1)) h_step_54353
      nlinarith
    calc 2 * (E.aux_sym_5734 : ℝ) * (c1 * ((E.aux_sym_5734 : ℝ) + 1) * X) ≤ 2 * c1 * (((E.aux_sym_5734 : ℝ) + 1) ^ 2 * X) := h3
      _ ≤ aux_sym_9065 * (((E.aux_sym_5734 : ℝ) + 1) ^ 2 * X) := mul_le_mul_of_nonneg_right hc hn
      _ = aux_sym_9065 * ((E.aux_sym_5734 : ℝ) + 1) ^ 2 * X := by ring
  have hP : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have e1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have e2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)
  refine ⟨AuxNs4978.aux_lem_23350 h E p hp, ?_, ?_⟩
  · rw [AuxNs4978.finset_sum_eq_lem_122 h E hP]
    refine le_trans ?_ h_step_2030
    calc ∑ j ∈ Finset.range (2 * E.aux_sym_5734), -h.auxDef_6549 ((E.aux_sym_228.aux_sym_347 ((p.1 : L), (p.2 : L))).step (E.aux_sym_5734 - j))
        ≤ ∑ _j ∈ Finset.range (2 * E.aux_sym_5734), AuxNs4978.aux_sym_1745 h c1 E Hp :=
          Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.2.1
      _ = ((2 * E.aux_sym_5734 : ℕ) : ℝ) * AuxNs4978.aux_sym_1745 h c1 E Hp := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · refine ⟨fun q => ∑ j ∈ Finset.range (2 * E.aux_sym_5734), ε j q,
      fun q => Finset.sum_nonneg fun j hj => (hε j (Finset.mem_range.1 hj)).1 q, fun s => ?_,
      fun q E' hE hq => ?_⟩
    · refine le_trans ?_ h_step_2030
      calc ∑ q ∈ s, (∑ j ∈ Finset.range (2 * E.aux_sym_5734), ε j q) * h.logCardDef_9 q
          = ∑ j ∈ Finset.range (2 * E.aux_sym_5734), ∑ q ∈ s, ε j q * h.logCardDef_9 q := by
            simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
        _ ≤ ∑ _j ∈ Finset.range (2 * E.aux_sym_5734), AuxNs4978.aux_sym_1745 h c1 E Hp :=
            Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.1 s
        _ = ((2 * E.aux_sym_5734 : ℕ) : ℝ) * AuxNs4978.aux_sym_1745 h c1 E Hp := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · refine le_trans (AuxNs4978.dist_finset_le_lem_14 h E p q E' hE hq) ?_
      have h_step_47396 : (0 : ℝ) ≤ 4 * E.aux_sym_5734 := by positivity
      refine mul_le_mul_of_nonneg_left ?_ h_step_47396
      exact Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.2.2 q E' hE hq

end AuxStruct6

end aux_sym_9833.Field
