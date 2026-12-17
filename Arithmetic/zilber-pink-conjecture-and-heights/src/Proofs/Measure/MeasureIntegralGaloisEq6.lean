module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Galois.GaloisNumberFieldMatrix42
public import Proofs.Measure.MeasureIntegrableIntegralLe35

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field.AuxNs4978
open aux_sym_4249 aux_sym_10020 AuxNs355

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem finset_sum_eq_lem_122 {k : ℕ} (E : h.AuxNs4061 k) {p : L × L} (hp : p ≠ 0) :
    h.aux_decl_136 (E.aux_sym_228.aux_sym_347 p) = ∑ j ∈ Finset.range (2 * E.aux_sym_5734), -h.auxDef_6549 ((E.aux_sym_228.aux_sym_347 p).step (E.aux_sym_5734 - j)) := by
  classical
  haveI : Infinite L := inferInstance
  obtain ⟨hc, htop, hbot⟩ := aux_sym_10033.AuxStruct29.aux_lem_3719 E.toAuxStruct29 hp
  set y := E.aux_sym_228.aux_sym_347 p with hy
  set R := E.aux_sym_5734 with hR
  have h0 : h.auxDef_6549 (⊤ : h.W.M.Sub Unit) = 0 := Ext.aux_eq_zero_lem_958 h.toExt
  have h1 : h.auxDef_6549 (⊥ : h.W.M.Sub Unit) = 0 := Ext.aux_eq_zero_lem_1971 h.toExt
  have h_step_5657 : (Finset.range (2 * R)).image (fun j : ℕ => (R : ℤ) - j) = Finset.Ioc (-(R : ℤ)) R := by
    ext n
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro hn
      exact ⟨(R - n).toNat, by omega, by omega⟩
  have hsum : ∑ j ∈ Finset.range (2 * R), -h.auxDef_6549 (y.step (R - j)) =
      ∑ n ∈ Finset.Ioc (-(R : ℤ)) R, -h.auxDef_6549 (y.step n) := by
    rw [← h_step_5657, Finset.sum_image (fun i _ j _ hij => by simpa using hij)]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rfl
  rw [hsum]
  have aux_sym_2202 : ∀ a : ℝ, h.auxDef_6549 (y.step a) = ∑ n ∈ Finset.Ioc (-(R : ℤ)) R,
      (Set.Ioc ((n : ℝ) - 1) n).indicator (fun _ => h.auxDef_6549 (y.step n)) a := by
    intro a
    have hind : ∀ n : ℤ, (Set.Ioc ((n : ℝ) - 1) n).indicator (fun _ => h.auxDef_6549 (y.step n)) a =
        if ⌈a⌉ = n then h.auxDef_6549 (y.step a) else 0 := by
      intro n
      by_cases hn : ⌈a⌉ = n
      · have hmem : a ∈ Set.Ioc ((n : ℝ) - 1) n := by
          rw [← hn]
          exact ⟨by linarith [Int.ceil_lt_add_one a], Int.le_ceil a⟩
        rw [Set.indicator_of_mem hmem, if_pos hn, hc a, hn]
      · have hmem : a ∉ Set.Ioc ((n : ℝ) - 1) n := by
          rintro ⟨h_step_48525, h2'⟩
          exact hn ((Int.ceil_eq_iff).2 ⟨by linarith, h2'⟩)
        rw [Set.indicator_of_notMem hmem, if_neg hn]
    rw [Finset.sum_congr rfl (fun n _ => hind n),
      Finset.sum_ite_eq (Finset.Ioc (-(R : ℤ)) R) ⌈a⌉ (fun _ => h.auxDef_6549 (y.step a))]
    by_cases aux_sym_7472 : ⌈a⌉ ∈ Finset.Ioc (-(R : ℤ)) R
    · rw [if_pos aux_sym_7472]
    · rw [if_neg aux_sym_7472]
      rw [Finset.mem_Ioc] at aux_sym_7472
      rcases not_and_or.1 aux_sym_7472 with hlo | hhi
      · have hle : a ≤ -(R : ℝ) := by
          have : ⌈a⌉ ≤ -(R : ℤ) := not_lt.1 hlo
          have : (⌈a⌉ : ℝ) ≤ -(R : ℝ) := by exact_mod_cast this
          linarith [Int.le_ceil a]
        have : y.step a = ⊤ := top_unique (htop ▸ y.anti hle)
        rw [this, h0]
      · have aux_sym_1561 : (R : ℝ) + 1 ≤ (⌈a⌉ : ℝ) := by
          have : (R : ℤ) + 1 ≤ ⌈a⌉ := by omega
          exact_mod_cast this
        have : y.step a = ⊥ := by
          rw [hc a]
          exact bot_unique (hbot ▸ y.anti aux_sym_1561)
        rw [this, h1]
  rw [show h.aux_decl_136 y = -∫ a, h.auxDef_6549 (y.step a) from rfl]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall aux_sym_2202)]
  rw [MeasureTheory.integral_finset_sum _ (fun n _ =>
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).2
      (MeasureTheory.integrableOn_const (by simp)))]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioc]
  simp

end aux_sym_9833.Field.AuxNs4978
