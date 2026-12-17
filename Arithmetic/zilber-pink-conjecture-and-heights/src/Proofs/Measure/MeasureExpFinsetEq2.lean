module
public import Mathlib
public import Proofs.Measure.MeasureZmodDistDefs4
public import Proofs.Finset.FinsetSum30
public import Proofs.Measure.MeasureEnnrealFinset2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory

noncomputable section
namespace aux_sym_9833.MeasureExpNs13

open aux_sym_9833.AuxNs38

theorem aux_eq_lem_7828 {g : aux_sym_9833.aux_sym_6503} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.aux_sym_2084 i) (hj : μ ∈ g.aux_sym_2084 j) :
    i = j := by
  have key : ∀ p q : ℕ, p < q → μ ∈ g.aux_sym_2084 p → μ ∈ g.aux_sym_2084 q → False := by
    intro p q hpq hp hq
    unfold aux_sym_6503.aux_sym_2084 at hp hq
    have hpq' : ((p : ℝ) + 1) ≤ q := by exact_mod_cast hpq
    have he : Real.exp (((p : ℝ) + 1) * g.η) ≤ Real.exp (q * g.η) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpq' g.fld_2681.le)
    have := mul_le_mul_of_nonneg_left he g.fld_2271.le
    linarith [hp.2, hq.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hi hj).elim
  · exact h
  · exact (key j i h hj hi).elim

theorem aux_le_lem_1923 (A a : ℕ) (x : ℝ) : 0 ≤ aux_sym_9833.aux_decl_55 A a x ∧ aux_sym_9833.aux_decl_55 A a x ≤ 1 := by
  unfold aux_sym_9833.aux_decl_55
  exact ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem aux_lt_lem_712 {B : ℕ} (hB : 2 ≤ B) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) {d : ℕ}
    (h : c < logFinsetSumDef_7 B y d) : d < aux_sym_217 B c y := by
  have h_step_9116 : d < aux_sym_10891 B := by
    by_contra hd
    rw [not_lt] at hd
    have h_step_24235 : (aux_sym_10891 B : ℝ) / 8 + 2 ≤ d := by
      have h12 : (12 : ℝ) ≤ aux_sym_10891 B := by
        unfold aux_sym_10891
        push_cast
        have : (2 : ℝ) ≤ B := by exact_mod_cast hB
        linarith
      have : (aux_sym_10891 B : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    rw [aux_eq_zero_lem_151 hy h_step_24235] at h
    linarith
  have hsub : Finset.range (d + 1) ⊆ (Finset.range (aux_sym_10891 B)).filter fun i => c < logFinsetSumDef_7 B y i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h.trans_le (aux_lem_4661 B y (by omega))⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  unfold aux_sym_217 aux_sym_10931
  exact lt_of_lt_of_le (Nat.lt_succ_self d) (hcard.trans (le_max_right _ _))

theorem aux_lt_lem_1019 {B : ℕ} {c y : ℝ} {d : ℕ} (hd : 1 ≤ d) (h : d < aux_sym_217 B c y) :
    c < logFinsetSumDef_7 B y d := by
  by_contra hW
  rw [not_lt] at hW
  have hsub : ((Finset.range (aux_sym_10891 B)).filter fun i => c < logFinsetSumDef_7 B y i) ⊆ Finset.range d := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_range]
    by_contra aux_sym_8526
    rw [not_lt] at aux_sym_8526
    have := aux_lem_4661 B y aux_sym_8526
    linarith [hi.2]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  unfold aux_sym_217 aux_sym_10931 at h
  rcases le_total 1 (((Finset.range (aux_sym_10891 B)).filter fun i => c < logFinsetSumDef_7 B y i).card) with h1 | h1
  · rw [max_eq_right h1] at h
    omega
  · rw [max_eq_left h1] at h
    omega

end aux_sym_9833.MeasureExpNs13
