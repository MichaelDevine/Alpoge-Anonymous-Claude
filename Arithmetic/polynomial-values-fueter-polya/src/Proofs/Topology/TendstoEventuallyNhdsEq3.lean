module
public import Proofs.Derivation.DerivationMatrixDet20

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.aux_sym_66
open Filter aux_sym_5167.V.aux_sym_6479

namespace AuxNs4503

theorem eq_of_option_lem_18 (aux_sym_7738 : AuxNs1230) (N : ℝ) (w : Option Nat.Primes) :
    aux_decl_754 (aux_sym_195 w) N = w.elim N fun _ => 1 := by
  obtain ⟨aux_sym_1515, hna, -⟩ := aux_sym_7738
  cases w with
  | some q => simp [aux_decl_754, hna q]
  | none =>
    unfold aux_decl_754
    split_ifs with h
    · have h2 := h 1 1
      simp only [aux_sym_1515, aux_sym_5179, Option.elim] at h2
      norm_num at h2
    · rfl

theorem lt_of_option_lem_6 (𝒮 : AuxNs1802) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : 0 < bound 𝒮 μ i w := by
  cases w <;> simp [bound, Real.exp_pos]

theorem log_lem_12 (𝒮 : AuxNs1802) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) :
    Real.log (bound 𝒮 μ i w) = w.elim (-μ * 𝒮.J i) fun _ => 0 := by
  cases w <;> simp [bound]

theorem log_sum_le_lem_75 (aux_sym_7738 : AuxNs1230) (𝒮 : AuxNs1802) (a a' : Option Nat.Primes → ℝ) (μ N : ℝ) (n : ℕ)
    (i : ℕ) (z : ℚ) (hz : z ≠ 0) (ha : (Function.support fun w => Real.log (a w)).Finite)
    (ha' : (Function.support fun w => Real.log (a' w)).Finite)
    (h : ∀ w, 0 < a w ∧ 0 < a' w ∧ aux_sym_5179 w z * a w ≤ aux_decl_754 (aux_sym_195 w) N * bound 𝒮 μ i w ^ n * a' w) :
    ∑ᶠ w, Real.log (a w) ≤ Real.log N + n * (-μ * 𝒮.J i) + ∑ᶠ w, Real.log (a' w) := by
  have h_step_17281 := aux_sym_7738
  obtain ⟨aux_sym_1515, -, aux_sym_8200⟩ := aux_sym_7738
  obtain ⟨aux_sym_10234, hz2, -⟩ := aux_sym_8200 z hz
  classical
  set S : Finset (Option Nat.Primes) := insert none (ha.toFinset ∪ ha'.toFinset ∪ aux_sym_10234.toFinset) with hS
  have sub : ∀ {g : Option Nat.Primes → ℝ} (hg : (Function.support g).Finite),
      (Function.support g) ⊆ ↑(hg.toFinset) := fun hg w hw => by simpa using hw
  have s1 : ha.toFinset ⊆ S :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have s2 : ha'.toFinset ⊆ S :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have aux_sym_7098 : aux_sym_10234.toFinset ⊆ S := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have e1 : ∑ᶠ w, Real.log (a w) = ∑ w ∈ S, Real.log (a w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha).trans (Finset.coe_subset.2 s1))
  have e2 : ∑ᶠ w, Real.log (a' w) = ∑ w ∈ S, Real.log (a' w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha').trans (Finset.coe_subset.2 s2))
  have aux_sym_7858 : ∑ w ∈ S, Real.log (aux_sym_5179 w z) = 0 := by
    rw [← hz2]; exact (finsum_eq_sum_of_support_subset _ ((sub aux_sym_10234).trans (Finset.coe_subset.2 aux_sym_7098))).symm
  have hnone : none ∈ S := Finset.mem_insert_self _ _
  have aux_sym_755 : ∑ w ∈ S, Real.log (aux_decl_754 (aux_sym_195 w) N) = Real.log N := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [eq_of_option_lem_18 h_step_17281]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [eq_of_option_lem_18 h_step_17281]
  have aux_sym_6595 : ∑ w ∈ S, (n : ℝ) * Real.log (bound 𝒮 μ i w) = n * (-μ * 𝒮.J i) := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [log_lem_12]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [log_lem_12]
  have loc : ∀ w, Real.log (aux_sym_5179 w z) + Real.log (a w) ≤
      Real.log (aux_decl_754 (aux_sym_195 w) N) + n * Real.log (bound 𝒮 μ i w) + Real.log (a' w) := by
    intro w
    obtain ⟨h1, h2, h3⟩ := h w
    have hy : 0 < aux_sym_5179 w z := by rw [← aux_sym_1515]; exact (aux_sym_195 w).pos hz
    have hb := lt_of_option_lem_6 𝒮 μ i w
    have hl : 0 < aux_sym_5179 w z * a w := mul_pos hy h1
    have hr := lt_of_lt_of_le hl h3
    have hs : aux_decl_754 (aux_sym_195 w) N ≠ 0 := by
      intro h0; rw [h0] at hr; simp at hr
    have := Real.log_le_log hl h3
    rw [Real.log_mul hy.ne' h1.ne', Real.log_mul (mul_ne_zero hs (pow_ne_zero _ hb.ne')) h2.ne',
      Real.log_mul hs (pow_ne_zero _ hb.ne'), Real.log_pow] at this
    exact this
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ S) => loc w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, aux_sym_7858, aux_sym_755, aux_sym_6595] at hsum
  rw [e1, e2]
  linarith

end AuxNs4503

open AuxNs4503 in
theorem aux_lem_15703 : auxDef_13678 := by
  intro values aux_sym_7738 𝒮 a a' x x' μ N n y hy hloc ha ha'
  have aux_sym_8036 := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.1 y hy
  have aux_sym_5952 : ∀ᶠ i in (𝒮.U : Filter ℕ), 0 < 𝒮.J i := 𝒮.tendsto.eventually_gt_atTop 0
  have key : ∀ᶠ i in (𝒮.U : Filter ℕ), (∑ᶠ w, Real.log (a i w)) / 𝒮.J i ≤
      Real.log N / 𝒮.J i - n * μ + (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i := by
    filter_upwards [hloc, aux_sym_8036, aux_sym_5952] with i ⟨h1, h2, h3⟩ hi hJi
    have := log_sum_le_lem_75 aux_sym_7738 𝒮 (a i) (a' i) μ N n i _ hi h1 h2 h3
    have e : Real.log N / 𝒮.J i - n * μ + (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i =
        (Real.log N + n * (-μ * 𝒮.J i) + ∑ᶠ w, Real.log (a' i w)) / 𝒮.J i := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right this hJi.le
  have hlim : Tendsto (fun i => Real.log N / 𝒮.J i - n * μ + (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i)
      (𝒮.U : Filter ℕ) (nhds (0 - n * μ + x')) :=
    ((tendsto_const_nhds.div_atTop 𝒮.tendsto).sub tendsto_const_nhds).add ha'
  have := le_of_tendsto_of_tendsto ha hlim key
  linarith

end aux_sym_5167.V.aux_sym_6479.aux_sym_66
