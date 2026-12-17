module
public import Proofs.Derivation.DerivationMatrixDet3
import Proofs.Topology.TendstoEventuallyNhdsEq3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_66
open aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.aux_sym_66

private theorem lt_of_option_lem_7 (Λ : ℝ) (w : Option Nat.Primes) : 0 < bound Λ w := by
  cases w <;> simp [bound, Real.exp_pos]

private theorem log_eq_of_option_lem (Λ : ℝ) (w : Option Nat.Primes) :
    Real.log (bound Λ w) = w.elim Λ fun _ => 0 := by
  cases w <;> simp [bound]

private theorem log_sum_le_of_option_lem (aux_sym_7738 : AuxNs1230) (a a' : Option Nat.Primes → ℝ) (Λ N : ℝ) (n : ℕ)
    (z : ℚ) (hz : z ≠ 0) (ha : (Function.support fun w => Real.log (a w)).Finite)
    (ha' : (Function.support fun w => Real.log (a' w)).Finite)
    (h : ∀ w, 0 < a w ∧ 0 < a' w ∧
      aux_sym_5179 w z * a w ≤ aux_decl_754 (aux_sym_195 w) N * bound Λ w ^ n * a' w) :
    ∑ᶠ w, Real.log (a w) ≤ Real.log N + n * Λ + ∑ᶠ w, Real.log (a' w) := by
  have h_step_17281 := aux_sym_7738
  obtain ⟨aux_sym_1515, -, aux_sym_8200⟩ := aux_sym_7738
  obtain ⟨aux_sym_10234, hz2, -⟩ := aux_sym_8200 z hz
  classical
  set S : Finset (Option Nat.Primes) :=
    insert none (ha.toFinset ∪ ha'.toFinset ∪ aux_sym_10234.toFinset) with hS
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
    rw [← hz2]
    exact (finsum_eq_sum_of_support_subset _ ((sub aux_sym_10234).trans (Finset.coe_subset.2 aux_sym_7098))).symm
  have hnone : none ∈ S := Finset.mem_insert_self _ _
  have aux_sym_755 : ∑ w ∈ S, Real.log (aux_decl_754 (aux_sym_195 w) N) = Real.log N := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [AuxNs4503.eq_of_option_lem_18 h_step_17281]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [AuxNs4503.eq_of_option_lem_18 h_step_17281]
  have aux_sym_6595 : ∑ w ∈ S, (n : ℝ) * Real.log (bound Λ w) = n * Λ := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [log_eq_of_option_lem]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [log_eq_of_option_lem]
  have loc : ∀ w, Real.log (aux_sym_5179 w z) + Real.log (a w) ≤
      Real.log (aux_decl_754 (aux_sym_195 w) N) + n * Real.log (bound Λ w) + Real.log (a' w) := by
    intro w
    obtain ⟨h1, h2, h3⟩ := h w
    have hy : 0 < aux_sym_5179 w z := by rw [← aux_sym_1515]; exact (aux_sym_195 w).pos hz
    have hb := lt_of_option_lem_7 Λ w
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

theorem aux_lem_16288 : auxDef_13678 := by
  intro aux_sym_7738 a a' Λ N n y hy ha ha' h
  have key := log_sum_le_of_option_lem aux_sym_7738 a a' Λ N n y hy ha ha' h
  have hN : 0 < N := by
    obtain ⟨h1, h2, h3⟩ := h none
    have hy0 : 0 < aux_sym_5179 none y := by rw [← aux_sym_7738.1]; exact (aux_sym_195 none).pos hy
    have hr := lt_of_lt_of_le (mul_pos hy0 h1) h3
    rw [AuxNs4503.eq_of_option_lem_18 aux_sym_7738] at hr
    have hb := lt_of_option_lem_7 Λ none
    by_contra hN
    replace hN := not_lt.mp hN
    have : N * bound Λ none ^ n * a' none ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hN (pow_pos hb n).le) h2.le
    simp only [Option.elim] at hr
    linarith
  have aux_sym_5417 := Real.log_le_sub_one_of_pos hN
  linarith

end aux_sym_5167.V.AuxNs1934.aux_sym_66
