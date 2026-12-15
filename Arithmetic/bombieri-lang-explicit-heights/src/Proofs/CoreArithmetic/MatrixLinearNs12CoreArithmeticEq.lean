module
public import Proofs.MatrixLinear.MatrixLinearNs12PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
open Filter Arithmetic2.V.MatrixLinearNs1664

namespace CoreArithmeticNs2636

theorem core_arithmetic_eq_of_prime_lem_20 (card_le_lem_860 : WittSubspaceNs188) (N : ℝ) (w : Option Nat.Primes) :
    matrixLinearDef_886 (norm_iff_lem w) N = w.elim N fun _ => 1 := by
  obtain ⟨zmodDef_48, hna, -⟩ := card_le_lem_860
  cases w with
  | some q => simp [matrixLinearDef_886, hna q]
  | none =>
    unfold matrixLinearDef_886
    split_ifs with h
    · have h2 := h 1 1
      simp only [zmodDef_48, padicNormAbsPrimeDef, Option.elim] at h2
      norm_num at h2
    · rfl

theorem exp_lt_of_prime_lem (𝒮 : MatrixLinearNs708) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : 0 < bound 𝒮 μ i w := by
  cases w <;> simp [bound, Real.exp_pos]

theorem abelian_heights_le_lem_230 (𝒮 : MatrixLinearNs708) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) :
    Real.log (bound 𝒮 μ i w) = w.elim (-μ * 𝒮.J i) fun _ => 0 := by
  cases w <;> simp [bound]

theorem log_sum_le_of_prime_lem_58 (card_le_lem_860 : WittSubspaceNs188) (𝒮 : MatrixLinearNs708) (a a' : Option Nat.Primes → ℝ) (μ N : ℝ) (n : ℕ)
    (i : ℕ) (z : ℚ) (hz : z ≠ 0) (ha : (Function.support fun w => Real.log (a w)).Finite)
    (ha' : (Function.support fun w => Real.log (a' w)).Finite)
    (h : ∀ w, 0 < a w ∧ 0 < a' w ∧ padicNormAbsPrimeDef w z * a w ≤ matrixLinearDef_886 (norm_iff_lem w) N * bound 𝒮 μ i w ^ n * a' w) :
    ∑ᶠ w, Real.log (a w) ≤ Real.log N + n * (-μ * 𝒮.J i) + ∑ᶠ w, Real.log (a' w) := by
  have h_eq_hyp_3012 := card_le_lem_860
  obtain ⟨zmodDef_48, -, mvpoly_poly_tot_deg_le_lem_206⟩ := card_le_lem_860
  obtain ⟨matrix_linear_eq_lem_13028, hz2, -⟩ := mvpoly_poly_tot_deg_le_lem_206 z hz
  classical
  set S : Finset (Option Nat.Primes) := insert none (ha.toFinset ∪ ha'.toFinset ∪ matrix_linear_eq_lem_13028.toFinset) with hS
  have sub : ∀ {g : Option Nat.Primes → ℝ} (hg : (Function.support g).Finite),
      (Function.support g) ⊆ ↑(hg.toFinset) := fun hg w hw => by simpa using hw
  have s1 : ha.toFinset ⊆ S :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have s2 : ha'.toFinset ⊆ S :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have witt_subspace_eq_lem_2272 : matrix_linear_eq_lem_13028.toFinset ⊆ S := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have e1 : ∑ᶠ w, Real.log (a w) = ∑ w ∈ S, Real.log (a w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha).trans (Finset.coe_subset.2 s1))
  have e2 : ∑ᶠ w, Real.log (a' w) = ∑ w ∈ S, Real.log (a' w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha').trans (Finset.coe_subset.2 s2))
  have matrix_linear_eq_lem_9940 : ∑ w ∈ S, Real.log (padicNormAbsPrimeDef w z) = 0 := by
    rw [← hz2]; exact (finsum_eq_sum_of_support_subset _ ((sub matrix_linear_eq_lem_13028).trans (Finset.coe_subset.2 witt_subspace_eq_lem_2272))).symm
  have hnone : none ∈ S := Finset.mem_insert_self _ _
  have matrix_linear_eq_lem_662 : ∑ w ∈ S, Real.log (matrixLinearDef_886 (norm_iff_lem w) N) = Real.log N := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [core_arithmetic_eq_of_prime_lem_20 h_eq_hyp_3012]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [core_arithmetic_eq_of_prime_lem_20 h_eq_hyp_3012]
  have matrix_linear_eq_lem_8308 : ∑ w ∈ S, (n : ℝ) * Real.log (bound 𝒮 μ i w) = n * (-μ * 𝒮.J i) := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [abelian_heights_le_lem_230]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [abelian_heights_le_lem_230]
  have loc : ∀ w, Real.log (padicNormAbsPrimeDef w z) + Real.log (a w) ≤
      Real.log (matrixLinearDef_886 (norm_iff_lem w) N) + n * Real.log (bound 𝒮 μ i w) + Real.log (a' w) := by
    intro w
    obtain ⟨h1, h2, h3⟩ := h w
    have hy : 0 < padicNormAbsPrimeDef w z := by rw [← zmodDef_48]; exact (norm_iff_lem w).pos hz
    have hb := exp_lt_of_prime_lem 𝒮 μ i w
    have hl : 0 < padicNormAbsPrimeDef w z * a w := mul_pos hy h1
    have hr := lt_of_lt_of_le hl h3
    have hs : matrixLinearDef_886 (norm_iff_lem w) N ≠ 0 := by
      intro h0; rw [h0] at hr; simp at hr
    have := Real.log_le_log hl h3
    rw [Real.log_mul hy.ne' h1.ne', Real.log_mul (mul_ne_zero hs (pow_ne_zero _ hb.ne')) h2.ne',
      Real.log_mul hs (pow_ne_zero _ hb.ne'), Real.log_pow] at this
    exact this
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ S) => loc w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308] at hsum
  rw [e1, e2]
  linarith

end CoreArithmeticNs2636

open CoreArithmeticNs2636 in
theorem core_arithmetic_eq_lem_12118 : IsMatrixLinearEqPred1938 := by
  intro values card_le_lem_860 𝒮 a a' x x' μ N n y hy hloc ha ha'
  have coeff_ne_zero_of_val_lem := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.1 y hy
  have matrix_eq_zero_lem_168 : ∀ᶠ i in (𝒮.U : Filter ℕ), 0 < 𝒮.J i := 𝒮.tendsto.eventually_gt_atTop 0
  have key : ∀ᶠ i in (𝒮.U : Filter ℕ), (∑ᶠ w, Real.log (a i w)) / 𝒮.J i ≤
      Real.log N / 𝒮.J i - n * μ + (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i := by
    filter_upwards [hloc, coeff_ne_zero_of_val_lem, matrix_eq_zero_lem_168] with i ⟨h1, h2, h3⟩ hi hJi
    have := log_sum_le_of_prime_lem_58 card_le_lem_860 𝒮 (a i) (a' i) μ N n i _ hi h1 h2 h3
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

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
