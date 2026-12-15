module
public import Proofs.WittSubspace.IsValidWittAuxiliaryPolyWittSubspaceNs514
public import Foundations.TensorSpectrum.WittJetPolynomialsProdEqSumPart2

@[expose] public section

noncomputable section
open scoped ENNReal

namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.CoreArithmeticNs950

theorem sum_eq_lem_38 {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype b (fun i c => c • w i) (fun _ => zero_smul _ _)]
  simp only [smul_eq_mul]

theorem prod_eq_of_sum_lem_26 {σ : Type} [Fintype σ] (x : ℝ≥0∞) (w : σ → ℕ) :
    ∑' b : σ →₀ ℕ, x ^ Finsupp.weight w b = ∏ v, (1 - x ^ w v)⁻¹ := by
  rw [← WittJetPolynomials.prod_eq_of_sum_lem_6, ← (Finsupp.equivFunOnFinite (α := σ) (M := ℕ)).symm.tsum_eq]
  refine tsum_congr fun a => ?_
  rw [sum_eq_lem_38, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finsupp.coe_equivFunOnFinite_symm, ← pow_mul, mul_comm]

theorem prod_lt_lem_22 {M : Type} [CommMonoid M] {s n : ℕ} (i : Fin s) (h : ℕ → M) :
    ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then h v.2 else 1) =
      ∏ j ∈ Finset.range n, h j := by
  rw [Fintype.prod_prod_type, Finset.prod_eq_single i (fun i' _ hi' => by simp [hi']) (by simp),
    Fin.prod_univ_castSucc]
  simpa using Fin.prod_univ_eq_prod_range h n

theorem prime_abs_sum_le_lem_4 {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : ∑ j ∈ Finset.range n, p ^ (j + 1) ≤ 2 * p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ p n]
    nlinarith [Nat.mul_le_mul_left (p ^ n) hp]

theorem core_arithmetic_prop_of_prime_lem_56 (p : ℕ) [Fact p.Prime] {s m l y : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1)
    (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ y * sumDef_180 p (m := m) x (fun b => Finsupp.weight (wittSubspaceDef_192 p i) b + y * p ^ m < l * p ^ m) ≤
      2 ^ l * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (fun v => wittMvpolyPolyDef_78 p v + wittSubspaceDef_192 p i v) b := by
  unfold sumDef_180
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs with h
  · have hw : Finsupp.weight (fun v => wittMvpolyPolyDef_78 p v + wittSubspaceDef_192 p i v) b =
        Finsupp.weight (wittMvpolyPolyDef_78 p) b + Finsupp.weight (wittSubspaceDef_192 p i) b := by
      simp only [sum_eq_lem_38, mul_add, Finset.sum_add_distrib]
    have h_ne_zero_hyp_236 : (2 : ℝ≥0∞) ^ l ≠ 0 := pow_ne_zero _ two_ne_zero
    have h_ne_hyp_254 : (2 : ℝ≥0∞) ^ l ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have h_step_hyp_55360 : (2 : ℝ≥0∞) ^ y ≠ 0 := pow_ne_zero _ two_ne_zero
    have h_ne_hyp_396 : (2 : ℝ≥0∞) ^ y ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : ((2 : ℝ≥0∞) ^ l)⁻¹ ≤ x ^ Finsupp.weight (wittSubspaceDef_192 p i) b * ((2 : ℝ≥0∞) ^ y)⁻¹ := by
      calc ((2 : ℝ≥0∞) ^ l)⁻¹ = x ^ (l * p ^ m) := by
            rw [mul_comm, pow_mul, hx, ENNReal.inv_pow]
        _ ≤ x ^ (Finsupp.weight (wittSubspaceDef_192 p i) b + y * p ^ m) := pow_le_pow_of_le_one zero_le hx1 h.le
        _ = x ^ Finsupp.weight (wittSubspaceDef_192 p i) b * ((2 : ℝ≥0∞) ^ y)⁻¹ := by
            rw [pow_add, mul_comm y, pow_mul, hx, ENNReal.inv_pow]
    have key : (2 : ℝ≥0∞) ^ y ≤ 2 ^ l * x ^ Finsupp.weight (wittSubspaceDef_192 p i) b := by
      calc (2 : ℝ≥0∞) ^ y = 2 ^ y * (2 ^ l * (2 ^ l)⁻¹) := by
            rw [ENNReal.mul_inv_cancel h_ne_zero_hyp_236 h_ne_hyp_254, mul_one]
        _ ≤ 2 ^ y * (2 ^ l * (x ^ Finsupp.weight (wittSubspaceDef_192 p i) b * (2 ^ y)⁻¹)) := by gcongr
        _ = 2 ^ l * x ^ Finsupp.weight (wittSubspaceDef_192 p i) b * (2 ^ y * (2 ^ y)⁻¹) := by ring
        _ = 2 ^ l * x ^ Finsupp.weight (wittSubspaceDef_192 p i) b := by rw [ENNReal.mul_inv_cancel h_step_hyp_55360 h_ne_hyp_396, mul_one]
    rw [hw, pow_add]
    calc (2 : ℝ≥0∞) ^ y * x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b
        ≤ 2 ^ l * x ^ Finsupp.weight (wittSubspaceDef_192 p i) b * x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b := by gcongr
      _ = 2 ^ l * (x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b * x ^ Finsupp.weight (wittSubspaceDef_192 p i) b) := by ring
  · simp

theorem core_arithmetic_prop_of_prime_sum_lem_4 (p : ℕ) [Fact p.Prime] {s m : ℕ} (hm : 0 < m) (hmp : 2 * m ≤ p) {x : ℝ≥0∞}
    (hx1 : x < 1) (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    (m : ℝ≥0∞) * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (fun v => wittMvpolyPolyDef_78 p v + wittSubspaceDef_192 p i v) b ≤
      2 * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b := by
  rw [prod_eq_of_sum_lem_26, prod_eq_of_sum_lem_26]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hp : 0 < p := by omega
  have hf : ∀ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 2 : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) else 1) *
        (1 - x ^ (wittMvpolyPolyDef_78 p v + wittSubspaceDef_192 p i v))⁻¹ ≤
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) *
        (1 - x ^ wittMvpolyPolyDef_78 p v)⁻¹ := by
    intro v
    by_cases h : v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1
    · have hD : wittSubspaceDef_192 p i v = p ^ ((v.2 : ℕ) + 1) := if_pos h.1
      have hW : wittMvpolyPolyDef_78 p v = ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) := rfl
      have hq : 0 < p ^ ((v.2 : ℕ) + 1) := pow_pos hp _
      have hg := WittJetPolynomials.polynomial_rings_le_lem_1228 hx1 (α := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        (β := ((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) (Nat.mul_pos (Nat.succ_pos _) hq)
        (Nat.mul_pos (Nat.succ_pos _) hq)
      rw [if_pos h, if_pos h, hD, hW, show ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) + p ^ ((v.2 : ℕ) + 1) =
        ((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1) by ring]
      push_cast at hg ⊢
      have hp0 : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
      have matrix_linear_exists_lem_288 : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
      rw [← ENNReal.mul_le_mul_iff_right hp0 matrix_linear_exists_lem_288]
      convert hg using 1 <;> ring
    · rw [if_neg h, if_neg h, one_mul, one_mul]
      exact ENNReal.inv_le_inv.2
        (tsub_le_tsub_left (pow_le_pow_of_le_one zero_le hx1.le (Nat.le_add_right _ _)) 1)
  have hfac : ∀ k : ℕ, ∏ j ∈ Finset.range k, (j + 2) = (k + 1).factorial := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]; ring
  set E := ∑ j ∈ Finset.range n, (j + 2) * p ^ (j + 1) with h_step_hyp_46612
  have hA : ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 2 : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) else 1) =
      ((n + 1).factorial : ℝ≥0∞) * x ^ E := by
    rw [prod_lt_lem_22 i (fun j => ((j + 2 : ℕ) : ℝ≥0∞) * x ^ ((j + 2) * p ^ (j + 1)))]
    beta_reduce
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod, hfac]
  have hC : ∏ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) =
      (n.factorial : ℝ≥0∞) := by
    rw [prod_lt_lem_22 i (fun j => ((j + 1 : ℕ) : ℝ≥0∞))]
    beta_reduce
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have mvpoly_poly_tot_deg_le_lem_206 := Finset.prod_le_prod (fun v (_ : v ∈ Finset.univ) => hf v)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hA, hC] at mvpoly_poly_tot_deg_le_lem_206
  have hE : E ≤ p ^ (n + 1) := by
    calc E ≤ ∑ j ∈ Finset.range n, (n + 1) * p ^ (j + 1) :=
          Finset.sum_le_sum fun j hj => Nat.mul_le_mul_right _ (by simp at hj; omega)
      _ = (n + 1) * ∑ j ∈ Finset.range n, p ^ (j + 1) := by rw [Finset.mul_sum]
      _ ≤ (n + 1) * (2 * p ^ n) := Nat.mul_le_mul_left _ (prime_abs_sum_le_lem_4 (by omega) n)
      _ = 2 * (n + 1) * p ^ n := by ring
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hmp
      _ = p ^ (n + 1) := by ring
  have hXE : (2⁻¹ : ℝ≥0∞) ≤ x ^ E := by
    rw [← hx]; exact pow_le_pow_of_le_one zero_le hx1.le hE
  have hF0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [← ENNReal.mul_le_mul_iff_right hF0 (ENNReal.natCast_ne_top n.factorial)]
  calc _ = ((n + 1).factorial : ℝ≥0∞) * ∏ v : Fin s × Fin (n + 1), (1 - x ^ (wittMvpolyPolyDef_78 p v + wittSubspaceDef_192 p i v))⁻¹ := by
        rw [Nat.factorial_succ]; push_cast; ring
    _ = 2 * (2⁻¹ * (((n + 1).factorial : ℝ≥0∞) *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (wittMvpolyPolyDef_78 p v + wittSubspaceDef_192 p i v))⁻¹)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (x ^ E * (((n + 1).factorial : ℝ≥0∞) *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (wittMvpolyPolyDef_78 p v + wittSubspaceDef_192 p i v))⁻¹)) := by gcongr
    _ = 2 * (((n + 1).factorial : ℝ≥0∞) * x ^ E *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (wittMvpolyPolyDef_78 p v + wittSubspaceDef_192 p i v))⁻¹) := by ring
    _ ≤ 2 * ((n.factorial : ℝ≥0∞) * ∏ v : Fin s × Fin (n + 1), (1 - x ^ wittMvpolyPolyDef_78 p v)⁻¹) :=
        by first | (gcongr; done) | (gcongr; exact mvpoly_poly_tot_deg_le_lem_206)
    _ = _ := by ring

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.CoreArithmeticNs950

open Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.CoreArithmeticNs950 in
theorem Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.prime_eq_lem_168 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.CoreArithmeticNs950 p := by
  intro p _
  unfold Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.CoreArithmeticNs950
  intro s l x hp _ hx1 hx i y
  have h1 := core_arithmetic_prop_of_prime_lem_56 p (l := l) (y := y) hx1.le hx i
  have h2 := core_arithmetic_prop_of_prime_sum_lem_4 p (Nat.two_pow_pos l) hp hx1 hx i
  have h3 : Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) =
      ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ, x ^ Finsupp.weight (Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.wittMvpolyPolyDef_78 p) b := by
    simp [Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.sumDef_180]
  rw [h3]
  refine h1.trans ?_
  rw [show (2 : ℝ≥0∞) ^ l = ((2 ^ l : ℕ) : ℝ≥0∞) by norm_num]
  exact h2
