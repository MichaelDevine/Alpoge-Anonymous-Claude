import Proofs.MvPolynomial.MvpolyPrimeLog3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable [AuxNs32]

namespace AuxNs2501

theorem aux_eq_zero_lem_2130 : aux_sym_17 0 = 0 := by simp [aux_sym_17]

theorem log_le_lem_481 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    aux_sym_17 (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have h_step_13424 : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have aux_sym_5417 : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : aux_sym_17 (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith

theorem aux_sym_3465 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (hL : AuxNs6177 ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ AuxNs32.sz k ∧ 2 / (AuxNs32.sz k : ℝ) ≤ aux_sym_2158 k / k ∧ aux_sym_2158 k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((aux_sym_9892 (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤ aux_sym_2158 k / k * AuxNs32.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_9068 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : aux_sym_2158 k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold aux_sym_2158; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h_step_43846 : 24 * (k:ℝ) ^ 3 ≤ AuxNs32.sz k := by exact_mod_cast (show 24 * k ^ 3 ≤ AuxNs32.sz k by have := AuxNs32.aux_sym_7269 k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

theorem aux_decl_275 {t R J : ℝ} (aux_sym_5952 : 0 ≤ J) (ht : 1 / R ≤ t) : aux_sym_17 0 ≤ (t - 1 / R) * J := by
  rw [aux_eq_zero_lem_2130]; exact mul_nonneg (by linarith) aux_sym_5952

theorem aux_decl_362 {a τ t e R J : ℝ} (aux_sym_5952 : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) aux_sym_5952
  linarith

theorem aux_decl_67 {a t R J : ℝ} (ht : t = 1) (aux_sym_5952 : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 aux_sym_5952
  nlinarith

theorem aux_le_lem_567 {a t R J : ℝ} (ht : t = 1) (aux_sym_5952 : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 aux_sym_5952
  nlinarith

theorem aux_decl_396 {a L t τ e R J : ℝ} (ha : a ≤ L) (hL : L + 2 ≤ e * R) (ht : τ + e ≤ t) (hτ : 0 ≤ τ)
    (he : 2 / R ≤ e) (hR : 0 < R) (h_step_31368 : R ≤ J) : a ≤ (t - 1 / R) * J := by
  have hr : 0 < 1 / R := by positivity
  have h2 : 2 * (1 / R) ≤ e := by rw [show 2 * (1 / R) = 2 / R by ring]; exact he
  have h1 : 0 ≤ e - 1 / R := by linarith
  have h3 : (e - 1 / R) * R ≤ (t - 1 / R) * J := mul_le_mul (by linarith) h_step_31368 hR.le (by linarith)
  have h4 : (e - 1 / R) * R = e * R - 1 := by rw [sub_mul, one_div, inv_mul_cancel₀ hR.ne']
  linarith

theorem aux_sym_6438 {a t L Q' R J e : ℝ} (ht : t = 1) (ha : a ≤ J / Q' + L) (hQ' : R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (h_step_31368 : R ≤ J) : a ≤ (t - 1 / R) * J := by
  subst ht
  have h_step_8789 : 0 < R := by linarith
  have h_step_35628 : 0 ≤ J := by linarith
  have h1 : J / Q' ≤ J / R := div_le_div_of_nonneg_left h_step_35628 h_step_8789 hQ'
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left h_step_35628 (by norm_num) hR
  have h3 : e * R ≤ R / 12 := by nlinarith
  have h4 : (1 - 1 / R) * J = J - J / R := by ring
  rw [h4]; linarith

theorem aux_decl_149 {Q J : ℝ} (aux_sym_5952 : 0 ≤ J) : Q * aux_sym_17 0 ≤ J := by rw [aux_eq_zero_lem_2130, mul_zero]; exact aux_sym_5952

theorem aux_decl_399 {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (aux_sym_5952 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith

theorem aux_decl_131 {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (aux_sym_5952 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h_step_8789 : 0 < R := by linarith
  have h_step_35628 : 0 ≤ J := by nlinarith
  have h_step_23059 : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ h_step_23059 h_step_8789]; nlinarith
  have h_step_48525 : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 h_step_35628
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left h_step_35628 (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have aux_sym_10106 : Q * R ≤ J := by nlinarith
  nlinarith

end AuxNs2501

end aux_sym_5167.aux_sym_10514.AuxNs3032
