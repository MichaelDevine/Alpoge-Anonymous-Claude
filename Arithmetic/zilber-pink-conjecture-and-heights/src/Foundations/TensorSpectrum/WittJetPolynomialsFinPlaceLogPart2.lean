module
public import Foundations.TensorSpectrum.WittJetPolynomialsProdLe162Part2

@[expose] public section

noncomputable section
namespace WittJetPolynomials
open MvPolynomial
open scoped Polynomial ENNReal

namespace Count2

lemma fin_place_log_sum_exists_lem_2 {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) {A B : CombinatoricsGraphNs4 n m → Prop}
    (h : ∀ a, A a → B a) : mass_2 x w A ≤ mass_2 x w B := by
  unfold mass_2
  exact ENNReal.tsum_le_tsum fun a => by split_ifs with h1 h2 <;> simp_all
lemma witt_subspace_prop_lem_2 {a b : ℝ≥0∞} (k : ℕ) (h : 2 ^ k * a ≤ 2 ^ k * b) : a ≤ b :=
  (ENNReal.mul_le_mul_iff_right (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).1 h
lemma matrix_linear_exists_lem_1410 {n m p : ℕ} (hp : 0 < p) {x : ℝ≥0∞} (hx : x < 1) :
    mass_2 (n := n) (m := m) x (wittSubspaceDef_598 p) (fun _ => True) ≠ 0 ∧
    mass_2 (n := n) (m := m) x (wittSubspaceDef_598 p) (fun _ => True) ≠ ⊤ := by
  rw [polynomial_rings_prop_lem_188]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ => ENNReal.inv_ne_zero.2
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self), ENNReal.prod_ne_top fun v _ =>
    ENNReal.inv_ne_top.2 (tsub_pos_of_lt (pow_lt_one₀ (by positivity) hx ?_)).ne'⟩
  simp [wittSubspaceDef_598, hp.ne']
lemma sum_eq_lem_1284 (n : ℕ) : ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i) = 2 ^ n := by
  simpa [Finset.prod_pow_eq_pow_sum, ENNReal.one_sub_inv_two] using
    prod_eq_of_sum_lem_6 fun _ : Fin n => (2⁻¹ : ℝ≥0∞)
end Count2

open WittJetPolynomials.Count2 in
theorem count_2 (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ p : ℕ, 0 < p → ∀ T : ℕ,
    (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
      (q : ℝ≥0∞) * (∑ i : Fin n, mass_2 (m := m) x (wittSubspaceDef_598 p) (fun a => a.wt (wittSubspaceDef_654 p i) < l * T)
        + ∑ i : Fin n, mass_2 (m := m) x (wittSubspaceDef_598 p) (fun a => (l + c) * T < a.wt (wittSubspaceDef_654 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, mass_2 (m := m) x (wittSubspaceDef_308 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (wittSubspaceDef_1018 p i0)))
      < mass_2 (n := n) (m := m) x (wittSubspaceDef_598 p) (fun _ => True) := by
  obtain ⟨k, hk⟩ : ∃ k, 10 * n * q ≤ 2 ^ k := ⟨_, (Nat.lt_two_pow_self (n := 10 * n * q)).le⟩
  obtain ⟨r, hr⟩ : ∃ r, r = k + (k + 2) * n + 1 := ⟨_, rfl⟩
  refine ⟨k + 1 + 2 * r, fun l => ?_⟩
  obtain ⟨h, h_step_hyp_26740, h_log_height_hyp⟩ : ∃ h, l + k ≤ 2 * h ∧ 2 * h ≤ l + k + 1 :=
    ⟨(l + k + 1) / 2, by omega, by omega⟩
  have h4 : 4 ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = 4 ^ h :=
    ⟨4 ^ h - 1, Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))⟩
  have hlk : 2 ^ (l + k) ≤ m + 1 := by rw [hm, h4]; exact Nat.pow_le_pow_right (by norm_num) h_step_hyp_26740
  have hmn : (m + 1) ^ n ≤ 2 ^ (l * n + (k + 1) * n) := by
    rw [hm, h4, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  refine ⟨m, fun p hp T hT => ?_⟩
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (Nat.mul_pos (by positivity) (pow_pos hp _)) hT
  obtain ⟨z, hz⟩ : ∃ z : ℝ≥0∞, z ^ (2 * T) = 2⁻¹ := ⟨2⁻¹ ^ ((1 : ℝ) / (2 * T : ℕ)), by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      one_div_mul_cancel (by exact_mod_cast (by omega : 2 * T ≠ 0)), ENNReal.rpow_one]⟩
  have h_step_hyp_16180 : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul, hz]
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) (PolynomialRingsNs178.polynomial_rings_le_lem_1120 hz) two_ne_zero
  have h_step_hyp_21172 : z ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hz; exact absurd hz.symm (by simp)
  obtain ⟨hF0, h_has_deriv_hyp_4⟩ := matrix_linear_exists_lem_1410 (n := n) (m := m) hp hx1
  set F := mass_2 (n := n) (m := m) (z ^ 2) (wittSubspaceDef_598 p) (fun _ => True)
  refine ⟨z ^ 2, pos_iff_ne_zero.2 (pow_ne_zero 2 h_step_hyp_21172), hx1, ?_⟩
  have h_le_hyp_5810 : k ≤ r := by omega
  have mvpoly_poly_eq_lem_1986 : ∀ i : Fin n,
      2 ^ k * mass_2 (m := m) (z ^ 2) (wittSubspaceDef_598 p) (fun a => a.wt (wittSubspaceDef_654 p i) < l * T) ≤ 2 * F :=
    fun i => witt_subspace_prop_lem_2 l <| le_trans
      (by rw [← mul_assoc, ← pow_add]; gcongr; exact_mod_cast hlk.trans (Nat.le_succ _))
      ((polynomial_rings_prop_lem_974 (l := l) hp h_step_hyp_16180 hT i).trans_eq (by ring))
  have polynomial_rings_eq_lem_4406 : ∀ i : Fin n, 2 ^ k * mass_2 (m := m) (z ^ 2) (wittSubspaceDef_598 p)
      (fun a => (l + (k + 1 + 2 * r)) * T < a.wt (wittSubspaceDef_654 p i)) ≤ 2 * F :=
    fun i => witt_subspace_prop_lem_2 h <| le_trans
      (by
        rw [pow_add, mul_assoc]
        exact mul_le_mul_right (mul_le_mul' (pow_le_pow_right₀ one_le_two h_le_hyp_5810)
          (fin_place_log_sum_exists_lem_2 _ _ fun a ha => lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) ha)) _)
      ((convex_measure_eq_of_zmod_lem_256 (u := h + r) (h := h) hp hz hm.le i).trans_eq (by ring))
  have polynomial_rings_eq_lem_3516 : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ n * 2 ^ k *
               mass_2 (m := m) (z ^ 2) (wittSubspaceDef_308 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
                  (l + (k + 1 + 2 * r)) * T + 2 * T * ∑ i, e i < a.wt (wittSubspaceDef_1018 p i0)) ≤
      (2⁻¹) ^ (∑ i, e i) * F := by
    intro e i0
    set s := ∑ i, e i
    have key : 2 ^ s * (2 ^ n * 2 ^ k *
          mass_2 (m := m) (z ^ 2) (wittSubspaceDef_308 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
             (l + (k + 1 + 2 * r)) * T + 2 * T * s < a.wt (wittSubspaceDef_1018 p i0))) ≤ F := by
      refine witt_subspace_prop_lem_2 (h + l * n + (k + 1) * n + 1) ?_
      calc _ = 2 ^ (h + r + s) * 2 ^ (l * n) *
          mass_2 (m := m) (z ^ 2) (wittSubspaceDef_308 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
             (l + (k + 1 + 2 * r)) * T + 2 * T * s < a.wt (wittSubspaceDef_1018 p i0)) := by
            rw [hr]; ring
        _ ≤ 2 ^ (h + r + s) * 2 ^ (l * n) *
          mass_2 (m := m) (z ^ 2) (wittSubspaceDef_308 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
             2 * (h + r + s) * T < a.wt (wittSubspaceDef_1018 p i0)) :=
            mul_le_mul_right (fin_place_log_sum_exists_lem_2 _ _ fun a ha => ⟨ha.1, lt_of_le_of_lt (by
              have := Nat.mul_le_mul_right T h_log_height_hyp; nlinarith) ha.2⟩) _
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := polynomial_rings_prop_lem_1032 hp hz hm.le i0
        _ ≤ 2 * 2 ^ h * 2 ^ (l * n + (k + 1) * n) * F :=
            mul_le_mul_left (mul_le_mul_right (by exact_mod_cast hmn) _) _
        _ = _ := by ring
    calc _ = (2⁻¹) ^ s * (2 ^ s * (2 ^ n * 2 ^ k *
          mass_2 (m := m) (z ^ 2) (wittSubspaceDef_308 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
             (l + (k + 1 + 2 * r)) * T + 2 * T * s < a.wt (wittSubspaceDef_1018 p i0)))) := by
          rw [← mul_assoc, ← ENNReal.inv_pow, ENNReal.inv_mul_cancel (by positivity)
            (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]
      _ ≤ _ := mul_le_mul_right key _
  have witt_subspace_eq_lem_2272 : 2 ^ k * ∑' e : Fin n → ℕ, ∑ i0 : Fin n,
               mass_2 (m := m) (z ^ 2) (wittSubspaceDef_308 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
                  (l + (k + 1 + 2 * r)) * T + 2 * T * ∑ i, e i < a.wt (wittSubspaceDef_1018 p i0)) ≤ n * F := by
    refine witt_subspace_prop_lem_2 n ?_
    rw [← mul_assoc, ← ENNReal.tsum_mul_left]
    calc _ ≤ ∑' e : Fin n → ℕ, ∑ h_step_hyp_25222 : Fin n, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i) * F :=
          ENNReal.tsum_le_tsum fun e => by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i0 _ => polynomial_rings_eq_lem_3516 e i0
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, sum_eq_lem_1284]
          ring
  have artin_galois_le_lem_2234 : ∀ f : Fin n → ℝ≥0∞, (∀ i, 2 ^ k * f i ≤ 2 * F) → 2 ^ k * ∑ i, f i ≤ n * (2 * F) :=
    fun f hf => by
      simpa [Finset.mul_sum] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hf i
  have fin : ∀ S1 CoreArithmeticNs2740 MatrixLinearNs2454 : ℝ≥0∞, 2 ^ k * S1 ≤ n * (2 * F) → 2 ^ k * CoreArithmeticNs2740 ≤ n * (2 * F) →
      2 ^ k * MatrixLinearNs2454 ≤ n * F → (q : ℝ≥0∞) * (S1 + CoreArithmeticNs2740 + MatrixLinearNs2454) < F := by
    intro S1 CoreArithmeticNs2740 MatrixLinearNs2454 h1 h2 h3
    have hS : 2 * ((q : ℝ≥0∞) * (S1 + CoreArithmeticNs2740 + MatrixLinearNs2454)) ≤ F := witt_subspace_prop_lem_2 k <| by
      calc _ = 2 * q * (2 ^ k * S1 + 2 ^ k * CoreArithmeticNs2740 + 2 ^ k * MatrixLinearNs2454) := by ring
        _ ≤ 2 * q * (n * (2 * F) + n * (2 * F) + n * F) := by gcongr
        _ = ((10 * n * q : ℕ) : ℝ≥0∞) * F := by push_cast; ring
        _ ≤ _ := by gcongr; exact_mod_cast hk
    exact ((ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).2
      (by rwa [mul_comm])).trans_lt (ENNReal.half_lt_self hF0 h_has_deriv_hyp_4)
  exact fin _ _ _ (artin_galois_le_lem_2234 _ mvpoly_poly_eq_lem_1986) (artin_galois_le_lem_2234 _ polynomial_rings_eq_lem_4406) witt_subspace_eq_lem_2272
end WittJetPolynomials
