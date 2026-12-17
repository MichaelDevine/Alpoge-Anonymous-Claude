import Mathlib
import Proofs.Polynomial.PolyMatrixDet78

set_option autoImplicit false

namespace aux_sym_6671.aux_sym_3199
open Filter Topology

theorem norm_le_of_prime_lem_39 (l : ℕ) [Fact l.Prime] (n : ℕ) (hn : 0 < n) :
    ‖((n : ℚ_[l]))⁻¹‖ ≤ n := by
  have hn' : (n : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [norm_inv]
  rw [Padic.norm_eq_zpow_neg_valuation hn', Padic.valuation_natCast, zpow_neg, inv_inv,
    zpow_natCast]
  exact_mod_cast Nat.le_of_dvd hn pow_padicValNat_dvd

theorem norm_le_of_matrix_prime_lem_2 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℚ_[l]) {r : ℝ} (hr : 0 ≤ r) (hX : ∀ i j, ‖X i j‖ ≤ r) :
    ∀ n : ℕ, ∀ i j, ‖(X ^ (n + 1)) i j‖ ≤ r ^ (n + 1) := by
  intro n
  induction n with
  | zero => simpa using hX
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr _) fun k _ => ?_
    rw [norm_mul, pow_succ]
    exact mul_le_mul (ih i k) (hX k j) (norm_nonneg _) (pow_nonneg hr _)

theorem exists_of_matrix_prime_lem {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι ℚ_[l]) (hg : ∀ i k, ‖(g - 1) i k‖ ≤ ((l : ℝ) ^ 2)⁻¹) : ∃ A, aux_sym_5128 g A := by
  refine ⟨_, hg, Summable.hasSum ?_⟩
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with h_step_19755
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [h_step_19755]; apply inv_lt_one_of_one_lt₀; nlinarith
  have h_step_12338 : ∀ k : ℕ, ∀ i j, ‖(((-1) ^ k / (k + 1) : ℚ_[l]) • (g - 1) ^ (k + 1)) i j‖ ≤
      ((k : ℝ) + 1) * r ^ (k + 1) := by
    intro k i j
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    have hc : ‖((-1) ^ k / (k + 1) : ℚ_[l])‖ ≤ (k : ℝ) + 1 := by
      rw [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have := norm_le_of_prime_lem_39 l (k + 1) (Nat.succ_pos k)
      push_cast at this
      exact this
    exact mul_le_mul hc (norm_le_of_matrix_prime_lem_2 _ hr0 hg k i j) (norm_nonneg _) (by positivity)
  have hlim : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * r ^ (k + 1)) atTop (𝓝 0) := by
    have h := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun k => ?_
    simp [Function.comp]
  refine Pi.summable.mpr fun i => Pi.summable.mpr fun j => ?_
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm (fun k => h_step_12338 k i j) hlim

theorem norm_le_of_prime_lem_7 (l : ℕ) [Fact l.Prime] (k : ℕ) :
    ∀ i : ℕ, i < l ^ k → ‖((-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l])) - 1‖ ≤ (i : ℝ) * ((l : ℝ) ^ k)⁻¹ := by
  have aux_sym_2961 : 1 ≤ l := (Fact.out : l.Prime).one_lt.le
  have hN : ‖((l : ℚ_[l]) ^ k)‖ = ((l : ℝ) ^ k)⁻¹ := by
    rw [Padic.norm_p_pow, zpow_neg, zpow_natCast]
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hi' : i < l ^ k := by omega
    have hb := ih hi'
    set b : ℚ_[l] := (-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) with h_step_48490
    set ε : ℚ_[l] := ((l : ℚ_[l]) ^ k) * ((i + 1 : ℕ) : ℚ_[l])⁻¹ with h_step_14735
    have hi1 : ((i + 1 : ℕ) : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    have hrec : ((-1) ^ (i + 1) * ((l ^ k - 1).choose (i + 1) : ℚ_[l])) = b * (1 - ε) := by
      have hc := Nat.choose_succ_right_eq (l ^ k - 1) i
      have hsub : ((l ^ k - 1 - i : ℕ) : ℚ_[l]) = (l : ℚ_[l]) ^ k - ((i + 1 : ℕ) : ℚ_[l]) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
        push_cast; ring
      have hc' : ((l ^ k - 1).choose (i + 1) : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l]) =
          ((l ^ k - 1).choose i : ℚ_[l]) * ((l : ℚ_[l]) ^ k - ((i + 1 : ℕ) : ℚ_[l])) := by
        rw [← hsub]; exact_mod_cast hc
      have aux_sym_1661 : ((l ^ k - 1).choose (i + 1) : ℚ_[l]) =
          ((l ^ k - 1).choose i : ℚ_[l]) * ((l : ℚ_[l]) ^ k - ((i + 1 : ℕ) : ℚ_[l])) *
            ((i + 1 : ℕ) : ℚ_[l])⁻¹ := by
        rw [← hc', mul_assoc, mul_inv_cancel₀ hi1, mul_one]
      rw [aux_sym_1661, h_step_48490, h_step_14735]
      field_simp
      ring
    have h_step_35997 : ‖ε‖ ≤ ((i : ℝ) + 1) * ((l : ℝ) ^ k)⁻¹ := by
      rw [h_step_14735, norm_mul, hN, mul_comm]
      have := norm_le_of_prime_lem_39 l (i + 1) (Nat.succ_pos i)
      exact mul_le_mul_of_nonneg_right (this.trans_eq (by push_cast; ring)) (by positivity)
    have aux_sym_3785 : ‖ε‖ ≤ 1 := by
      refine h_step_35997.trans ?_
      have hlk : ((i : ℝ) + 1) ≤ (l : ℝ) ^ k := by exact_mod_cast hi.le
      have hpos : (0 : ℝ) < (l : ℝ) ^ k := by positivity
      rw [← div_eq_mul_inv, div_le_one hpos]; exact hlk
    have h_step_17385 : ‖1 - ε‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      simp [aux_sym_3785]
    rw [hrec]
    have hsplit : b * (1 - ε) - 1 = (b - 1) * (1 - ε) + (-ε) := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖b - 1‖ * ‖1 - ε‖ ≤ ‖b - 1‖ * 1 := mul_le_mul_of_nonneg_left h_step_17385 (norm_nonneg _)
        _ ≤ (i : ℝ) * ((l : ℝ) ^ k)⁻¹ := by rw [mul_one]; exact hb
        _ ≤ ((i + 1 : ℕ) : ℝ) * ((l : ℝ) ^ k)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); push_cast; linarith
    · rw [norm_neg]; push_cast; exact h_step_35997

theorem finset_sum_mem_of_matrix_lem_3 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℚ_[l]) (N : ℕ) (hN : 0 < N) :
    ((N : ℚ_[l]))⁻¹ • ((X + 1) ^ N - 1) =
      ∑ i ∈ Finset.range N, (((N - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹) • X ^ (i + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [(Commute.one_right X).add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, one_mul, mul_one, Nat.choose_zero_right, Nat.cast_one,
    add_sub_cancel_right, Nat.add_sub_cancel, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul]
  congr 1
  have h := Nat.add_one_mul_choose_eq n i
  have hn1 : ((n + 1 : ℕ) : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hi1 : ((i + 1 : ℕ) : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  have h' : ((n + 1 : ℕ) : ℚ_[l]) * (n.choose i : ℚ_[l]) =
      ((n + 1).choose (i + 1) : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l]) := by exact_mod_cast h
  field_simp
  linear_combination h'.symm

theorem aux_le_lem_3986 (i : ℕ) : ((i : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ (i + 1) ≤ 1 := by
  have h2i : ((i : ℝ) + 1) ≤ 2 ^ (i + 1) := by
    have := Nat.lt_two_pow_self (n := i + 1)
    exact_mod_cast this.le
  calc ((i : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ (i + 1) ≤ (2 ^ (i + 1)) ^ 2 * (1 / 4 : ℝ) ^ (i + 1) := by
        gcongr
    _ = 1 := by rw [sq, ← mul_pow, ← mul_pow]; norm_num

theorem aux_le_lem_5124 (i : ℕ) : ((i : ℝ) + 1) * (1 / 4 : ℝ) ^ (i + 1) ≤ (1 / 2 : ℝ) ^ (i + 1) := by
  have h2i : ((i : ℝ) + 1) ≤ 2 ^ (i + 1) := by
    have := Nat.lt_two_pow_self (n := i + 1)
    exact_mod_cast this.le
  calc ((i : ℝ) + 1) * (1 / 4 : ℝ) ^ (i + 1) ≤ 2 ^ (i + 1) * (1 / 4 : ℝ) ^ (i + 1) := by gcongr
    _ = (1 / 2 : ℝ) ^ (i + 1) := by rw [← mul_pow]; norm_num

theorem tendsto_nhds_lem_29 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g A : Matrix ι ι ℚ_[l]) (h : aux_sym_5128 g A) :
    Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1)) atTop (nhds A) := by
  obtain ⟨hg, hA⟩ := h
  set X := g - 1 with hX
  have h_step_40088 : g = X + 1 := by rw [hX, sub_add_cancel]
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  have aux_sym_2961 : 1 < l := (Fact.out : l.Prime).one_lt
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with h_step_19755
  have hr0 : 0 ≤ r := by positivity
  have h_step_45546 : r ≤ 1 / 4 := by
    rw [h_step_19755, one_div]; apply inv_anti₀ (by norm_num); nlinarith
  set c : ℕ → ℚ_[l] := fun i => (-1) ^ i / (i + 1) with hc
  set t : ℕ → ℕ → Matrix ι ι ℚ_[l] := fun k i =>
    (((l ^ k - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹) • X ^ (i + 1) with ht
  have hT : ∀ k, ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1) = ∑ i ∈ Finset.range (l ^ k), t k i := by
    intro k
    rw [h_step_40088]
    have := finset_sum_mem_of_matrix_lem_3 X (l ^ k) (pow_pos (Fact.out : l.Prime).pos k)
    rw [Nat.cast_pow] at this
    exact this
  have h_step_52917 : ∀ k, HasSum (t k) (∑ i ∈ Finset.range (l ^ k), t k i) := by
    intro k
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    rw [Finset.mem_range, not_lt] at hi
    have hpos : 0 < l ^ k := pow_pos (Fact.out : l.Prime).pos k
    have h0 : (l ^ k - 1).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [ht, h0]
  have hdiff : ∀ k, HasSum (fun i => (c i • X ^ (i + 1)) - t k i)
      (A - ∑ i ∈ Finset.range (l ^ k), t k i) := fun k => hA.sub (h_step_52917 k)
  have hbound : ∀ k i a b, ‖((c i • X ^ (i + 1)) - t k i) a b‖ ≤ ((2 : ℝ) ^ k)⁻¹ := by
    intro k i a b
    have h_step_55233 : ‖(X ^ (i + 1)) a b‖ ≤ (1 / 4 : ℝ) ^ (i + 1) :=
      (norm_le_of_matrix_prime_lem_2 X hr0 hg i a b).trans (pow_le_pow_left₀ hr0 h_step_45546 _)
    have hinv : ‖((i + 1 : ℕ) : ℚ_[l])⁻¹‖ ≤ (i : ℝ) + 1 :=
      (norm_le_of_prime_lem_39 l (i + 1) (Nat.succ_pos i)).trans_eq (by push_cast; ring)
    have hsq : ((-1 : ℚ_[l]) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
    have h_step_36023 : ‖c i - ((l ^ k - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹‖ =
        ‖(-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) - 1‖ * ‖((i + 1 : ℕ) : ℚ_[l])⁻¹‖ := by
      rw [← norm_mul]
      have h1 : c i - ((l ^ k - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹ =
          -(-1) ^ i * (((-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) - 1) *
            ((i + 1 : ℕ) : ℚ_[l])⁻¹) := by
        simp only [hc]
        push_cast
        rw [div_eq_mul_inv]
        linear_combination (((l ^ k - 1).choose i : ℚ_[l]) * ((i : ℚ_[l]) + 1)⁻¹) * hsq
      rw [h1, norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have he : ((c i • X ^ (i + 1)) - t k i) a b =
        (c i - ((l ^ k - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹) * (X ^ (i + 1)) a b := by
      simp only [ht, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [he, norm_mul, h_step_36023]
    by_cases hik : i < l ^ k
    · have hb := norm_le_of_prime_lem_7 l k i hik
      have hlk : ((l : ℝ) ^ k)⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hl k)
      have hb' : ‖(-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) - 1‖ ≤ ((i : ℝ) + 1) * ((2 : ℝ) ^ k)⁻¹ :=
        hb.trans (mul_le_mul (by linarith) hlk (by positivity) (by positivity))
      calc ‖(-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) - 1‖ * ‖((i + 1 : ℕ) : ℚ_[l])⁻¹‖ *
            ‖(X ^ (i + 1)) a b‖
          ≤ ((i : ℝ) + 1) * ((2 : ℝ) ^ k)⁻¹ * ((i : ℝ) + 1) * (1 / 4 : ℝ) ^ (i + 1) :=
            mul_le_mul (mul_le_mul hb' hinv (norm_nonneg _) (by positivity)) h_step_55233 (norm_nonneg _)
              (by positivity)
        _ = (((i : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ (i + 1)) * ((2 : ℝ) ^ k)⁻¹ := by ring
        _ ≤ 1 * ((2 : ℝ) ^ k)⁻¹ := by gcongr; exact aux_le_lem_3986 i
        _ = ((2 : ℝ) ^ k)⁻¹ := one_mul _
    · have hki : k ≤ i + 1 := by
        have := Nat.lt_pow_self (n := k) aux_sym_2961
        omega
      have hpos : 0 < l ^ k := pow_pos (Fact.out : l.Prime).pos k
      have h0 : (l ^ k - 1).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, Nat.cast_zero, mul_zero, zero_sub, norm_neg, norm_one, one_mul]
      calc ‖((i + 1 : ℕ) : ℚ_[l])⁻¹‖ * ‖(X ^ (i + 1)) a b‖
          ≤ ((i : ℝ) + 1) * (1 / 4 : ℝ) ^ (i + 1) :=
            mul_le_mul hinv h_step_55233 (norm_nonneg _) (by positivity)
        _ ≤ (1 / 2 : ℝ) ^ (i + 1) := aux_le_lem_5124 i
        _ = ((2 : ℝ) ^ (i + 1))⁻¹ := by rw [one_div, inv_pow]
        _ ≤ ((2 : ℝ) ^ k)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hki)
  have h_step_1308 : ∀ k a b, ‖(A - ∑ i ∈ Finset.range (l ^ k), t k i) a b‖ ≤ ((2 : ℝ) ^ k)⁻¹ := by
    intro k a b
    have hs : HasSum (fun i => ((c i • X ^ (i + 1)) - t k i) a b)
        ((A - ∑ i ∈ Finset.range (l ^ k), t k i) a b) :=
      Pi.hasSum.mp (Pi.hasSum.mp (hdiff k) a) b
    refine le_of_tendsto' ((continuous_norm.tendsto _).comp hs.tendsto_sum_nat) fun n => ?_
    simp only [Function.comp]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      fun i _ => hbound k i a b
  rw [show (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1)) =
      fun k => ∑ i ∈ Finset.range (l ^ k), t k i from funext hT]
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
  have := h_step_1308 k a b
  rw [Matrix.sub_apply, norm_sub_rev] at this
  exact this

theorem norm_le_of_matrix_prime_lem_5 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℚ_[l]) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hP : ∀ i j, ‖P i j‖ ≤ s)
    (hQ : ∀ i j, ‖Q i j‖ ≤ t) : ∀ i j, ‖(P * Q) i j‖ ≤ s * t := by
  intro i j
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hs ht) fun k _ => ?_
  rw [norm_mul]; exact mul_le_mul (hP i k) (hQ k j) (norm_nonneg _) hs

theorem norm_le_of_matrix_prime_lem_4 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι ℚ_[l]) (hg : ∀ i k, ‖(g - 1) i k‖ ≤ ((l : ℝ) ^ 2)⁻¹) :
    ∀ m : ℕ, ∀ i k, ‖(g ^ m - 1) i k‖ ≤ ((l : ℝ) ^ 2)⁻¹ := by
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with h_step_19755
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by rw [h_step_19755]; apply inv_le_one_of_one_le₀; nlinarith
  intro m
  induction m with
  | zero => intro i k; simp [hr0]
  | succ m ih =>
    intro i k
    have he : g ^ (m + 1) - 1 = (g ^ m - 1) + (g ^ m - 1) * (g - 1) + (g - 1) := by
      rw [pow_succ]; noncomm_ring
    rw [he, Matrix.add_apply, Matrix.add_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih i k) ?_)) (hg i k))
    exact (norm_le_of_matrix_prime_lem_5 _ _ hr0 hr0 ih hg i k).trans (by nlinarith)

theorem of_matrix_prime_lem_5 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g A : Matrix ι ι ℚ_[l]) (h : aux_sym_5128 g A) (m : ℕ) : aux_sym_5128 (g ^ m) (m • A) := by
  obtain ⟨B, hB⟩ := exists_of_matrix_prime_lem (g ^ m) (norm_le_of_matrix_prime_lem_4 g h.1 m)
  have h1 := tendsto_nhds_lem_29 _ _ hB
  set L : ℕ → ℚ_[l] := fun k => (l : ℚ_[l]) ^ k with hL
  set Y : ℕ → Matrix ι ι ℚ_[l] := fun k => (L k)⁻¹ • (g ^ l ^ k - 1) with hY
  have h_step_20285 : Tendsto Y atTop (nhds A) := tendsto_nhds_lem_29 g A h
  have h_step_14704 : ∀ k, L k ≠ 0 := fun k =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)
  have h_step_26496 : ∀ k, g ^ l ^ k = 1 + L k • Y k := by
    intro k; simp only [hY]; rw [smul_smul, mul_inv_cancel₀ (h_step_14704 k), one_smul, add_sub_cancel]
  have aux_sym_8526 : ∀ k, (L k)⁻¹ • ((g ^ m) ^ l ^ k - 1) =
      ∑ i ∈ Finset.range m, ((m.choose (i + 1) : ℚ_[l]) * L k ^ i) • Y k ^ (i + 1) := by
    intro k
    rw [show (g ^ m) ^ l ^ k = (g ^ l ^ k) ^ m by rw [← pow_mul, ← pow_mul, mul_comm], h_step_26496 k,
      add_comm, (Commute.one_right (L k • Y k)).add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
      add_sub_cancel_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_pow, smul_smul, smul_smul]
    congr 1
    field_simp [h_step_14704 k]
    ring
  have h_step_44441 : Tendsto L atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : (fun k => ‖L k‖) = fun k => ((l : ℝ) ^ k)⁻¹ := by
      funext k; simp only [hL]; rw [Padic.norm_p_pow, zpow_neg, zpow_natCast]
    rw [this]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast (Fact.out : l.Prime).one_lt))
  have h2 : Tendsto (fun k => ∑ i ∈ Finset.range m, ((m.choose (i + 1) : ℚ_[l]) * L k ^ i) •
      Y k ^ (i + 1)) atTop (nhds (∑ i ∈ Finset.range m, if i = 0 then (m : ℚ_[l]) • A else 0)) := by
    apply tendsto_finsetSum
    intro i _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [if_true, pow_zero, mul_one, zero_add, pow_one, Nat.choose_one_right]
      exact h_step_20285.const_smul _
    · rw [if_neg hi.ne']
      have hs : Tendsto (fun k => (m.choose (i + 1) : ℚ_[l]) * L k ^ i) atTop (nhds 0) := by
        have := (h_step_44441.pow i).const_mul (m.choose (i + 1) : ℚ_[l])
        rwa [zero_pow hi.ne', mul_zero] at this
      have := hs.smul (h_step_20285.pow (i + 1))
      rwa [zero_smul] at this
  have h_step_54013 : (∑ i ∈ Finset.range m, if i = 0 then (m : ℚ_[l]) • A else 0) = m • A := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Finset.sum_ite_eq' (Finset.range m) 0, if_pos (Finset.mem_range.mpr hm),
        Nat.cast_smul_eq_nsmul]
  rw [h_step_54013] at h2
  have h_step_48525 : Tendsto (fun k => ∑ i ∈ Finset.range m, ((m.choose (i + 1) : ℚ_[l]) * L k ^ i) •
      Y k ^ (i + 1)) atTop (nhds B) := by
    refine h1.congr fun k => ?_
    exact aux_sym_8526 k
  have hBA : B = m • A := tendsto_nhds_unique h_step_48525 h2
  exact ⟨norm_le_of_matrix_prime_lem_4 g h.1 m, hBA ▸ hB.2⟩

theorem mem_of_matrix_prime_lem {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g A : Matrix ι ι ℚ_[l]) (h : aux_sym_5128 g A) : A ∈ Algebra.adjoin ℚ_[l] {g} := by
  set S := Algebra.adjoin ℚ_[l] ({g} : Set (Matrix ι ι ℚ_[l])) with hS
  have aux_sym_446 : IsClosed (Subalgebra.toSubmodule S : Set (Matrix ι ι ℚ_[l])) :=
    Submodule.closed_of_finiteDimensional _
  have h_step_12338 : ∀ k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • (g - 1) ^ (k + 1) ∈ S := fun k =>
    S.smul_mem (S.pow_mem (S.sub_mem (Algebra.self_mem_adjoin_singleton _ _) S.one_mem) _) _
  exact aux_sym_446.mem_of_tendsto h.2.tendsto_sum_nat
    (Eventually.of_forall fun n => S.sum_mem fun k _ => h_step_12338 k)

def matrixPrimeDef_3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι]
  (g A : Matrix ι ι ℚ_[l]), aux_sym_5128 g A → g ∈ Algebra.adjoin ℚ_[l] {A}

def matrixSubmoduleRingHomDef : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι]
  (j : ℚ_[l] →+* ℂ) (G : Submonoid (Matrix ι ι ℚ_[l])) (m : ℕ), (∀ g ∈ G, aux_sym_82 (g.map j) ≤ m) →
    ∀ A ∈ Submodule.span ℂ {B | ∃ g ∈ G, ∃ A, aux_sym_5128 g A ∧ B = A.map j}, aux_sym_82 A ≤ m

theorem aux_lem_1947 (hadj : matrixPrimeDef_3) (aux_sym_8036 : matrixSubmoduleRingHomDef) : auxDef_13449 := by
  intro l _ ι _ _ j
  refine ⟨fun g hg => exists_of_matrix_prime_lem g hg, fun g A h => ⟨?_, fun m => of_matrix_prime_lem_5 g A h m, tendsto_nhds_lem_29 g A h⟩,
    aux_sym_8036 l ι j⟩
  exact le_antisymm (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (hadj l ι g A h)))
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (mem_of_matrix_prime_lem g A h)))

theorem aux_le_lem_3667 (k : ℕ) (hk : 1 ≤ k) : ((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k ≤ 1 / 2 := by
  have h_step_10441 : ((k : ℝ) + 1) ≤ 2 ^ k := by
    have := Nat.lt_two_pow_self (n := k)
    exact_mod_cast this
  calc ((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k ≤ 2 ^ k * (1 / 4 : ℝ) ^ k := by gcongr
    _ = (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    _ = 1 / 2 := pow_one _

theorem sum_of_matrix_prime_lem {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z : Matrix ι ι ℚ_[l]) (aux_sym_5944 : ∀ i j, ‖Z i j‖ ≤ ((l : ℝ) ^ 2)⁻¹) :
    HasSum (fun k : ℕ => ((-1) ^ k / (k + 1) : ℚ_[l]) • Z ^ (k + 1))
      (∑' k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • Z ^ (k + 1)) := by
  obtain ⟨B, -, hB⟩ := exists_of_matrix_prime_lem (1 + Z) (by simpa using aux_sym_5944)
  simp only [add_sub_cancel_left] at hB
  exact hB.summable.hasSum

theorem norm_le_of_matrix_prime_lem_3 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z W : Matrix ι ι ℚ_[l]) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) (aux_sym_5944 : ∀ i j, ‖Z i j‖ ≤ r)
    (hW : ∀ i j, ‖W i j‖ ≤ r) (hZW : ∀ i j, ‖(Z - W) i j‖ ≤ δ) :
    ∀ n : ℕ, ∀ i j, ‖(Z ^ (n + 1) - W ^ (n + 1)) i j‖ ≤ r ^ n * δ := by
  intro n
  induction n with
  | zero => simpa using hZW
  | succ n ih =>
    intro i j
    have he : Z ^ (n + 1 + 1) - W ^ (n + 1 + 1) =
        Z * (Z ^ (n + 1) - W ^ (n + 1)) + (Z - W) * W ^ (n + 1) := by
      rw [pow_succ' Z (n + 1), pow_succ' W (n + 1)]; noncomm_ring
    rw [he, Matrix.add_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (norm_le_of_matrix_prime_lem_5 _ _ hr (by positivity) aux_sym_5944 ih i j).trans_eq ?_
      ring
    · refine (norm_le_of_matrix_prime_lem_5 _ _ hδ (pow_nonneg hr _) hZW (norm_le_of_matrix_prime_lem_2 W hr hW n) i j).trans_eq ?_
      ring

theorem norm_sum_le_of_matrix_lem_2 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z W : Matrix ι ι ℚ_[l]) {δ : ℝ} (hδ : 0 ≤ δ) (aux_sym_5944 : ∀ i j, ‖Z i j‖ ≤ ((l : ℝ) ^ 2)⁻¹)
    (hW : ∀ i j, ‖W i j‖ ≤ ((l : ℝ) ^ 2)⁻¹) (hZW : ∀ i j, ‖(Z - W) i j‖ ≤ δ) :
    ∀ i j, ‖((∑' k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • Z ^ (k + 1)) -
      (∑' k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • W ^ (k + 1)) - (Z - W)) i j‖ ≤ δ / 2 := by
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with h_step_19755
  have hr0 : 0 ≤ r := by positivity
  have h_step_45546 : r ≤ 1 / 4 := by
    rw [h_step_19755, one_div]; apply inv_anti₀ (by norm_num); nlinarith
  set c : ℕ → ℚ_[l] := fun k => (-1) ^ k / (k + 1) with hc
  have hs := ((sum_of_matrix_prime_lem Z aux_sym_5944).sub (sum_of_matrix_prime_lem W hW)).sub
    (hasSum_ite_eq (0 : ℕ) (Z - W))
  intro a b
  have hs' := Pi.hasSum.mp (Pi.hasSum.mp hs a) b
  refine le_of_tendsto' ((continuous_norm.tendsto _).comp hs'.tendsto_sum_nat) fun n => ?_
  simp only [Function.comp]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp; positivity
  · rw [if_neg hk.ne', sub_zero, ← smul_sub, Matrix.smul_apply, smul_eq_mul, norm_mul]
    have h_step_36023 : ‖c k‖ ≤ (k : ℝ) + 1 := by
      simp only [hc]
      rw [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have := norm_le_of_prime_lem_39 l (k + 1) (Nat.succ_pos k)
      exact (le_of_eq (by push_cast; ring)).trans (this.trans_eq (by push_cast; ring))
    have hd := norm_le_of_matrix_prime_lem_3 Z W hr0 hδ aux_sym_5944 hW hZW k a b
    calc ‖c k‖ * ‖(Z ^ (k + 1) - W ^ (k + 1)) a b‖ ≤ ((k : ℝ) + 1) * (r ^ k * δ) :=
          mul_le_mul h_step_36023 hd (norm_nonneg _) (by positivity)
      _ ≤ ((k : ℝ) + 1) * ((1 / 4 : ℝ) ^ k * δ) := by gcongr
      _ = (((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k) * δ := by ring
      _ ≤ (1 / 2) * δ := by gcongr; exact aux_le_lem_3667 k hk
      _ = δ / 2 := by ring

theorem aux_lem_1087 : matrixPrimeDef_3 := by
  intro l _ ι _ _ g A h
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with h_step_19755
  have hr0 : 0 ≤ r := by positivity
  set X := g - 1 with h_step_47152
  have hX : ∀ i j, ‖X i j‖ ≤ r := h.1
  set T : Matrix ι ι ℚ_[l] → Matrix ι ι ℚ_[l] :=
    fun Z => ∑' k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • Z ^ (k + 1) with hT
  have h_step_1003 : T X = A := (sum_of_matrix_prime_lem X hX).unique h.2
  set S := Algebra.adjoin ℚ_[l] ({A} : Set (Matrix ι ι ℚ_[l])) with hS
  have aux_sym_446 : IsClosed (Subalgebra.toSubmodule S : Set (Matrix ι ι ℚ_[l])) :=
    Submodule.closed_of_finiteDimensional _
  have h_step_109 : A ∈ S := Algebra.self_mem_adjoin_singleton _ _
  have hTS : ∀ Z, (∀ i j, ‖Z i j‖ ≤ r) → Z ∈ S → T Z ∈ S := by
    intro Z aux_sym_5944 hZS
    exact aux_sym_446.mem_of_tendsto (sum_of_matrix_prime_lem Z aux_sym_5944).tendsto_sum_nat
      (Eventually.of_forall fun n => S.sum_mem fun k _ => S.smul_mem (S.pow_mem hZS _) _)
  set F : Matrix ι ι ℚ_[l] → Matrix ι ι ℚ_[l] := fun Z => A + Z - T Z with hF
  have h_step_44191 : F X = X := by simp only [hF, h_step_1003]; abel
  have key : ∀ n : ℕ, F^[n] 0 ∈ S ∧ ∀ i j, ‖(F^[n] 0 - X) i j‖ ≤ r * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨S.zero_mem, fun i j => ?_⟩
      simpa using hX i j
    | succ n ih =>
      obtain ⟨hmem, hb⟩ := ih
      set Z := F^[n] 0 with h_step_28647
      have aux_sym_5944 : ∀ i j, ‖Z i j‖ ≤ r := by
        intro i j
        have : Z i j = (Z - X) i j + X i j := by simp
        rw [this]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hb i j).trans ?_) (hX i j))
        calc r * (1 / 2) ^ n ≤ r * 1 := by
              gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
          _ = r := mul_one r
      rw [Function.iterate_succ_apply']
      refine ⟨S.sub_mem (S.add_mem h_step_109 hmem) (hTS Z aux_sym_5944 hmem), fun i j => ?_⟩
      have hc := norm_sum_le_of_matrix_lem_2 Z X (by positivity) aux_sym_5944 hX hb i j
      have he : (F Z - X) = -((T Z - T X) - (Z - X)) := by
        simp only [hF]; rw [h_step_1003]; abel
      rw [he, Matrix.neg_apply, norm_neg]
      refine hc.trans_eq ?_
      ring
  have htend : Tendsto (fun n => F^[n] 0) atTop (nhds X) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => r * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul r
      rwa [mul_zero] at this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
    have := (key n).2 a b
    rwa [Matrix.sub_apply] at this
  have h_step_20085 : X ∈ S := aux_sym_446.mem_of_tendsto htend (Eventually.of_forall fun n => (key n).1)
  have : g = X + 1 := by rw [h_step_47152, sub_add_cancel]
  rw [this]
  exact S.add_mem h_step_20085 S.one_mem

theorem aux_lem_13732 (aux_sym_8036 : matrixSubmoduleRingHomDef) : auxDef_13449 := aux_lem_1947 aux_lem_1087 aux_sym_8036

theorem tendsto_nhds_of_matrix_lem_4 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix ι ι ℚ_[l] × Matrix ι ι ℚ_[l])) (hL : ∀ p ∈ L, aux_sym_5128 p.1 p.2) :
    Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • ((L.map fun p => p.1 ^ l ^ k).prod - 1))
      atTop (nhds (L.map Prod.snd).sum) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp : aux_sym_5128 p.1 p.2 := hL p (List.mem_cons_self)
    have ih' := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    set c : ℕ → ℚ_[l] := fun k => (l : ℚ_[l]) ^ k with hc
    have hc0 : ∀ k, c k ≠ 0 := fun k =>
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)
    set Y : ℕ → Matrix ι ι ℚ_[l] := fun k => (c k)⁻¹ • (p.1 ^ l ^ k - 1) with hY
    set Q : ℕ → Matrix ι ι ℚ_[l] := fun k => (c k)⁻¹ • ((L.map fun p => p.1 ^ l ^ k).prod - 1)
      with hQ
    have h_step_39829 : Tendsto Y atTop (nhds p.2) := tendsto_nhds_lem_29 p.1 p.2 hp
    have hct : Tendsto c atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun k => ‖c k‖) = fun k => ((l : ℝ) ^ k)⁻¹ := by
        funext k; simp only [hc]; rw [Padic.norm_p_pow, zpow_neg, zpow_natCast]
      rw [this]
      exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
        (by exact_mod_cast (Fact.out : l.Prime).one_lt))
    have aux_sym_8526 : ∀ k, (c k)⁻¹ • (((p :: L).map fun p => p.1 ^ l ^ k).prod - 1) =
        Y k + Q k + c k • (Y k * Q k) := by
      intro k
      have h1 : p.1 ^ l ^ k = 1 + c k • Y k := by
        simp only [hY]; rw [smul_smul, mul_inv_cancel₀ (hc0 k), one_smul, add_sub_cancel]
      have h2 : (L.map fun p => p.1 ^ l ^ k).prod = 1 + c k • Q k := by
        simp only [hQ]; rw [smul_smul, mul_inv_cancel₀ (hc0 k), one_smul, add_sub_cancel]
      rw [List.map_cons, List.prod_cons, h1, h2]
      have e : ∀ (a : ℚ_[l]) (U V : Matrix ι ι ℚ_[l]),
          (1 + a • U) * (1 + a • V) - 1 = a • (U + V + a • (U * V)) := by
        intro a U V
        simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, smul_add, smul_smul]
        abel
      rw [e (c k) (Y k) (Q k), smul_smul, inv_mul_cancel₀ (hc0 k), one_smul]
    have hlim : Tendsto (fun k => Y k + Q k + c k • (Y k * Q k)) atTop
        (nhds (p.2 + (L.map Prod.snd).sum + (0 : ℚ_[l]) • (p.2 * (L.map Prod.snd).sum))) :=
      (h_step_39829.add ih').add (hct.smul (h_step_39829.mul ih'))
    rw [zero_smul, add_zero] at hlim
    rw [List.map_cons, List.sum_cons]
    refine hlim.congr fun k => ?_
    rw [aux_sym_8526 k]

end aux_sym_6671.aux_sym_3199
