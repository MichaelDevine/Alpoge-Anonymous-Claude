import Proofs.WittSubspace.WittSubspaceFieldNsWittSubspaceLe

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open scoped ENNReal

private def IsSuppLePred2 (p m : ℕ) (θ c : ℝ) (α : Fin (m + 1) → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(c * IsWittSubspaceLePred88 p α / (θ * p ^ m))))

private def IsExpAbsSumEqPred (p m : ℕ) (θ : ℝ) (S : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(1 * (S : ℝ) / (θ * p ^ m))))

private lemma sum_prod_eq_lem_96 {β : Type*} : ∀ (n : ℕ) (f : Fin n → β → ℝ≥0∞),
    ∑' a : Fin n → β, ∏ k, f k (a k) = ∏ k, ∑' b, f k b
  | 0, f => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact tsum_eq_single (Fin.elim0 : Fin 0 → β) fun b hb => absurd (funext fun i => i.elim0) hb
  | n + 1, f => by
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => β).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, sum_prod_eq_lem_96 n fun k => f k.succ]

private lemma ncard_abs_sum_eq_lem {γ : Type*} (D : γ → ℕ) (P : γ → Prop) [DecidablePred P] (S : ℕ)
    (hs : {a | D a = S ∧ P a}.Finite) :
    ({a | D a = S ∧ P a}.ncard : ℝ≥0∞) = ∑' a, if D a = S ∧ P a then 1 else 0 := by
  have hx' : ∀ x ∈ hs.toFinset, D x = S ∧ P x := fun x hx => hs.mem_toFinset.mp hx
  rw [tsum_eq_sum (f := fun a => if D a = S ∧ P a then (1 : ℝ≥0∞) else 0)
      (s := hs.toFinset) fun x hx => if_neg fun h => hx (hs.mem_toFinset.mpr h),
    Set.ncard_eq_toFinset_card _ hs, Finset.sum_ite_of_true hx']
  simp

private lemma combinatorics_graph_le_lem_234 {p m : ℕ} (hp : 0 < p) (α : Fin (m + 1) → ℕ) (j : Fin (m + 1)) :
    α j ≤ IsWittSubspaceLePred88 p α :=
  calc α j ≤ p ^ (j : ℕ) * α j := Nat.le_mul_of_pos_left _ (pow_pos hp _)
    _ ≤ ∑ i : Fin (m + 1), p ^ (i : ℕ) * α i :=
      Finset.single_le_sum (f := fun i : Fin (m + 1) => p ^ (i : ℕ) * α i)
          (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    _ = IsWittSubspaceLePred88 p α := rfl

private lemma abs_eq_lem_320 (p m N S : ℕ) (hp : 0 < p) :
    {a : Fin N → Fin (m + 1) → ℕ | ∑ k, IsWittSubspaceLePred88 p (a k) = S}.Finite := by
  refine (Fintype.piFinset fun _ : Fin N =>
    Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (S + 1)).finite_toSet.subset ?_
  intro a ha
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro k
  rw [Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_range]
  refine Nat.lt_succ_of_le ?_
  calc a k j ≤ IsWittSubspaceLePred88 p (a k) := combinatorics_graph_le_lem_234 hp _ _
    _ ≤ ∑ k, IsWittSubspaceLePred88 p (a k) :=
      Finset.single_le_sum (f := fun k => IsWittSubspaceLePred88 p (a k)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k)
    _ = S := ha

private lemma exp_sum_prod_eq_lem_2 (p m N : ℕ) (θ c : ℝ) (a : Fin N → Fin (m + 1) → ℕ) :
    ∏ k, IsSuppLePred2 p m θ c (a k) =
      ENNReal.ofReal (Real.exp (-(c * ((∑ k, IsWittSubspaceLePred88 p (a k) : ℕ) : ℝ) / (θ * p ^ m)))) := by
  have h : -(c * ((∑ k, IsWittSubspaceLePred88 p (a k) : ℕ) : ℝ) / (θ * p ^ m)) =
      ∑ k, -(c * (IsWittSubspaceLePred88 p (a k) : ℝ) / (θ * p ^ m)) := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [h, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
    (f := fun k => Real.exp (-(c * (IsWittSubspaceLePred88 p (a k) : ℝ) / (θ * p ^ m)))) fun _ _ =>
        (Real.exp_pos _).le]
  rfl

private lemma sum_prod_eq_lem_146 (p m N : ℕ) (θ : ℝ) (a : Fin N → Fin (m + 1) → ℕ) :
    ∏ k, IsSuppLePred2 p m θ 1 (a k) = IsExpAbsSumEqPred p m θ (∑ k, IsWittSubspaceLePred88 p (a k)) := by
  rw [exp_sum_prod_eq_lem_2, IsExpAbsSumEqPred]

private lemma ncard_abs_sum_le_lem_16 {γ : Type*} (D : γ → ℕ) (P : γ → Prop) [DecidablePred P] (F : γ → ℝ≥0∞)
    (e : ℕ → ℝ≥0∞) (hF : ∀ a, F a = e (D a)) (V : ℕ) (hfin : ∀ S, {a | D a = S ∧ P a}.Finite) :
    ∑ S ∈ Finset.range (V + 1), e S * ({a | D a = S ∧ P a}.ncard : ℝ≥0∞) =
      ∑' a, if D a ≤ V ∧ P a then F a else 0 := by
  calc ∑ S ∈ Finset.range (V + 1), e S * ({a | D a = S ∧ P a}.ncard : ℝ≥0∞) =
        ∑ S ∈ Finset.range (V + 1), ∑' a, if D a = S ∧ P a then F a else 0 :=
        Finset.sum_congr rfl fun S _ => by
          rw [ncard_abs_sum_eq_lem D P S (hfin S), ← ENNReal.tsum_mul_left]
          refine tsum_congr fun a => ?_
          split_ifs with h
          · rw [mul_one, hF, h.1]
          · rw [mul_zero]
    _ = ∑' a, ∑ S ∈ Finset.range (V + 1), if D a = S ∧ P a then F a else 0 :=
        (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
    _ = ∑' a, if D a ≤ V ∧ P a then F a else 0 := tsum_congr fun a => by
        by_cases hP : P a
        · simp only [hP, and_true]
          rw [Finset.sum_ite_eq]
          simp [Finset.mem_range, Nat.lt_succ_iff]
        · simp [hP]

private lemma exp_le_lem_614 {x n d T : ℝ} (hx : 0 ≤ x) (hT : 0 < T) (hd : d < n * (1 - x) * T) :
    Real.exp (-(1 * d / T)) ≤ Real.exp (x * (n * (1 - x))) * Real.exp (-((1 + x) * d / T)) := by
  have h : d / T ≤ n * (1 - x) := by
    rw [div_le_iff₀ hT]
    linarith
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have e : (1 + x) * d / T = d / T + x * (d / T) := by ring
  rw [e, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h hx]

private lemma exp_le_lem_124 {x s U T : ℝ} (hx : 0 ≤ x) (hT : 0 < T) (hs : U ≤ s) :
    Real.exp (-(1 * s / T)) ≤ Real.exp (-(x * U / T)) * Real.exp (-((1 - x) * s / T)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : x * U / T ≤ x * s / T := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hx) hT.le
  have e : (1 - x) * s / T = s / T - x * s / T := by ring
  rw [e, one_mul]
  linarith

private lemma convex_measure_prop_of_matrix_sum_lem {x θ : ℝ} {m b : ℕ} (hx : 0 < x) (hx1 : x ≤ 1 / 16) (hθ : 8 ≤ θ)
    (hb : ((m : ℝ) + 1) * x ^ 2 = 2 * b) :
    Real.exp (x * (((m : ℝ) + 1) * (1 - x))) * (Real.exp (2 * (1 + x) / θ) / (1 + x) ^ (m + 1)) ≤
      2 / 2 ^ b := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x - 5 / 8 * x ^ 2 := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; nlinarith
  have hyx : y ≤ x := by rw [hy]; nlinarith
  have matrix_linear_eq_lem_5150 : Real.exp y ≤ 1 + x := by
    have h := Real.exp_bound' (n := 3) hy0 (by linarith) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    have h2 : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy0 hyx 2
    have h3 : y ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hy0 hyx 3
    have h4 : x ^ 3 ≤ x ^ 2 / 16 := by nlinarith
    nlinarith [sq_nonneg x]
  have deriv_coeff_nat_deg_le_lem_6 : Real.exp (((m : ℝ) + 1) * y) ≤ (1 + x) ^ (m + 1) := by
    rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos y).le matrix_linear_eq_lem_5150 _
  have h_step_hyp_27092 : 2 * (1 + x) / θ ≤ 17 / 64 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have he1 : Real.exp (2 * (1 + x) / θ) ≤ 2 :=
    calc Real.exp (2 * (1 + x) / θ) ≤ Real.exp (17 / 64) := Real.exp_le_exp.mpr h_step_hyp_27092
      _ ≤ 1 / (1 - 17 / 64) := (Real.exp_bound_div_one_sub_of_interval' (by norm_num)
          (by norm_num)).le
      _ ≤ 2 := by norm_num
  have matrix_linear_eq_lem_6442 : (2 : ℝ) ^ b ≤ Real.exp (3 / 4 * b) := by
    rw [mul_comm, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    have := Real.quadratic_le_exp_of_nonneg (x := 3 / 4) (by norm_num)
    norm_num at this ⊢
    linarith
  have h_eq_hyp_1590 : Real.exp (-(3 / 4 * b)) ≤ 1 / 2 ^ b := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) matrix_linear_eq_lem_6442
  have hsub : x * (((m : ℝ) + 1) * (1 - x)) - ((m : ℝ) + 1) * y = -(3 / 4 * b) := by
    rw [hy]
    linear_combination (-3 / 8 : ℝ) * hb
  calc Real.exp (x * (((m : ℝ) + 1) * (1 - x))) * (Real.exp (2 * (1 + x) / θ) / (1 + x) ^ (m + 1)) =
        Real.exp (2 * (1 + x) / θ) * Real.exp
            (x * (((m : ℝ) + 1) * (1 - x))) / (1 + x) ^ (m + 1) := by
        ring
    _ ≤ Real.exp (2 * (1 + x) / θ) * Real.exp (x * (((m : ℝ) + 1) * (1 - x))) /
        Real.exp (((m : ℝ) + 1) * y) := div_le_div_of_nonneg_left (by positivity)
            (Real.exp_pos _) deriv_coeff_nat_deg_le_lem_6
    _ = Real.exp (2 * (1 + x) / θ) * Real.exp (-(3 / 4 * b)) := by
        rw [mul_div_assoc, ← Real.exp_sub, hsub]
    _ ≤ 2 * (1 / 2 ^ b) := mul_le_mul he1 h_eq_hyp_1590 (Real.exp_pos _).le (by norm_num)
    _ = 2 / 2 ^ b := by ring

private lemma integral_le_lem_122 {x θ : ℝ} {m b N : ℕ} (hx : 0 < x) (hx1 : x ≤ 1 / 16) (hθ : 8 ≤ θ)
    (hb : ((m : ℝ) + 1) * x ^ 2 = 2 * b) (h_mem_hyp_4052 : 3 ≤ b) (hN : 1 ≤ N) :
    Real.exp (-(x * (N * ((m : ℝ) + 1) * (1 + 2 * x)))) *
      (Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1)) ^ N ≤ 1 / 4 := by
  have h1x : 0 < 1 - x := by linarith
  have matrix_linear_le_lem_796 : 1 ≤ (1 - x) * Real.exp (x + 16 / 15 * x ^ 2) := by
    have h := Real.add_one_le_exp (x / (1 - x))
    have hq : x / (1 - x) ≤ x + 16 / 15 * x ^ 2 := by
      rw [div_le_iff₀ h1x]
      nlinarith
    have e : (1 - x) * (x / (1 - x) + 1) = 1 := by field_simp; ring
    calc (1 : ℝ) = (1 - x) * (x / (1 - x) + 1) := e.symm
      _ ≤ (1 - x) * Real.exp (x / (1 - x)) := mul_le_mul_of_nonneg_left h h1x.le
      _ ≤ (1 - x) * Real.exp (x + 16 / 15 * x ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) h1x.le
  have hρ : Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1) ≤
      Real.exp (1 / 4) * Real.exp (((m : ℝ) + 1) * (x + 16 / 15 * x ^ 2)) := by
    rw [div_le_iff₀ (pow_pos h1x _)]
    have deriv_coeff_nat_deg_le_lem_6 : 1 ≤ (1 - x) ^ (m + 1) * Real.exp (((m : ℝ) + 1) * (x + 16 / 15 * x ^ 2)) := by
      rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul, ← mul_pow]
      exact one_le_pow₀ matrix_linear_le_lem_796
    have he : Real.exp (2 * (1 - x) / θ) ≤ Real.exp (1 / 4) := by
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 (Real.exp_pos (1 / 4)).le]
  have hA : Real.exp (-(x * (((m : ℝ) + 1) * (1 + 2 * x)))) *
      (Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1)) ≤ 1 / 4 :=
    calc Real.exp (-(x * (((m : ℝ) + 1) * (1 + 2 * x)))) *
          (Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1)) ≤
          Real.exp (-(x * (((m : ℝ) + 1) * (1 + 2 * x)))) *
            (Real.exp (1 / 4) * Real.exp (((m : ℝ) + 1) * (x + 16 / 15 * x ^ 2))) :=
          mul_le_mul_of_nonneg_left hρ (Real.exp_pos _).le
      _ = Real.exp (1 / 4 - 28 / 15 * b) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          linear_combination (-14 / 15 : ℝ) * hb
      _ ≤ Real.exp (-5) := by
          apply Real.exp_le_exp.mpr
          have : (3 : ℝ) ≤ b := by exact_mod_cast h_mem_hyp_4052
          linarith
      _ ≤ 1 / 4 := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 5])
  have h_ne_zero_hyp_1368 : 0 ≤ Real.exp (-(x * (((m : ℝ) + 1) * (1 + 2 * x)))) *
      (Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1)) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le (pow_pos h1x _).le)
  rw [show -(x * (N * ((m : ℝ) + 1) * (1 + 2 * x))) =
      (N : ℝ) * -(x * (((m : ℝ) + 1) * (1 + 2 * x))) by ring,
    Real.exp_nat_mul, ← mul_pow]
  exact (pow_le_of_le_one h_ne_zero_hyp_1368 (by linarith) (by omega)).trans hA

private lemma sum_eq_lem_1762 {ι κ : Type*} (s : Finset κ) (t : Finset ι) (e : κ → ℝ≥0∞) (c : ℝ≥0∞)
    (B : ι → κ → ℝ≥0∞) :
    ∑ S ∈ s, e S * (c * ∑ i ∈ t, B i S) = c * ∑ i ∈ t, ∑ S ∈ s, e S * B i S := by
  calc ∑ S ∈ s, e S * (c * ∑ i ∈ t, B i S) = ∑ S ∈ s, ∑ i ∈ t, c * (e S * B i S) :=
        Finset.sum_congr rfl fun S _ => by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = c * ∑ i ∈ t, ∑ S ∈ s, e S * B i S := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]

private lemma prod_le_of_sum_lem_6 (p m N : ℕ) (θ c L : ℝ) (K R : ℝ≥0∞) (i : Fin N)
    (hw : ∀ α : Fin (m + 1) → ℕ, (IsWittSubspaceLePred88 p α : ℝ) < L → IsSuppLePred2 p m θ 1 α ≤
        K * IsSuppLePred2 p m θ c α)
    (h_ne_zero_hyp_806 : expSumDef_2 p m θ c ≤ R * expSumDef_2 p m θ 1) :
    ∑' a : Fin N → Fin (m + 1) → ℕ,
        (if (IsWittSubspaceLePred88 p (a i) : ℝ) < L then ∏ k, IsSuppLePred2 p m θ 1 (a k) else 0) ≤
      K * R * expSumDef_2 p m θ 1 ^ N := by
  calc ∑' a : Fin N → Fin (m + 1) → ℕ,
        (if (IsWittSubspaceLePred88 p (a i) : ℝ) < L then ∏ k, IsSuppLePred2 p m θ 1 (a k) else 0) ≤
      ∑' a : Fin N → Fin (m + 1) → ℕ,
        K * ∏ k, (if k = i then IsSuppLePred2 p m θ c else IsSuppLePred2 p m θ 1) (a k) :=
        ENNReal.tsum_le_tsum fun a => by
          split_ifs with h
          · calc ∏ k, IsSuppLePred2 p m θ 1 (a k) ≤
                ∏ k, ((if k = i then K else 1) *
                  (if k = i then IsSuppLePred2 p m θ c else IsSuppLePred2 p m θ 1) (a k)) :=
                Finset.prod_le_prod fun k _ => by
                  split_ifs with hk
                  · subst hk
                    exact hw (a k) h
                  · rw [one_mul]
              _ = K * ∏ k, (if k = i then IsSuppLePred2 p m θ c else IsSuppLePred2 p m θ 1) (a k) := by
                rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ i)]
          · simp
    _ = K * ∏ k, ∑' α, (if k = i then IsSuppLePred2 p m θ c else IsSuppLePred2 p m θ 1) α := by
        rw [ENNReal.tsum_mul_left, sum_prod_eq_lem_96]
    _ ≤ K * ∏ k : Fin N, ((if k = i then R else 1) * expSumDef_2 p m θ 1) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun k _ => ?_) (by simp)
        split_ifs
        · exact h_ne_zero_hyp_806
        · rw [one_mul]
          exact le_rfl
    _ = K * R * expSumDef_2 p m θ 1 ^ N := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ i),
            Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, mul_assoc]

private lemma sum_prod_le_lem_62 (p m N V : ℕ) (θ c : ℝ) (K R : ℝ≥0∞)
    (hw : ∀ a : Fin N → Fin (m + 1) → ℕ, V < ∑ k, IsWittSubspaceLePred88 p (a k) →
      ∏ k, IsSuppLePred2 p m θ 1 (a k) ≤ K * ∏ k, IsSuppLePred2 p m θ c (a k))
    (h_ne_zero_hyp_806 : expSumDef_2 p m θ c ≤ R * expSumDef_2 p m θ 1) :
    ∑' a : Fin N → Fin (m + 1) → ℕ,
        (if ∑ k, IsWittSubspaceLePred88 p (a k) ≤ V ∧ True then 0 else ∏ k, IsSuppLePred2 p m θ 1 (a k)) ≤
      K * R ^ N * expSumDef_2 p m θ 1 ^ N := by
  calc ∑' a : Fin N → Fin (m + 1) → ℕ,
        (if ∑ k, IsWittSubspaceLePred88 p (a k) ≤ V ∧ True then 0 else ∏ k, IsSuppLePred2 p m θ 1 (a k)) ≤
      ∑' a : Fin N → Fin (m + 1) → ℕ, K * ∏ k, IsSuppLePred2 p m θ c (a k) :=
        ENNReal.tsum_le_tsum fun a => by
          split_ifs with h
          · simp
          · exact hw a (by simpa using h)
    _ = K * expSumDef_2 p m θ c ^ N := by
        rw [ENNReal.tsum_mul_left, sum_prod_eq_lem_96 N (fun _ => IsSuppLePred2 p m θ c), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        rfl
    _ ≤ K * (R * expSumDef_2 p m θ 1) ^ N := by gcongr
    _ = K * R ^ N * expSumDef_2 p m θ 1 ^ N := by rw [mul_pow, mul_assoc]

private lemma ncard_abs_le_of_prod_lem (p m N V : ℕ) (θ L : ℝ) (K : ℝ≥0∞) (hp : 0 < p) (i : Fin N)
    (h_step_hyp_34028 : ∑' a : Fin N → Fin (m + 1) → ℕ,
      (if (IsWittSubspaceLePred88 p (a i) : ℝ) < L then ∏ k, IsSuppLePred2 p m θ 1 (a k) else 0) ≤ K) :
    ∑ S ∈ Finset.range (V + 1), IsExpAbsSumEqPred p m θ S *
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, IsWittSubspaceLePred88 p (a k) = S ∧
            (IsWittSubspaceLePred88 p (a i) : ℝ) < L}.ncard : ℝ≥0∞) ≤
      K := by
  have h := ncard_abs_sum_le_lem_16 (γ := Fin N → Fin (m + 1) → ℕ) (fun a => ∑ k : Fin N, IsWittSubspaceLePred88 p (a k))
    (fun a => (IsWittSubspaceLePred88 p (a i) : ℝ) < L) (fun a => ∏ k : Fin N, IsSuppLePred2 p m θ 1 (a k))
        (IsExpAbsSumEqPred p m θ)
    (fun a => sum_prod_eq_lem_146 p m N θ a) V fun S =>
        (abs_eq_lem_320 p m N S hp).subset fun a ha => ha.1
  refine h.trans_le (le_trans (ENNReal.tsum_le_tsum fun a => ?_) h_step_hyp_34028)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.2 h2
  · simp
  · exact le_rfl

private lemma card_le_lem_214 (p m N q V : ℕ) (θ L : ℝ) (K : ℝ≥0∞) (hp : 0 < p)
    (hcon : ∀ S ≤ V, {a : Fin N → Fin (m + 1) → ℕ | ∑ k, IsWittSubspaceLePred88 p (a k) = S}.ncard ≤
      q * ∑ i : Fin N, {a : Fin N → Fin (m + 1) → ℕ | ∑ k, IsWittSubspaceLePred88 p (a k) = S ∧
        (IsWittSubspaceLePred88 p (a i) : ℝ) < L}.ncard)
    (h_step_hyp_34028 : ∀ i : Fin N, ∑' a : Fin N → Fin (m + 1) → ℕ,
      (if (IsWittSubspaceLePred88 p (a i) : ℝ) < L then ∏ k, IsSuppLePred2 p m θ 1 (a k) else 0) ≤ K) :
    ∑ S ∈ Finset.range (V + 1), IsExpAbsSumEqPred p m θ S *
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, IsWittSubspaceLePred88 p (a k) = S ∧ True}.ncard : ℝ≥0∞) ≤
      q * (N * K) := by
  have hF : ∀ a : Fin N → Fin (m + 1) → ℕ, ∏ k, IsSuppLePred2 p m θ 1 (a k) =
      IsExpAbsSumEqPred p m θ (∑ k, IsWittSubspaceLePred88 p (a k)) := sum_prod_eq_lem_146 p m N θ
  calc ∑ S ∈ Finset.range (V + 1), IsExpAbsSumEqPred p m θ S *
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, IsWittSubspaceLePred88 p (a k) = S ∧ True}.ncard : ℝ≥0∞) ≤
      ∑ S ∈ Finset.range (V + 1), IsExpAbsSumEqPred p m θ S * ((q : ℝ≥0∞) * ∑ i : Fin N,
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, IsWittSubspaceLePred88 p (a k) = S ∧
          (IsWittSubspaceLePred88 p (a i) : ℝ) < L}.ncard : ℝ≥0∞)) := by
        refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (by simp)
        have h := hcon S (Nat.lt_succ_iff.mp (Finset.mem_range.mp hS))
        simp only [and_true]
        exact_mod_cast h
    _ = q * ∑ i : Fin N, ∑ S ∈ Finset.range (V + 1), IsExpAbsSumEqPred p m θ S *
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, IsWittSubspaceLePred88 p (a k) = S ∧
          (IsWittSubspaceLePred88 p (a i) : ℝ) < L}.ncard : ℝ≥0∞) := sum_eq_lem_1762 _ _ _ _ _
    _ ≤ q * ∑ _i : Fin N, K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            ncard_abs_le_of_prod_lem p m N V θ L K hp i (h_step_hyp_34028 i)) (by simp)
    _ = q * (N * K) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem combinatorics_graph_lt_lem_132 : IsWittSubspaceEqPred1422 := by
  intro hM p N q b X m θ hp hN hb hX hm hθ
  have hp0 : 0 < p := by omega
  have h_eq_hyp_7056 : (0 : ℝ) < p := by exact_mod_cast hp0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_eq_hyp_3120 : (8 : ℝ) ≤ θ := by nlinarith
  have h_ne_zero_hyp_2022 : 0 < θ := by linarith
  have val_fld_2864 : 0 < θ * (p : ℝ) ^ m := mul_pos h_ne_zero_hyp_2022 (pow_pos h_eq_hyp_7056 m)
  have h_eq_hyp_3972 : (16 : ℝ) ≤ X := by exact_mod_cast hX
  have h_mem_hyp_3608 : (X : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hx0 : (0 : ℝ) < 1 / (X : ℝ) := div_pos one_pos (by linarith)
  have hx1 : (1 : ℝ) / (X : ℝ) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) h_eq_hyp_3972
  have artin_galois_exists_lem_376 : ((m : ℝ) + 1) * (1 / (X : ℝ)) ^ 2 = 2 * (b : ℝ) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) hm
    push_cast at h
    rw [h]
    calc (X : ℝ) ^ 2 * (2 * (b : ℝ)) * (1 / (X : ℝ)) ^ 2 =
          2 * (b : ℝ) * ((X : ℝ) * (1 / (X : ℝ))) ^ 2 := by
          ring
      _ = 2 * (b : ℝ) := by rw [mul_one_div_cancel h_mem_hyp_3608, one_pow, mul_one]
  have h_mem_hyp_4052 : 3 ≤ b := by
    have h_dvd_hyp_98 : 8 ≤ 2 ^ b := le_trans (by nlinarith) hb
    by_contra h
    push_neg at h
    interval_cases b <;> norm_num at h_dvd_hyp_98
  obtain ⟨prop_fld_1538, h_step_hyp_15548, -⟩ := hM p m θ 1 hp h_ne_zero_hyp_2022 one_pos
  have h_mem_hyp_444 := (hM p m θ (1 + 1 / (X : ℝ)) hp h_ne_zero_hyp_2022 (by linarith)).2.2
  have h_step_hyp_29554 := (hM p m θ (1 - 1 / (X : ℝ)) hp h_ne_zero_hyp_2022 (by linarith)).2.2
  by_contra hcon
  push_neg at hcon
  set U : ℝ := (N : ℝ) * ((m : ℝ) + 1) * (1 + 2 / (X : ℝ)) * θ * (p : ℝ) ^ m with hU
  set L : ℝ := ((m : ℝ) + 1) * (1 - 1 / (X : ℝ)) * θ * (p : ℝ) ^ m with hL
  have h_le_hyp_6554 : 0 ≤ U := by rw [hU]; positivity
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = ⌊U⌋₊ := ⟨_, rfl⟩
  obtain ⟨h_eq_hyp_9212, h_mem_hyp_370⟩ : ∃ K : ℝ≥0∞, K = ENNReal.ofReal
      (Real.exp (1 / (X : ℝ) * (((m : ℝ) + 1) * (1 - 1 / (X : ℝ))))) :=
    ⟨_, rfl⟩
  obtain ⟨KU, hKU⟩ : ∃ K : ℝ≥0∞, K = ENNReal.ofReal
      (Real.exp (-(1 / (X : ℝ) * U / (θ * (p : ℝ) ^ m)))) := ⟨_, rfl⟩
  obtain ⟨CoreArithmeticNs1730, hRA⟩ : ∃ R : ℝ≥0∞,
      R = ENNReal.ofReal (Real.exp (2 * (1 + 1 / (X : ℝ)) / θ) / (1 + 1 / (X : ℝ)) ^ (m + 1)) :=
          ⟨_, rfl⟩
  obtain ⟨IsLogSumNeZeroPred6, hRT⟩ : ∃ R : ℝ≥0∞,
      R = ENNReal.ofReal (Real.exp (2 * (1 - 1 / (X : ℝ)) / θ) / (1 - 1 / (X : ℝ)) ^ (m + 1)) :=
          ⟨_, rfl⟩
  rw [← hRA] at h_mem_hyp_444
  rw [← hRT] at h_step_hyp_29554
  have h_step_hyp_34028 : ∀ i : Fin N, ∑' a : Fin N → Fin (m + 1) → ℕ,
      (if (IsWittSubspaceLePred88 p (a i) : ℝ) < L then ∏ k, IsSuppLePred2 p m θ 1 (a k) else 0) ≤
        h_eq_hyp_9212 * CoreArithmeticNs1730 * expSumDef_2 p m θ 1 ^ N := by
    intro i
    refine prod_le_of_sum_lem_6 p m N θ (1 + 1 / (X : ℝ)) L h_eq_hyp_9212 CoreArithmeticNs1730 i (fun α h => ?_) h_mem_hyp_444
    rw [h_mem_hyp_370]
    unfold IsSuppLePred2
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (exp_le_lem_614 hx0.le val_fld_2864 (lt_of_lt_of_eq h (by rw [hL]; ring)))
  have htail := sum_prod_le_lem_62 p m N V θ (1 - 1 / (X : ℝ)) KU IsLogSumNeZeroPred6 (fun a h => by
      have h_eq_hyp_8248 : U ≤ ((∑ k, IsWittSubspaceLePred88 p (a k) : ℕ) : ℝ) := by
        have h1 := Nat.lt_floor_add_one U
        have h2 : (V : ℝ) + 1 ≤ ((∑ k, IsWittSubspaceLePred88 p (a k) : ℕ) : ℝ) := by
          have h3 := Nat.succ_le_of_lt h
          exact_mod_cast h3
        rw [← hV] at h1
        linarith
      rw [exp_sum_prod_eq_lem_2, exp_sum_prod_eq_lem_2, hKU, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (exp_le_lem_124 hx0.le val_fld_2864 h_eq_hyp_8248)) h_step_hyp_29554
  have h_eq_hyp_1326 := card_le_lem_214 p m N q V θ L (h_eq_hyp_9212 * CoreArithmeticNs1730 * expSumDef_2 p m θ 1 ^ N) hp0
    (fun S hS => hcon S (by rw [hV] at hS; exact (Nat.le_floor_iff h_le_hyp_6554).mp hS)) h_step_hyp_34028
  have hsplit : expSumDef_2 p m θ 1 ^ N ≤ q * (N * (h_eq_hyp_9212 * CoreArithmeticNs1730 * expSumDef_2 p m θ 1 ^ N)) +
      KU * IsLogSumNeZeroPred6 ^ N * expSumDef_2 p m θ 1 ^ N := by
    have h_le_hyp_7034 : ∑' a : Fin N → Fin (m + 1) → ℕ, ∏ k, IsSuppLePred2 p m θ 1 (a k) =
        expSumDef_2 p m θ 1 ^ N := by
      rw [sum_prod_eq_lem_96 N (fun _ => IsSuppLePred2 p m θ 1), Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rfl
    have h_step_hyp_26934 := ncard_abs_sum_le_lem_16 (fun a : Fin N → Fin (m + 1) → ℕ => ∑ k, IsWittSubspaceLePred88 p (a k))
        (fun _ => True)
      (fun a => ∏ k, IsSuppLePred2 p m θ 1 (a k)) (IsExpAbsSumEqPred p m θ)
      (sum_prod_eq_lem_146 p m N θ) V fun S => (abs_eq_lem_320 p m N S hp0).subset fun a ha => ha.1
    rw [← h_le_hyp_7034]
    calc ∑' a : Fin N → Fin (m + 1) → ℕ, ∏ k, IsSuppLePred2 p m θ 1 (a k) =
        ∑' a : Fin N → Fin (m + 1) → ℕ,
          (if ∑ k, IsWittSubspaceLePred88 p (a k) ≤ V ∧ True then ∏ k, IsSuppLePred2 p m θ 1 (a k) else 0) +
        ∑' a : Fin N → Fin (m + 1) → ℕ,
          (if ∑ k, IsWittSubspaceLePred88 p (a k) ≤ V ∧ True then 0 else ∏ k, IsSuppLePred2 p m θ 1 (a k)) := by
          rw [← ENNReal.tsum_add]
          exact tsum_congr fun a => by split_ifs <;> simp
      _ ≤ _ := by
          rw [h_le_hyp_7034]
          exact add_le_add (h_step_hyp_26934.symm.le.trans h_eq_hyp_1326) htail
  have h_le_hyp_956 : h_eq_hyp_9212 * CoreArithmeticNs1730 ≤ ENNReal.ofReal (2 / 2 ^ b) := by
    rw [h_mem_hyp_370, hRA, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (convex_measure_prop_of_matrix_sum_lem hx0 hx1 h_eq_hyp_3120 artin_galois_exists_lem_376)
  have hUT : 1 / (X : ℝ) * U / (θ * (p : ℝ) ^ m) =
      1 / (X : ℝ) * (N * ((m : ℝ) + 1) * (1 + 2 * (1 / (X : ℝ)))) := by
    rw [mul_div_assoc]
    congr 1
    rw [div_eq_iff val_fld_2864.ne', hU]
    ring
  have h_le_hyp_5566 : KU * IsLogSumNeZeroPred6 ^ N ≤ ENNReal.ofReal (1 / 4) := by
    have h1x : (0 : ℝ) ≤ 1 - 1 / (X : ℝ) := by linarith
    rw [hKU, hRT, ← ENNReal.ofReal_pow (div_nonneg (Real.exp_pos _).le (pow_nonneg h1x _)),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, hUT]
    exact ENNReal.ofReal_le_ofReal (integral_le_lem_122 hx0 hx1 h_eq_hyp_3120 artin_galois_exists_lem_376 h_mem_hyp_4052 hN)
  have h_dvd_hyp_110 : (q : ℝ≥0∞) * N * (h_eq_hyp_9212 * CoreArithmeticNs1730) ≤ ENNReal.ofReal (1 / 4) := by
    have h_dvd_hyp_98 : (8 : ℝ) * (q + 1) * N ≤ 2 ^ b := by exact_mod_cast hb
    calc (q : ℝ≥0∞) * N * (h_eq_hyp_9212 * CoreArithmeticNs1730) ≤ (q : ℝ≥0∞) * N * ENNReal.ofReal (2 / 2 ^ b) := by gcongr
      _ = ENNReal.ofReal (q * N * (2 / 2 ^ b)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_natCast,
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (1 / 4) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q := by positivity
          nlinarith
  have h_step_hyp_40776 : (q : ℝ≥0∞) * N * (h_eq_hyp_9212 * CoreArithmeticNs1730) + KU * IsLogSumNeZeroPred6 ^ N < 1 := by
    calc (q : ℝ≥0∞) * N * (h_eq_hyp_9212 * CoreArithmeticNs1730) + KU * IsLogSumNeZeroPred6 ^ N ≤
          ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) :=
          add_le_add h_dvd_hyp_110 h_le_hyp_5566
      _ = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      _ < 1 := ENNReal.ofReal_lt_one.mpr (by norm_num)
  have h_ne_zero_hyp_1450 : expSumDef_2 p m θ 1 ^ N ≠ 0 := pow_ne_zero _ prop_fld_1538
  have h_ne_hyp_30 : expSumDef_2 p m θ 1 ^ N ≠ ⊤ := ENNReal.pow_ne_top_iff.2 (.inl h_step_hyp_15548)
  have hlt := ENNReal.mul_lt_mul_right h_ne_zero_hyp_1450 h_ne_hyp_30 h_step_hyp_40776
  have heq : (q : ℝ≥0∞) * (N * (h_eq_hyp_9212 * CoreArithmeticNs1730 * expSumDef_2 p m θ 1 ^ N)) + KU * IsLogSumNeZeroPred6 ^ N * expSumDef_2 p m
      θ 1 ^ N =
      ((q : ℝ≥0∞) * N * (h_eq_hyp_9212 * CoreArithmeticNs1730) + KU * IsLogSumNeZeroPred6 ^ N) * expSumDef_2 p m θ 1 ^ N := by ring
  rw [mul_one, mul_comm (expSumDef_2 p m θ 1 ^ N), ← heq] at hlt
  exact absurd (lt_of_le_of_lt hsplit hlt) (lt_irrefl _)

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
