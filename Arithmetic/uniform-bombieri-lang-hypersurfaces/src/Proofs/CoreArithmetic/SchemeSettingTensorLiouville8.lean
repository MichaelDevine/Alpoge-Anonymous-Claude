import Proofs.CoreArithmetic.SchemeSettingCoreArithmeticLe

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs184.SchemeSetting
open Finset Real

variable {K : Type} [Field K] {r m : ℕ}

def tensorLiouvilleDef_8 (y : Fin (m + 3) → K) (i : Fin (m + 3)) : K := (y i - y 1) * (y 2 - y 0) / ((y i - y 0) * (y 2 - y 1))

def ncard_supp_eq_zero_of_lin_indep_lem (k : Fin m) : Fin (m + 3) := k.succ.succ.succ

def prodDef_156 (y : Fin (m + 3) → K) (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : K := ∏ k, (y (τ (.inl k)) - y (τ (.inr k)))

def prodDef_12 (y : Fin (m + 3) → K) (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : K :=
  (∏ i, ∏ j ∈ Ioi i, (y (τ (.inl j)) - y (τ (.inl i)))) * ∏ i, ∏ j ∈ Ioi i, (y (τ (.inr j)) - y (τ (.inr i)))

def tensorLiouvilleDef_6 (y : Fin (m + 3) → K) : K := (y 2 - y 0) * (y 1 - y 0) / (y 2 - y 1)

def mvpolyPolyIdealDef (y : Fin (m + 3) → K) : K := tensorLiouvilleDef_6 y ^ (m + 1) / (∏ k : Fin (m + 2), (y k.succ - y 0)) ^ 2

theorem core_arithmetic_ne_zero_lem_712 : (2 : Fin (m + 3)) ≠ 0 := Fin.succ_ne_zero (1 : Fin (m + 2))
theorem core_arithmetic_ne_zero_lem_794 : (1 : Fin (m + 3)) ≠ 0 := Fin.succ_ne_zero (0 : Fin (m + 2))
theorem core_arithmetic_ne_lem_230 : (2 : Fin (m + 3)) ≠ 1 := fun h =>
  Fin.succ_ne_zero (0 : Fin (m + 1)) (Fin.succ_injective _ h)
theorem inj_ne_zero_lem_12 (k : Fin m) : 1 < ncard_supp_eq_zero_of_lin_indep_lem k := by
  rw [Fin.lt_def]; simp [ncard_supp_eq_zero_of_lin_indep_lem]

variable {y : Fin (m + 3) → K} (hy : Function.Injective y)
include hy

theorem core_arithmetic_ne_zero_lem_802 {i j : Fin (m + 3)} (h : i ≠ j) : y i - y j ≠ 0 := sub_ne_zero.2 (hy.ne h)

theorem core_arithmetic_ne_zero_lem_518 : tensorLiouvilleDef_6 y ≠ 0 :=
  div_ne_zero (mul_ne_zero (core_arithmetic_ne_zero_lem_802 hy core_arithmetic_ne_zero_lem_712) (core_arithmetic_ne_zero_lem_802 hy core_arithmetic_ne_zero_lem_794)) (core_arithmetic_ne_zero_lem_802 hy core_arithmetic_ne_lem_230)

theorem core_arithmetic_ne_zero_lem_672 : mvpolyPolyIdealDef y ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (core_arithmetic_ne_zero_lem_518 hy)) (pow_ne_zero _ (prod_ne_zero_iff.2 fun k _ => core_arithmetic_ne_zero_lem_802 hy k.succ_ne_zero))

theorem core_arithmetic_eq_lem_12054 {i j : Fin (m + 3)} (hi : i ≠ 0) (hj : j ≠ 0) :
    tensorLiouvilleDef_8 y i - tensorLiouvilleDef_8 y j = tensorLiouvilleDef_6 y * (y i - y j) / ((y i - y 0) * (y j - y 0)) := by
  have h1 := core_arithmetic_ne_zero_lem_802 hy hi
  have h2 := core_arithmetic_ne_zero_lem_802 hy hj
  have h3 := core_arithmetic_ne_zero_lem_802 hy core_arithmetic_ne_lem_230
  rw [tensorLiouvilleDef_8, tensorLiouvilleDef_8, tensorLiouvilleDef_6]
  field_simp
  ring

theorem core_arithmetic_ne_zero_lem_336 {i j : Fin (m + 3)} (hi : i ≠ 0) (hj : j ≠ 0) (h : i ≠ j) : tensorLiouvilleDef_8 y i - tensorLiouvilleDef_8 y j ≠ 0 := by
  rw [core_arithmetic_eq_lem_12054 hy hi hj]
  exact div_ne_zero (mul_ne_zero (core_arithmetic_ne_zero_lem_518 hy) (core_arithmetic_ne_zero_lem_802 hy h)) (mul_ne_zero (core_arithmetic_ne_zero_lem_802 hy hi) (core_arithmetic_ne_zero_lem_802 hy hj))

omit hy in
theorem core_arithmetic_eq_zero_lem_824 : tensorLiouvilleDef_8 y 0 = 0 := by simp [tensorLiouvilleDef_8]

omit hy in
theorem core_arithmetic_eq_zero_lem_26 : tensorLiouvilleDef_8 y 1 = 0 := by simp [tensorLiouvilleDef_8]

theorem core_arithmetic_ne_zero_lem_674 : tensorLiouvilleDef_8 y 2 = 1 := by
  rw [tensorLiouvilleDef_8, mul_comm]
  exact div_self (mul_ne_zero (core_arithmetic_ne_zero_lem_802 hy core_arithmetic_ne_zero_lem_712) (core_arithmetic_ne_zero_lem_802 hy core_arithmetic_ne_lem_230))

theorem core_arithmetic_exists_lem_850 (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (k : Fin r) : y (τ (.inl k)) - y (τ (.inr k)) ≠ 0 :=
  core_arithmetic_ne_zero_lem_802 hy (τ.injective.ne Sum.inl_ne_inr)

theorem inj_ne_zero_lem_28 (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : prodDef_156 y τ ≠ 0 := prod_ne_zero_iff.2 fun k _ => core_arithmetic_exists_lem_850 hy τ k

theorem matrix_det_ne_zero_lem_4 (f : Fin r → Fin (m + 3)) (hf : Function.Injective f) (i : Fin r) :
    ∀ j ∈ Ioi i, y (f j) - y (f i) ≠ 0 := fun _ hj => core_arithmetic_ne_zero_lem_802 hy (hf.ne (mem_Ioi.1 hj).ne')

theorem inj_sum_prod_ne_zero_lem (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : prodDef_12 y τ ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 (matrix_det_ne_zero_lem_4 hy _ (τ.injective.comp Sum.inl_injective) i))
    (prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 (matrix_det_ne_zero_lem_4 hy _ (τ.injective.comp Sum.inr_injective) i))

theorem sum_prod_mem_of_inj_lem (v : AbsoluteValue K ℝ) (f : Fin r → Fin (m + 3)) (hf : Function.Injective f) :
    log (v (∏ i, ∏ j ∈ Ioi i, (y (f j) - y (f i)))) = ∑ i, ∑ j ∈ Ioi i, log (v (y (f j) - y (f i))) := by
  rw [map_prod, log_prod fun i _ => v.ne_zero (prod_ne_zero_iff.2 (matrix_det_ne_zero_lem_4 hy f hf i))]
  refine sum_congr rfl fun i _ => ?_
  rw [map_prod, log_prod fun j hj => v.ne_zero (matrix_det_ne_zero_lem_4 hy f hf i j hj)]

theorem sum_eq_lem_116 (v : AbsoluteValue K ℝ) {D : Fin (m + 3) → Fin (m + 3) → ℝ} {μ : Fin (m + 3) → ℝ}
    (hD : ∀ i j, i ≠ j → D i j = log (v (y i - y j)) + (μ i + μ j)) (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) :
    sumDef_146 τ D = log (v (prodDef_156 y τ)) + ∑ i, μ i ∧ sumDef_152 τ D = log (v (prodDef_12 y τ)) + (r - 1) * ∑ i, μ i := by
  have hl := τ.injective.comp Sum.inl_injective
  have hr := τ.injective.comp Sum.inr_injective
  have row : ∀ f : Fin r → Fin (m + 3), Function.Injective f → ∑ i, ∑ j ∈ Ioi i, D (f j) (f i) =
      ∑ i, ∑ j ∈ Ioi i, log (v (y (f j) - y (f i))) + ∑ i, ∑ j ∈ Ioi i, (μ (f j) + μ (f i)) := fun f hf => by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj => hD _ _ (hf.ne (mem_Ioi.1 hj).ne')
  constructor
  · rw [← sum_eq_lem_198 τ, prodDef_156, map_prod, log_prod fun k _ => v.ne_zero (core_arithmetic_exists_lem_850 hy τ k), sumDef_146, sumDef_146,
      ← sum_add_distrib]
    exact sum_congr rfl fun k _ => hD _ _ (τ.injective.ne Sum.inl_ne_inr)
  · have h := inj_sum_prod_ne_zero_lem hy τ
    rw [prodDef_12] at h
    rw [← sum_eq_lem_1694 τ, prodDef_12, map_mul, log_mul (v.ne_zero (left_ne_zero_of_mul h)) (v.ne_zero (right_ne_zero_of_mul h)),
      sum_prod_mem_of_inj_lem hy v (fun k => τ (.inl k)) hl, sum_prod_mem_of_inj_lem hy v (fun k => τ (.inr k)) hr, sumDef_152, sumDef_152,
      row (fun k => τ (.inl k)) hl, row (fun k => τ (.inr k)) hr]
    ring

theorem abs_sum_exists_lem_30 (hr : 5 ≤ r) (τ₁ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (v : AbsoluteValue K ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (core_arithmetic_eq_lem_15176 : ∀ a b, v (a + b) ≤ exp κ * max (v a) (v b)) :
    ∃ (p : Fin m → Fin (m + 3)) (τ₀ : Fin r ⊕ Fin r ≃ Fin (m + 3)), (∀ k, p k ≠ 0 ∧ p k < ncard_supp_eq_zero_of_lin_indep_lem k) ∧
      ∀ (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (c : ℝ),
        (c ≤ 0 ∨ ∃ k, c ≤ |log (v (tensorLiouvilleDef_8 y (ncard_supp_eq_zero_of_lin_indep_lem k) - tensorLiouvilleDef_8 y (p k)))|) →
        (r - 1) * (log (v (prodDef_156 y τ)) + ∑ k, log (v (tensorLiouvilleDef_8 y (ncard_supp_eq_zero_of_lin_indep_lem k) - tensorLiouvilleDef_8 y (p k))) + c) ≤
          3 * log (v (prodDef_12 y τ₀)) + (r - 1) * log (v (mvpolyPolyIdealDef y)) + 32 * r ^ 4 * κ := by
  classical
  set L : Fin (m + 3) → Fin (m + 3) → ℝ := fun i j => log (v (tensorLiouvilleDef_8 y i - tensorLiouvilleDef_8 y j)) with hL
  obtain ⟨Λ₀, h_le_hyp_13046⟩ := Finite.exists_le fun q : Fin (m + 3) × Fin (m + 3) => |L q.1 q.2|
  obtain ⟨Λ, h_le_hyp_6862, hΛ⟩ : ∃ Λ : ℝ, 0 < Λ ∧ ∀ i j, -Λ < L i j ∧ L i j < Λ :=
    ⟨Λ₀ + 1, by linarith [h_le_hyp_13046 (0, 0), abs_nonneg (L 0 0)], fun i j => abs_lt.1 (by linarith [h_le_hyp_13046 (i, j)])⟩
  obtain ⟨D, hD0, hD1, val_fld_5152⟩ : ∃ D : Fin (m + 3) → Fin (m + 3) → ℝ, (∀ i, D i i = -Λ) ∧
      (∀ i j, i ≠ j → i = 0 ∨ j = 0 → D i j = Λ) ∧ ∀ i j, i ≠ j → i ≠ 0 → j ≠ 0 → D i j = L i j :=
    ⟨fun i j => if i = j then -Λ else if i = 0 ∨ j = 0 then Λ else L i j, fun i => if_pos rfl,
      fun i j h h' => (if_neg h).trans (if_pos h'), fun i j h h1 h2 => (if_neg h).trans (if_neg (by tauto))⟩
  have hb : ∀ i j, -Λ ≤ D i j ∧ D i j ≤ Λ := fun i j => by
    by_cases h : i = j
    · rw [h, hD0]; constructor <;> linarith
    · by_cases h' : i = 0 ∨ j = 0
      · rw [hD1 i j h h']; constructor <;> linarith
      · rw [val_fld_5152 i j h (by tauto) (by tauto)]; exact ⟨(hΛ i j).1.le, (hΛ i j).2.le⟩
  set μ : Fin (m + 3) → ℝ := fun i =>
    if i = 0 then Λ - log (v (tensorLiouvilleDef_6 y)) / 2 else log (v (tensorLiouvilleDef_6 y)) / 2 - log (v (y i - y 0)) with hμ
  have hD : ∀ i j, i ≠ j → D i j = log (v (y i - y j)) + (μ i + μ j) := fun i j h => by
    by_cases hi : i = 0
    · rw [hD1 i j h (.inl hi)]
      subst hi
      simp only [hμ, if_neg h.symm, if_true, v.map_sub (y 0)]
      ring
    · by_cases hj : j = 0
      · rw [hD1 i j h (.inr hj)]
        subst hj
        simp only [hμ, if_neg hi, if_true]
        ring
      · have h1 := v.ne_zero (core_arithmetic_ne_zero_lem_518 hy)
        have h2 := v.ne_zero (core_arithmetic_ne_zero_lem_802 hy h)
        have h3 := v.ne_zero (core_arithmetic_ne_zero_lem_802 hy hi)
        have h4 := v.ne_zero (core_arithmetic_ne_zero_lem_802 hy hj)
        rw [val_fld_5152 i j h hi hj]
        simp only [hL, hμ, if_neg hi, if_neg hj]
        rw [core_arithmetic_eq_lem_12054 hy hi hj, map_div₀, map_mul, map_mul, log_div (mul_ne_zero h1 h2) (mul_ne_zero h3 h4),
          log_mul h1 h2, log_mul h3 h4]
        ring
  have symm : ∀ i j, D i j = D j i := fun i j => by
    by_cases h : i = j
    · rw [h]
    · rw [hD i j h, hD j i (Ne.symm h), v.map_sub, add_comm (μ i)]
  have IrredStruct2 : ∀ i j k, D i k ≤ max (D i j) (D j k) + κ := fun i j k => by
    have m1 := le_max_left (D i j) (D j k)
    have log_sum_prod_exists_lem := le_max_right (D i j) (D j k)
    by_cases hik : i = k
    · rw [show D i k = -Λ by rw [hik, hD0]]; linarith [(hb i j).1]
    by_cases hij : i = j
    · rw [show D i k = D j k by rw [hij]]; linarith
    by_cases hjk : j = k
    · rw [show D i k = D i j by rw [hjk]]; linarith
    by_cases h0 : i = 0 ∨ j = 0
    · linarith [hD1 i j hij h0, (hb i k).2]
    by_cases hk : k = 0
    · linarith [hD1 j k hjk (.inr hk), (hb i k).2]
    obtain ⟨hi, hj⟩ := not_or.1 h0
    have p1 := v.pos (core_arithmetic_ne_zero_lem_336 hy hi hj hij)
    have p2 := v.pos (core_arithmetic_ne_zero_lem_336 hy hj hk hjk)
    have h := log_le_log (v.pos (core_arithmetic_ne_zero_lem_336 hy hi hk hik))
      (sub_add_sub_cancel (tensorLiouvilleDef_8 y i) (tensorLiouvilleDef_8 y j) (tensorLiouvilleDef_8 y k) ▸ core_arithmetic_eq_lem_15176 (tensorLiouvilleDef_8 y i - tensorLiouvilleDef_8 y j) (tensorLiouvilleDef_8 y j - tensorLiouvilleDef_8 y k))
    rw [log_mul (exp_ne_zero _) (lt_max_of_lt_left p1).ne', log_exp] at h
    have e1 := val_fld_5152 i j hij hi hj
    have e2 := val_fld_5152 j k hjk hj hk
    rw [val_fld_5152 i k hik hi hk]
    simp only [hL] at e1 e2 ⊢
    rcases max_choice (v (tensorLiouvilleDef_8 y i - tensorLiouvilleDef_8 y j)) (v (tensorLiouvilleDef_8 y j - tensorLiouvilleDef_8 y k)) with h' | h' <;> rw [h'] at h <;> linarith
  have : Nonempty (Fin r ⊕ Fin r ≃ Fin (m + 3)) := ⟨τ₁⟩
  obtain ⟨τ₀, artin_galois_exists_of_submodule_matrix_lem⟩ := Finite.exists_min fun τ : Fin r ⊕ Fin r ≃ Fin (m + 3) => sumDef_146 τ D
  choose q hq sum_ne_zero_of_abs_lem using fun k : Fin (m + 2) =>
    exists_min_image (Iio k.succ) (D k.succ) ⟨0, mem_Iio.2 k.succ_pos⟩
  simp only [mem_Iio] at hq sum_ne_zero_of_abs_lem
  have polynomial_rings_eq_lem_1442 : ∀ k : Fin (m + 2), 1 < k.succ → q k ≠ 0 := fun k hk h => by
    have := sum_ne_zero_of_abs_lem k 1 hk
    rw [h, hD1 _ _ k.succ_ne_zero (.inr rfl), val_fld_5152 _ _ hk.ne' k.succ_ne_zero core_arithmetic_ne_zero_lem_794] at this
    linarith [(hΛ k.succ 1).2]
  have hp : ∀ k : Fin m, q k.succ.succ ≠ 0 ∧ q k.succ.succ < ncard_supp_eq_zero_of_lin_indep_lem k := fun k => ⟨polynomial_rings_eq_lem_1442 _ (inj_ne_zero_lem_12 k), hq _⟩
  have h_supp_mem_hyp_54 : ∀ k : Fin m, D (ncard_supp_eq_zero_of_lin_indep_lem k) (q k.succ.succ) = L (ncard_supp_eq_zero_of_lin_indep_lem k) (q k.succ.succ) := fun k =>
    val_fld_5152 _ _ (hp k).2.ne' (Fin.succ_ne_zero _) (hp k).1
  have h21 : D 2 1 = 0 := by
    rw [val_fld_5152 _ _ core_arithmetic_ne_lem_230 core_arithmetic_ne_zero_lem_712 core_arithmetic_ne_zero_lem_794]
    simp only [hL, core_arithmetic_ne_zero_lem_674 hy, core_arithmetic_eq_zero_lem_26, sub_zero, map_one, log_one]
  have h_step_hyp_48100 : D 1 0 = Λ := hD1 _ _ core_arithmetic_ne_zero_lem_794 (.inr rfl)
  have h_sum_le_hyp_24 : ∑ k : Fin (m + 2), D k.succ (q k) = Λ + ∑ k, L (ncard_supp_eq_zero_of_lin_indep_lem k) (q k.succ.succ) := by
    have e0 : q 0 = 0 := by
      have := Fin.lt_def.1 (hq 0)
      exact Fin.ext (by simpa using this)
    have e1 : q (Fin.succ 0) = 1 := by
      have h1 := Fin.lt_def.1 (hq (Fin.succ 0))
      have h2 := Fin.val_ne_of_ne (polynomial_rings_eq_lem_1442 (Fin.succ 0) (Fin.lt_def.2 (by
        simp only [Fin.val_succ, Fin.val_zero, Fin.val_one]; omega)))
      refine Fin.ext ?_
      simp only [Fin.val_succ, Fin.val_zero, Fin.val_one] at h1 h2 ⊢
      omega
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, e0, e1, ← sum_congr rfl fun k _ => h_supp_mem_hyp_54 k]
    change D 1 0 + (D 2 1 + ∑ k, D (ncard_supp_eq_zero_of_lin_indep_lem k) (q k.succ.succ)) = _
    rw [h_step_hyp_48100, h21, zero_add]
  have hw : log (v (mvpolyPolyIdealDef y)) = 2 * ∑ i, μ i - 2 * Λ := by
    have h1 := v.ne_zero (core_arithmetic_ne_zero_lem_518 hy)
    have h2 : ∀ k ∈ (univ : Finset (Fin (m + 2))), v (y k.succ - y 0) ≠ 0 := fun k _ =>
      v.ne_zero (core_arithmetic_ne_zero_lem_802 hy k.succ_ne_zero)
    rw [mvpolyPolyIdealDef, map_div₀, map_pow, map_pow, map_prod,
      log_div (pow_ne_zero _ h1) (pow_ne_zero _ (prod_ne_zero_iff.2 h2)), log_pow, log_pow, log_prod h2,
      Fin.sum_univ_succ μ]
    simp only [hμ, if_true, if_neg (Fin.succ_ne_zero _), sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  refine ⟨fun k => q k.succ.succ, τ₀, hp, fun τ c hc => ?_⟩
  obtain ⟨hi, lo, hlo, hhi, hc⟩ : ∃ hi lo : Fin (m + 3) × Fin (m + 3), lo.1 ≠ lo.2 ∧ (hi.1 ≠ 0 ∧ hi.2 ≠ 0) ∧
      c ≤ D hi.1 hi.2 - D lo.1 lo.2 := by
    rcases hc with hc | ⟨k, hc⟩
    · exact ⟨(2, 1), (2, 1), core_arithmetic_ne_lem_230, ⟨core_arithmetic_ne_zero_lem_712, core_arithmetic_ne_zero_lem_794⟩, by rwa [sub_self]⟩
    · rcases le_abs.1 hc with hc | hc
      · exact ⟨(ncard_supp_eq_zero_of_lin_indep_lem k, q k.succ.succ), (2, 1), core_arithmetic_ne_lem_230, ⟨Fin.succ_ne_zero k.succ.succ, (hp k).1⟩, by
          rwa [h21, h_supp_mem_hyp_54, sub_zero]⟩
      · exact ⟨(2, 1), (ncard_supp_eq_zero_of_lin_indep_lem k, q k.succ.succ), (hp k).2.ne', ⟨core_arithmetic_ne_zero_lem_712, core_arithmetic_ne_zero_lem_794⟩, by
          rwa [h21, h_supp_mem_hyp_54, zero_sub]⟩
  have main := core_arithmetic_prop_lem_3408 hr τ₀ τ q hi lo D hκ symm (fun i j k => by rw [hD0]; exact (hb j k).1) (fun i j => (hb i j).2)
    (fun j hj => hD1 _ _ (Ne.symm hj) (.inl rfl)) IrredStruct2 artin_galois_exists_of_submodule_matrix_lem sum_ne_zero_of_abs_lem hlo hhi
  rw [matrix_linear_eq_lem_9032, (sum_eq_lem_116 hy v hD τ).1, (sum_eq_lem_116 hy v hD τ₀).2, h_sum_le_hyp_24, h_step_hyp_48100] at main
  have h5 : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ r - 1 by linarith)
  rw [hw]
  simp only [hL] at main
  linarith

end MatrixLinearNs184.SchemeSetting
