import Proofs.Finset.FinsetCardSumLe2

set_option autoImplicit false

noncomputable section
namespace AuxNs604.aux_sym_956
open Finset Real

variable {K : Type} [Field K] {r m : ℕ}

def aux_sym_243 (y : Fin (m + 3) → K) (i : Fin (m + 3)) : K := (y i - y 1) * (y 2 - y 0) / ((y i - y 0) * (y 2 - y 1))

def aux_decl_202 (k : Fin m) : Fin (m + 3) := k.succ.succ.succ

def prodDef_76 (y : Fin (m + 3) → K) (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : K := ∏ k, (y (τ (.inl k)) - y (τ (.inr k)))

def prodDef_6 (y : Fin (m + 3) → K) (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : K :=
  (∏ i, ∏ j ∈ Ioi i, (y (τ (.inl j)) - y (τ (.inl i)))) * ∏ i, ∏ j ∈ Ioi i, (y (τ (.inr j)) - y (τ (.inr i)))

def aux_sym_226 (y : Fin (m + 3) → K) : K := (y 2 - y 0) * (y 1 - y 0) / (y 2 - y 1)

def aux_sym_257 (y : Fin (m + 3) → K) : K := aux_sym_226 y ^ (m + 1) / (∏ k : Fin (m + 2), (y k.succ - y 0)) ^ 2

theorem aux_ne_zero_lem_1068 : (2 : Fin (m + 3)) ≠ 0 := Fin.succ_ne_zero (1 : Fin (m + 2))
theorem aux_ne_zero_lem_1168 : (1 : Fin (m + 3)) ≠ 0 := Fin.succ_ne_zero (0 : Fin (m + 2))
theorem aux_ne_lem_245 : (2 : Fin (m + 3)) ≠ 1 := fun h =>
  Fin.succ_ne_zero (0 : Fin (m + 1)) (Fin.succ_injective _ h)
theorem aux_lt_lem_536 (k : Fin m) : 1 < aux_decl_202 k := by
  rw [Fin.lt_def]; simp [aux_decl_202]

variable {y : Fin (m + 3) → K} (hy : Function.Injective y)
include hy

theorem aux_ne_zero_lem_1177 {i j : Fin (m + 3)} (h : i ≠ j) : y i - y j ≠ 0 := sub_ne_zero.2 (hy.ne h)

theorem aux_ne_zero_lem_768 : aux_sym_226 y ≠ 0 :=
  div_ne_zero (mul_ne_zero (aux_ne_zero_lem_1177 hy aux_ne_zero_lem_1068) (aux_ne_zero_lem_1177 hy aux_ne_zero_lem_1168)) (aux_ne_zero_lem_1177 hy aux_ne_lem_245)

theorem aux_ne_zero_lem_1011 : aux_sym_257 y ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (aux_ne_zero_lem_768 hy)) (pow_ne_zero _ (prod_ne_zero_iff.2 fun k _ => aux_ne_zero_lem_1177 hy k.succ_ne_zero))

theorem aux_eq_lem_7749 {i j : Fin (m + 3)} (hi : i ≠ 0) (hj : j ≠ 0) :
    aux_sym_243 y i - aux_sym_243 y j = aux_sym_226 y * (y i - y j) / ((y i - y 0) * (y j - y 0)) := by
  have h1 := aux_ne_zero_lem_1177 hy hi
  have h2 := aux_ne_zero_lem_1177 hy hj
  have h3 := aux_ne_zero_lem_1177 hy aux_ne_lem_245
  rw [aux_sym_243, aux_sym_243, aux_sym_226]
  field_simp
  ring

theorem aux_ne_zero_lem_508 {i j : Fin (m + 3)} (hi : i ≠ 0) (hj : j ≠ 0) (h : i ≠ j) : aux_sym_243 y i - aux_sym_243 y j ≠ 0 := by
  rw [aux_eq_lem_7749 hy hi hj]
  exact div_ne_zero (mul_ne_zero (aux_ne_zero_lem_768 hy) (aux_ne_zero_lem_1177 hy h)) (mul_ne_zero (aux_ne_zero_lem_1177 hy hi) (aux_ne_zero_lem_1177 hy hj))

omit hy in
theorem aux_eq_zero_lem_1672 : aux_sym_243 y 0 = 0 := by simp [aux_sym_243]

omit hy in
theorem aux_eq_zero_lem_54 : aux_sym_243 y 1 = 0 := by simp [aux_sym_243]

theorem aux_eq_lem_14288 : aux_sym_243 y 2 = 1 := by
  rw [aux_sym_243, mul_comm]
  exact div_self (mul_ne_zero (aux_ne_zero_lem_1177 hy aux_ne_zero_lem_1068) (aux_ne_zero_lem_1177 hy aux_ne_lem_245))

theorem aux_ne_zero_lem_726 (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (k : Fin r) : y (τ (.inl k)) - y (τ (.inr k)) ≠ 0 :=
  aux_ne_zero_lem_1177 hy (τ.injective.ne Sum.inl_ne_inr)

theorem aux_ne_zero_lem_1039 (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : prodDef_76 y τ ≠ 0 := prod_ne_zero_iff.2 fun k _ => aux_ne_zero_lem_726 hy τ k

theorem aux_ne_zero_lem_67 (f : Fin r → Fin (m + 3)) (hf : Function.Injective f) (i : Fin r) :
    ∀ j ∈ Ioi i, y (f j) - y (f i) ≠ 0 := fun _ hj => aux_ne_zero_lem_1177 hy (hf.ne (mem_Ioi.1 hj).ne')

theorem aux_ne_zero_lem_703 (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : prodDef_6 y τ ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 (aux_ne_zero_lem_67 hy _ (τ.injective.comp Sum.inl_injective) i))
    (prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 (aux_ne_zero_lem_67 hy _ (τ.injective.comp Sum.inr_injective) i))

theorem log_sum_eq_lem_29 (v : AbsoluteValue K ℝ) (f : Fin r → Fin (m + 3)) (hf : Function.Injective f) :
    log (v (∏ i, ∏ j ∈ Ioi i, (y (f j) - y (f i)))) = ∑ i, ∑ j ∈ Ioi i, log (v (y (f j) - y (f i))) := by
  rw [map_prod, log_prod fun i _ => v.ne_zero (prod_ne_zero_iff.2 (aux_ne_zero_lem_67 hy f hf i))]
  refine sum_congr rfl fun i _ => ?_
  rw [map_prod, log_prod fun j hj => v.ne_zero (aux_ne_zero_lem_67 hy f hf i j hj)]

theorem log_sum_eq_lem_3 (v : AbsoluteValue K ℝ) {D : Fin (m + 3) → Fin (m + 3) → ℝ} {μ : Fin (m + 3) → ℝ}
    (hD : ∀ i j, i ≠ j → D i j = log (v (y i - y j)) + (μ i + μ j)) (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) :
    auxDef_2765 τ D = log (v (prodDef_76 y τ)) + ∑ i, μ i ∧ sumDef_53 τ D = log (v (prodDef_6 y τ)) + (r - 1) * ∑ i, μ i := by
  have hl := τ.injective.comp Sum.inl_injective
  have hr := τ.injective.comp Sum.inr_injective
  have row : ∀ f : Fin r → Fin (m + 3), Function.Injective f → ∑ i, ∑ j ∈ Ioi i, D (f j) (f i) =
      ∑ i, ∑ j ∈ Ioi i, log (v (y (f j) - y (f i))) + ∑ i, ∑ j ∈ Ioi i, (μ (f j) + μ (f i)) := fun f hf => by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj => hD _ _ (hf.ne (mem_Ioi.1 hj).ne')
  constructor
  · rw [← sum_eq_lem_54 τ, prodDef_76, map_prod, log_prod fun k _ => v.ne_zero (aux_ne_zero_lem_726 hy τ k), auxDef_2765, auxDef_2765,
      ← sum_add_distrib]
    exact sum_congr rfl fun k _ => hD _ _ (τ.injective.ne Sum.inl_ne_inr)
  · have h := aux_ne_zero_lem_703 hy τ
    rw [prodDef_6] at h
    rw [← sum_eq_lem_589 τ, prodDef_6, map_mul, log_mul (v.ne_zero (left_ne_zero_of_mul h)) (v.ne_zero (right_ne_zero_of_mul h)),
      log_sum_eq_lem_29 hy v (fun k => τ (.inl k)) hl, log_sum_eq_lem_29 hy v (fun k => τ (.inr k)) hr, sumDef_53, sumDef_53,
      row (fun k => τ (.inl k)) hl, row (fun k => τ (.inr k)) hr]
    ring

theorem log_sum_ne_zero_of_exp_lem (hr : 5 ≤ r) (τ₁ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (v : AbsoluteValue K ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (aux_sym_6589 : ∀ a b, v (a + b) ≤ exp κ * max (v a) (v b)) :
    ∃ (p : Fin m → Fin (m + 3)) (τ₀ : Fin r ⊕ Fin r ≃ Fin (m + 3)), (∀ k, p k ≠ 0 ∧ p k < aux_decl_202 k) ∧
      ∀ (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (c : ℝ),
        (c ≤ 0 ∨ ∃ k, c ≤ |log (v (aux_sym_243 y (aux_decl_202 k) - aux_sym_243 y (p k)))|) →
        (r - 1) * (log (v (prodDef_76 y τ)) + ∑ k, log (v (aux_sym_243 y (aux_decl_202 k) - aux_sym_243 y (p k))) + c) ≤
          3 * log (v (prodDef_6 y τ₀)) + (r - 1) * log (v (aux_sym_257 y)) + 32 * r ^ 4 * κ := by
  classical
  set L : Fin (m + 3) → Fin (m + 3) → ℝ := fun i j => log (v (aux_sym_243 y i - aux_sym_243 y j)) with hL
  obtain ⟨Λ₀, h_step_46987⟩ := Finite.exists_le fun q : Fin (m + 3) × Fin (m + 3) => |L q.1 q.2|
  obtain ⟨Λ, h_step_24673, hΛ⟩ : ∃ Λ : ℝ, 0 < Λ ∧ ∀ i j, -Λ < L i j ∧ L i j < Λ :=
    ⟨Λ₀ + 1, by linarith [h_step_46987 (0, 0), abs_nonneg (L 0 0)], fun i j => abs_lt.1 (by linarith [h_step_46987 (i, j)])⟩
  obtain ⟨D, hD0, hD1, aux_sym_8433⟩ : ∃ D : Fin (m + 3) → Fin (m + 3) → ℝ, (∀ i, D i i = -Λ) ∧
      (∀ i j, i ≠ j → i = 0 ∨ j = 0 → D i j = Λ) ∧ ∀ i j, i ≠ j → i ≠ 0 → j ≠ 0 → D i j = L i j :=
    ⟨fun i j => if i = j then -Λ else if i = 0 ∨ j = 0 then Λ else L i j, fun i => if_pos rfl,
      fun i j h h' => (if_neg h).trans (if_pos h'), fun i j h h1 h2 => (if_neg h).trans (if_neg (by tauto))⟩
  have hb : ∀ i j, -Λ ≤ D i j ∧ D i j ≤ Λ := fun i j => by
    by_cases h : i = j
    · rw [h, hD0]; constructor <;> linarith
    · by_cases h' : i = 0 ∨ j = 0
      · rw [hD1 i j h h']; constructor <;> linarith
      · rw [aux_sym_8433 i j h (by tauto) (by tauto)]; exact ⟨(hΛ i j).1.le, (hΛ i j).2.le⟩
  set μ : Fin (m + 3) → ℝ := fun i =>
    if i = 0 then Λ - log (v (aux_sym_226 y)) / 2 else log (v (aux_sym_226 y)) / 2 - log (v (y i - y 0)) with hμ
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
      · have h1 := v.ne_zero (aux_ne_zero_lem_768 hy)
        have h2 := v.ne_zero (aux_ne_zero_lem_1177 hy h)
        have h3 := v.ne_zero (aux_ne_zero_lem_1177 hy hi)
        have h4 := v.ne_zero (aux_ne_zero_lem_1177 hy hj)
        rw [aux_sym_8433 i j h hi hj]
        simp only [hL, hμ, if_neg hi, if_neg hj]
        rw [aux_eq_lem_7749 hy hi hj, map_div₀, map_mul, map_mul, log_div (mul_ne_zero h1 h2) (mul_ne_zero h3 h4),
          log_mul h1 h2, log_mul h3 h4]
        ring
  have symm : ∀ i j, D i j = D j i := fun i j => by
    by_cases h : i = j
    · rw [h]
    · rw [hD i j h, hD j i (Ne.symm h), v.map_sub, add_comm (μ i)]
  have aux_sym_7520 : ∀ i j k, D i k ≤ max (D i j) (D j k) + κ := fun i j k => by
    have m1 := le_max_left (D i j) (D j k)
    have aux_sym_1112 := le_max_right (D i j) (D j k)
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
    have p1 := v.pos (aux_ne_zero_lem_508 hy hi hj hij)
    have p2 := v.pos (aux_ne_zero_lem_508 hy hj hk hjk)
    have h := log_le_log (v.pos (aux_ne_zero_lem_508 hy hi hk hik))
      (sub_add_sub_cancel (aux_sym_243 y i) (aux_sym_243 y j) (aux_sym_243 y k) ▸ aux_sym_6589 (aux_sym_243 y i - aux_sym_243 y j) (aux_sym_243 y j - aux_sym_243 y k))
    rw [log_mul (exp_ne_zero _) (lt_max_of_lt_left p1).ne', log_exp] at h
    have e1 := aux_sym_8433 i j hij hi hj
    have e2 := aux_sym_8433 j k hjk hj hk
    rw [aux_sym_8433 i k hik hi hk]
    simp only [hL] at e1 e2 ⊢
    rcases max_choice (v (aux_sym_243 y i - aux_sym_243 y j)) (v (aux_sym_243 y j - aux_sym_243 y k)) with h' | h' <;> rw [h'] at h <;> linarith
  have : Nonempty (Fin r ⊕ Fin r ≃ Fin (m + 3)) := ⟨τ₁⟩
  obtain ⟨τ₀, aux_sym_2099⟩ := Finite.exists_min fun τ : Fin r ⊕ Fin r ≃ Fin (m + 3) => auxDef_2765 τ D
  choose q hq aux_sym_3679 using fun k : Fin (m + 2) =>
    exists_min_image (Iio k.succ) (D k.succ) ⟨0, mem_Iio.2 k.succ_pos⟩
  simp only [mem_Iio] at hq aux_sym_3679
  have aux_sym_2439 : ∀ k : Fin (m + 2), 1 < k.succ → q k ≠ 0 := fun k hk h => by
    have := aux_sym_3679 k 1 hk
    rw [h, hD1 _ _ k.succ_ne_zero (.inr rfl), aux_sym_8433 _ _ hk.ne' k.succ_ne_zero aux_ne_zero_lem_1168] at this
    linarith [(hΛ k.succ 1).2]
  have hp : ∀ k : Fin m, q k.succ.succ ≠ 0 ∧ q k.succ.succ < aux_decl_202 k := fun k => ⟨aux_sym_2439 _ (aux_lt_lem_536 k), hq _⟩
  have h_step_31574 : ∀ k : Fin m, D (aux_decl_202 k) (q k.succ.succ) = L (aux_decl_202 k) (q k.succ.succ) := fun k =>
    aux_sym_8433 _ _ (hp k).2.ne' (Fin.succ_ne_zero _) (hp k).1
  have h21 : D 2 1 = 0 := by
    rw [aux_sym_8433 _ _ aux_ne_lem_245 aux_ne_zero_lem_1068 aux_ne_zero_lem_1168]
    simp only [hL, aux_eq_lem_14288 hy, aux_eq_zero_lem_54, sub_zero, map_one, log_one]
  have h_step_42554 : D 1 0 = Λ := hD1 _ _ aux_ne_zero_lem_1168 (.inr rfl)
  have h_step_9944 : ∑ k : Fin (m + 2), D k.succ (q k) = Λ + ∑ k, L (aux_decl_202 k) (q k.succ.succ) := by
    have e0 : q 0 = 0 := by
      have := Fin.lt_def.1 (hq 0)
      exact Fin.ext (by simpa using this)
    have e1 : q (Fin.succ 0) = 1 := by
      have h1 := Fin.lt_def.1 (hq (Fin.succ 0))
      have h2 := Fin.val_ne_of_ne (aux_sym_2439 (Fin.succ 0) (Fin.lt_def.2 (by
        simp only [Fin.val_succ, Fin.val_zero, Fin.val_one]; omega)))
      refine Fin.ext ?_
      simp only [Fin.val_succ, Fin.val_zero, Fin.val_one] at h1 h2 ⊢
      omega
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, e0, e1, ← sum_congr rfl fun k _ => h_step_31574 k]
    change D 1 0 + (D 2 1 + ∑ k, D (aux_decl_202 k) (q k.succ.succ)) = _
    rw [h_step_42554, h21, zero_add]
  have hw : log (v (aux_sym_257 y)) = 2 * ∑ i, μ i - 2 * Λ := by
    have h1 := v.ne_zero (aux_ne_zero_lem_768 hy)
    have h2 : ∀ k ∈ (univ : Finset (Fin (m + 2))), v (y k.succ - y 0) ≠ 0 := fun k _ =>
      v.ne_zero (aux_ne_zero_lem_1177 hy k.succ_ne_zero)
    rw [aux_sym_257, map_div₀, map_pow, map_pow, map_prod,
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
    · exact ⟨(2, 1), (2, 1), aux_ne_lem_245, ⟨aux_ne_zero_lem_1068, aux_ne_zero_lem_1168⟩, by rwa [sub_self]⟩
    · rcases le_abs.1 hc with hc | hc
      · exact ⟨(aux_decl_202 k, q k.succ.succ), (2, 1), aux_ne_lem_245, ⟨Fin.succ_ne_zero k.succ.succ, (hp k).1⟩, by
          rwa [h21, h_step_31574, sub_zero]⟩
      · exact ⟨(2, 1), (aux_decl_202 k, q k.succ.succ), (hp k).2.ne', ⟨aux_ne_zero_lem_1068, aux_ne_zero_lem_1168⟩, by
          rwa [h21, h_step_31574, zero_sub]⟩
  have main := aux_le_lem_9347 hr τ₀ τ q hi lo D hκ symm (fun i j k => by rw [hD0]; exact (hb j k).1) (fun i j => (hb i j).2)
    (fun j hj => hD1 _ _ (Ne.symm hj) (.inl rfl)) aux_sym_7520 aux_sym_2099 aux_sym_3679 hlo hhi
  rw [aux_lem_21320, (log_sum_eq_lem_3 hy v hD τ).1, (log_sum_eq_lem_3 hy v hD τ₀).2, h_step_9944, h_step_42554] at main
  have h5 : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ r - 1 by linarith)
  rw [hw]
  simp only [hL] at main
  linarith

end AuxNs604.aux_sym_956
