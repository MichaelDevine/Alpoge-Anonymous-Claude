module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmeticEq
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic2846
import Proofs.CoreArithmetic.IsSubadditiveTensorNormCoreArithmeticCard
import Proofs.CoreArithmetic.IsSubadditiveTensorNormCoreArithmetic3612

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

open IsSubadditiveTensorNorm CoreArithmeticNs414

set_option linter.unusedSectionVars false

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

noncomputable def expDef_2 (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ρ : ℝ) :
    (Λ → Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) → ℚ :=
  sum_eq_of_has_deriv_lem (X := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) fun e => core_arithmetic_prop_lem_1934 {e.1.1, e.1.2}

variable {E : Finset (Λ × Λ)} {len : Λ × Λ → ℝ} {ρ : ℝ}

private theorem log_exp_le_lem_192 (x : ℝ) : Nonempty (Fin ⌈Real.exp x⌉₊) :=
  ⟨⟨0, Nat.ceil_pos.2 (Real.exp_pos x)⟩⟩

private theorem log_exp_le_lem_140 (x : ℝ) : x ≤ Real.log ⌈Real.exp x⌉₊ :=
  (Real.le_log_iff_exp_le ((Real.exp_pos x).trans_le (Nat.le_ceil _))).2 (Nat.le_ceil _)

private theorem exp_le_lem_424 {x : ℝ} (hx : 0 ≤ x) : (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) := by
  have h1 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have h2 := Real.one_le_exp hx
  have h3 := Real.add_one_le_exp 1
  rw [Real.exp_add]
  nlinarith

private theorem log_exp_le_lem_46 {x : ℝ} (hx : 0 ≤ x) : Real.log ⌈Real.exp x⌉₊ ≤ x + 1 :=
  (Real.log_le_iff_le_exp ((Real.exp_pos x).trans_le (Nat.le_ceil _))).2 (exp_le_lem_424 hx)

private theorem core_arithmetic_eq_of_exp_lem [Nonempty Λ] (e : E) (t : Fin ⌈Real.exp (ρ / len e)⌉₊) :
    expDef_2 E len ρ (fun _ => ⟨e, t⟩) = 1 :=
  (core_arithmetic_eq_lem_13054 (W := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) _ e fun _ => t).trans (by simp [core_arithmetic_prop_lem_1934])

theorem core_arithmetic_ne_zero_lem_584 : Integral (expDef_2 E len ρ) := Integral.sum_eq_of_has_deriv_lem fun _ => core_arithmetic_exists_lem_546 _

theorem core_arithmetic_ne_zero_lem_422 (hE : E.Nonempty) : expDef_2 E len ρ ≠ 0 := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨t⟩ := log_exp_le_lem_192 (ρ / len e)
  have : Nonempty Λ := ⟨e.1⟩
  exact Function.ne_iff.2 ⟨_, (core_arithmetic_eq_of_exp_lem ⟨e, he⟩ t).trans_ne one_ne_zero⟩

theorem abs_eq_zero_lem_36 (z) : |(expDef_2 E len ρ z : ℝ)| ≤ 1 := by
  by_cases hz : expDef_2 E len ρ z = 0
  · simp [hz]
  obtain ⟨e, x, rfl⟩ := core_arithmetic_exists_lem_468 hz
  have : Nonempty Λ := ⟨e.1.1⟩
  rw [expDef_2, core_arithmetic_eq_lem_13054, core_arithmetic_prop_lem_1934]
  split_ifs <;> simp

theorem log_exp_card_le_lem_24 (hρ : 0 ≤ ρ) {l : ℝ} (hl : 0 < l) (h : ∀ e ∈ E, l ≤ len e) :
    Real.log (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊)) ≤ Real.log #E + ρ / l + 1 := by
  have hx : 0 ≤ ρ / l := div_nonneg hρ hl.le
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp only [Fintype.card_eq_zero, card_empty, Nat.cast_zero, Real.log_zero]
    linarith
  have h_exp_le_hyp_114 : (0 : ℝ) < #E := Nat.cast_pos.2 hE.card_pos
  have hcard : (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) : ℝ) ≤ #E * Real.exp (ρ / l + 1) := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (Real.exp (ρ / l + 1)) fun e _ => ?_).trans_eq (by simp)
    have hle := h e e.2
    refine (exp_le_lem_424 (div_nonneg hρ (hl.le.trans hle))).trans ?_
    gcongr
  obtain ⟨e, he⟩ := hE
  obtain ⟨t⟩ := log_exp_le_lem_192 (ρ / len e)
  have : Nonempty (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) := ⟨⟨⟨e, he⟩, t⟩⟩
  refine (Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hcard).trans_eq ?_
  rw [Real.log_mul h_exp_le_hyp_114.ne' (Real.exp_pos _).ne', Real.log_exp, add_assoc]

theorem LogPlacedTensorCost.core_arithmetic_lt_of_matrix_lem (F : LogPlacedTensorCost Λ) (hlen : ∀ e ∈ E, 0 < len e) : ∃ s : ℝ, 0 ≤ s ∧
    (∀ e ∈ E, F.d e.1 e.2 ≤ s * len e) ∧ ∀ ρ, 0 ≤ ρ → ρ * s ≤ F.val (core_arithmetic_eq_lem_4396 (expDef_2 E len ρ) id) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨0, le_rfl, by simp, fun ρ _ => by simpa using F.tensor_liouville_le_lem_6 _⟩
  obtain ⟨e, he, hmax⟩ := E.exists_max_image (fun e => F.d e.1 e.2 / len e) hE
  refine ⟨F.d e.1 e.2 / len e, div_nonneg (F.tensor_liouville_eq_zero_lem_14 _ _) (hlen e he).le,
    fun e' matrix_linear_eq_zero_lem_1192 => (div_le_iff₀ (hlen e' matrix_linear_eq_zero_lem_1192)).1 (hmax e' matrix_linear_eq_zero_lem_1192), fun ρ _ => le_trans ?_ (F.tensor_liouville_le_lem_38 _ id ⟨e, he⟩)⟩
  rw [F.tensor_liouville_prop_lem_76, Fintype.card_fin, mul_div_left_comm]
  exact mul_le_mul_of_nonneg_left (log_exp_le_lem_140 _) (F.tensor_liouville_eq_zero_lem_14 _ _)

theorem LogPlacedTensorCost.log_le_lem_6 (F : LogPlacedTensorCost Λ) (hρ : 0 ≤ ρ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e) :
    F.val (core_arithmetic_eq_lem_4396 (expDef_2 E len ρ) id) ≤ ρ + L + F.g (id : Λ → Λ) * Real.log #E := by
  rw [← Fintype.card_coe E]
  refine F.log_card_le_lem_12 _ id (add_nonneg hρ hL) fun e => ?_
  obtain ⟨h0, hL, hd⟩ := h e e.2
  rw [F.tensor_liouville_prop_lem_76, Fintype.card_fin]
  calc _ ≤ len e * (ρ / len e + 1) :=
        mul_le_mul hd (log_exp_le_lem_46 (div_nonneg hρ h0.le)) (Real.log_natCast_nonneg _) h0.le
    _ = ρ + len e := by field_simp
    _ ≤ ρ + L := by linarith

theorem core_arithmetic_prop_of_log_card_lem_10 {W : Type} [Fintype W] [DecidableEq W] (en : W → Bool → Λ) (A : W → Type)
    [∀ w, Fintype (A w)] [∀ w, DecidableEq (A w)] [∀ w, Nonempty (A w)] (l : W → ℝ) (hE : E.Nonempty) (hρ : 0 < ρ)
    (hlen : ∀ e ∈ E, 0 < len e) (hl : ∀ w, 0 ≤ l w)
    (h : ∀ w, en w false = en w true ∨ (en w false, en w true) ∈ E ∧ len (en w false, en w true) ≤ l w) {m : ℕ}
    (hm : ∑ w, l w * Real.log (Fintype.card (A w)) + ρ * #E ≤ ρ * m) :
    CoreArithmeticNs1646 (log_card_sum_eq_lem_8 en A) (tensorPower m (expDef_2 E len ρ)) := by
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨t₀⟩ := log_exp_le_lem_192 (ρ / len e₀)
  have : Nonempty Λ := ⟨e₀.1⟩
  let N : E → ℝ := fun e => ∑ w ∈ absDef_374 en e, Real.log (Fintype.card (A w))
  have hN : ∀ e, 0 ≤ N e := fun e => sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  let k : E → ℕ := fun e => ⌈len e * N e / ρ⌉₊
  have h_exp_eq_hyp_4 := core_arithmetic_prop_of_card_prod_lem A en E k (fun e => ⌈Real.exp (ρ / len e)⌉₊) (fun w => (h w).imp_right And.left)
    fun e => exp_card_le_of_log_lem_6 A _ (by
      have h1 : len e * N e / ρ ≤ k e := Nat.le_ceil _
      rw [div_le_iff₀ hρ] at h1
      rw [← mul_div_assoc, le_div_iff₀' (hlen e e.2)]
      exact h1)
  have hsum : ∑ e : E, len e * N e ≤ ∑ w, l w * Real.log (Fintype.card (A w)) := by
    refine le_trans (sum_le_sum fun e _ => ?_)
      (sum_le_lem_1010 en E fun w => mul_nonneg (hl w) (Real.log_natCast_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    obtain ⟨-, coeff_ne_zero_of_val_lem, hwe⟩ := mem_filter.1 hw
    exact hwe ▸ ((h w).resolve_left coeff_ne_zero_of_val_lem).2
  have hk : (∑ e, k e : ℝ) ≤ m := by
    have h1 : (∑ e, k e : ℝ) ≤ ∑ e : E, (len e * N e / ρ + 1) := sum_le_sum fun e _ =>
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (hlen e e.2).le (hN e)) hρ.le)).le
    rw [sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_coe, nsmul_one] at h1
    refine h1.trans (le_of_mul_le_mul_left ?_ hρ)
    rw [mul_add, mul_div_cancel₀ _ hρ.ne']
    linarith
  have h_abs_hyp_36 : ∀ e : E, CoreArithmeticNs1646 (core_arithmetic_prop_lem_1934 {e.1.1, e.1.2}) (expDef_2 E len ρ) :=
    CoreArithmeticNs1646.sum_eq_lem_510 (W := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) fun e => core_arithmetic_prop_lem_1934 {e.1.1, e.1.2}
  refine (h_exp_eq_hyp_4.trans (CoreArithmeticNs1646.sum_eq_lem_390 fun i => h_abs_hyp_36 i.1)).trans (core_arithmetic_prop_of_card_lem_24 _ (core_arithmetic_eq_of_exp_lem ⟨e₀, he₀⟩ t₀) ?_)
  simp only [Fintype.card_sigma, Fintype.card_fin]
  exact_mod_cast hk

theorem sum_le_lem_270 [Nonempty Λ] {ι : Type} [Fintype ι] {W Y₁ Y₂ : Λ → Type} [∀ v, Fintype (W v)]
    [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] (B : ι → (∀ v, W v) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ)
    (T₂ : (∀ v, Y₂ v) → ℚ) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (a c : ι → ℕ)
    (h : ∀ i (F : LogPlacedTensorCost Λ), F.val (core_arithmetic_eq_lem_4396 (B i) id) ≤ a i * F.val (core_arithmetic_eq_lem_4396 T₁ id) + c i * F.val (core_arithmetic_eq_lem_4396 T₂ id))
    {η : ℝ} (hη : 0 < η) : ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ (ω : Fin j → ι) (α β : ℕ), ∑ i, a (ω i) ≤ α →
      ∑ i, c (ω i) ≤ β → ∃ (J : ℕ) (R : Fin J → (∀ v, Fin j → W v) → ℚ), (J : ℝ) ≤ Real.exp (η * j) ∧
        sum_eq_lem_390 (X := fun _ => W) (fun i => B (ω i)) = ∑ t, R t ∧ ∀ t,
          CoreArithmeticNs2092 (Real.exp (r * (j + α + β))) (R t) (tensorKronecker (tensorPower α T₁) (tensorPower β T₂)) ∧
          ∀ x, |(R t x : ℝ)| ≤ Real.exp (r * (j + α + β)) := by
  classical
  have val_fld_128 : 0 < η / 2 := half_pos hη
  have h0 : ∀ i, tensorKronecker (tensorPower (a i) T₁) (tensorPower (c i) T₂) ≠ 0 := fun i => core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_650 h₁.2 _) (core_arithmetic_ne_zero_lem_650 h₂.2 _)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i, ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, CoreArithmeticNs1620 (K * Real.exp (η / 2 * n)) (H ^ n) (tensorPower n (B i))
      (tensorPower n (tensorKronecker (tensorPower (a i) T₁) (tensorPower (c i) T₂))) := fun i => by
    have h_sum_hyp_218 := TensorRestricts.core_arithmetic_prop_lem_2846 (S := B i) (h0 i) (fun F => by
      rw [F.mul _ _ _ (core_arithmetic_ne_zero_lem_650 h₁.2 _) (core_arithmetic_ne_zero_lem_650 h₂.2 _), F.pow, F.pow]
      exact h i F) val_fld_128
    obtain ⟨m, hm, J, matrix_eq_zero_lem_168, hres⟩ := ((eventually_gt_atTop 0).and h_sum_hyp_218).exists
    exact CoreArithmeticNs1620.core_arithmetic_prop_of_exp_lem (h0 i) val_fld_128.le hm matrix_eq_zero_lem_168 hres
  choose K H hK hH deriv_coeff_nat_deg_le_lem_6 using deriv_coeff_nat_deg_le_lem_6
  have h_ne_zero_hyp_280 : ∀ i, 0 ≤ H i := fun i => zero_le_one.trans (hH i)
  have h_lt_hyp_1960 : 0 ≤ ∑ i, H i := sum_nonneg fun i _ => h_ne_zero_hyp_280 i
  have hl₁ := abs_le_lem_658 T₁
  have hl₂ := abs_le_lem_658 T₂
  refine ⟨∑ i, H i + sum_le_lem_8 T₁ + sum_le_lem_8 T₂, ?_⟩
  have h_eq_hyp_6426 : Tendsto (fun j : ℕ => Real.exp (η / 2 * j)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop val_fld_128)
  filter_upwards [h_eq_hyp_6426.eventually_ge_atTop (∏ i, K i)] with j hj ω α β hα hβ
  refine (CoreArithmeticNs1620.IsSumProdMemPred2 h₁ h₂ (H := ∑ i, H i) (fun i n => (deriv_coeff_nat_deg_le_lem_6 i n).mono le_rfl
    (pow_le_pow_left₀ (h_ne_zero_hyp_280 i) (single_le_sum (fun i _ => h_ne_zero_hyp_280 i) (mem_univ i)) n)) ω hα hβ).mono ?_ ?_
  · refine (mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]
  · refine (mul_le_mul_of_nonneg_right (exp_le_of_log_prime_lem h_lt_hyp_1960 j) (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have hα0 : (0 : ℝ) ≤ α := α.cast_nonneg
    have h_ne_zero_hyp_1696 : (0 : ℝ) ≤ β := β.cast_nonneg
    nlinarith [mul_nonneg h_lt_hyp_1960 hα0, mul_nonneg h_lt_hyp_1960 h_ne_zero_hyp_1696, mul_nonneg hl₁ hj0, mul_nonneg hl₁ h_ne_zero_hyp_1696, mul_nonneg hl₂ hj0,
      mul_nonneg hl₂ hα0]

end PlacedTensorLiouville
