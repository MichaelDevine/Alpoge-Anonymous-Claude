module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmeticEqPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic2846Part2
import Proofs.CoreArithmetic.IsSubadditiveTensorNormCoreArithmeticCardPart2
import Proofs.CoreArithmetic.IsSubadditiveTensorNormCoreArithmetic3612Part2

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

private theorem log_exp_le_lem_140 (x : ℝ) : x ≤ Real.log ⌈Real.exp x⌉₊ :=
  (Real.log_exp x).symm.le.trans (Real.log_le_log (Real.exp_pos x) (Nat.le_ceil _))

private theorem exp_le_lem_424 {x : ℝ} (hx : 0 ≤ x) : (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) := by
  rw [Real.exp_add]
  nlinarith [Nat.ceil_lt_add_one (Real.exp_pos x).le, Real.one_le_exp hx, Real.add_one_le_exp 1]

private theorem core_arithmetic_eq_of_exp_lem [Nonempty Λ] (e : E) (t : Fin ⌈Real.exp (ρ / len e)⌉₊) :
    expDef_2 E len ρ (fun _ => ⟨e, t⟩) = 1 := by
  rw [expDef_2, core_arithmetic_eq_lem_13054]; simp [core_arithmetic_prop_lem_1934]

private theorem core_arithmetic_prop_lem_3074 (e : E) :
    CoreArithmeticNs1646 (core_arithmetic_prop_lem_1934 (A := Fin ⌈Real.exp (ρ / len e)⌉₊) {e.1.1, e.1.2}) (expDef_2 E len ρ) :=
  have := Nonempty.intro e.1.1
  CoreArithmeticNs1646.sum_eq_lem_510 (fun e : E => core_arithmetic_prop_lem_1934 (A := Fin ⌈Real.exp (ρ / len e)⌉₊) {e.1.1, e.1.2}) e

theorem core_arithmetic_ne_zero_lem_584 : Integral (expDef_2 E len ρ) := Integral.sum_eq_of_has_deriv_lem fun _ => core_arithmetic_exists_lem_546 _

theorem core_arithmetic_ne_zero_lem_422 (hE : E.Nonempty) : expDef_2 E len ρ ≠ 0 := by
  obtain ⟨p, hp⟩ := hE
  have := Nonempty.intro p.1
  exact Function.ne_iff.2
    ⟨_, (core_arithmetic_eq_of_exp_lem ⟨p, hp⟩ ⟨0, Nat.ceil_pos.2 (Real.exp_pos _)⟩).trans_ne one_ne_zero⟩

theorem abs_eq_zero_lem_36 (z) : |(expDef_2 E len ρ z : ℝ)| ≤ 1 := by
  by_cases h : expDef_2 E len ρ z = 0
  · simp [h]
  obtain ⟨i, x, rfl⟩ := core_arithmetic_exists_lem_468 h
  have := Nonempty.intro i.1.1
  rw [expDef_2, core_arithmetic_eq_lem_13054]
  unfold core_arithmetic_prop_lem_1934; split_ifs <;> simp

theorem log_exp_card_le_lem_24 (hρ : 0 ≤ ρ) {l : ℝ} (hl : 0 < l) (h : ∀ e ∈ E, l ≤ len e) :
    Real.log (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊)) ≤ Real.log #E + ρ / l + 1 := by
  have hc : (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) : ℝ) ≤
      #E * Real.exp (ρ / l + 1) := by
    push_cast [Fintype.card_sigma, Fintype.card_fin]
    calc _ ≤ ∑ _e : E, Real.exp (ρ / l + 1) := sum_le_sum fun e _ =>
          (exp_le_lem_424 (div_nonneg hρ (hl.trans_le (h e e.2)).le)).trans
            (Real.exp_le_exp.2 (by gcongr; exact h e e.2))
      _ = _ := by simp
  rcases Nat.eq_zero_or_pos (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊)) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    linarith [Real.log_natCast_nonneg #E, div_nonneg hρ hl.le]
  rw [Real.log_le_iff_le_exp (by exact_mod_cast h0), add_assoc, Real.exp_add]
  exact hc.trans (by gcongr; exact Real.le_exp_log _)

theorem LogPlacedTensorCost.core_arithmetic_lt_of_matrix_lem (F : LogPlacedTensorCost Λ) (hlen : ∀ e ∈ E, 0 < len e) : ∃ s : ℝ, 0 ≤ s ∧
    (∀ e ∈ E, F.d e.1 e.2 ≤ s * len e) ∧ ∀ ρ, 0 ≤ ρ → ρ * s ≤ F.val (core_arithmetic_eq_lem_4396 (expDef_2 E len ρ) id) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨0, le_rfl, by simp, fun ρ _ => by simpa using F.tensor_liouville_le_lem_6 _⟩
  obtain ⟨e, he, hm⟩ := E.exists_max_image (fun e => F.d e.1 e.2 / len e) hE
  refine ⟨F.d e.1 e.2 / len e, div_nonneg (F.tensor_liouville_eq_zero_lem_14 _ _) (hlen e he).le,
    fun e' matrix_linear_eq_zero_lem_1192 => (div_le_iff₀ (hlen e' matrix_linear_eq_zero_lem_1192)).1 (hm e' matrix_linear_eq_zero_lem_1192), fun ρ hρ => ?_⟩
  calc ρ * (F.d e.1 e.2 / len e) = F.d e.1 e.2 * (ρ / len e) := by ring
    _ ≤ F.d e.1 e.2 * Real.log (Fintype.card (Fin ⌈Real.exp (ρ / len e)⌉₊)) := by
      rw [Fintype.card_fin]; exact mul_le_mul_of_nonneg_left (log_exp_le_lem_140 _) (F.tensor_liouville_eq_zero_lem_14 _ _)
    _ = _ := (F.tensor_liouville_prop_lem_76 e.1 e.2 id).symm
    _ ≤ _ := F.tensor_liouville_le_lem_2 (core_arithmetic_prop_lem_3074 ⟨e, he⟩).tensor_liouville_le_lem_2 id

theorem LogPlacedTensorCost.log_le_lem_6 (F : LogPlacedTensorCost Λ) (hρ : 0 ≤ ρ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e) :
    F.val (core_arithmetic_eq_lem_4396 (expDef_2 E len ρ) id) ≤ ρ + L + F.g (id : Λ → Λ) * Real.log #E := by
  refine (F.log_card_le_lem_12 (fun e : E => core_arithmetic_prop_lem_1934 (A := Fin ⌈Real.exp (ρ / len e)⌉₊) {e.1.1, e.1.2}) id
    (add_nonneg hρ hL) fun e => ?_).trans_eq (by rw [Fintype.card_coe])
  obtain ⟨h0, hL', hd⟩ := h e e.2
  rw [F.tensor_liouville_prop_lem_76, Fintype.card_fin]
  have := Real.log_le_log (Nat.cast_pos.2 (Nat.ceil_pos.2 (Real.exp_pos _)))
    (exp_le_lem_424 (div_nonneg hρ h0.le))
  rw [Real.log_exp] at this
  calc _ ≤ len e * (ρ / len e + 1) := mul_le_mul hd this (Real.log_natCast_nonneg _) h0.le
    _ ≤ ρ + L := by rw [mul_add, mul_div_cancel₀ _ h0.ne']; linarith

theorem core_arithmetic_prop_of_log_card_lem_10 {W : Type} [Fintype W] [DecidableEq W] (en : W → Bool → Λ) (A : W → Type)
    [∀ w, Fintype (A w)] [∀ w, DecidableEq (A w)] [∀ w, Nonempty (A w)] (l : W → ℝ)
    (hE : E.Nonempty) (hρ : 0 < ρ) (hlen : ∀ e ∈ E, 0 < len e) (hl : ∀ w, 0 ≤ l w)
    (h : ∀ w, en w false = en w true ∨
      (en w false, en w true) ∈ E ∧ len (en w false, en w true) ≤ l w) {m : ℕ}
    (hm : ∑ w, l w * Real.log (Fintype.card (A w)) + ρ * #E ≤ ρ * m) :
    CoreArithmeticNs1646 (log_card_sum_eq_lem_8 en A) (tensorPower m (expDef_2 E len ρ)) := by
  obtain ⟨p, hp⟩ := hE
  have := Nonempty.intro p.1
  let N (e : Λ × Λ) : ℝ := ∑ w ∈ absDef_374 en e, Real.log (Fintype.card (A w))
  have hN e : 0 ≤ N e := sum_nonneg fun w _ => Real.log_natCast_nonneg _
  have hk (e : E) : N e ≤ ⌈len e * N e / ρ⌉₊ * (ρ / len e) := by
    have h0 := hlen e e.2
    calc N e = len e * N e / ρ * (ρ / len e) := by field_simp
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  refine (core_arithmetic_prop_of_card_prod_lem A en E (fun e => ⌈len e * N e / ρ⌉₊) (fun e => ⌈Real.exp (ρ / len e)⌉₊)
    (fun w => (h w).imp_right And.left) fun e => exp_card_le_of_log_lem_6 A _ (hk e)).trans
    ((CoreArithmeticNs1646.sum_eq_lem_390 fun k => core_arithmetic_prop_lem_3074 k.1).trans (core_arithmetic_prop_of_card_lem_24
      (fun _ => ⟨⟨p, hp⟩, ⟨0, Nat.ceil_pos.2 (Real.exp_pos _)⟩⟩) (core_arithmetic_eq_of_exp_lem _ _) ?_))
  simp only [Fintype.card_sigma, Fintype.card_fin]
  have hs : ∑ e : E, len e * N e ≤ ∑ w, l w * Real.log (Fintype.card (A w)) :=
    (sum_le_sum fun e _ => by
      rw [mul_sum]
      refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
      simp [absDef_374] at hw
      rw [← hw.2]; exact ((h w).resolve_left hw.1).2).trans
    (sum_le_lem_1010 en E fun w => mul_nonneg (hl w) (Real.log_natCast_nonneg _))
  have : (∑ e : E, (⌈len e * N e / ρ⌉₊ : ℝ)) ≤ m := by
    refine (sum_le_sum fun (e : E) _ => (Nat.ceil_lt_add_one
      (div_nonneg (mul_nonneg (hlen e e.2).le (hN e)) hρ.le)).le).trans ?_
    rw [sum_add_distrib, ← sum_div, div_add' _ _ _ hρ.ne', div_le_iff₀ hρ]
    simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
    linarith
  exact_mod_cast this

theorem sum_le_lem_270 [Nonempty Λ] {ι : Type} [Fintype ι] {W Y₁ Y₂ : Λ → Type} [∀ v, Fintype (W v)]
    [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] (B : ι → (∀ v, W v) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ)
    (T₂ : (∀ v, Y₂ v) → ℚ) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (a c : ι → ℕ)
    (h : ∀ i (F : LogPlacedTensorCost Λ), F.val (core_arithmetic_eq_lem_4396 (B i) id) ≤ a i * F.val (core_arithmetic_eq_lem_4396 T₁ id) + c i * F.val (core_arithmetic_eq_lem_4396 T₂ id))
    {η : ℝ} (hη : 0 < η) : ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ (ω : Fin j → ι) (α β : ℕ),
      ∑ i, a (ω i) ≤ α → ∑ i, c (ω i) ≤ β → ∃ (J : ℕ) (R : Fin J → (∀ v, Fin j → W v) → ℚ),
        (J : ℝ) ≤ Real.exp (η * j) ∧
        sum_eq_lem_390 (X := fun _ => W) (fun i => B (ω i)) = ∑ t, R t ∧ ∀ t,
          CoreArithmeticNs2092 (Real.exp (r * (j + α + β))) (R t) (tensorKronecker (tensorPower α T₁) (tensorPower β T₂)) ∧
          ∀ x, |(R t x : ℝ)| ≤ Real.exp (r * (j + α + β)) := by
  classical
  have hp i : ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, CoreArithmeticNs1620 (K * Real.exp (η / 2 * n)) (H ^ n)
      (tensorPower n (B i)) (tensorPower n (tensorKronecker (tensorPower (a i) T₁) (tensorPower (c i) T₂))) := by
    have hT := core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_650 h₁.2 (a i)) (core_arithmetic_ne_zero_lem_650 h₂.2 (c i))
    obtain ⟨m, ⟨J, matrix_eq_zero_lem_168, hr⟩, hm⟩ := ((TensorRestricts.core_arithmetic_prop_lem_2846 hT (fun F => (h i F).trans_eq
      (by rw [F.mul _ _ _ (core_arithmetic_ne_zero_lem_650 h₁.2 _) (core_arithmetic_ne_zero_lem_650 h₂.2 _), F.pow, F.pow]))
      (half_pos hη)).and (eventually_gt_atTop 0)).exists
    exact CoreArithmeticNs1620.core_arithmetic_prop_of_exp_lem hT (half_pos hη).le hm matrix_eq_zero_lem_168 hr
  choose K H hK hH h_step_hyp_35992 using hp
  refine ⟨∑ i, H i + sum_le_lem_8 T₁ + sum_le_lem_8 T₂, ((Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hη))).eventually_ge_atTop
      (∏ i, K i)).mono fun j hj ω α β hα hβ => ?_⟩
  have h0 : 0 ≤ ∑ i, H i := sum_nonneg fun i _ => zero_le_one.trans (hH i)
  obtain ⟨J, R, matrix_eq_zero_lem_168, hs, hR⟩ := CoreArithmeticNs1620.IsSumProdMemPred2 h₁ h₂ (fun i n => (h_step_hyp_35992 i n).mono le_rfl
    (pow_le_pow_left₀ (zero_le_one.trans (hH i)) (single_le_sum (fun i _ =>
      zero_le_one.trans (hH i)) (mem_univ i)) n)) ω hα hβ
  have hb : (∑ i, H i) ^ j * (Real.exp (sum_le_lem_8 T₁ * α) * Real.exp (sum_le_lem_8 T₂ * β)) ≤
      Real.exp ((∑ i, H i + sum_le_lem_8 T₁ + sum_le_lem_8 T₂) * (j + α + β)) := by
    refine (mul_le_mul_of_nonneg_right (exp_le_of_log_prime_lem h0 j) (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_nonneg h0 (by positivity : (0 : ℝ) ≤ α + β),
      mul_nonneg (abs_le_lem_658 T₁) (by positivity : (0 : ℝ) ≤ j + β),
      mul_nonneg (abs_le_lem_658 T₂) (by positivity : (0 : ℝ) ≤ j + α)]
  refine ⟨J, R, matrix_eq_zero_lem_168.trans ((mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le).trans_eq
    (by rw [Function.comp_apply, ← Real.exp_add]; ring_nf)), hs,
    fun t => ⟨(hR t).1.mono hb, fun x => ((hR t).2 x).trans hb⟩⟩

end PlacedTensorLiouville
