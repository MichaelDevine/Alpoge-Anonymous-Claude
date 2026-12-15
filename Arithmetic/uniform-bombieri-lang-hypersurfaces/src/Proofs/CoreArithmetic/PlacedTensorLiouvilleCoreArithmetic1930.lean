module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExp2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace CoreArithmeticNs1708

section
variable {V : Type} {X X' Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
  [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {S' : (∀ v, X' v) → ℚ} {T : (∀ v, Y v) → ℚ} {θ acc J H : ℝ}

theorem core_arithmetic_prop_lem_1930 (h : TensorLiouvilleNs44 θ acc J H S' T) (g : ∀ v, X v → X' v) (hg : ∀ x, S x = S' fun v => g v (x v)) :
    TensorLiouvilleNs44 θ acc J H S T := by
  obtain ⟨ι, _, R, c, Z, matrix_eq_zero_lem_168, hR, hx⟩ := h
  refine ⟨ι, inferInstance, fun i x => R i fun v => g v (x v), c, fun x => Z fun v => g v (x v), matrix_eq_zero_lem_168,
    fun i => ⟨(CoreArithmeticNs1646.sub' g fun _ => rfl).core_arithmetic_eq_lem_5864 (hR i).1, fun x => (hR i).2 _⟩, fun x => ?_⟩
  rw [hg]
  exact hx _

def IsAbsSumExistsPred6 (J H : ℝ) (P : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ P = ∑ t, R t ∧
    ∀ t, CoreArithmeticNs2092 H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

omit [∀ v, Fintype (X v)] in
theorem core_arithmetic_prop_of_abs_sum_lem_2 {κ : Type} (s : Finset κ) (P : κ → (∀ v, X v) → ℚ) (hP : ∀ τ ∈ s, IsAbsSumExistsPred6 J H (P τ) T)
    (θ₁ : ℝ) (Z : (∀ v, X v) → ℤ) (h : ∀ x, |θ * S x - θ₁ * ∑ τ ∈ s, (P τ x : ℝ) - Z x| ≤ acc) :
    TensorLiouvilleNs44 θ acc (#s * J) H S T := by
  choose n R hn hsum hR using fun τ : s => hP τ τ.2
  refine ⟨Σ τ : s, Fin (n τ), inferInstance, fun i => R i.1 i.2, fun _ => θ₁, Z, ?_, fun i => hR i.1 i.2,
    fun x => ?_⟩
  · have : ∑ τ : s, (n τ : ℝ) ≤ ∑ h_step_hyp_22570 : s, J := sum_le_sum fun τ _ => hn τ
    simpa using this
  · have : ∑ i : Σ τ : s, Fin (n τ), θ₁ * (R i.1 i.2 x : ℝ) = θ₁ * ∑ τ ∈ s, (P τ x : ℝ) := by
      rw [← mul_sum, Fintype.sum_sigma, ← sum_coe_sort s]
      congr 1
      refine sum_congr rfl fun τ _ => ?_
      rw [hsum τ, Finset.sum_apply]
      push_cast
      rfl
    rw [this]
    exact h x

theorem core_arithmetic_prop_of_exp_lem_2 [Nonempty V] (hT : Integral T)
    (h : ∀ η : ℝ, 0 < η → ∀ C : ℝ, 1 ≤ C → ∀ᶠ n : ℕ in atTop, ∀ θ : ℝ,
      TensorLiouvilleNs44 θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (Real.exp (η * n))) (tensorPower n S) (tensorPower n T)) :
    CoreArithmeticNs2010 TensorLiouvilleNs156.tensorLiouvilleDef_2 S T := by
  refine CoreArithmeticNs2010.core_arithmetic_prop_of_exp_lem_8 hT fun η hη => ?_
  choose n₀ hn₀ using fun (C : ℝ) (hC : 1 ≤ C) => eventually_atTop.1 (h η hη C hC)
  refine ⟨fun C => if hC : 1 ≤ C then n₀ C hC else 0, trivial, fun C hC n hn => hn₀ C hC n ?_⟩
  simpa [hC] using hn

end

theorem core_arithmetic_prop_lem_1282 {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {ι : Type} [Fintype ι]
    {W Y₁ Y₂ : Λ → Type} [∀ v, Fintype (W v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)]
    (B : ι → (∀ v, W v) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ) (T₂ : (∀ v, Y₂ v) → ℚ) (h₁ : Integral T₁ ∧ T₁ ≠ 0)
    (h₂ : Integral T₂ ∧ T₂ ≠ 0) (a c : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i (F : LogPlacedTensorCost Λ), F.val (core_arithmetic_eq_lem_4396 (B i) id) ≤ a i * F.val (core_arithmetic_eq_lem_4396 T₁ id) + c i * F.val (core_arithmetic_eq_lem_4396 T₂ id)) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ (ω : Fin j → ι) (α β : ℕ), ∑ i, a (ω i) + j ≤ α → ∑ i, c (ω i) + j ≤ β →
      IsAbsSumExistsPred6 (Real.exp j) (Real.exp (r * (j + α + β))) (sum_eq_lem_390 (X := fun _ => W) fun i => B (ω i))
        (tensorKronecker (tensorPower α T₁) (tensorPower β T₂)) := by
  have round : ∀ (e : ι → ℝ), (∀ i, 0 ≤ e i) → ∀ {j : ℕ} (ω : Fin j → ι) (γ : ℕ), ∑ i, e (ω i) + j ≤ γ →
      ∑ i, ⌈e (ω i)⌉₊ ≤ γ := by
    intro e he j ω γ hγ
    have : ∑ i, (⌈e (ω i)⌉₊ : ℝ) ≤ ∑ i, (e (ω i) + 1) :=
      sum_le_sum fun i _ => (Nat.ceil_lt_add_one (he _)).le
    rw [sum_add_distrib] at this
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this.trans hγ
  obtain ⟨r, hr⟩ := sum_le_lem_270 B T₁ T₂ h₁ h₂ (fun i => ⌈a i⌉₊) (fun i => ⌈c i⌉₊)
    (fun i F => (h i F).trans (add_le_add
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (F.tensor_liouville_le_lem_6 _))
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (F.tensor_liouville_le_lem_6 _)))) one_pos
  refine ⟨r, hr.mono fun j hj ω α β hα hβ => ?_⟩
  obtain ⟨J, R, matrix_eq_zero_lem_168, hR⟩ := hj ω α β (round a ha ω α hα) (round c hc ω β hβ)
  exact ⟨J, R, by simpa using matrix_eq_zero_lem_168, hR⟩

theorem sum_le_lem_948 {ι : Type} [Fintype ι] (τ : ι → ℕ) {M : ℕ} (h : M ≤ ∑ i, τ i) :
    ∃ μ : ι → ℕ, (∀ i, μ i ≤ τ i) ∧ ∑ i, μ i = M := by
  classical
  induction M with
  | zero => exact ⟨0, fun _ => Nat.zero_le _, by simp⟩
  | succ M ih =>
    obtain ⟨μ, hμ, hM⟩ := ih (by omega)
    obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (s := univ) (f := μ) (g := τ) (by omega)
    refine ⟨μ + Pi.single i 1, fun i' => ?_, by simp [sum_add_distrib, hM]⟩
    by_cases hi' : i' = i
    · subst hi'
      simpa using hi
    · simpa [hi'] using hμ i'

theorem exp_le_lem_220 (c : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, c * n ≤ Real.exp (η * n) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * c / η ^ 2)] with n hn
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : 2 * c ≤ n * η ^ 2 := (div_le_iff₀ (by positivity)).1 hn
  have h2 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hη.le h0)
  nlinarith [mul_le_mul_of_nonneg_right h1 h0, mul_nonneg hη.le h0]

theorem log_le_lem_350 (G : ℝ) (ϱ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, 2 ≤ k ∧ G * Real.log (k * ϱ + 1) + 1 ≤ η * k := by
  have hG : 0 < |G| + 1 := by positivity
  have hδ : 0 < η / (2 * (|G| + 1)) := by positivity
  obtain ⟨k, h2, matrix_linear_eq_lem_5150, matrix_linear_le_lem_796⟩ := ((eventually_ge_atTop 2).and ((exp_le_lem_220 (ϱ + 1) hδ).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / η)))).exists
  refine ⟨k, h2, ?_⟩
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast one_le_two.trans h2
  have hpos : (0 : ℝ) ≤ k * ϱ := by positivity
  have diff_on_diff_exists_lem_8 : Real.log (k * ϱ + 1) ≤ η / (2 * (|G| + 1)) * k :=
    (Real.log_le_iff_le_exp (by positivity)).2 (le_trans (by nlinarith) matrix_linear_eq_lem_5150)
  have h0 : 0 ≤ Real.log (k * ϱ + 1) := Real.log_nonneg (by linarith)
  have h3 : (|G| + 1) * Real.log (k * ϱ + 1) ≤ η * k / 2 :=
    (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hG.le).trans_eq (by field_simp)
  have h4 : 2 ≤ k * η := (div_le_iff₀ hη).1 matrix_linear_le_lem_796
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self G) h0]

end CoreArithmeticNs1708

end PlacedTensorLiouville
