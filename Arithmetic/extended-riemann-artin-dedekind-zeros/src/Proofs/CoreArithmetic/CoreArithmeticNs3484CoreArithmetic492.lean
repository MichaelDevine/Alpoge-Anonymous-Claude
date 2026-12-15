module

public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.CoreArithmetic.CoreArithmeticNs130ArtinGalois26
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96.CoreArithmeticNs3484

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

theorem core_arithmetic_prop_lem_492 {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {f : Λ → ℤ → ℕ} {e : ℕ → ℕ} {E ρ o ε lo U δ o' ε' U' δ' : ℝ} (ho : o ≤ o') (hε : ε ≤ ε') (hU : U' ≤ U)
    (hδ : δ ≤ δ') (hL : IsConvexMeasurePropPred38 w sc h η m f e E ρ o ε lo U δ) : IsConvexMeasurePropPred38 w sc h η m f e E ρ o' ε' lo U' δ' := by
  obtain ⟨S, hS⟩ := hL
  obtain ⟨S', hy⟩ := AbelianHeightsNs16.mono le_rfl le_rfl ho hε S
  refine ⟨S', ?_⟩
  rw [hy]
  exact convex_measure_prop_lem_32 hU hδ hS

theorem sum_mem_of_mvpoly_poly_lem {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in Filter.atTop, C * x ^ (-A) + x ^ (-(A / 3)) ≤ x ^ (-(A / 4)) := by
  have t1 := tendsto_rpow_neg_atTop (show 0 < A / 12 by positivity)
  have t2 := tendsto_rpow_neg_atTop (show 0 < 3 * A / 4 by positivity)
  filter_upwards [Filter.eventually_gt_atTop 0, t1.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    t2.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / (2 * (C + 1)) by positivity))] with x hx h1 h2
  have e1 : x ^ (-(A / 3)) = x ^ (-(A / 4)) * x ^ (-(A / 12)) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have e2 : x ^ (-A) = x ^ (-(A / 4)) * x ^ (-(3 * A / 4)) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have hp : 0 < x ^ (-(A / 4)) := Real.rpow_pos_of_pos hx _
  have hq : 0 ≤ x ^ (-(3 * A / 4)) := Real.rpow_nonneg hx.le _
  have hk : (C + 1) * (1 / (2 * (C + 1))) = 1 / 2 := by field_simp
  have h2' : C * x ^ (-(3 * A / 4)) ≤ 1 / 2 := by
    have : C * x ^ (-(3 * A / 4)) ≤ (C + 1) * (1 / (2 * (C + 1))) :=
      mul_le_mul (by linarith) h2 hq (by linarith)
    linarith
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left h2' hp.le, mul_le_mul_of_nonneg_left h1 hp.le]

theorem schemes_curves_le_lem_58 {n C C₃ C₃' : ℝ} (hn : 1 ≤ n) (hC : C ≤ n) (h : C₃' + 1 ≤ C₃) (val_fld_5594 : 0 ≤ C) :
    C * n ^ (-C₃) ≤ n ^ (-C₃') := by
  have core_arithmetic_le_lem_1142 : 0 < n := by linarith
  have h1 : n ^ (-C₃) ≤ n ^ (-(C₃' + 1)) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have h2 : n ^ (-(C₃' + 1)) = n ^ (-C₃') * n⁻¹ := by
    rw [show -(C₃' + 1) = -C₃' + (-1) by ring, Real.rpow_add core_arithmetic_le_lem_1142, Real.rpow_neg_one]
  have h3 : C / n ≤ 1 := by rw [div_le_one core_arithmetic_le_lem_1142]; exact hC
  have hp : 0 ≤ n ^ (-C₃') := Real.rpow_nonneg core_arithmetic_le_lem_1142.le _
  calc C * n ^ (-C₃) ≤ C * (n ^ (-C₃') * n⁻¹) := by rw [← h2]; exact mul_le_mul_of_nonneg_left h1 val_fld_5594
    _ = n ^ (-C₃') * (C / n) := by ring
    _ ≤ n ^ (-C₃') * 1 := mul_le_mul_of_nonneg_left h3 hp
    _ = n ^ (-C₃') := mul_one _

theorem log_le_lem_436 {n l : ℝ} (hn : 1 ≤ n) (hl : 2 ≤ l) :
    n * l ^ 3 / Real.log 2 ≤ (⌈n * l ^ 3 / Real.log 2⌉₊ : ℝ) ∧
      (⌈n * l ^ 3 / Real.log 2⌉₊ : ℝ) ≤ 2 * n * l ^ 3 / Real.log 2 ∧
      n * l ^ 3 ≤ (⌈n * l ^ 3 / Real.log 2⌉₊ : ℝ) ∧ (⌈n * l ^ 3 / Real.log 2⌉₊ : ℝ) ≤ 2 * n * l ^ 3 := by
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_gt_d9
  have h_log_eq_hyp_10 := Real.log_two_lt_d9
  have hL : 0 < Real.log 2 := by linarith
  have h_log_le_hyp_540 : (2 : ℝ) ^ 3 ≤ l ^ 3 := pow_le_pow_left₀ (by norm_num) hl 3
  have h_le_hyp_5168 : 8 ≤ n * l ^ 3 := by nlinarith
  have hyL : n * l ^ 3 / Real.log 2 * Real.log 2 = n * l ^ 3 := div_mul_cancel₀ _ hL.ne'
  have h_step_hyp_38010 : n * l ^ 3 ≤ n * l ^ 3 / Real.log 2 := by rw [le_div_iff₀ hL]; nlinarith
  have hc1 : n * l ^ 3 / Real.log 2 ≤ (⌈n * l ^ 3 / Real.log 2⌉₊ : ℝ) := Nat.le_ceil _
  have norm_le_lem_26 : (⌈n * l ^ 3 / Real.log 2⌉₊ : ℝ) < n * l ^ 3 / Real.log 2 + 1 := Nat.ceil_lt_add_one (by linarith)
  have h_step_hyp_55360 : 2 * n * l ^ 3 / Real.log 2 = 2 * (n * l ^ 3 / Real.log 2) := by ring
  refine ⟨hc1, ?_, h_step_hyp_38010.trans hc1, ?_⟩
  · rw [h_step_hyp_55360]; linarith
  · have hm := mul_le_mul_of_nonneg_left (le_of_lt polynomial_rings_mem_of_mvpoly_poly_lem_170) (show 0 ≤ n * l ^ 3 / Real.log 2 by linarith)
    nlinarith

theorem core_arithmetic_le_lem_2184 {cp : ℝ} {n m : ℕ} (hcp : 0 < cp) (hn : 1 ≤ n) (h_le_hyp_2434 : cp * n ≤ m) (hmn : m ≤ n)
    (h4 : 4 / cp ^ 2 ≤ n) : cp ^ 2 / 4 * n ≤ (⌊cp * m / 2⌋₊ : ℝ) ∧ (⌊cp * m / 2⌋₊ : ℝ) ≤ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have h_le_hyp_8054 : cp ≤ 1 := by nlinarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h0 : 0 ≤ cp * m / 2 := by positivity
  have h_eq_hyp_1048 : 4 ≤ (n : ℝ) * cp ^ 2 := (div_le_iff₀ (by positivity)).1 h4
  constructor
  · have hf := Nat.sub_one_lt_floor (cp * m / 2)
    nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_2434 hcp.le]
  · have := Nat.floor_le h0
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_8054 hm0]

theorem card_abs_le_lem_26 {m r N₁ n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {x a a' : ℝ} (hx : 2 ≤ x)
    (hΛ : (Fintype.card Λ : ℝ) ≤ x ^ a) (hN : (N₁ : ℝ) ≤ x ^ a') (hmn : m ≤ n) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ x ^ (0.95 : ℝ)) :
    (Fintype.card (ArtinDedekindLSeries.CoreArithmeticNs130.ArtinGaloisNs2458 m r Λ × Fin N₁) : ℝ) ≤ x ^ (a + 2 + |a'|) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hK : Fintype.card (ArtinDedekindLSeries.CoreArithmeticNs130.ArtinGaloisNs2458 m r Λ) ≤ Fintype.card Λ * (m + 1) := by
    calc Fintype.card (ArtinDedekindLSeries.CoreArithmeticNs130.ArtinGaloisNs2458 m r Λ) ≤ Fintype.card (Λ × Fin (m + 1)) := Fintype.card_subtype_le _
      _ = Fintype.card Λ * (m + 1) := by simp
  have hK' : (Fintype.card (ArtinDedekindLSeries.CoreArithmeticNs130.ArtinGaloisNs2458 m r Λ) : ℝ) ≤ Fintype.card Λ * ((m : ℝ) + 1) := by
    exact_mod_cast hK
  have hm : (m : ℝ) + 1 ≤ x ^ (2 : ℝ) := by
    have h1 : x ^ (0.95 : ℝ) ≤ x := by
      calc x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x := Real.rpow_one x
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [Real.rpow_two]; nlinarith
  have hN' : x ^ a' ≤ x ^ |a'| := Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self a')
  rw [Fintype.card_prod, Fintype.card_fin, Real.rpow_add hx0, Real.rpow_add hx0]
  push_cast
  apply mul_le_mul _ (hN.trans hN') (Nat.cast_nonneg _) (by positivity)
  exact hK'.trans (mul_le_mul hΛ hm (by positivity) (by positivity))

theorem log_le_lem_450 {xA h_mem_hyp_2718 C ϑ cp β₀ cr h₀ A₁ : ℝ} (val_fld_2606 : 0 < ϑ) (hh₀ : 0 < h₀) (hA₁ : 0 < A₁) (hC : 0 ≤ C)
    (hβ₀ : 0 < β₀) :
    ∀ᶠ x : ℝ in Filter.atTop, xA ≤ x ∧ h_mem_hyp_2718 ≤ x ∧ 2 ≤ x ∧ 2 * C + 2 ≤ Real.log x ∧ 4 / cp ^ 2 ≤ x ^ ϑ ∧
      10 ^ 6 / β₀ / cr ≤ x ^ ϑ ∧ C ≤ x ^ ϑ ∧ x ^ (-h₀) ≤ β₀ ^ 2 / 10 ^ 6 ∧
      C * x ^ (-A₁) + x ^ (-(A₁ / 3)) ≤ x ^ (-(A₁ / 4)) := by
  have hr : Filter.Tendsto (fun x : ℝ => x ^ ϑ) Filter.atTop Filter.atTop := tendsto_rpow_atTop val_fld_2606
  filter_upwards [Filter.eventually_ge_atTop xA, Filter.eventually_ge_atTop h_mem_hyp_2718, Filter.eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * C + 2), hr.eventually_ge_atTop (4 / cp ^ 2),
    hr.eventually_ge_atTop (10 ^ 6 / β₀ / cr), hr.eventually_ge_atTop C,
    (tendsto_rpow_neg_atTop hh₀).eventually (ge_mem_nhds (show (0 : ℝ) < β₀ ^ 2 / 10 ^ 6 by positivity)),
    sum_mem_of_mvpoly_poly_lem hA₁ hC] with x h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32
  exact ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32⟩

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96.CoreArithmeticNs3484
