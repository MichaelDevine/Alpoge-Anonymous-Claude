module

public import Proofs.ConvexMeasure.ConvexMeasureNs212SumLePred24
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogLe414
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrime
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_le_lem_1050 {Θ T : ℝ} {K j r : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ K ≤ T) (hr : r ≠ 0) (hj : j * r ≤ K) :
    Θ ^ j ≤ T ^ (1 / r : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  calc Θ ^ j = ((Θ ^ j) ^ r) ^ ((r : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by positivity) hr).symm
    _ ≤ (Θ ^ K) ^ ((r : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ hΘ hj) (by positivity)
    _ ≤ T ^ ((r : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hT (by positivity)
    _ = T ^ (1 / r : ℝ) := by rw [one_div]

theorem exp_prime_le_of_log_lem {T η ε : ℝ} {kl val_fld_1420 : ℕ} (hT : 100 ≤ T) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 10)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (h_ne_hyp_194 : val_fld_1420 = ⌈Real.log 2 / η⌉₊) (artin_galois_exists_lem_838 : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    ∃ q₀ : ℕ, q₀.Prime ∧ (q₀ : ℝ) ≤ 10 / ε ∧ Real.exp (((kl + val_fld_1420 : ℕ) : ℝ) * η) ≤ q₀ * (1 - 1 / T) := by
  have h_log_eq_hyp_6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have prop_fld_734 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 (by linarith)
  have h_step_hyp_23916 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg prop_fld_734
  have h1 : (val_fld_1420 : ℝ) * η < Real.log 2 + η := by
    have hc := Nat.ceil_lt_add_one (div_nonneg h_log_eq_hyp_6 hη.le)
    rw [← h_ne_hyp_194] at hc
    calc (val_fld_1420 : ℝ) * η < (Real.log 2 / η + 1) * η := mul_lt_mul_of_pos_right hc hη
      _ = Real.log 2 + η := by field_simp
  have h2 : (kl : ℝ) * η < Real.log ε⁻¹ + η := by
    have hc := Nat.ceil_lt_add_one (div_nonneg h_step_hyp_23916 hη.le)
    rw [← artin_galois_exists_lem_838] at hc
    calc (kl : ℝ) * η < (Real.log ε⁻¹ / η + 1) * η := mul_lt_mul_of_pos_right hc hη
      _ = Real.log ε⁻¹ + η := by field_simp
  have hsum : ((kl + val_fld_1420 : ℕ) : ℝ) * η < Real.log ε⁻¹ + Real.log 2 + 2 * η := by
    push_cast
    linarith
  have h_exp_le_hyp_34 : Real.exp (2 * η) ≤ 1.24 := by
    have hx : |2 * η| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have h := Real.abs_exp_sub_one_sub_id_le hx
    rw [abs_le] at h
    nlinarith
  have hE : Real.exp (((kl + val_fld_1420 : ℕ) : ℝ) * η) ≤ ε⁻¹ * 2 * 1.24 := by
    calc Real.exp (((kl + val_fld_1420 : ℕ) : ℝ) * η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 2 + 2 * η) :=
          Real.exp_le_exp.2 hsum.le
      _ = ε⁻¹ * 2 * Real.exp (2 * η) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
      _ ≤ ε⁻¹ * 2 * 1.24 := by gcongr
  have hn₀ : ⌈3 / ε⌉₊ ≠ 0 := (Nat.ceil_pos.2 (by positivity)).ne'
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 / ε⌉₊ hn₀
  have hp3 : 3 / ε ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hlt.le)
  have h_ne_zero_hyp_928 : (p : ℝ) ≤ 10 / ε := by
    have hp2 : (p : ℝ) ≤ 2 * (⌈3 / ε⌉₊ : ℕ) := by exact_mod_cast hle
    have hc := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 3 / ε)
    have h_eq_hyp_5498 : 40 ≤ 4 / ε := by
      rw [le_div_iff₀ hε]
      linarith
    have h_step_hyp_48100 : (10 : ℝ) / ε = 2 * (3 / ε) + 4 / ε := by ring
    linarith
  refine ⟨p, hp, h_ne_zero_hyp_928, ?_⟩
  have hT' : (0.99 : ℝ) ≤ 1 - 1 / T := by
    have : 1 / T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have h_step_hyp_32868 := inv_pos.2 hε
  calc Real.exp (((kl + val_fld_1420 : ℕ) : ℝ) * η) ≤ ε⁻¹ * 2 * 1.24 := hE
    _ ≤ 3 / ε * 0.99 := by
        rw [div_eq_mul_inv]
        nlinarith
    _ ≤ p * (1 - 1 / T) := mul_le_mul hp3 hT' (by norm_num) (by positivity)

theorem convex_measure_le_lem_1742 {c c' : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (hR : ConvexMeasureNs326 c sc g) (hG : (g.β * sc.T) ^ c ≤ sc.G)
    (hc : c' ≤ c) : ConvexMeasureNs326 c' sc g ∧ (g.β * sc.T) ^ c' ≤ sc.G := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  obtain ⟨⟨he, hτ⟩, hW⟩ := hR
  obtain ⟨-, -, h_step_hyp_61750, -, -, -, -, -⟩ := id hW
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_61750
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  refine ⟨⟨⟨he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hc)), hτ⟩, ArtinGaloisNs1314.convex_measure_prop_lem_1146 hW val_fld_5822 hc⟩,
    (pow_le_pow_right₀ h_mem_hyp_3552 hc).trans hG⟩

theorem convex_measure_le_of_log_lem_18 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ mvpoly_poly_coeff_le_lem_92 : ℕ, ∀ c : ℕ, mvpoly_poly_coeff_le_lem_92 ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422),
    ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (ε : ℝ) (i₀ kl val_fld_1420 m : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → 10 / ε ≤ sc.T → kl ≤ i₀ → i₀ + val_fld_1420 ≤ g.K →
      val_fld_1420 = ⌈Real.log 2 / g.η⌉₊ → kl = ⌈Real.log ε⁻¹ / g.η⌉₊ → m ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], (10 / ε) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
    ∀ a : ℕ → ℝ → ℝ≥0, AnalyticZeroFree.ConvexMeasureNs1910 m a → g.CoreArithmeticNs2604 a → (∀ j μ, a j μ ≤ 1) →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420), μ ∈ g.absDef_114 i) →
      ∃ ζ : ZmodLogZmodStruct w sc q a, ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := ArtinDedekindLSeries.PolynomialRingsNs50.exp_exists_of_prime_lem_10 hH
  refine ⟨mvpoly_poly_coeff_le_lem_92, fun c hc w sc g hR hG ε i₀ kl val_fld_1420 m hε hε' hη h_step_hyp_39094 h_ne_zero_hyp_1362 hK h_ne_hyp_194 artin_galois_exists_lem_838 hm q _ hq hlq a ha polynomial_rings_lt_lem_106 h_mem_hyp_1824 h_le_hyp_860 =>
    ?_⟩
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  obtain ⟨hR', hG'⟩ := convex_measure_le_lem_1742 hR hG hc
  obtain ⟨q₀, hq₀, h_le_hyp_856, matrix_linear_eq_lem_5150⟩ := exp_prime_le_of_log_lem sc.artin_galois_le_lem_1846 g.val_fld_6058 hη hε hε' h_ne_hyp_194 artin_galois_exists_lem_838
  have hLK : i₀ - kl + (kl + val_fld_1420) = i₀ + val_fld_1420 := by omega
  refine hC w sc g hR' hG' q₀ hq₀ (h_le_hyp_856.trans h_step_hyp_39094) (i₀ - kl) (kl + val_fld_1420) (by omega) matrix_linear_eq_lem_5150 a m hm ha h_mem_hyp_1824 polynomial_rings_lt_lem_106
    (by rw [hLK]; exact h_le_hyp_860) q ?_ hlq
  calc (q₀ : ℝ) ^ m * sc.T ^ mvpoly_poly_coeff_le_lem_92 ≤ (10 / ε) ^ m * sc.T ^ c :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h_le_hyp_856 m) (pow_le_pow_right₀ val_fld_5822 hc) (by positivity)
          (by positivity)
    _ ≤ q := hq

theorem log_le_of_exp_lem (hH : AnalyticZeroFree.IsExpGaloisExistsPred) (a : ℕ) : ∃ cF : ℕ, ∀ c : ℕ, cF ≤ c →
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ArtinGaloisNs1314 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    sc.e = (sc.T ^ a)⁻¹ → g.β⁻¹ ≤ sc.τ → sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) →
    ∀ m : ℕ, m ≤ sc.n → ∀ b : ℕ → ℝ → ℝ≥0, AnalyticZeroFree.ConvexMeasureNs1910 m b → g.CoreArithmeticNs2604 b → (∀ j μ, b j μ ≤ 1) →
    ∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.ConvexMeasureNs1206 sc Q b) := by
  obtain ⟨cF, hF⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.log_le_lem_414 hH a
  refine ⟨cF, fun c hc w sc g hW hG he hτ prod_prop_lem m hm b hb h_mem_hyp_1824 hb1 Q _ h_step_hyp_20778 h_log_le_hyp_132 => ?_⟩
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  obtain ⟨-, -, h_step_hyp_61750, -, -, -, -, -⟩ := id hW
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_61750
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have hW' : ArtinGaloisNs1314 cF sc g sc.T := ArtinGaloisNs1314.convex_measure_prop_lem_1146 hW val_fld_5822 hc
  have hG' : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ h_mem_hyp_3552 hc).trans hG
  obtain ⟨polynomial_rings_eq_lem_496, h_le_hyp_3448, h_step_hyp_15528, core_arithmetic_prop_lem_3428⟩ := id hb
  have h_step_hyp_51626 : AnalyticZeroFree.ConvexMeasureNs1910 sc.n b := ⟨polynomial_rings_eq_lem_496, h_le_hyp_3448, h_step_hyp_15528, fun j hj => core_arithmetic_prop_lem_3428 j (hm.trans hj)⟩
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.computable_exists_lem_38 P hP).2
  have h_mem_hyp_784 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q := by
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_hyp_3552 hc) (pow_nonneg hY _)
      _ ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := prod_prop_lem
      _ ≤ Real.exp (Real.log Q) := Real.exp_le_exp.2 h_step_hyp_20778
      _ = Q := Real.exp_log h_ne_zero_hyp_604
  have h_log_hyp_64 : Real.log Q ≤ sc.T := by
    refine h_log_le_hyp_132.trans ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  exact hF w sc g hW' hG' he hτ b Q h_step_hyp_51626 h_mem_hyp_1824 hb1 h_mem_hyp_784 h_log_hyp_64

def ConvexMeasureNs848 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 m q : ℕ) [NeZero q] : Prop :=
  ∀ a : ℕ → ℝ → ℝ≥0, AnalyticZeroFree.ConvexMeasureNs1910 m a → g.CoreArithmeticNs2604 a → (∀ j μ, a j μ ≤ 1) →
    (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420), μ ∈ g.absDef_114 i) →
    (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.ConvexMeasureNs1206 sc Q a)) ∧ ∃ ζ : ZmodLogZmodStruct w sc q a, ConvexMeasureNs1482.AbsZmodStruct2 ζ

theorem log_le_lem_764 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c₀ sc g → ArtinGaloisNs1314 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    sc.e = (sc.T ^ ce)⁻¹ → ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ (Θ ε : ℝ) (i₀ kl val_fld_1420 m : ℕ), 100 ≤ Θ → Θ ^ c ≤ sc.T → sc.n * Real.log sc.Y ≤ Θ → 0 < ε → ε ≤ 1 / 10 →
      ε⁻¹ ≤ Θ → g.η ≤ 1 / 10 → kl ≤ i₀ → i₀ + val_fld_1420 ≤ g.K → val_fld_1420 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ → m ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], (10 / ε) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 → ConvexMeasureNs848 w sc g i₀ kl val_fld_1420 m q := by
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := convex_measure_le_of_log_lem_18 hH
  refine ⟨mvpoly_poly_coeff_le_lem_92, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := log_le_of_exp_lem hH ce
  refine ⟨max (max mvpoly_poly_coeff_le_lem_92 cF) 4000, fun c hc w sc g hR hW hG he h_step_hyp_56632 Θ ε i₀ kl val_fld_1420 m hΘ prop_fld_1586 h_le_hyp_15186 hε hε' h_le_hyp_13772 hη h_ne_zero_hyp_1362 hK
    h_ne_hyp_194 artin_galois_exists_lem_838 hm q _ hq hlq => ?_⟩
  intro b hb h_mem_hyp_1824 hb1 h_le_hyp_860
  have h_eq_zero_hyp_128 : mvpoly_poly_coeff_le_lem_92 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_eq_hyp_1426 : 4000 ≤ c := le_trans (le_max_right _ _) hc
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  obtain ⟨-, -, h_step_hyp_61750, hlo, -, -, -, -⟩ := id hW
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_61750
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  have h_le_hyp_11400 : sc.lo ≤ sc.Y := ((sc.computable_exists_lem_38 P hP).1).trans (sc.computable_exists_lem_38 P hP).2
  have h_le_hyp_11368 : 1 ≤ sc.Y := ((one_le_pow₀ h_mem_hyp_3552).trans hlo).trans h_le_hyp_11400
  have h_mem_hyp_2608 : 0 < sc.Y := by linarith
  have hn1 : 1 ≤ sc.n := sc.core_arithmetic_le_lem_838
  have h_le_hyp_2356 : Θ ^ 2 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h := convex_measure_le_lem_1050 (j := 2) (r := 2000) (by linarith : (1 : ℝ) ≤ Θ) prop_fld_1586 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have h_step_hyp_32994 : sc.Y ^ sc.n ≤ Real.exp Θ := by
    calc sc.Y ^ sc.n = Real.exp (Real.log (sc.Y ^ sc.n)) := (Real.exp_log (pow_pos h_mem_hyp_2608 _)).symm
      _ = Real.exp (sc.n * Real.log sc.Y) := by rw [Real.log_pow]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 h_le_hyp_15186
  have prod_prop_lem : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := by
    have h1 : (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n := (hlo.trans h_le_hyp_11400).trans (le_self_pow₀ h_le_hyp_11368 (by omega))
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp Θ * Real.exp Θ :=
          mul_le_mul h_step_hyp_32994 (h1.trans h_step_hyp_32994) (by positivity) (by positivity)
      _ = Real.exp (2 * Θ) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.exp_le_exp.2 (by nlinarith)
  have h_step_hyp_39094 : 10 / ε ≤ sc.T := by
    have h1 : 10 / ε ≤ 10 * Θ := by
      rw [div_eq_mul_inv]
      linarith
    have h2 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
        _ = sc.T := Real.rpow_one _
    nlinarith
  have val_fld_656 : (g.β * sc.T) ^ mvpoly_poly_coeff_le_lem_92 ≤ sc.G := (pow_le_pow_right₀ h_mem_hyp_3552 h_eq_zero_hyp_128).trans hG
  have h_ne_zero_hyp_136 : (10 / ε) ^ m * sc.T ^ mvpoly_poly_coeff_le_lem_92 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 h_eq_zero_hyp_128) (by positivity)) hq
  exact ⟨hF c hcF w sc g hW hG he hR.1.2 prod_prop_lem m hm b hb h_mem_hyp_1824 hb1,
    hC mvpoly_poly_coeff_le_lem_92 le_rfl w sc g hR val_fld_656 ε i₀ kl val_fld_1420 m hε hε' hη h_step_hyp_39094 h_ne_zero_hyp_1362 hK h_ne_hyp_194 artin_galois_exists_lem_838 hm q h_ne_zero_hyp_136 hlq b hb h_mem_hyp_1824 hb1 h_le_hyp_860⟩

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212
