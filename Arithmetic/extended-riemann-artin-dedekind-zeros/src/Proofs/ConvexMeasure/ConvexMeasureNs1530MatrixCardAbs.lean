module
public import Proofs.ConvexMeasure.ConvexMeasureNs1530LogExistsPred4
import Proofs.ConvexMeasure.ConvexMeasureNs1530LogLe316
import Proofs.ConvexMeasure.ConvexMeasureNs1530ConvexMeasure1088
import Proofs.ConvexMeasure.ConvexMeasureNs1530ConvexMeasure356
import Proofs.ConvexMeasure.FullConvexMeasureLt
import Proofs.ConvexMeasure.ConvexMeasureNs282ConvexMeasure994
import Proofs.ConvexMeasure.ConvexMeasureNs1176ConvexMeasureLt
import Proofs.ConvexMeasure.ConvexMeasureNs828ConvexMeasure716
import Proofs.CoreArithmetic.AnalyticZeroFreeMono
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs556CoreArithmeticLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1530
open ArtinDedekindLSeries.Full
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

private theorem matrix_card_abs_le_lem_4 {Θ : ℝ} (hΘ : 2 ≤ Θ) (x : ℕ) : (x : ℝ) ≤ Θ ^ x :=
  calc (x : ℝ) ≤ 2 ^ x := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ Θ ^ x := pow_le_pow_left₀ (by norm_num) hΘ x

private theorem convex_measure_le_lem_3220 {Θ T x : ℝ} {c : ℕ} (hΘ : 0 ≤ Θ) (h : Θ ^ c ≤ T) (hx : 0 ≤ x) :
    Θ ^ ((c : ℝ) * x) ≤ T ^ x := by
  rw [Real.rpow_mul hΘ, Real.rpow_natCast]
  exact Real.rpow_le_rpow (pow_nonneg hΘ c) h hx

private theorem convex_measure_le_lem_880 {Θ T x : ℝ} {c : ℕ} (hΘ : 0 < Θ) (h : Θ ^ c ≤ T) (hx : 0 ≤ x) :
    T ^ (-x) ≤ Θ ^ (-((c : ℝ) * x)) := by
  have hT : 0 ≤ T := (pow_pos hΘ c).le.trans h
  rw [Real.rpow_neg hT, Real.rpow_neg hΘ.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hΘ _) (convex_measure_le_lem_3220 hΘ.le h hx)

private theorem convex_measure_prop_of_prime_zmod_lem_40 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : IsLinearRecurrenceExistsPred2 sc τ' y yp e) (he : e ≤ e') : IsLinearRecurrenceExistsPred2 sc τ' y yp e' := by
  intro X hX
  exact ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (h X hX) he fun P _ hP E hE h_step_hyp_42726 => (hP E hE h_step_hyp_42726).trans he

theorem convex_measure_eq_lem_2274 (hTS : MatrixLinearNs28.IsLogExistsPred12) (h_step_hyp_10084 : AnalyticZeroFree.IsExpGaloisExistsPred) : IsLogExistsPred4 := by
  obtain ⟨h_step_hyp_32910, h_step_hyp_61046⟩ := log_le_lem_316 hTS
  obtain ⟨h_step_hyp_53504, h_mem_hyp_2116⟩ := absDef_170 h_step_hyp_10084
  obtain ⟨h_step_hyp_58002, h_step_hyp_48242⟩ := convex_measure_ne_zero_of_log_exp_lem_6
  refine ⟨h_step_hyp_32910 + h_step_hyp_53504 + h_step_hyp_58002, fun ce hce A => ?_⟩
  obtain ⟨C, matrix_linear_prop_of_prime_lem_26, hq⟩ := h_step_hyp_61046 ce (by omega) (A + 1)
  obtain ⟨c₂, hmo⟩ := h_mem_hyp_2116 ce (matrix_linear_prop_of_prime_lem_26 + 1)
  set s : ℕ := matrix_linear_prop_of_prime_lem_26 + c₂ + h_step_hyp_58002 + 20 * ce + 729 * A + 20000 with hs
  refine ⟨C, 1000000 * s * s, ?_⟩
  intro w sc g hR h_nat_deg_eq_hyp hG h_step_hyp_56632 h_le_hyp_8320 he Θ r m k hm1 artin_galois_eq_lem_782 hrn h_le_hyp_2382 hΘ prop_fld_1586 h_le_hyp_15186 hβ hη ϖ i₀ hi₀ h_le_hyp_5310 hϖ f hf hft
  set c : ℕ := 1000000 * s * s with hc
  have hs1 : 1 ≤ s := by omega
  have h_le_hyp_15014 : 10000 + 20 * ce ≤ s := by omega
  have mvpoly_poly_supp_mem_lem_114 : 1000000 * s ≤ c := Nat.le_mul_of_pos_right _ hs1
  have hss : s * s ≤ c := by
    rw [hc, mul_assoc]
    exact Nat.le_mul_of_pos_left (s * s) (by norm_num)
  have hcs : s ≤ c := le_trans (Nat.le_mul_of_pos_left s (by norm_num)) mvpoly_poly_supp_mem_lem_114
  have h_le_hyp_2628 : (matrix_linear_prop_of_prime_lem_26 + c₂ + 9) * matrix_linear_prop_of_prime_lem_26 ≤ c := le_trans (Nat.mul_le_mul (by omega) (by omega)) hss
  have h_eq_hyp_6070 : ∀ a : ℕ, a ≤ s → a * 1000000 ≤ c := fun a ha =>
    le_trans (Nat.mul_le_mul_right _ ha) (by rw [mul_comm]; exact mvpoly_poly_supp_mem_lem_114)
  have h_step_hyp_33912 : ∀ a : ℕ, a ≤ s → 1000 * a ≤ c := fun a ha =>
    le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left a (by norm_num : 1000 ≤ 1000000)) (h_eq_hyp_6070 a ha)
  have hle : ∀ a : ℕ, a ≤ s → a ≤ c := fun a ha => le_trans ha hcs
  have hc0 : c ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by omega : 0 < s) hcs)
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : 0 < sc.T := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : ∀ a : ℕ, a ≤ c → Θ ^ a ≤ sc.T := fun a ha => (pow_le_pow_right₀ h_le_hyp_10286 ha).trans prop_fld_1586
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ a : ℕ, 1000 * a ≤ c → Θ ^ a ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro a ha
    calc Θ ^ a = Θ ^ ((a : ℕ) : ℝ) := (Real.rpow_natCast Θ a).symm
      _ ≤ Θ ^ ((c : ℝ) * (1 / 1000)) := by
          refine Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 ?_
          have : (1000 * a : ℕ) ≤ (c : ℕ) := ha
          have h' : ((1000 * a : ℕ) : ℝ) ≤ c := by exact_mod_cast this
          push_cast at h'
          linarith
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := convex_measure_le_lem_3220 h_le_hyp_6660.le prop_fld_1586 (by norm_num)
  have h_le_hyp_2042 : Θ ≤ Θ ^ 3 := le_self_pow₀ h_le_hyp_10286 (by norm_num)
  have h_le_hyp_5096 : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ h_le_hyp_6660.le
  have h_le_hyp_2356 : 5 * Θ + 4 ≤ Θ ^ 2 := by rw [sq]; linarith
  have h_le_hyp_2972 : 1 ≤ g.β := by
    have h1 : 1 ≤ sc.T ^ c := one_le_pow₀ val_fld_5822
    exact h1.trans h_nat_deg_eq_hyp.2.2.1
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have val_fld_2938 : 1 ≤ sc.G := by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]
  have h_step_hyp_8394 : ∀ a : ℕ, a ≤ c → sc.G ^ a ≤ sc.ω.Λ := fun a ha => (pow_le_pow_right₀ val_fld_2938 ha).trans h_le_hyp_8320
  have h_le_hyp_8634 : ∀ a : ℕ, a ≤ c → (g.β * sc.T) ^ a ≤ sc.G := fun a ha => (pow_le_pow_right₀ h_le_hyp_5008 ha).trans hG
  have h_le_hyp_10594 : m ≤ r := by omega
  have hrR : (r : ℝ) = m + k := by exact_mod_cast artin_galois_eq_lem_782.symm
  obtain ⟨q, q', N₁, R, iq, h_step_hyp_2860, iN, J, WeightedHomogProdStruct, hN₁, h_step_hyp_1628, h_step_hyp_25678, hlq, h_step_hyp_20876, h_eq_zero_hyp_34, hR1, h_le_hyp_668⟩ :=
    hmo c (hle _ (by omega)) w sc g (AnalyticZeroFree.ConvexMeasureNs326.mono (by omega) hR) h_nat_deg_eq_hyp hG h_step_hyp_56632 h_le_hyp_8320 he Θ r m k hm1 artin_galois_eq_lem_782 hrn h_le_hyp_2382 hΘ prop_fld_1586 h_le_hyp_15186 hβ
      hη ϖ i₀ ⌈C * Real.log Θ / g.η⌉₊ hi₀ h_le_hyp_5310 hϖ f hf hft
  haveI := iq
  haveI := h_step_hyp_2860
  haveI := iN
  have h_mem_hyp_2086 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_le_hyp_7746 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have h_le_hyp_1950 : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have h_inj_hyp_258 : (1 : ℝ) ≤ Θ ^ (((matrix_linear_prop_of_prime_lem_26 + 1 : ℕ) : ℝ) * Θ) := Real.one_le_rpow h_le_hyp_10286 (by positivity)
  have h_le_hyp_5598 : (N₁ : ℝ) ≤ q' := le_trans (le_mul_of_one_le_right (by positivity) h_inj_hyp_258) h_step_hyp_1628
  have h_le_hyp_5958 : (q' : ℝ) ≤ q := by
    refine le_trans ?_ h_step_hyp_25678
    have h3 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
    have hr1 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h1 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 hr1) h_ne_zero_hyp_2010
    calc (q' : ℝ) = q' * 1 := by ring
      _ ≤ q' * (3 ^ r * (r + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
  have h_log_le_hyp_608 : 0 ≤ Real.log q := Real.log_nonneg h_mem_hyp_2086
  have h_step_hyp_14350 : Real.log q' ≤ Real.log q := Real.log_le_log (by linarith) h_le_hyp_5958
  have h_log_ne_zero_hyp : Real.log N₁ ≤ Real.log q := Real.log_le_log (by linarith) (h_le_hyp_5598.trans h_le_hyp_5958)
  set Z : ℝ := ((matrix_linear_prop_of_prime_lem_26 + c₂ + 6 : ℕ) : ℝ) * Θ ^ 3 with IsConvexMeasureExistsPred82
  have h_le_hyp_13326 : 0 ≤ Θ ^ 3 := (pow_pos h_le_hyp_6660 3).le
  have h_le_hyp_14548 : Θ ^ 3 ≤ Z :=
    le_mul_of_one_le_left h_le_hyp_13326 (by exact_mod_cast (by omega : 1 ≤ matrix_linear_prop_of_prime_lem_26 + c₂ + 6))
  have h_card_le_hyp_64 : Z ≤ Θ ^ (matrix_linear_prop_of_prime_lem_26 + c₂ + 9) := by
    rw [IsConvexMeasureExistsPred82, show matrix_linear_prop_of_prime_lem_26 + c₂ + 9 = (matrix_linear_prop_of_prime_lem_26 + c₂ + 6) + 3 by omega, pow_add]
    exact mul_le_mul_of_nonneg_right (matrix_card_abs_le_lem_4 (by linarith) _) h_le_hyp_13326
  have h_log_le_hyp_280 : Real.log q ≤ Z := by
    refine hlq.trans ?_
    rw [IsConvexMeasureExistsPred82]
    refine mul_le_mul_of_nonneg_right ?_ h_le_hyp_13326
    push_cast
    linarith
  have h_le_hyp_9648 : 100 ≤ Z := by linarith
  have hZT : Z ^ 1000000 ≤ sc.T := by
    calc Z ^ 1000000 ≤ (Θ ^ (matrix_linear_prop_of_prime_lem_26 + c₂ + 9)) ^ 1000000 := pow_le_pow_left₀ (by linarith) h_card_le_hyp_64 _
      _ = Θ ^ ((matrix_linear_prop_of_prime_lem_26 + c₂ + 9) * 1000000) := (pow_mul _ _ _).symm
      _ ≤ sc.T := deriv_coeff_nat_deg_le_lem_6 _ (h_eq_hyp_6070 _ (by omega))
  have h_log_le_hyp_118 : Real.log q ^ matrix_linear_prop_of_prime_lem_26 ≤ sc.T := by
    calc Real.log q ^ matrix_linear_prop_of_prime_lem_26 ≤ (Θ ^ (matrix_linear_prop_of_prime_lem_26 + c₂ + 9)) ^ matrix_linear_prop_of_prime_lem_26 := pow_le_pow_left₀ h_log_le_hyp_608 (h_log_le_hyp_280.trans h_card_le_hyp_64) _
      _ = Θ ^ ((matrix_linear_prop_of_prime_lem_26 + c₂ + 9) * matrix_linear_prop_of_prime_lem_26) := (pow_mul _ _ _).symm
      _ ≤ sc.T := deriv_coeff_nat_deg_le_lem_6 _ h_le_hyp_2628
  have h_log_eq_hyp_6 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hP := pow_pos h_le_hyp_6660 (matrix_linear_prop_of_prime_lem_26 + c₂ + 9)
    have h1 : Real.log q + Real.log q' ≤ Θ ^ (matrix_linear_prop_of_prime_lem_26 + c₂ + 10) := by
      calc Real.log q + Real.log q' ≤ 2 * Θ ^ (matrix_linear_prop_of_prime_lem_26 + c₂ + 9) := by linarith
        _ ≤ Θ ^ (matrix_linear_prop_of_prime_lem_26 + c₂ + 9) * Θ := by
          have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ)      ≤ Θ) hP.le
          linarith
        _ = Θ ^ (matrix_linear_prop_of_prime_lem_26 + c₂ + 10) := (pow_succ _ _).symm
    exact h1.trans (witt_subspace_prop_of_mvpoly_poly_lem_138 _ (h_step_hyp_33912 _ (by omega)))
  have h_le_hyp_13740 : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (m : ℝ) + k + 4 ≤ Θ ^ 2 := by rw [← hrR]; linarith
    exact this.trans (witt_subspace_prop_of_mvpoly_poly_lem_138 2 (h_step_hyp_33912 _ (by omega)))
  have h_le_hyp_6188 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_le_hyp_10594) h_le_hyp_2382
  have h_lt_hyp_908 : (5 * m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (by linarith : (5 * m : ℝ) + 4 ≤ Θ ^ 2).trans (witt_subspace_prop_of_mvpoly_poly_lem_138 2 (h_step_hyp_33912 _ (by omega)))
  have h_log_le_hyp_678 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.2 ?_) h_nat_deg_eq_hyp.2.1
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (by omega : i₀ ≤ g.K)
    exact mul_le_mul_of_nonneg_right this g.val_fld_6058.le
  have h_exp_le_hyp_80 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le)
  have h_step_hyp_55652 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ val_fld_5822 (hle 2 (by omega))).trans h_nat_deg_eq_hyp.2.2.1
  have h_le_hyp_5088 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.val_fld_5168.le h_exp_le_hyp_80
  have val_fld_6406 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right sc.artin_galois_le_lem_1846 val_fld_2864.le
  have h_le_hyp_1090 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have h_le_hyp_2742 : g.β * sc.T ≤ sc.G := (le_self_pow₀ h_le_hyp_5008 hc0).trans hG
  have h_exp_hyp_82 : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_log_le_hyp_678 g.val_fld_5168.le
  have h_le_hyp_7598 : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith
  have h_step_hyp_53540 : (R : ℝ) ≤ sc.G ^ 4 := h_le_hyp_668.trans (pow_le_pow_right₀ val_fld_2938 (by norm_num))
  have h_eq_hyp_5318 : (3 : ℝ) ^ m * (m + 1) * q' * sc.T ^ 10 ≤ q := by
    refine le_trans ?_ h_step_hyp_25678
    have h3 : (3 : ℝ) ^ m ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) h_le_hyp_10594
    have hm' : (m : ℝ) + 1 ≤ r + 1 := by
      have : (m : ℝ) ≤ r := by exact_mod_cast h_le_hyp_10594
      linarith
    have hA : (3 : ℝ) ^ m * (m + 1) ≤ 3 ^ r * (r + 1) := mul_le_mul h3 hm' (by positivity) (by positivity)
    have hB : (0 : ℝ) ≤ q' * sc.T ^ 10 := mul_nonneg (by positivity) (pow_nonneg val_fld_2864.le _)
    calc (3 : ℝ) ^ m * (m + 1) * q' * sc.T ^ 10 = (3 ^ m * (m + 1)) * (q' * sc.T ^ 10) := by ring
      _ ≤ (3 ^ r * (r + 1)) * (q' * sc.T ^ 10) := mul_le_mul_of_nonneg_right hA hB
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
  have h_step_hyp_41426 := hq w sc g (AnalyticZeroFree.ConvexMeasureNs326.mono (by omega) hR) (AnalyticZeroFree.CombinatoricsGraphNs556.combinatorics_graph_prop_lem_716 h_nat_deg_eq_hyp (hle _ (by omega)))
    (h_le_hyp_8634 matrix_linear_prop_of_prime_lem_26 (hle _ (by omega))) h_step_hyp_56632 (h_step_hyp_8394 matrix_linear_prop_of_prime_lem_26 (hle _ (by omega))) he Θ r m k hm1 artin_galois_eq_lem_782 hrn h_le_hyp_2382 hΘ (deriv_coeff_nat_deg_le_lem_6 matrix_linear_prop_of_prime_lem_26 (hle _ (by omega))) h_le_hyp_15186 hβ
    hη ϖ i₀ hi₀ h_le_hyp_5310 hϖ f hf hft q q' N₁ R
    (le_trans (Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (by push_cast; rw [add_mul, one_mul]; linarith)) hN₁)
    (le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (by push_cast; rw [add_mul, one_mul]; linarith))
      (by positivity)) h_step_hyp_1628)
    h_step_hyp_25678 h_log_le_hyp_118 h_step_hyp_20876 h_eq_zero_hyp_34 hR1 h_le_hyp_668 J WeightedHomogProdStruct
  have h_eq_hyp_8688 := h_step_hyp_48242 w sc g (AnalyticZeroFree.ConvexMeasureNs326.mono (by omega) hR) (h_le_hyp_8634 h_step_hyp_58002 (hle _ (by omega))) h_step_hyp_56632 (h_step_hyp_8394 h_step_hyp_58002 (hle _ (by omega))) Θ r
    m k hm1 artin_galois_eq_lem_782 hrn h_le_hyp_2382 hΘ (deriv_coeff_nat_deg_le_lem_6 h_step_hyp_58002 (hle _ (by omega))) h_le_hyp_15186 hβ hη ϖ i₀ h_le_hyp_5310 hϖ f hf hft R hR1 h_step_hyp_53540 q q' h_step_hyp_25678 h_log_eq_hyp_6 h_step_hyp_20876 J
  have h_step_hyp_56674 := (convex_measure_prop_of_log_lem_90 h_step_hyp_56632 h_le_hyp_13740 (ArtinDedekindLSeries.ConvexMeasureNs828.convex_measure_lt_lem_14 g f hf)
    (ArtinDedekindLSeries.Full.ConvexMeasureNs1176.prime_ne_zero_lem_22 g f) J h_eq_hyp_5318 h_log_eq_hyp_6 h_step_hyp_20876 (h_step_hyp_8394 100 (hle _ (by omega))) h_le_hyp_1090 h_le_hyp_7598 hR1 h_step_hyp_53540).1
  have h_log_le_hyp_720 : Real.log N₁ ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans h_log_ne_zero_hyp (le_trans (by linarith [Real.log_nonneg h_le_hyp_7746]) h_log_eq_hyp_6)
  have h_log_le_hyp_268 := convex_measure_prop_lem_1382 h_step_hyp_56632 g (by omega : m ≤ sc.n) h_lt_hyp_908 i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ WeightedHomogProdStruct h_eq_zero_hyp_34
    h_log_le_hyp_720
  have h_step_hyp_51018 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := Real.rpow_nonneg val_fld_2864.le _
  have h_le_hyp_1342 : ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_314 : ConvexMeasureNs1482.tendstoDef sc 6 ≤ Θ ^ (-((A : ℝ) + 10)) := by
    have h1 := convex_measure_le_lem_880 (x := (1 / 3 : ℝ) ^ 6) h_le_hyp_6660 prop_fld_1586 (by norm_num)
    unfold ConvexMeasureNs1482.tendstoDef
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 ?_)
    have : ((729 * (A + 10) : ℕ) : ℝ) ≤ c := by exact_mod_cast le_trans (Nat.mul_le_mul_right _ (by norm_num : 729 ≤ 1000)) (h_step_hyp_33912 (A + 10) (by omega))
    push_cast at this
    norm_num
    linarith
  have hu : 0 < Θ ^ (-(A : ℝ)) := Real.rpow_pos_of_pos h_le_hyp_6660 _
  have h_step_hyp_48100 : Θ ^ (-((A : ℝ) + 10)) ≤ Θ ^ (-(A : ℝ)) / 10000 := by
    rw [show -((A : ℝ) + 10) = -(A : ℝ) + (-10) by ring, Real.rpow_add h_le_hyp_6660]
    have h_le_hyp_11718 : Θ ^ (-10 : ℝ) ≤ 1 / 10000 := by
      rw [Real.rpow_neg h_le_hyp_6660.le]
      have h2 : (10000 : ℝ) ≤ Θ ^ (10 : ℝ) := by
        have h3 : Θ ^ (2 : ℝ) ≤ Θ ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (by norm_num)
        rw [Real.rpow_two, sq] at h3
        have h4 : (100 : ℝ) * 100 ≤ Θ * Θ := mul_le_mul hΘ hΘ (by norm_num) h_le_hyp_6660.le
        linarith
      rw [one_div]
      exact inv_anti₀ (by norm_num) h2
    calc Θ ^ (-(A : ℝ)) * Θ ^ (-10 : ℝ) ≤ Θ ^ (-(A : ℝ)) * (1 / 10000) := mul_le_mul_of_nonneg_left h_le_hyp_11718 hu.le
      _ = Θ ^ (-(A : ℝ)) / 10000 := by ring
  have h1 : Θ ^ (-((A + 1 : ℕ) : ℝ)) ≤ Θ ^ (-(A : ℝ)) / 100 := by
    rw [show -((A + 1 : ℕ) : ℝ) = -(A : ℝ) + (-1) by push_cast; ring, Real.rpow_add h_le_hyp_6660, Real.rpow_neg_one]
    have h_eq_hyp_8490 : Θ⁻¹ ≤ 1 / 100 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hΘ
    calc Θ ^ (-(A : ℝ)) * Θ⁻¹ ≤ Θ ^ (-(A : ℝ)) * (1 / 100) := mul_le_mul_of_nonneg_left h_eq_hyp_8490 hu.le
      _ = Θ ^ (-(A : ℝ)) / 100 := by ring
  have ho : 10 * ConvexMeasureNs1482.tendstoDef sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) := by
    have h_le_hyp_1654 : (10 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := (by rw [pow_one]; linarith : (10 : ℝ) ≤ Θ ^ 1).trans (witt_subspace_prop_of_mvpoly_poly_lem_138 1 (h_step_hyp_33912 _ (by omega)))
    unfold ConvexMeasureNs1482.tendstoDef
    calc 10 * sc.T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 5)) :=
          mul_le_mul_of_nonneg_right h_le_hyp_1654 (Real.rpow_nonneg val_fld_2864.le _)
      _ = sc.T ^ (1 / 1000 + -((1 / 3 : ℝ) ^ 5)) := (Real.rpow_add val_fld_2864 _ _).symm
      _ ≤ sc.T ^ (-(1 / 400 : ℝ)) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_14604 : 1 / sc.T ≤ 10 * ConvexMeasureNs1482.tendstoDef sc 5 := by
    unfold ConvexMeasureNs1482.tendstoDef
    have h_eq_hyp_8490 : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    rw [h_eq_hyp_8490]
    have h2 : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    linarith [Real.rpow_nonneg val_fld_2864.le (-((1 / 3 : ℝ) ^ 5))]
  have h_le_hyp_8702 : sc.τ ≠ 0 := sc.core_arithmetic_lt_lem_244.ne'
  have h_mem_hyp_3216 : sc.T / sc.τ ≤ g.β * sc.T := by
    have h_eq_hyp_8490 : sc.T / sc.τ ≤ sc.T / g.β⁻¹ :=
      div_le_div_of_nonneg_left val_fld_2864.le (inv_pos.2 g.val_fld_5168) hR.1.2
    rw [div_inv_eq_mul] at h_eq_hyp_8490
    linarith
  have h_exp_le_hyp_30 : g.β * sc.T ≤ Real.exp Θ := by
    rw [← Real.exp_log (by linarith : 0 < g.β * sc.T)]
    exact Real.exp_le_exp.2 hβ
  have h_exp_le_hyp_122 : Real.exp Θ ≤ Θ ^ (((matrix_linear_prop_of_prime_lem_26 + 1 : ℕ) : ℝ) * Θ) := by
    rw [Real.rpow_def_of_pos h_le_hyp_6660]
    apply Real.exp_le_exp.2
    have hl : 1 ≤ Real.log Θ := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hc1 : (1 : ℝ) ≤ ((matrix_linear_prop_of_prime_lem_26 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ matrix_linear_prop_of_prime_lem_26 + 1)
    have hP : 1 ≤ Real.log Θ * ((matrix_linear_prop_of_prime_lem_26 + 1 : ℕ) : ℝ) := one_le_mul_of_one_le_of_one_le hl hc1
    calc Θ = 1 * Θ := by ring
      _ ≤ (Real.log Θ * ((matrix_linear_prop_of_prime_lem_26 + 1 : ℕ) : ℝ)) * Θ := mul_le_mul_of_nonneg_right hP h_le_hyp_6660.le
      _ = Real.log Θ * (((matrix_linear_prop_of_prime_lem_26 + 1 : ℕ) : ℝ) * Θ) := by ring
  have h_dvd_hyp_224 : (N₁ : ℝ) ≤ sc.τ / sc.T * q' := by
    have h_step_hyp_60502 : 0 ≤ sc.τ / sc.T := div_nonneg sc.core_arithmetic_lt_lem_244.le val_fld_2864.le
    calc (N₁ : ℝ) = sc.τ / sc.T * (N₁ * (sc.T / sc.τ)) := by field_simp
      _ ≤ sc.τ / sc.T * (N₁ * Θ ^ (((matrix_linear_prop_of_prime_lem_26 + 1 : ℕ) : ℝ) * Θ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_mem_hyp_3216.trans (h_exp_le_hyp_30.trans h_exp_le_hyp_122)) (by positivity)) h_step_hyp_60502
      _ ≤ sc.τ / sc.T * q' := mul_le_mul_of_nonneg_left h_step_hyp_1628 h_step_hyp_60502
  have h_le_hyp_4204 : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * N₁ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ val_fld_2864]
    linarith
  have h_step_hyp_30498 : ((((5 * r - k : ℕ) : ℝ≥0)) : ℝ) ≤ Z := by
    rw [NNReal.coe_natCast]
    have h_eq_hyp_8490 : ((5 * r - k : ℕ) : ℝ) ≤ 5 * r := by
      have : (5 * r - k : ℕ) ≤ 5 * r := Nat.sub_le _ _
      exact_mod_cast this
    have h_le_hyp_10048 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
    linarith
  have h_card_eq_hyp_66 : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ Z := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    have h_le_hyp_10048 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
    linarith
  refine ⟨q', N₁, h_step_hyp_2860, iN, zmodDef_10 m k J q' ϖ R, ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (WeightedHomogProdStruct α).toArtinGaloisNs814.toConvexMeasureNs1988),
    sc.τ / sc.T, Θ ^ (-((A + 1 : ℕ) : ℝ)), 20 * ConvexMeasureNs1482.tendstoDef sc 6, 10 * ConvexMeasureNs1482.tendstoDef sc 5, Z, ?_⟩
  have h_step_hyp_1288 : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := h_step_hyp_8394 (10000 + 20 * ce) (hle _ h_le_hyp_15014)
  refine ⟨h_le_hyp_9648, hZT, h_le_hyp_15186.trans (h_le_hyp_2042.trans h_le_hyp_14548), h_step_hyp_1288, div_pos sc.core_arithmetic_lt_lem_244 val_fld_2864, div_le_self sc.core_arithmetic_lt_lem_244.le val_fld_5822,
    h_le_hyp_4204, h_log_ne_zero_hyp.trans h_log_le_hyp_280, h_dvd_hyp_224, h_step_hyp_14350.trans h_log_le_hyp_280, h_step_hyp_30498, h_card_eq_hyp_66, h_step_hyp_41426, ?_, ?_, ?_, h_eq_hyp_8688, ?_, ?_, ?_⟩
  · exact ho
  · exact PolynomialRingsNs52.witt_subspace_prop_lem_1006 h_step_hyp_56674 (pow_le_pow_right₀ val_fld_2938 (by norm_num)) (pow_le_pow_right₀ val_fld_2938 (by norm_num)) le_rfl
  · exact PolynomialRingsNs52.witt_subspace_prop_lem_1006 h_log_le_hyp_268.2 (pow_le_pow_right₀ val_fld_2938 (by norm_num)) (pow_le_pow_right₀ val_fld_2938 (by norm_num)) h_le_hyp_14604
  · exact convex_measure_prop_of_prime_zmod_lem_40 h_log_le_hyp_268.1 (by linarith)
  · linarith
  · linarith

end ArtinDedekindLSeries.Full.ConvexMeasureNs1530
