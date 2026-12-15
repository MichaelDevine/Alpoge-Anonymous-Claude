module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.FullLogLe1358
public import Proofs.ConvexMeasure.FullConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureNs282ConvexMeasure994
public import Proofs.ConvexMeasure.FullCombinatoricsGraphLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1530LocalMeasurableLt18
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogLe414
public import Proofs.ConvexMeasure.ConvexMeasureNs828ConvexMeasure716
public import Proofs.ConvexMeasure.ConvexMeasureNs1176ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1176ConvexMeasureLt
public import Proofs.CoreArithmetic.ConvexMeasureNs1176ConvexMeasureExists
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1146

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs392
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full

set_option maxHeartbeats 800000 in
theorem log_le_lem_1154 (hTS : MatrixLinearNs28.IsLogExistsPred12) (h_step_hyp_10084 : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ C c : ℕ, 1 ≤ C ∧ ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c₀ sc g →
    ArtinGaloisNs1314 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.absDef_114 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      sc.ω.ConvexMeasureNs2124 (Θ ^ (-(A : ℝ))) fun P =>
        ∀ E : towerBound → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E →
          dist (primeZmodDef_58 (w := w) sc.n ϖ r 0 g f P E) (primeZmodDef_14 (w := w) sc.n (IsSaturated.IsPolynomialRingsExistsPred124 r (absSumZmodDef g f)) P E) ≤
            Θ ^ (-(A : ℝ)) := by
  obtain ⟨mvpoly_poly_eq_lem_1628, h_mem_hyp_1110⟩ := log_le_lem_1358 hTS h_step_hyp_10084
  obtain ⟨cS, h_eq_hyp_9522⟩ := convex_measure_ne_zero_of_log_exp_lem_6
  refine ⟨mvpoly_poly_eq_lem_1628 + cS, fun ce hce A => ?_⟩
  obtain ⟨LinearRecurrenceNatNs8, h_eq_hyp_2380, h_le_hyp_14650⟩ := h_mem_hyp_1110 ce (by omega) (2 * A + 10)
  obtain ⟨cF, hF⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.log_le_lem_414 h_step_hyp_10084 ce
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = h_eq_hyp_2380 + cS + cF + (10000 + 20 * ce) + 2000000 + 1000 * (cF + 31) +
      729 * (2 * A + 10) := ⟨_, rfl⟩
  refine ⟨LinearRecurrenceNatNs8 + 1, c, by omega, ?_⟩
  intro w sc g h_step_hyp_6722 h_eq_hyp_6304 h_mem_hyp_2032 h_step_hyp_56632 h_le_hyp_8320 he Θ r hr1 hrn h_le_hyp_2382 hΘ prop_fld_1586 h_le_hyp_15186 h_step_hyp_40198 hη ϖ i₀ hi₀ h_le_hyp_5310 hϖ f matrix_eq_lem_224 hf
  rcases sc.ω.S.eq_empty_or_nonempty with hS | ⟨P₀, hP₀⟩
  · refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.matrix_linear_eq_lem_1110 sc.ω (Q := fun _ => False) fun P hP => ?_)
      (Real.rpow_nonneg (by linarith) _) fun _ _ h => h.elim
    rw [hS] at hP
    exact absurd hP (Finset.notMem_empty P)
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := val_fld_5822.trans sc.polynomial_rings_le_lem_1844
  have h_le_hyp_64 : (100 : ℝ) ≤ sc.G := sc.artin_galois_le_lem_1846.trans sc.polynomial_rings_le_lem_1844
  obtain ⟨-, matrix_linear_eq_lem_5150, h_step_hyp_55652, h_le_hyp_10894, -, -, -, -⟩ := id h_eq_hyp_6304
  have h_ne_zero_hyp_1696 : 0 < g.β := g.val_fld_5168
  have h_le_hyp_1730 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ val_fld_5822 (by omega)).trans h_step_hyp_55652
  have h_step_hyp_26376 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right sc.artin_galois_le_lem_1846 val_fld_2864.le
  have h_le_hyp_2086 : 100 ≤ g.β := by linarith [sc.artin_galois_le_lem_1846]
  have h_le_hyp_13924 : 100 ≤ g.β * sc.T := h_le_hyp_2086.trans (le_mul_of_one_le_right h_ne_zero_hyp_1696.le val_fld_5822)
  have h_step_hyp_14712 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left val_fld_2864.le (by linarith)
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have h_le_hyp_14990 : 10 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_le_hyp_728 : (g.β * sc.T) ^ 2 ≤ sc.lo := (pow_le_pow_right₀ h_le_hyp_5008 (by omega)).trans h_le_hyp_10894
  have h_le_hyp_12984 : g.β * sc.T ≤ sc.G :=
    (le_self_pow₀ h_le_hyp_5008 (by omega : c ≠ 0)).trans h_mem_hyp_2032
  have h_le_hyp_8128 : Θ ≤ sc.T := (le_self_pow₀ h_le_hyp_10286 (by omega)).trans prop_fld_1586
  have h_step_hyp_53404 : i₀ ≤ g.K := by omega
  have h_exp_le_hyp_80 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le)
  have h_log_le_hyp_678 : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_hyp_53404) g.val_fld_6058.le)) matrix_linear_eq_lem_5150
  have h_le_hyp_5088 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right h_ne_zero_hyp_1696.le h_exp_le_hyp_80
  have h_exp_hyp_110 : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_log_le_hyp_678 h_ne_zero_hyp_1696.le
  have h_le_hyp_1090 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have h_le_hyp_7598 : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith
  have h_lt_hyp_78 : (0 : ℝ) < ϖ := by linarith
  have h_ne_zero_hyp_1776 : 0 < ϖ := by exact_mod_cast h_lt_hyp_78
  have h_lt_hyp_1414 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) ∧ r < (P : ℕ) ∧ 4 * (ϖ : ℝ) < ((P : ℕ) : ℝ) ∧
      ((P : ℕ) : ℝ) ≤ sc.Y := by
    intro P hP
    have hw := sc.computable_exists_lem_38 P hP
    have h4 : 4 * (ϖ : ℝ) < sc.lo := by rw [hϖ]; linarith
    have h_sum_eq_hyp_28 : (r : ℝ) < sc.lo := by linarith
    have h7 : (7 : ℝ) ≤ sc.lo := by linarith
    refine ⟨by exact_mod_cast h7.trans hw.1, by exact_mod_cast h_sum_eq_hyp_28.trans_le hw.1, by linarith [hw.1], hw.2⟩
  have h_step_hyp_11512 : (7 : ℝ) ≤ sc.Y := by
    have h := h_lt_hyp_1414 P₀ hP₀
    have : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast h.1
    linarith [h.2.2.2]
  have h_le_hyp_11368 : (1 : ℝ) ≤ sc.Y := by linarith
  have h_step_hyp_32994 : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ h_le_hyp_11368
  have h_eq_hyp_1020 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_le_hyp_11368
  have h_log_le_hyp_694 : 0 ≤ sc.n * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) h_eq_hyp_1020
  have h_log_le_hyp_296 : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg h_le_hyp_5008
  have h_lt_hyp_922 : sc.Y ^ sc.n ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos h_step_hyp_32994)
  have h_le_hyp_4640 : g.β * sc.T ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos h_le_hyp_5008)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ k m : ℕ, 0 < m → k * m ≤ c → Θ ^ k ≤ sc.T ^ (1 / (m : ℝ)) := fun k m hm artin_galois_eq_lem_8704 =>
    ConvexMeasureNs1176.convex_measure_le_lem_3072 h_le_hyp_10286 prop_fld_1586 (by exact_mod_cast hm) (by exact_mod_cast artin_galois_eq_lem_8704)
  have h_le_hyp_2356 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := witt_subspace_prop_of_mvpoly_poly_lem_138 2 1000 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have h_le_hyp_6620 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ h_le_hyp_6660.le
  have hcF : cF ≤ c := by omega
  have h_log_hyp_152 : Real.log (sc.Y ^ sc.n) ≤ Θ := by rw [Real.log_pow]; exact h_le_hyp_15186
  have h_poly_hyp_78 : Θ ^ (cF + 31) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := witt_subspace_prop_of_mvpoly_poly_lem_138 (cF + 31) 1000 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  obtain ⟨q, q', polynomial_rings_eq_lem_1442, h_ne_zero_hyp_1986, h_card_le_hyp_322, h_step_hyp_10548, h_log_le_hyp_1080, h_step_hyp_14350, h_le_hyp_3422⟩ := ConvexMeasureNs1176.convex_measure_exists_of_log_lem (r := r) (c := cF) h_step_hyp_32994
    h_log_hyp_152 h_le_hyp_13924 h_step_hyp_40198 val_fld_5822 h_step_hyp_14712 h_le_hyp_2382 hΘ h_poly_hyp_78 h_ne_zero_hyp_1696 rfl h_step_hyp_6722.1.2
  haveI : NeZero q := ⟨polynomial_rings_eq_lem_1442.ne'⟩
  haveI : NeZero q' := ⟨h_ne_zero_hyp_1986.ne'⟩
  have h_log_le_hyp_114 : Real.log q ≤ sc.T := by
    have h_log_le_hyp_502 : 0 ≤ Real.log q' := Real.log_nonneg (Nat.one_le_cast.2 h_ne_zero_hyp_1986)
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  set R : ℕ := ⌈(ϖ : ℝ) * sc.G ^ 2⌉₊ with h_step_hyp_33862
  have h_le_hyp_3638 : (ϖ : ℝ) * sc.G ^ 2 ≤ R := Nat.le_ceil _
  have h_le_hyp_11810 : (R : ℝ) ≤ sc.G ^ 4 := by
    have h1 : (R : ℝ) < (ϖ : ℝ) * sc.G ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right h_le_hyp_7598 (sq_nonneg _)
    have h3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ val_fld_2938
    have h4 : 100 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right h_le_hyp_64 (by linarith)
    have e1 : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
    have e2 : sc.G * sc.G ^ 3 = sc.G ^ 4 := by ring
    linarith
  obtain ⟨J⟩ := hF w sc g (ArtinGaloisNs1314.convex_measure_prop_lem_1146 h_eq_hyp_6304 val_fld_5822 hcF) ((pow_le_pow_right₀ h_le_hyp_5008 hcF).trans h_mem_hyp_2032) he h_step_hyp_6722.1.2
    (IsSumLtPred18 g f) q (ArtinDedekindLSeries.ConvexMeasureNs828.convex_measure_lt_lem_14 g f matrix_eq_lem_224) (ConvexMeasureNs1176.convex_measure_eq_lem_5792 g f)
    (ConvexMeasureNs1176.prime_ne_zero_lem_22 g f) h_step_hyp_10548 h_log_le_hyp_114
  have h_mem_hyp_1054 : cS ≤ c := by omega
  have h_coeff_eq_hyp_48 := h_eq_hyp_9522 w sc g (ConvexMeasureNs326.mono (by omega) h_step_hyp_6722) ((pow_le_pow_right₀ h_le_hyp_5008 h_mem_hyp_1054).trans h_mem_hyp_2032) h_step_hyp_56632
    ((pow_le_pow_right₀ val_fld_2938 h_mem_hyp_1054).trans h_le_hyp_8320) Θ r r 0 hr1 (by simp) hrn h_le_hyp_2382 hΘ ((pow_le_pow_right₀ h_le_hyp_10286 h_mem_hyp_1054).trans prop_fld_1586)
    h_le_hyp_15186 h_step_hyp_40198 hη ϖ i₀ h_le_hyp_5310 hϖ f matrix_eq_lem_224 hf R h_le_hyp_3638 h_le_hyp_11810 q q' h_card_le_hyp_322 h_log_le_hyp_1080 h_le_hyp_3422 J
  have h_le_hyp_11456 : sc.G ^ 100 ≤ sc.ω.Λ := (pow_le_pow_right₀ val_fld_2938 (by omega)).trans h_le_hyp_8320
  have artin_galois_eq_lem_782 : (r : ℝ) + ((0 : ℕ) : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have h_eq_hyp_6570 : (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 ≤ (q : ℝ) :=
    le_trans (le_of_eq (by ring)) h_card_le_hyp_322
  have log_height_finrank_le_lem_62 := (convex_measure_prop_of_log_lem_90 (w := w) h_step_hyp_56632 artin_galois_eq_lem_782 (ArtinDedekindLSeries.ConvexMeasureNs828.convex_measure_lt_lem_14 g f matrix_eq_lem_224)
    (ConvexMeasureNs1176.prime_ne_zero_lem_22 g f) J h_eq_hyp_6570 h_log_le_hyp_1080 h_le_hyp_3422 h_le_hyp_11456 h_le_hyp_1090 h_le_hyp_7598 h_le_hyp_3638 h_le_hyp_11810).1
  have h_le_hyp_1424 : 10 * ConvexMeasureNs1482.tendstoDef sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) := by
    unfold ConvexMeasureNs1482.tendstoDef
    exact ConvexMeasureNs1176.convex_measure_le_lem_1770 h_step_hyp_56632.1
  have hZT : (100 * Θ) ^ 1000000 ≤ sc.T := by
    calc (100 * Θ) ^ 1000000 ≤ (Θ ^ 2) ^ 1000000 := pow_le_pow_left₀ (by positivity) h_le_hyp_6620 _
      _ = Θ ^ 2000000 := by rw [← pow_mul]
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
      _ ≤ sc.T := prop_fld_1586
  have hτ' : 0 < sc.τ / sc.T := div_pos sc.core_arithmetic_lt_lem_244 val_fld_2864
  have h_mem_hyp_4058 : sc.τ / sc.T ≤ sc.τ := div_le_self sc.core_arithmetic_lt_lem_244.le val_fld_5822
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ 100 * Θ := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have h_ne_zero_hyp_1046 : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * q' := by
    rw [div_mul_eq_mul_div, le_div_iff₀ val_fld_2864]
    linarith
  have h_step_hyp_11766 : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := (pow_le_pow_right₀ val_fld_2938 (by omega)).trans h_le_hyp_8320
  have M2 := ContainsSpecialLinear.convex_measure_prop_of_log_card_lem_2 h_step_hyp_56632 he h_step_hyp_11766 (by linarith : (100 : ℝ) ≤ 100 * Θ) hZT (by linarith) hτ' h_mem_hyp_4058 hcard
    (q := fun _ : Unit × Fin (r + 1) => q') (fun _ => h_ne_zero_hyp_1046) (fun _ => by linarith) h_le_hyp_1424 log_height_finrank_le_lem_62
    (fun P => ConvexMeasureNs1530.convex_measure_prop_of_prime_lem_22 sc.n ϖ r 0 g matrix_eq_lem_224 P) h_coeff_eq_hyp_48
  have h_step_hyp_54798 : h_eq_hyp_2380 ≤ c := by omega
  have h_step_hyp_58474 : ⌈(LinearRecurrenceNatNs8 : ℝ) * Real.log Θ / g.η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg h_le_hyp_10286)) g.val_fld_6058.le
    push_cast
    linarith
  have MatrixLinearNs328 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 sc.ω (Finset.range (r + 1)) (fun _ => Θ ^ (-((2 * A + 10 : ℕ) : ℝ)))
    (fun k P => IsConvexMeasureLePred118 (Θ ^ (-((2 * A + 10 : ℕ) : ℝ)))
      (primeZmodDef_14 (w := w) sc.n (IsSaturated.core_arithmetic_eq_lem_18000 r k (IsSaturated.CoreArithmeticNs1482 r (r - k) k (absSumZmodDef g f))) P) (primeZmodDef_58 sc.n ϖ r 0 g f P))
    (fun k hk => h_le_hyp_14650 w sc g (ConvexMeasureNs326.mono (by omega) h_step_hyp_6722) (ArtinGaloisNs1314.convex_measure_prop_lem_1146 h_eq_hyp_6304 val_fld_5822 h_step_hyp_54798)
      ((pow_le_pow_right₀ h_le_hyp_5008 h_step_hyp_54798).trans h_mem_hyp_2032) h_step_hyp_56632 ((pow_le_pow_right₀ val_fld_2938 h_step_hyp_54798).trans h_le_hyp_8320) he Θ r k hr1
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hrn h_le_hyp_2382 hΘ ((pow_le_pow_right₀ h_le_hyp_10286 h_step_hyp_54798).trans prop_fld_1586) h_le_hyp_15186 h_step_hyp_40198 hη
      ϖ i₀ h_step_hyp_58474 h_le_hyp_5310 hϖ f matrix_eq_lem_224 hf)
  set a : ℝ := Θ ^ A with h_step_hyp_7092
  have ha : 1 ≤ a := one_le_pow₀ h_le_hyp_10286
  have h_eq_hyp_526 : Θ ^ (2 * A + 10) = a ^ 2 * Θ ^ 10 := by rw [h_step_hyp_7092]; ring
  have hA' : Θ ^ (-((2 * A + 10 : ℕ) : ℝ)) = (a ^ 2 * Θ ^ 10)⁻¹ := by
    rw [Real.rpow_neg h_le_hyp_6660.le, Real.rpow_natCast, h_eq_hyp_526]
  have hA : Θ ^ (-(A : ℝ)) = a⁻¹ := by rw [Real.rpow_neg h_le_hyp_6660.le, Real.rpow_natCast]
  have abs_sum_le_lem_246 : 0 ≤ (a ^ 2 * Θ ^ 10)⁻¹ := by positivity
  have h_sum_hyp_8 : ∀ j ≤ 6, ConvexMeasureNs1482.tendstoDef sc j ≤ (a ^ 2 * Θ ^ 10)⁻¹ := by
    intro j hj
    have h1 := ConvexMeasureNs1176.convex_measure_le_lem_3320 val_fld_5822 hj
    have h2 : Θ ^ (2 * A + 10) ≤ sc.T ^ (1 / 729 : ℝ) := by
      have h := witt_subspace_prop_of_mvpoly_poly_lem_138 (2 * A + 10) 729 (by norm_num) (by omega)
      norm_num at h ⊢
      exact h
    unfold ConvexMeasureNs1482.tendstoDef
    refine h1.trans ?_
    rw [Real.rpow_neg val_fld_2864.le, ← h_eq_hyp_526]
    exact inv_anti₀ (by positivity) h2
  have h5 := h_sum_hyp_8 5 (by norm_num)
  have core_arithmetic_eq_lem_23628 := h_sum_hyp_8 6 le_rfl
  have h_le_hyp_7904 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := Real.rpow_nonneg val_fld_2864.le _
  have h_le_hyp_4054 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := Real.rpow_nonneg val_fld_2864.le _
  have h_step_hyp_10032 : 62 * (a ^ 2 * Θ ^ 10)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have h2 : Θ ^ 10 ≤ a ^ 2 * Θ ^ 10 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha)
    norm_num at h1
    linarith
  rw [hA]
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω MatrixLinearNs328 M2) ?_ fun P hP hQ E hE => ?_
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hA']
    have := ConvexMeasureNs1176.convex_measure_le_lem_2664 hΘ ha h_le_hyp_2382 h_le_hyp_4054 core_arithmetic_eq_lem_23628
    push_cast
    linarith
  · obtain ⟨h7, h_poly_hyp_56, h_mem_hyp_4380, h_step_hyp_49020⟩ := h_lt_hyp_1414 P hP
    have h_step_hyp_50300 := ConvexMeasureNs1176.convex_measure_prop_of_prime_lem_12 w.matrix_linear_mem_lem_64 g f matrix_eq_lem_224 hf P (by linarith) h_mem_hyp_4380
    have prop_fld_1244 : 0 ≤ (a ^ 2 * Θ ^ 10)⁻¹ + (20 * ConvexMeasureNs1482.tendstoDef sc 6 + 4 * (10 * ConvexMeasureNs1482.tendstoDef sc 5) + ConvexMeasureNs1482.tendstoDef sc 6) := by
      linarith
    have h_step_hyp_51364 : (a ^ 2 * Θ ^ 10)⁻¹ + (20 * ConvexMeasureNs1482.tendstoDef sc 6 + 4 * (10 * ConvexMeasureNs1482.tendstoDef sc 5) + ConvexMeasureNs1482.tendstoDef sc 6) ≤
        62 * (a ^ 2 * Θ ^ 10)⁻¹ := by linarith
    have hd := ConvexMeasureNs1176.convex_measure_prop_of_prime_lem_32 (w := w) hr1 sc.core_arithmetic_le_lem_838 h_ne_zero_hyp_1776 g f P h7 h_poly_hyp_56 h_step_hyp_50300 prop_fld_1244 (by linarith)
      (fun k hk => by
        intro E₁ E₂ h
        refine (hQ.1 k (Finset.mem_range.2 (by omega)) E₁ E₂ h).trans ?_
        rw [hA']
        linarith)
      (fun E hE => (hQ.2 E hE).trans (by linarith)) hE
    refine hd.trans ?_
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have hL : ((r : ℝ) + 1) * sc.n * Real.log (P : ℕ) ≤ ((r : ℝ) + 1) * Θ := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_step_hyp_49020) (Nat.cast_nonneg _)) h_le_hyp_15186
    exact ConvexMeasureNs1176.convex_measure_le_lem_1560 hΘ ha (Nat.cast_nonneg r) h_le_hyp_2382 hL prop_fld_1244 h_step_hyp_51364

end ArtinDedekindLSeries.Full.ConvexMeasureNs392
