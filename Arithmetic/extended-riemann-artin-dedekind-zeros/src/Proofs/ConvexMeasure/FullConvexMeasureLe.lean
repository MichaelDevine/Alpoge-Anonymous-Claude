module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
import Proofs.ConvexMeasure.ConvexMeasureNs392LogLe1154
import Proofs.ConvexMeasure.ConvexMeasureNs392ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs392ConvexMeasureLtPart2
import Proofs.ConvexMeasure.ConvexMeasureNs392ConvexMeasureLt
import Proofs.ConvexMeasure.CoreArithmeticNs32PrimeZmod54
import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
import Proofs.ConvexMeasure.ConvexMeasureNs2154ConvexMeasure376
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs556CoreArithmeticLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_le_lem_2066 {Θ T m : ℝ} {c k : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ c ≤ T) (hm : 0 < m) (hk : (k : ℝ) * m ≤ c) :
    Θ ^ k ≤ T ^ (1 / m) := by
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  have h1 : Θ ^ ((k : ℝ) * m) ≤ T := by
    calc Θ ^ ((k : ℝ) * m) ≤ Θ ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hΘ hk
      _ = Θ ^ c := Real.rpow_natCast Θ c
      _ ≤ T := hT
  calc Θ ^ k = (Θ ^ ((k : ℝ) * m)) ^ (1 / m) := by
        rw [← Real.rpow_mul h_le_hyp_6660, mul_assoc, mul_one_div_cancel hm.ne', mul_one, Real.rpow_natCast]
    _ ≤ T ^ (1 / m) := Real.rpow_le_rpow (Real.rpow_nonneg h_le_hyp_6660 _) h1 (one_div_pos.mpr hm).le

theorem convex_measure_le_lem_1648 {T : ℝ} (hT : 1 ≤ T) {j : ℕ} (hj : j ≤ 7) :
    T ^ (-((1 / 3 : ℝ) ^ j)) ≤ T ^ (-(1 / 2187 : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le hT
  have h1 : (1 / 3 : ℝ) ^ 7 ≤ (1 / 3) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  have core_arithmetic_eq_lem_23628 : (1 / 3 : ℝ) ^ 7 = 1 / 2187 := by norm_num
  rw [neg_le_neg_iff]
  linarith

theorem coreArithmeticDef_8 (hTS : MatrixLinearNs28.IsLogExistsPred12) (h_step_hyp_10084 : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c₀ sc g →
    ArtinGaloisNs1314 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.absDef_114 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.ConvexMeasureNs1206 sc q (IsSumLtPred18 g f)) (J' : ∀ l : Fin (r + 1), w.ConvexMeasureNs1206 sc q' (IsSumLtPred10 g f r l)),
      PolynomialRingsNs52.MatrixLinearExpansionNs (zmodDef_10 r 0 J q' ϖ R)
        (ConvexMeasureNs1988.smul (10 * r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Unit × Fin (r + 1) => (J' α.2).toArtinGaloisNs814.toConvexMeasureNs1988))
        (Θ ^ (-(A : ℝ))) := by
  obtain ⟨c₀, hc₀⟩ := ConvexMeasureNs392.log_le_lem_1154 hTS h_step_hyp_10084
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C, c₁, val_fld_5610, h_step_hyp_33862⟩ := hc₀ ce hce (A + 1)
  refine ⟨C, c₁ + 3000 * (A + 10), ?_⟩
  intro w sc g h_step_hyp_6722 h_eq_hyp_6304 h_mem_hyp_2032 h_step_hyp_56632 h_le_hyp_8320 he Θ r hr1 hrn h_le_hyp_2382 hΘ prop_fld_1586 h_le_hyp_15186 h_step_hyp_40198 hη ϖ i₀ hi₀ h_le_hyp_5310 hϖ f matrix_eq_lem_224 hf R h_le_hyp_3638
    h_le_hyp_11810 q q' _ _ h_step_hyp_62604 hlq h_step_hyp_44434 J J'
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_hyp_13692
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_le_hyp_13692
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_le_hyp_6660 : 0 < Θ := lt_of_lt_of_le (by norm_num) hΘ
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := val_fld_5822.trans sc.polynomial_rings_le_lem_1844
  have hc1 : c₁ ≤ c₁ + 3000 * (A + 10) := by omega
  have val_fld_6406 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine convex_measure_le_lem_2066 (m := 1000) h_le_hyp_10286 prop_fld_1586 (by norm_num) ?_
    have : ((2 * 1000 : ℕ) : ℝ) ≤ ((c₁ + 3000 * (A + 10) : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * 1000 ≤ c₁ + 3000 * (A + 10) by omega)
    push_cast at this ⊢
    linarith only [this]
  have h_le_hyp_2356 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ h_le_hyp_6660.le
  have hu : sc.T ^ (-(1 / 2187 : ℝ)) ≤ (Θ ^ A)⁻¹ * (Θ ^ 5)⁻¹ := by
    have h := convex_measure_le_lem_2066 (m := 2187) (k := A + 5) h_le_hyp_10286 prop_fld_1586 (by norm_num) (by
      have : (((A + 5) * 2187 : ℕ) : ℝ) ≤ ((c₁ + 3000 * (A + 10) : ℕ) : ℝ) := by
        exact_mod_cast (show (A + 5) * 2187 ≤ c₁ + 3000 * (A + 10) by omega)
      push_cast at this ⊢
      linarith only [this])
    rw [Real.rpow_neg val_fld_2864.le, ← mul_inv, ← pow_add]
    exact inv_anti₀ (pow_pos h_le_hyp_6660 _) h
  have h_sum_hyp_8 : ∀ j ≤ 7, ConvexMeasureNs1482.tendstoDef sc j ≤ sc.T ^ (-(1 / 2187 : ℝ)) := fun j hj => convex_measure_le_lem_1648 val_fld_5822 hj
  have hx0 : 0 ≤ (Θ ^ A)⁻¹ := inv_nonneg.2 (pow_nonneg h_le_hyp_6660.le _)
  have hx1 : (Θ ^ A)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h_le_hyp_10286)
  have h5 : (Θ ^ 5)⁻¹ ≤ 1 / 10 ^ 10 := by
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
  have hu' : sc.T ^ (-(1 / 2187 : ℝ)) ≤ (Θ ^ A)⁻¹ / 10 ^ 10 := by
    calc _ ≤ (Θ ^ A)⁻¹ * (Θ ^ 5)⁻¹ := hu
      _ ≤ (Θ ^ A)⁻¹ * (1 / 10 ^ 10) := mul_le_mul_of_nonneg_left h5 hx0
      _ = (Θ ^ A)⁻¹ / 10 ^ 10 := by ring
  have hxA : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg h_le_hyp_6660.le, Real.rpow_natCast]
  have h_step_hyp_7648 : Θ ^ (-((A + 1 : ℕ) : ℝ)) ≤ (Θ ^ A)⁻¹ / 100 := by
    rw [Real.rpow_neg h_le_hyp_6660.le, Real.rpow_natCast, pow_succ, mul_inv]
    have : Θ⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hΘ
    calc (Θ ^ A)⁻¹ * Θ⁻¹ ≤ (Θ ^ A)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left this hx0
      _ = (Θ ^ A)⁻¹ / 100 := by ring
  have hW' := h_eq_hyp_6304
  obtain ⟨_, matrix_linear_eq_lem_5150, h_step_hyp_55652, h_le_hyp_10894, _, _, _, _⟩ := hW'
  have h_ne_zero_hyp_1696 : 0 < g.β := g.val_fld_5168
  have hβ : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ val_fld_5822 (by omega)).trans h_step_hyp_55652
  have h_step_hyp_26376 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_le_hyp_13692 val_fld_2864.le
  have h_le_hyp_3412 : g.β ≤ g.β * sc.T := le_mul_of_one_le_right h_ne_zero_hyp_1696.le val_fld_5822
  have h_le_hyp_14990 : 10 ≤ g.β * sc.T := by linarith only [h_le_hyp_3412, hβ, h_step_hyp_26376, h_le_hyp_13692]
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := by linarith only [h_le_hyp_14990]
  have h_le_hyp_12984 : g.β * sc.T ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := le_self_pow₀ h_le_hyp_5008 (by omega)
  have h_le_hyp_824 : (7 : ℝ) ≤ sc.lo := by linarith only [h_le_hyp_10894, h_le_hyp_12984, h_le_hyp_14990]
  have h_step_hyp_53404 : i₀ ≤ g.K := by omega
  have h_exp_le_hyp_80 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le)
  have h_log_le_hyp_678 : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_hyp_53404) g.val_fld_6058.le)) matrix_linear_eq_lem_5150
  have h_le_hyp_5088 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right h_ne_zero_hyp_1696.le h_exp_le_hyp_80
  have h_exp_hyp_110 : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_log_le_hyp_678 h_ne_zero_hyp_1696.le
  have h_le_hyp_1090 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith only [h_le_hyp_5088, hβ, h_step_hyp_26376, h_le_hyp_13692]
  have h_le_hyp_7598 : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith only [h_exp_hyp_110, h_le_hyp_12984, h_mem_hyp_2032, h_le_hyp_5008]
  have h_lt_hyp_78 : (0 : ℝ) < ϖ := by linarith only [h_le_hyp_1090, val_fld_2864]
  have h_ne_zero_hyp_1776 : 0 < ϖ := by exact_mod_cast h_lt_hyp_78
  have h_le_hyp_1496 : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := by
    rw [le_div_iff₀ h_lt_hyp_78, mul_comm]; exact h_le_hyp_3638
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_le_hyp_10924 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have h_log_lt_hyp_62 : 0 ≤ Real.log q := Real.log_nonneg polynomial_rings_eq_lem_774
  have h_log_le_hyp_502 : 0 ≤ Real.log q' := Real.log_nonneg h_le_hyp_10924
  have h_log_hyp_70 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith only [hlq, h_log_le_hyp_502]
  have h_log_le_hyp_586 : Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith only [hlq, h_log_lt_hyp_62]
  have h_step_hyp_9322 : (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 ≤ (q : ℝ) := by
    calc (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ (q : ℝ) := h_step_hyp_62604
  have h_le_hyp_3422 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' := by
    have hC : (1 : ℝ) ≤ (C : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast val_fld_5610)
    have h2 : 10 * sc.T * g.β ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := by
      have : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := pow_le_pow_right₀ h_le_hyp_5008 (by omega)
      have h_step_hyp_48100 : 10 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right h_le_hyp_14990 (by linarith only [h_le_hyp_5008])
      linarith only [h_step_hyp_48100, this]
    have h3 : 10 * sc.Y ^ sc.n * sc.T * g.β ≤ q' := by
      rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
      · have a1 := mul_le_mul_of_nonneg_left h2 hY
        have a2 : sc.Y ^ sc.n * (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) ≤
            (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (mul_nonneg hY (pow_nonneg (by linarith) _)) hC
        linarith only [a1, a2, h_step_hyp_44434]
      · linarith only [mul_neg_of_neg_of_pos hY (mul_pos val_fld_2864 h_ne_zero_hyp_1696), h_le_hyp_10924]
    have h_ne_zero_hyp_798 : g.β ≠ 0 := h_ne_zero_hyp_1696.ne'
    calc 10 * sc.Y ^ sc.n * sc.T = g.β⁻¹ * (10 * sc.Y ^ sc.n * sc.T * g.β) := by
          rw [inv_mul_eq_div, mul_div_assoc, div_self h_ne_zero_hyp_798, mul_one]
      _ ≤ g.β⁻¹ * q' := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 h_ne_zero_hyp_1696.le)
      _ ≤ sc.τ * q' := mul_le_mul_of_nonneg_right h_step_hyp_6722.1.2 (by linarith only [h_le_hyp_10924])
  set witt_subspace_eq_lem_2272 := sc.T ^ (1 / 1000 : ℝ)
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ witt_subspace_eq_lem_2272 := by
    rw [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]; push_cast; linarith only [val_fld_6406, h_le_hyp_2356, hΘ, h_le_hyp_2382]
  have h_le_hyp_5804 : ((3 : ℕ) : ℝ) ≤ witt_subspace_eq_lem_2272 := by rw [Nat.cast_ofNat]; linarith only [val_fld_6406, h_le_hyp_2356, hΘ]
  have hc3 : ∀ i : Fin 3, (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) + r + (zmodAbsDef 0 (injAbsDef_2 i) : ℝ) ≤ witt_subspace_eq_lem_2272 := by
    intro i; fin_cases i <;> simp [injAbsDef_2, mvpolyPolyDef_574, zmodAbsDef] <;> linarith only [val_fld_6406, h_le_hyp_2356, hΘ, h_le_hyp_2382]
  have core_arithmetic_eq_lem_15176 : ∀ (i : Fin 3) (u : ℤ), injAbsDef_2 i = some u → |u| ≤ 2 := by
    intro i u h; fin_cases i <;> simp [injAbsDef_2] at h <;> subst h <;> norm_num
  have matrix_linear_exists_lem_288 : PolynomialRingsNs52.IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  have log_height_finrank_log_le_lem_8 : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith only [val_fld_6406, h_le_hyp_2356, hΘ]
    · simp <;> linarith only [val_fld_6406, h_le_hyp_2356, hΘ]
    · simp <;> linarith only [val_fld_6406, h_le_hyp_2356, hΘ]
  have h_le_hyp_11456 : sc.G ^ 100 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ val_fld_2938 (by omega)) h_le_hyp_8320
  have h_step_hyp_1538 := fun i : Fin 3 => ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2154.convex_measure_prop_lem_376
    (CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_26 (Q := fun _ : Unit × Fin (r + 1) => q) (Q' := fun _ : Unit × Fin (r + 1) => q')
      (g := fun _ => IsSumLtPred18 g f) h_step_hyp_56632 (injAbsDef_2 i) (core_arithmetic_eq_lem_15176 i) (zmodAbsDef 0 (injAbsDef_2 i)) (mvpolyPolyDef_574 (injAbsDef_2 i)) (hc3 i)
      (fun _ => J) (fun _ => h_le_hyp_3422) (fun _ => hlq) hcard) h_le_hyp_1496
  have h_le_hyp_13570 : ((10 * r / 3 : ℝ≥0) : ℝ) ≤ witt_subspace_eq_lem_2272 := by push_cast; linarith only [val_fld_6406, h_le_hyp_2356, hΘ, h_le_hyp_2382]
  have h_le_hyp_1830 : ConvexMeasureNs1482.tendstoDef sc 5 ≤ 1 / 100 := by linarith only [h_sum_hyp_8 5 (by norm_num), hu', hx1]
  have h_abs_mem_hyp_16 := h_step_hyp_33862 w sc g h_step_hyp_6722 (AnalyticZeroFree.CombinatoricsGraphNs556.combinatorics_graph_prop_lem_716 h_eq_hyp_6304 hc1)
    ((pow_le_pow_right₀ h_le_hyp_5008 hc1).trans h_mem_hyp_2032) h_step_hyp_56632 ((pow_le_pow_right₀ val_fld_2938 hc1).trans h_le_hyp_8320) he Θ r hr1 hrn h_le_hyp_2382 hΘ
    ((pow_le_pow_right₀ h_le_hyp_10286 hc1).trans prop_fld_1586) h_le_hyp_15186 h_step_hyp_40198 hη ϖ i₀ hi₀ h_le_hyp_5310 hϖ f matrix_eq_lem_224 hf
  have h_step_hyp_47996 := CoreArithmeticNs32.convex_measure_prop_of_inj_abs_lem_2 (Φ := Unit) (r := r) h_step_hyp_56632 inj_eq_lem_582 (by norm_num) h_le_hyp_5804 matrix_linear_exists_lem_288 log_height_finrank_log_le_lem_8 ϖ h_le_hyp_1090 h_le_hyp_7598 R
    h_le_hyp_11810 h_le_hyp_11456 injAbsDef_2 core_arithmetic_eq_lem_15176 (fun i => mvpolyPolyDef_574 (injAbsDef_2 i)) (fun i => zmodAbsDef 0 (injAbsDef_2 i)) hc3
    (g := fun _ _ => IsSumLtPred18 g f) (fun _ _ => J.convex_measure_eq_lem_2594) (fun _ _ => J.le_one) hcard (Q := fun _ _ => q)
    (fun _ _ => h_log_hyp_70) (fun _ _ => J) q' (fun _ _ => h_step_hyp_9322) h_le_hyp_3422 h_le_hyp_1830 h_step_hyp_1538 (10 * r / 3 : ℝ≥0) h_le_hyp_13570
    (a' := fun α => IsSumLtPred10 g f r α.2) (fun α => (J' α.2).convex_measure_eq_lem_2594) (fun α => (J' α.2).le_one) (fun α => J' α.2)
    (3⁻¹ * Θ ^ (-((A + 1 : ℕ) : ℝ))) (by
      refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω h_abs_mem_hyp_16 (by linarith only [h_step_hyp_7648, hx1]) fun P hP h E hE => ?_
      have h7 : 7 ≤ (P : ℕ) := by
        have : (7 : ℝ) ≤ (P : ℕ) := h_le_hyp_824.trans (sc.computable_exists_lem_38 P hP).1
        exact_mod_cast this
      have hd := h E hE
      rw [ConvexMeasureNs392.convex_measure_prop_of_prime_zmod_lem_12 g f matrix_eq_lem_224 r 0 h_ne_zero_hyp_1776 P h7 hE, ← ConvexMeasureNs392.convex_measure_prop_of_prime_zmod_lem_18 (w := w) g f hr1 matrix_eq_lem_224 P hE] at hd
      have e1 : ∀ z : (w.core P).W'.M.F, (10 * r : ℝ≥0) • z = (3 : ℝ≥0) • ((10 * r / 3 : ℝ≥0) • z) := by
        intro z; rw [smul_smul]; congr 1; exact NNReal.eq (by push_cast; ring)
      have h_step_hyp_19020 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
      rw [e1, CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_step_hyp_19020] at hd
      refine le_of_mul_le_mul_left ?_ (by norm_num : (0 : ℝ) < 3)
      exact hd.trans (le_of_eq (by ring)))
  intro X hX
  have h1 := PolynomialRingsNs52.MatrixLinearExpansionNs.smul 3 h_step_hyp_47996 X hX
  have e2 : ((ConvexMeasureNs1988.smul (10 * r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Unit × Fin (r + 1) => (J' α.2).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X) =
      (ConvexMeasureNs1988.smul 3 (ConvexMeasureNs1988.smul (10 * r / 3 : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Unit × Fin (r + 1) => (J' α.2).toArtinGaloisNs814.toConvexMeasureNs1988))).Y X := by
    show (10 * r : ℝ≥0) • _ = (3 : ℝ≥0) • ((10 * r / 3 : ℝ≥0) • _)
    rw [smul_smul]; congr 1; exact NNReal.eq (by push_cast; ring)
  rw [e2]
  refine h1.trans ?_
  have h_step_hyp_19020 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  rw [hxA, h_step_hyp_19020]
  linarith only [h_step_hyp_7648, h_sum_hyp_8 7 le_rfl, h_sum_hyp_8 5 (by norm_num), hu', hx0]

theorem mvpolyPolyMvpolyDef (hTS : MatrixLinearNs28.IsLogExistsPred12) (h_step_hyp_10084 : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c₀ sc g →
    ArtinGaloisNs1314 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ (U : Finset ℕ) (n' : ℕ), r ≤ n' → n' ≤ sc.n →
      (∀ i ∈ U, i < g.K ∧ g.absDef_114 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (∃ e' : ℕ, q' = 2 ^ e') → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.ConvexMeasureNs1206 sc q (IsSumLtPred18 g fun i => if i ∈ U then n' else 0))
      (J' : ∀ l : Fin (r + 1), w.ConvexMeasureNs1206 sc q' (IsSumLtPred8 g U r l)),
      PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.card_prop_lem_8 (5 * r : ℝ≥0) (zmodDef_10 r 0 J q' ϖ R))
        (ConvexMeasureNs1988.smul (r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Unit × Fin (r + 1) => (J' α.2).toArtinGaloisNs814.toConvexMeasureNs1988))
        (Θ ^ (-(A : ℝ))) :=
  ConvexMeasureNs392.convex_measure_prop_of_log_lem_64 hTS h_step_hyp_10084 (coreArithmeticDef_8 hTS h_step_hyp_10084)

end ArtinDedekindLSeries.Full
