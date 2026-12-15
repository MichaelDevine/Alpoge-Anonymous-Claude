module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CoreArithmeticNs2038MatrixLinearNs104
public import Proofs.CoreArithmetic.CoreArithmeticNs2038AbsLe340
public import Proofs.CoreArithmetic.CoreArithmeticNs1202CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs318LogExists62
public import Proofs.CoreArithmetic.CoreArithmeticNs800CoreArithmeticNe
public import Proofs.ConvexMeasure.ConvexMeasureNs562ZmodEq1066
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

theorem combinatorics_graph_prop_lem_1522 {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) {c θ : ℝ≥0} (h_cont_hyp_188 : c * θ ≤ 1) :
    (coreArithmeticDef_1558 c (coreArithmeticDef_464 P θ)).ConvexMeasureSitesNs2 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · simp only [coreArithmeticDef_1558, coreArithmeticDef_464]
    exact mul_le_mul_of_nonneg_left (min_le_min (h1 k hjj') le_rfl) (by positivity)
  · simp only [coreArithmeticDef_1558, coreArithmeticDef_464]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans h_cont_hyp_188
  · simp [coreArithmeticDef_1558, coreArithmeticDef_464, h3 j k hj]
  · refine h4 j k fun h0 => coeff_ne_zero_of_val_lem ?_
    simp [coreArithmeticDef_1558, coreArithmeticDef_464, h0]

theorem combinatorics_graph_eq_lem_2196 {w : CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (c : ℝ≥0) (F : ∀ α, ConvexMeasureNs1988 w (Γ α)) (X : towerBound → ∀ α, Γ α) :
    (ConvexMeasureNs1988.smul c (ConvexMeasureNs1988.coreArithmeticDef_34 F)).Y X = (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul c (F α)).Y X := by
  show c • core_arithmetic_prop_lem_1546 Finset.univ (fun α => (F α).Y fun o => X o α) =
    core_arithmetic_prop_lem_1546 Finset.univ fun α => c • (F α).Y fun o => X o α
  exact AnalyticZeroFree.convex_measure_eq_lem_336 _ _ _

theorem combinatorics_graph_prop_lem_962 {w : CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y y' y'' : ConvexMeasureNs1988 w Γ} {e e' : ℝ} (h : MatrixLinearExpansionNs y y' e)
    (h' : MatrixLinearExpansionNs y' y'' e') : MatrixLinearExpansionNs y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem core_arithmetic_le_lem_6618 {sc : CoreArithmeticNs3364} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) :
    10 * ConvexMeasureNs1482.tendstoDef sc 3 + 11 * ConvexMeasureNs1482.tendstoDef sc 2 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h23 : ConvexMeasureNs1482.tendstoDef sc 2 ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by
    unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h21 : (21 : ℝ) ≤ sc.T ^ (1 / 30 : ℝ) := by
    rw [show (1 / 30 : ℝ) = (30 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos (by norm_num) val_fld_2864.le (by norm_num),
      show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (le_trans (by norm_num : (21 : ℝ) ^ 30 ≤ 10 ^ 40) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have hsplit : ConvexMeasureNs1482.tendstoDef sc 3 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [← Real.rpow_add val_fld_2864]
    congr 1
    ring
  have h_step_hyp_47216 : sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ (21 : ℝ)⁻¹ := by
    rw [Real.rpow_neg val_fld_2864.le]
    exact inv_anti₀ (by norm_num) (h21.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)))
  have hpos : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
    unfold ConvexMeasureNs1482.tendstoDef
    positivity
  have h1 : 21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ 1 :=
    calc 21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ 21 * (21 : ℝ)⁻¹ := by gcongr
      _ = 1 := by norm_num
  calc 10 * ConvexMeasureNs1482.tendstoDef sc 3 + 11 * ConvexMeasureNs1482.tendstoDef sc 2 ≤ 21 * ConvexMeasureNs1482.tendstoDef sc 3 := by linarith
    _ = ConvexMeasureNs1482.tendstoDef sc 9 * (21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)))                 := by
        rw [hsplit]
        unfold ConvexMeasureNs1482.tendstoDef
        ring
    _ ≤ ConvexMeasureNs1482.tendstoDef sc 9 * 1 := mul_le_mul_of_nonneg_left h1 hpos
    _ = ConvexMeasureNs1482.tendstoDef sc 9 := mul_one _

theorem combinatorics_graph_eq_lem_778 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ),
    MatrixLinearNs104 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em →
    ∀ Y : CoreArithmeticStruct356 w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r (g α.1) α.2) (1 / 2))
      (fun α => IsLogLePred52 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em,
    ∃ ζ : ∀ α : σ₀ × Fin (r + 1), ZmodLogZmodStruct w sc q ((IsCoreArithmeticLtPred46 r (g α.1) α.2).convex_measure_eq_lem_2594 h η),
      (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) ∧
        MatrixLinearExpansionNs (coreArithmeticDef_994 q₁ Y.y) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)
          ((10 * e + ConvexMeasureNs1482.tendstoDef sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_step_hyp_17880, hG⟩ := CombinatoricsGraphNs678.CoreArithmeticNs318.log_exists_lem_62 hH
  refine ⟨max h_step_hyp_17880 20, fun ce hce => ?_⟩
  obtain ⟨cG, polyCoeffSumDef_2⟩ := hG ce (le_trans (le_max_left _ _) hce)
  refine ⟨max cG 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y
  have h_le_hyp_3372 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  have h_le_hyp_10694 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have h_cont_hyp_150 := polyCoeffSumDef_2 c (le_trans (le_max_left _ _) hc)
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := H.step.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_le_hyp_4388
  have deriv_coeff_nat_deg_le_lem_6 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 h_le_hyp_10694) H.step.pow_le
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have core_arithmetic_eq_of_matrix_lem_356 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 val_fld_2864.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)) deriv_coeff_nat_deg_le_lem_6
  have h_le_hyp_5096 : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have key : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have h_le_hyp_264 : (10 : ℝ) ^ 5000 ≤ sc.T :=
    calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
      _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
      _ ≤ Θ ^ 3000 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
      _ ≤ sc.T := deriv_coeff_nat_deg_le_lem_6
  have h_step_hyp_56632 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := by
    unfold ConvexMeasureNs1482.IsTendstoEqPred20
    refine ⟨h_le_hyp_264, le_trans H.step.coreArithmeticDef_1150 key, ?_⟩
    rw [H.prime_val_lt_lem_2.polynomial_rings_iff_lem_178, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg val_fld_2864.le, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 h_le_hyp_3372)
  have h_step_hyp_59844 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := H.step.names.trans key
  have h_step_hyp_58010 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_ne_zero_hyp_1600 : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have h_le_hyp_2766 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right h_ne_zero_hyp_1600.le h_ne_zero_hyp_2010) H.val_fld_4388
  have h_le_hyp_5258 : (q₁ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) h_ne_zero_hyp_1600.le) H.val_fld_4388
  have hlq : Real.log q ≤ Θ := H.log_le_fld_12
  have h_log_le_hyp_778 : Real.log q₁ ≤ Θ := (Real.log_le_log h_ne_zero_hyp_1600 h_le_hyp_2766).trans H.log_le_fld_12
  have h_log_height_hyp_12 : Real.log sc.T ≤ Θ := by
    have h1 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ val_fld_5822) H.prime_val_lt_lem_2.prop_fld_1688
    calc Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log val_fld_2864 (le_mul_of_one_le_left val_fld_2864.le h1)
      _ ≤ Θ := H.step.hT
  have h_log_eq_hyp_6 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  obtain ⟨N, hN1, h_le_hyp_1950, h_log_le_hyp_632⟩ : ∃ N : ℕ, sc.T ≤ N ∧ (0 : ℝ) < N ∧ Real.log N ≤ 1 + Θ := by
    refine ⟨⌈sc.T⌉₊, Nat.le_ceil _, lt_of_lt_of_le val_fld_2864 (Nat.le_ceil _), ?_⟩
    have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := Nat.ceil_le_two_mul (le_trans (by norm_num) val_fld_5822)
    calc Real.log ⌈sc.T⌉₊ ≤ Real.log (2 * sc.T) := Real.log_le_log (lt_of_lt_of_le val_fld_2864 (Nat.le_ceil _)) hN2
      _ = Real.log 2 + Real.log sc.T := Real.log_mul (by norm_num) val_fld_2864.ne'
      _ ≤ 1 + Θ := by linarith
  have h_le_hyp_12796 : 0 < N := Nat.cast_pos.mp h_le_hyp_1950
  obtain ⟨Q, h_ne_zero_hyp_604, hQ, h_step_hyp_58704⟩ : ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ 11 * Θ + 10 := by
    refine ⟨q * N ^ 10, Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (pow_pos h_le_hyp_12796 _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ val_fld_2864.le hN1 10) polynomial_rings_eq_lem_1442.le
    · push_cast
      rw [Real.log_mul polynomial_rings_eq_lem_1442.ne' (pow_ne_zero _ h_le_hyp_1950.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q := ⟨h_ne_zero_hyp_604.ne'⟩
  have h_lt_hyp_742 : (0 : ℝ) < Q := Nat.cast_pos.mpr h_ne_zero_hyp_604
  obtain ⟨Q₂, h_lt_hyp_440, hQ₂, h_step_hyp_36006⟩ : ∃ Q₂ : ℕ, 0 < Q₂ ∧ (Q : ℝ) * sc.T ^ 10 ≤ Q₂ ∧
      Real.log Q₂ ≤ 21 * Θ + 20 := by
    refine ⟨Q * N ^ 10, Nat.mul_pos h_ne_zero_hyp_604 (pow_pos h_le_hyp_12796 _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ val_fld_2864.le hN1 10) h_lt_hyp_742.le
    · push_cast
      rw [Real.log_mul h_lt_hyp_742.ne' (pow_ne_zero _ h_le_hyp_1950.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q₂ := ⟨h_lt_hyp_440.ne'⟩
  have h_le_hyp_7830 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_log_le_hyp_948 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_le_hyp_10742 : (q₁ : ℝ) ≤ Q := h_le_hyp_2766.trans (le_trans (le_mul_of_one_le_right polynomial_rings_eq_lem_1442.le h_ne_zero_hyp_2010) hQ)
  have h_le_hyp_5352 : (q₁ : ℝ) ≤ Q₂ := h_le_hyp_10742.trans (le_trans (le_mul_of_one_le_right h_lt_hyp_742.le h_ne_zero_hyp_2010) hQ₂)
  have IsCoreArithmeticExistsPred54 : ∀ P : AbelianHeightsNs136, P.ConvexMeasureSitesNs2 m 0 (logDef_38 η) → ∀ f : ℕ → ℝ → ℝ≥0, P.convex_measure_eq_lem_2594 h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₁ : ℝ) ≤ Q' → Real.log Q' ≤ Θ → ∃ ζ : ZmodLogZmodStruct w sc Q' f, ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (h_cont_hyp_150 Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q₁ H.prime_val_lt_lem_2 H.step H.combinatorics_graph_le_lem_680 H.val_fld_3666 P hP).1
      Q' h1 h2
  have h_step_hyp_15758 : ∀ P : AbelianHeightsNs136, P.ConvexMeasureSitesNs2 m 0 (logDef_38 η) → ∀ f : ℕ → ℝ → ℝ≥0, P.convex_measure_eq_lem_2594 h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₁ : ℝ) ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.ConvexMeasureNs1206 sc Q' f) := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (h_cont_hyp_150 Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q₁ H.prime_val_lt_lem_2 H.step H.combinatorics_graph_le_lem_680 H.val_fld_3666 P hP).2
      Q' h1 (h2.trans h_step_hyp_58010)
  have ha : ∀ α : σ₀ × Fin (r + 1), (coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r (g α.1) α.2) (1 / 2)).ConvexMeasureSitesNs2 m 0 (logDef_38 η) := fun α =>
    CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_20626 (CoreArithmeticNs800.log_prop_lem_26 H.prop_fld_2116 (fun k => H.depth.1 α.1 k)
      (fun k hk => CoreArithmeticNs800.core_arithmetic_ne_zero_lem_262 H.val_fld_6058 H.depth α.1 k hk) α.2) (1 / 2)
  have h_cont_hyp_188 : (10 : ℝ≥0) * (1 / 10) ≤ 1 := by norm_num
  obtain ⟨ζ, hζ, h_step_hyp_47996⟩ := Y.sum_ne_zero_of_abs_lem
  suffices h_eq_hyp_322 : ∀ ac : σ₀ × Fin (r + 1) → ℕ → ℝ → ℝ≥0,
      ac = (fun α => (10 : ℝ≥0) • fun j μ =>
        min ((coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r (g α.1) α.2) (1 / 2)).convex_measure_eq_lem_2594 h η j μ) (1 / 10)) →
      ∃ h_step_hyp_43366 : ∀ α, ZmodLogZmodStruct w sc q (ac α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (h_step_hyp_43366 α)) ∧
        MatrixLinearExpansionNs (coreArithmeticDef_994 q₁ Y.y) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_43366 α).toConvexMeasureNs1988)
          ((10 * e + ConvexMeasureNs1482.tendstoDef sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) by
    exact h_eq_hyp_322 (fun α => (IsCoreArithmeticLtPred46 r (g α.1) α.2).convex_measure_eq_lem_2594 h η) (funext fun α => by
      rw [core_arithmetic_eq_lem_9058 r H.prop_fld_2116 (g α.1) α.2 (Nat.lt_succ_iff.mp α.2.isLt),
        CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_23444, CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_17082])
  intro ac hac
  subst hac
  choose h_step_hyp_55514 h_step_hyp_7920 using fun α => IsCoreArithmeticExistsPred54 _ (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_5224 (ha α) (1 / 10)) _
    (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_17082 _ (1 / 10) h η) q h_le_hyp_2766 hlq
  choose h_step_hyp_50368 h_step_hyp_28466 using fun α => IsCoreArithmeticExistsPred54 _ (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_20626 (ha α) (1 / 10)) _
    (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_14854 _ (1 / 10) h η) q₁ le_rfl h_log_le_hyp_778
  choose h_step_hyp_38028 h_step_hyp_43496 using fun α => IsCoreArithmeticExistsPred54 _ (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_20626 (ha α) (1 / 10)) _
    (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_14854 _ (1 / 10) h η) q h_le_hyp_2766 hlq
  choose h_step_hyp_44986 h_step_hyp_25536 using fun α => IsCoreArithmeticExistsPred54 _
    (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_21402 (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
    (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_23444 (1 / 2) _ h η) q h_le_hyp_2766 hlq
  choose h_step_hyp_16724 h_step_hyp_48780 using fun α => IsCoreArithmeticExistsPred54 _
    (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_12646 (ha α) (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_5224 (ha α) (1 / 10))) _
    (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_19174 _ (1 / 10) h η) q h_le_hyp_2766 hlq
  choose h_step_hyp_49226 h_step_hyp_51512 using fun α => IsCoreArithmeticExistsPred54 _
    (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_12646 (ha α) (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_20626 (ha α) (1 / 10))) _
    (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_10536 _ (1 / 10) h η) q h_le_hyp_2766 hlq
  have h_le_hyp_4180 := fun α => And.intro (h_step_hyp_15758 _ (ha α) _ rfl Q h_le_hyp_10742 h_le_hyp_7830)
    (And.intro (h_step_hyp_15758 _ (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_5224 (ha α) (1 / 10)) _
        (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_17082 _ (1 / 10) h η) Q h_le_hyp_10742 h_le_hyp_7830)
      (h_step_hyp_15758 _ (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_20626 (ha α) (1 / 10)) _
        (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_14854 _ (1 / 10) h η) Q h_le_hyp_10742 h_le_hyp_7830))
  have h_eq_hyp_2090 := fun α => And.intro
    (h_step_hyp_15758 _ (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_21402 (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
      (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_23444 (1 / 2) _ h η) Q h_le_hyp_10742 h_le_hyp_7830)
    (And.intro (h_step_hyp_15758 _ (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_12646 (ha α) (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_5224 (ha α) (1 / 10))) _
        (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_19174 _ (1 / 10) h η) Q h_le_hyp_10742 h_le_hyp_7830)
      (h_step_hyp_15758 _ (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_12646 (ha α) (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_20626 (ha α) (1 / 10))) _
        (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_10536 _ (1 / 10) h η) Q h_le_hyp_10742 h_le_hyp_7830))
  have h_eq_hyp_4016 := fun α => h_step_hyp_15758 _ (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_5224 (ha α) (1 / 10)) _
    (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_17082 _ (1 / 10) h η) Q₂ h_le_hyp_5352 h_log_le_hyp_948
  have h_le_hyp_7072 : (sc.T)⁻¹ ≤ ((1 / 10 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) sc.artin_galois_le_lem_1846
    norm_num at h1 ⊢
    linarith
  have h_step_hyp_35970 := ConvexMeasureNs1482.card_le_lem_582 (w := w) (sc := sc) (q := fun _ : σ₀ × Fin (r + 1) => q)
    (q' := fun _ : σ₀ × Fin (r + 1) => q₁) (Q := fun _ : σ₀ × Fin (r + 1) => Q)
    (a := fun α => (coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r (g α.1) α.2) (1 / 2)).convex_measure_eq_lem_2594 h η) (θ := 1 / 10) h_le_hyp_7072 (by rw [← NNReal.coe_le_coe]; norm_num)
    h_step_hyp_56632 h_step_hyp_59844 ζ h_step_hyp_55514 h_step_hyp_50368 h_step_hyp_38028 hζ h_step_hyp_7920 h_step_hyp_28466 h_step_hyp_43496 h_step_hyp_44986 h_step_hyp_16724 h_step_hyp_49226 h_step_hyp_25536 h_step_hyp_48780 h_step_hyp_51512 (fun _ => h_le_hyp_5258) (fun _ => hQ)
    (fun _ => h_le_hyp_7830) h_le_hyp_4180 h_eq_hyp_2090 (fun _ => Q₂) (fun _ => hQ₂) (fun _ => h_log_le_hyp_948) h_eq_hyp_4016
  have h_eq_hyp_6100 := ArtinDedekindLSeries.PolynomialRingsNs52.MatrixLinearExpansionNs.IsZmodZmodPropPred38 (1 / 10) (fun _ : σ₀ × Fin (r + 1) => q₁) h_step_hyp_47996
  have h_step_hyp_30854 : ∀ P : AbelianHeightsNs136, (coreArithmeticDef_1558 10 (coreArithmeticDef_464 P (1 / 10))).convex_measure_eq_lem_2594 h η =
      (10 : ℝ≥0) • fun j μ => min (P.convex_measure_eq_lem_2594 h η j μ) (1 / 10) := fun P => by
    rw [CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_23444, CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_17082]
  have h_step_hyp_12530 : ∀ P : AbelianHeightsNs136, (coreArithmeticDef_1558 (1 / 2) (coreArithmeticDef_464 P (1 / 10) + coreArithmeticDef_1558 10 (coreArithmeticDef_464 P (1 / 10)))).convex_measure_eq_lem_2594 h η =
      (1 / 2 : ℝ≥0) • ((fun j μ => min (P.convex_measure_eq_lem_2594 h η j μ) (1 / 10)) +
        (10 : ℝ≥0) • fun j μ => min (P.convex_measure_eq_lem_2594 h η j μ) (1 / 10)) := fun P => by
    rw [CombinatoricsGraphNs678.CoreArithmeticNs1202.convex_measure_eq_lem_6334, h_step_hyp_30854, CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_17082]
  have linear_recurrence_exists_lem_90 := fun α => combinatorics_graph_prop_lem_1522 (ha α) h_cont_hyp_188
  have h_eq_hyp_4554 := fun α => CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_12646 (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_5224 (ha α) (1 / 10)) (linear_recurrence_exists_lem_90 α)
  choose h_step_hyp_43366 h_step_hyp_47580 using fun α => IsCoreArithmeticExistsPred54 _ (linear_recurrence_exists_lem_90 α) _ (h_step_hyp_30854 _) q h_le_hyp_2766 hlq
  choose h_step_hyp_198 h_diff_hyp_8 using fun α => IsCoreArithmeticExistsPred54 _ (h_eq_hyp_4554 α) _ (h_step_hyp_12530 _) q h_le_hyp_2766 hlq
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := fun α => ConvexMeasureNs1482.convex_measure_prop_of_log_lem_18 10 hQ h_le_hyp_7830 h_step_hyp_56632
    (h_step_hyp_15758 _ (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_5224 (ha α) (1 / 10)) _
      (CombinatoricsGraphNs678.CoreArithmeticNs1202.core_arithmetic_eq_lem_17082 _ (1 / 10) h η) Q h_le_hyp_10742 h_le_hyp_7830).some
    (h_step_hyp_15758 _ (linear_recurrence_exists_lem_90 α) _ (h_step_hyp_30854 _) Q h_le_hyp_10742 h_le_hyp_7830).some (h_step_hyp_15758 _ (h_eq_hyp_4554 α) _ (h_step_hyp_12530 _) Q h_le_hyp_10742 h_le_hyp_7830).some
    (h_diff_hyp_8 α) (h_step_hyp_7920 α) (h_step_hyp_47580 α)
  have h_step_hyp_30618 : ∀ α, MatrixLinearExpansionNs (ConvexMeasureNs1988.smul 10 (h_step_hyp_55514 α).toConvexMeasureNs1988) (h_step_hyp_43366 α).toConvexMeasureNs1988 (11 * ConvexMeasureNs1482.tendstoDef sc 2) := fun α X hX =>
    ((polynomial_rings_eq_of_mvpoly_poly_lem_560 α) X hX).trans (le_of_eq (by norm_num))
  have hpi := ArtinDedekindLSeries.PolynomialRingsNs52.MatrixLinearExpansionNs.coreArithmeticDef_34 h_step_hyp_30618
  have matrix_linear_eq_lem_6442 : 0 ≤ 11 * ConvexMeasureNs1482.tendstoDef sc 2 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  have hsum : Real.sqrt (∑ _α : σ₀ × Fin (r + 1), (11 * ConvexMeasureNs1482.tendstoDef sc 2) ^ 2) =
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (11 * ConvexMeasureNs1482.tendstoDef sc 2) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq matrix_linear_eq_lem_6442]
  have hb := core_arithmetic_le_lem_6618 h_le_hyp_264
  have hs : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  refine ⟨h_step_hyp_43366, h_step_hyp_47580, fun X hX => ?_⟩
  have h1 := (ArtinDedekindLSeries.PolynomialRingsNs52.MatrixLinearExpansionNs.smul 10 (combinatorics_graph_prop_lem_962 h_eq_hyp_6100 h_step_hyp_35970)) X hX
  have h2 : dist ((ConvexMeasureNs1988.smul 10 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988)).Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_43366 α).toConvexMeasureNs1988).Y X) ≤
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (11 * ConvexMeasureNs1482.tendstoDef sc 2) := by
    rw [combinatorics_graph_eq_lem_2196]
    exact (hpi X hX).trans (le_of_eq hsum)
  refine (dist_triangle _ ((ConvexMeasureNs1988.smul 10 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988)).Y X) _).trans ?_
  refine (add_le_add h1 h2).trans ?_
  have hbs := mul_le_mul_of_nonneg_right hb hs
  have h_step_hyp_48100 : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
  rw [h_step_hyp_48100]
  nlinarith [hbs, hs]

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038
