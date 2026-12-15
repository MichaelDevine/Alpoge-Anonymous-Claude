module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482CardZmodEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

private def convexMeasureDef_710 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r] [NeZero r']
    (e : r = r') (ζ : ZmodLogZmodStruct w sc r a) : ZmodLogZmodStruct w sc r' a := by
  subst e
  exact ζ

private theorem zmod_eq_lem_424 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r]
    [NeZero r'] (e : r = r') (ζ : ZmodLogZmodStruct w sc r a) (X : towerBound → ZMod r') :
    (convexMeasureDef_710 e ζ).Y X = ζ.Y (fun o => ((X o).val : ZMod r)) := by
  subst e
  change ζ.Y X = _
  congr 1
  funext o
  exact (ZMod.natCast_zmod_val _).symm

private theorem convex_measure_prop_lem_1168 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r]
    [NeZero r'] (e : r = r') (ζ : ZmodLogZmodStruct w sc r a) (h : ConvexMeasureNs1482.AbsZmodStruct2 ζ) : ConvexMeasureNs1482.AbsZmodStruct2 (convexMeasureDef_710 e ζ) := by
  subst e
  exact h

private theorem core_arithmetic_eq_lem_9008 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ}
    {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hb : ∀ d, Function.Bijective fun a => act' a d)
    (he : ∀ (A : towerBound → Γ) (X : towerBound → Δ),
      ξ.Y (fun o => act (A o) (X o)) = ξ.Y (fun o => act' (A o) (X o))) :
    Le act' ξ y δ := by
  refine ⟨hb, fun A X h_log_hyp_334 => ?_⟩
  rw [← he A X]
  exact h.2 A X h_log_hyp_334

private theorem sqrt_le_lem_64 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    4 * Real.sqrt (1 / T) + 2 * T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h_step_hyp_48100 : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans h_step_hyp_48100 hT
  have hs : Real.sqrt (1 / T) = T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow val_fld_2864.le, Real.rpow_neg val_fld_2864.le]
  have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h2 : 6 * T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    have e : T ^ (-((1 / 3 : ℝ) ^ 5)) = T ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) * T ^ (-((1 / 3 : ℝ) ^ 1)) := by
      rw [← Real.rpow_add val_fld_2864]
      congr 1
      ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg val_fld_2864.le _)
    calc (6 : ℝ) ≤ ((10 : ℝ) ^ 5000) ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          calc (6 : ℝ) ≤ 10 ^ (1 : ℝ) := by norm_num
            _ ≤ 10 ^ (((5000 : ℕ) : ℝ) * ((1 / 3 : ℝ) - (1 / 3) ^ 5)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ T ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  rw [hs]
  linarith [Real.rpow_nonneg val_fld_2864.le (-(1 / 2 : ℝ))]

private theorem log_le_lem_536 {T U : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {Q q : ℕ} (hQ : 0 < Q) (hq : 0 < q)
    (h_le_hyp_1918 : Real.log Q + 10 * Real.log T ≤ U) (h_mem_hyp_3974 : Real.log q + 30 * Real.log T ≤ U) :
    (Q : ℝ) * T ^ 4 ≤ (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ∧ (q : ℝ) * T ^ 10 ≤ (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ∧
      Real.log (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ≤ U := by
  have h_step_hyp_48100 : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans h_step_hyp_48100 hT
  have val_fld_2864 : 0 < T := lt_of_lt_of_le one_pos val_fld_5822
  have h_le_hyp_13692 : 100 ≤ T := le_trans (by
    calc (100 : ℝ) = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have hN1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
  have hN2 : (⌈T⌉₊ : ℝ) ≤ 2 * T := by
    have := Nat.ceil_lt_add_one val_fld_2864.le
    linarith only [this, val_fld_5822]
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast hq
  have hcast : ((Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) : ℝ) = Q * (⌈T⌉₊ : ℝ) ^ 4 + q * (⌈T⌉₊ : ℝ) ^ 10 := by
    push_cast; ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp U := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul h_ne_zero_hyp_604.ne' (by positivity), Real.log_pow]
    push_cast; linarith only [h_le_hyp_1918]
  have hB : (q : ℝ) * T ^ 30 ≤ Real.exp U := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul polynomial_rings_eq_lem_1442.ne' (by positivity), Real.log_pow]
    push_cast; linarith only [h_mem_hyp_3974]
  have matrix_linear_le_lem_512 : (0 : ℝ) ≤ T ^ 4 := by positivity
  have h_eq_hyp_1038 : (0 : ℝ) ≤ T ^ 10 := by positivity
  have val_fld_5996 : T ^ 4 ≤ (⌈T⌉₊ : ℝ) ^ 4 := pow_le_pow_left₀ val_fld_2864.le hN1 4
  have h_le_hyp_4618 : T ^ 10 ≤ (⌈T⌉₊ : ℝ) ^ 10 := pow_le_pow_left₀ val_fld_2864.le hN1 10
  have h_le_hyp_9894 : (⌈T⌉₊ : ℝ) ^ 4 ≤ (2 * T) ^ 4 := pow_le_pow_left₀ (by positivity) hN2 4
  have h_le_hyp_11630 : (⌈T⌉₊ : ℝ) ^ 10 ≤ (2 * T) ^ 10 := pow_le_pow_left₀ (by positivity) hN2 10
  refine ⟨?_, ?_, ?_⟩
  · rw [hcast]
    have a1 := mul_le_mul_of_nonneg_left val_fld_5996 h_ne_zero_hyp_604.le
    have a2 : (0 : ℝ) ≤ q * (⌈T⌉₊ : ℝ) ^ 10 := by positivity
    linarith only [a1, a2]
  · rw [hcast]
    have a1 := mul_le_mul_of_nonneg_left h_le_hyp_4618 polynomial_rings_eq_lem_1442.le
    have a2 : (0 : ℝ) ≤ Q * (⌈T⌉₊ : ℝ) ^ 4 := by positivity
    linarith only [a1, a2]
  · rw [Real.log_le_iff_le_exp (by rw [hcast]; positivity), hcast]
    have e1 : (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 ≤ Real.exp U / 2 := by
      have core_arithmetic_eq_lem_23628 : (2 : ℝ) ^ 5 ≤ T ^ 6 := by
        calc (2 : ℝ) ^ 5 ≤ 100 ^ 6 := by norm_num
          _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) h_le_hyp_13692 6
      have : (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 * T ^ 6 ≤ 16 * Real.exp U := by
        calc (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 * T ^ 6 ≤ Q * (2 * T) ^ 4 * T ^ 6 := by gcongr
          _ = 16 * (Q * T ^ 10) := by ring
          _ ≤ 16 * Real.exp U := by linarith only [hA]
      have hx : (0 : ℝ) ≤ Q * (⌈T⌉₊ : ℝ) ^ 4 := by positivity
      nlinarith only [this, core_arithmetic_eq_lem_23628, hx]
    have e2 : (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 ≤ Real.exp U / 2 := by
      have h_le_hyp_11598 : (2 : ℝ) ^ 11 ≤ T ^ 20 := by
        calc (2 : ℝ) ^ 11 ≤ 100 ^ 20 := by norm_num
          _ ≤ T ^ 20 := pow_le_pow_left₀ (by norm_num) h_le_hyp_13692 20
      have : (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 * T ^ 20 ≤ 1024 * Real.exp U := by
        calc (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 * T ^ 20 ≤ q * (2 * T) ^ 10 * T ^ 20 := by gcongr
          _ = 1024 * (q * T ^ 30) := by ring
          _ ≤ 1024 * Real.exp U := by linarith only [hB]
      have hx : (0 : ℝ) ≤ q * (⌈T⌉₊ : ℝ) ^ 10 := by positivity
      nlinarith only [this, h_le_hyp_11598, hx]
    linarith only [e1, e2]

theorem log_card_le_lem_72 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → AbelianHeightsNs136} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ h_step_hyp_30626 : ℝ}
    (q₂ : σ → ℕ) [∀ α, NeZero (q₂ α)] [∀ α, NeZero (convexMeasureDef_510 P q q₂ α)],
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e ≤ (sc.T ^ c)⁻¹ → ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, zc ≤ Real.log (q₂ α) ∧ Real.log (q₂ α) ≤ z) → (∀ α, Real.log (q₂ α) + 30 * Real.log sc.T ≤ U) → 1 ≤ Fintype.card σ →
    ∀ s : AbelianHeightsNs16 w sc h η P q D R o ε,
      ∃ s' : AbelianHeightsNs16 w sc h η P (convexMeasureDef_510 P q q₂) (D + S₁ ^ 6 * Real.log S) (R + h_step_hyp_30626) (o + 2 * h_step_hyp_30626) (ε + o₁ sc),
        s'.y = convexMeasureDef_526 P q₂ s.y ∧ ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) s.y lo U δ →
          ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_hyp_30626 q₂ _ _ hT h_step_hyp_9762 hsup h_step_hyp_2238 h_step_hyp_20504 h_step_hyp_43586 matrix_linear_eq_lem_13028 h_ne_zero_hyp_434
    hr hR h_step_hyp_27426 hD h_mem_hyp_3974 h_step_hyp_48868 h_step_hyp_702 hUT hq₂ h_log_hyp_164 h_step_hyp_49782 s
  classical
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  set M : ℝ := (Fintype.card σ : ℝ) with h_step_hyp_22732
  have prop_fld_1538 : 0 ≤ M := Nat.cast_nonneg _
  have h_step_hyp_40234 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  set b : ℝ := Real.sqrt (1 / sc.T) with h_step_hyp_54758
  have polynomial_rings_eq_lem_496 : 0 ≤ b := Real.sqrt_nonneg _
  have hnum := sqrt_le_lem_64 hT.1
  have h_step_hyp_2420 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_nonneg val_fld_2864.le _
  have hsq : Real.sqrt (∑ _α : σ, b ^ 2) = b * Real.sqrt M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul prop_fld_1538, Real.sqrt_sq polynomial_rings_eq_lem_496, mul_comm]
  have h_step_hyp_27884 : ∀ α, MatrixLinearNs134 P α → (P α).convex_measure_eq_lem_2594 h η = fun _ _ => 0 := by
    intro α hα
    funext j μ
    simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594]
    split_ifs <;> simp [hα j]
  have h_step_hyp_36206 : ∀ α, MatrixLinearNs134 P α → sumIntegralDef sc.n ((P α).convex_measure_eq_lem_2594 h η) ((P α).convex_measure_eq_lem_2594 h η) = 0 := by
    intro α hα
    rw [h_step_hyp_27884 α hα]
    simp [sumIntegralDef]
  have h_step_hyp_47216 : ∀ (x : w.A.M.F) (g : ℝ), |norm_integral_eq_of_measurable_lem x ^ 2 - g| ≤ 1 / sc.T → g = 0 → dist x 0 ≤ b := by
    intro x g hx hg
    subst hg
    rw [sub_zero, abs_of_nonneg (sq_nonneg _)] at hx
    exact (le_abs_self _).trans (Real.abs_le_sqrt hx)
  have he : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have h_le_hyp_11598 : sc.e ≤ (sc.T ^ (20 : ℕ))⁻¹ := by
      have := hT.2.2
      rwa [Real.rpow_neg val_fld_2864.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := le_trans (by
      calc (100 : ℝ) = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
    have hp : 100 * sc.T ^ 2 ≤ sc.T ^ 20 := by
      have e : sc.T ^ 20 = sc.T ^ 18 * sc.T ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_trans h_le_hyp_13692 (le_self_pow₀ val_fld_5822 (by norm_num))) (sq_nonneg _)
    have h_prime_mem_hyp_6 : 0 < sc.T ^ 20 := by positivity
    rw [le_div_iff₀ val_fld_2864]
    calc 100 * sc.e * sc.T * sc.T ≤ 100 * (sc.T ^ 20)⁻¹ * sc.T * sc.T := by gcongr
      _ = 100 * sc.T ^ 2 / sc.T ^ 20 := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 := by rw [div_le_one h_prime_mem_hyp_6]; exact hp
  have hcell : ∀ α, MatrixLinearNs134 P α → ∃ ζ : ZmodLogZmodStruct w sc (q₂ α) ((P α).convex_measure_eq_lem_2594 h η), ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    intro α _
    exact (hsup (P α) (h_step_hyp_2238 α)).2 (q₂ α) (hq₂ α).1 (by linarith [h_log_hyp_164 α, h_log_height_hyp_12])
  have h_step_hyp_36754 : ∀ α, ¬ MatrixLinearNs134 P α → q α = convexMeasureDef_510 P q q₂ α := fun α hα => by simp [convexMeasureDef_510, hα]
  have h_step_hyp_10412 : ∀ α, MatrixLinearNs134 P α → q₂ α = convexMeasureDef_510 P q q₂ α := fun α hα => by simp [convexMeasureDef_510, hα]
  let ζ' : ∀ α, ZmodLogZmodStruct w sc (convexMeasureDef_510 P q q₂ α) ((P α).convex_measure_eq_lem_2594 h η) := fun α =>
    if hα : MatrixLinearNs134 P α then convexMeasureDef_710 (h_step_hyp_10412 α hα) (hcell α hα).choose else convexMeasureDef_710 (h_step_hyp_36754 α hα) (s.ζ α)
  have h_step_hyp_58940 : ∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ' α) := by
    intro α
    by_cases hα : MatrixLinearNs134 P α
    · simp only [ζ', hα, ↓reduceDIte]
      exact convex_measure_prop_lem_1168 _ _ (hcell α hα).choose_spec
    · simp only [ζ', hα, ↓reduceDIte]
      exact convex_measure_prop_lem_1168 _ _ (s.good α)
  have : Nonempty (Box q) := ⟨fun _ => 0⟩
  have log_height_finrank_le_lem_62 : WittSubspaceNs42 (convexMeasureDef_526 P q₂ s.y) (R + h_step_hyp_30626) (D + S₁ ^ 6 * Real.log S) (o + 2 * h_step_hyp_30626) := by
    have hS₁ := hr.prop_fld_2148
    have hS := hr.prop_fld_1016
    exact log_prop_lem_2 hr (by linarith) (by linarith) (convex_measure_prop_lem_496 _ s.rat)
  let F : ∀ α, ConvexMeasureNs1988 w (ZMod (q α)) := fun α => if MatrixLinearNs134 P α then mvpoly_poly_eq_lem_20 else (s.ζ α).toConvexMeasureNs1988
  let G : ∀ α, ConvexMeasureNs1988 w (ZMod (convexMeasureDef_510 P q q₂ α)) := fun α => if MatrixLinearNs134 P α then mvpoly_poly_eq_lem_20 else (ζ' α).toConvexMeasureNs1988
  have h_ne_zero_hyp_980 : MatrixLinearExpansionNs (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 F) (b * Real.sqrt M) := by
    rw [← hsq]
    refine MatrixLinearExpansionNs.coreArithmeticDef_34 fun α X hX => ?_
    by_cases hα : MatrixLinearNs134 P α
    · simp only [F, hα, ↓reduceIte]
      exact h_step_hyp_47216 _ _ ((s.good α).finrank_abs_zmod_eq_lem X hX) (h_step_hyp_36206 α hα)
    · simp only [F, hα, ↓reduceIte, dist_self]
      exact polynomial_rings_eq_lem_496
  have h_ne_zero_hyp_784 : MatrixLinearExpansionNs (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 G) (b * Real.sqrt M) := by
    rw [← hsq]
    refine MatrixLinearExpansionNs.coreArithmeticDef_34 fun α X hX => ?_
    by_cases hα : MatrixLinearNs134 P α
    · simp only [G, hα, ↓reduceIte]
      exact h_step_hyp_47216 _ _ ((h_step_hyp_58940 α).finrank_abs_zmod_eq_lem X hX) (h_step_hyp_36206 α hα)
    · simp only [G, hα, ↓reduceIte, dist_self]
      exact polynomial_rings_eq_lem_496
  have h_step_hyp_31246 : ∀ X : towerBound → Box (convexMeasureDef_510 P q q₂), MatrixLinearNs1134 X →
      (convexMeasureDef_526 P q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 F)).Y X = (ConvexMeasureNs1988.coreArithmeticDef_34 G).Y X := by
    intro X hX
    obtain ⟨U', hU', hind⟩ := sum_eq_zero_of_submodule_card_lem (Box q) hX.1
    have h_le_hyp_10292 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U') := convex_measure_iff_lem_102.mpr ⟨hX, hU', hind.symm⟩
    have zmodDef_48 : (tensorLiouvilleDef_10 (zmodDef_210 P) (convex_measure_prop_lem_1026 P) (ConvexMeasureNs1988.coreArithmeticDef_34 F)).Y (mvpoly_poly_eq_lem_28 X U') = (ConvexMeasureNs1988.coreArithmeticDef_34 G).Y X := by
      show ConvexMeasureNs1988.IsConvexMeasureEqPred134 F (fun o => zmodDef_210 P (mvpoly_poly_eq_lem_28 X U' o)) = ConvexMeasureNs1988.IsConvexMeasureEqPred134 G X
      unfold ConvexMeasureNs1988.IsConvexMeasureEqPred134
      congr 1
      funext α
      by_cases hα : MatrixLinearNs134 P α
      · simp only [F, G, hα, ↓reduceIte]
        rfl
      · simp only [F, G, hα, ζ', ↓reduceDIte, ↓reduceIte]
        rw [zmod_eq_lem_424]
        congr 1
        funext o
        simp [zmodDef_210, hα]
    show (push _).Y X = _
    rw [matrix_linear_eq_lem_12342 _ X U' h_le_hyp_10292, zmodDef_48]
    exact ConvexMeasureNs506.convex_measure_le_lem_3762 ((ConvexMeasureNs1988.coreArithmeticDef_34 G).fix X hX)
  have hn1 : MatrixLinearExpansionNs (convexMeasureDef_526 P q₂ s.y) (convexMeasureDef_526 P q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988)) (ε * Real.sqrt M) :=
    MatrixLinearExpansionNs.push (MatrixLinearExpansionNs.tensorLiouvilleDef_10 (convex_measure_prop_lem_1026 P) s.sum_ne_zero_of_abs_lem)
  have hn2 : MatrixLinearExpansionNs (convexMeasureDef_526 P q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988)) (convexMeasureDef_526 P q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 F)) (b * Real.sqrt M) :=
    MatrixLinearExpansionNs.push (MatrixLinearExpansionNs.tensorLiouvilleDef_10 (convex_measure_prop_lem_1026 P) h_ne_zero_hyp_980)
  have hbo : 2 * b ≤ o₁ sc := by
    unfold o₁ ConvexMeasureNs1482.tendstoDef
    linarith [hnum, h_step_hyp_2420, polynomial_rings_eq_lem_496]
  have h_step_hyp_47996 : MatrixLinearExpansionNs (convexMeasureDef_526 P q₂ s.y) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988) ((ε + o₁ sc) * Real.sqrt M) := by
    intro X hX
    have e1 := hn1 X hX
    have e2 := hn2 X hX
    have matrix_linear_eq_lem_9940 := h_ne_zero_hyp_784 X hX
    rw [h_step_hyp_31246 X hX] at e2
    rw [dist_comm] at matrix_linear_eq_lem_9940
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_right hbo h_step_hyp_40234
    calc dist _ _ ≤ dist ((convexMeasureDef_526 P q₂ s.y).Y X) ((convexMeasureDef_526 P q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988)).Y X) +
          dist ((convexMeasureDef_526 P q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988)).Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 G).Y X) +
          dist ((ConvexMeasureNs1988.coreArithmeticDef_34 G).Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y X) := dist_triangle4 _ _ _ _
      _ ≤ (ε + o₁ sc) * Real.sqrt M := by nlinarith
  refine ⟨⟨ζ', h_step_hyp_58940, convexMeasureDef_526 P q₂ s.y, log_height_finrank_le_lem_62, h_step_hyp_47996⟩, rfl, ?_⟩
  intro δ h_step_hyp_52972
  unfold ConvexMeasureNs1482.ArtinGaloisMemNs2 at h_step_hyp_52972 ⊢
  intro Q _ hQq hQl J
  have hσ : M ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (le_mul_of_one_le_right prop_fld_1538 matrix_linear_eq_lem_13028) h_ne_zero_hyp_434
  have hN : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr val_fld_2864
  have h_lt_hyp_742 : ∀ α, 0 < Q α := fun α => Nat.pos_of_ne_zero (NeZero.ne _)
  have h_card_lt_hyp := fun α => log_le_lem_536 hT.1 (h_lt_hyp_742 α) (Nat.pos_of_ne_zero (NeZero.ne (q α)))
    (by linarith [(hQl α).2]) (h_mem_hyp_3974 α)
  let Q₀ : σ → ℕ := fun α => Q α * ⌈sc.T⌉₊ ^ 4 + q α * ⌈sc.T⌉₊ ^ 10
  have h_lt_hyp_814 : ∀ α, 0 < Q₀ α := fun α =>
    lt_of_lt_of_le (Nat.mul_pos (h_lt_hyp_742 α) (pow_pos hN 4)) (Nat.le_add_right _ _)
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(h_lt_hyp_814 α).ne'⟩
  have h_step_hyp_52600 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (h_card_lt_hyp α).2.1
  have h_step_hyp_14082 : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α := fun α => (h_card_lt_hyp α).1
  have h_log_le_hyp_406 : ∀ α, lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U := fun α => by
    refine ⟨?_, (h_card_lt_hyp α).2.2⟩
    have hle : (Q α : ℝ) ≤ Q₀ α :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ val_fld_5822)) (h_step_hyp_14082 α)
    exact le_trans (hQl α).1 (Real.log_le_log (by exact_mod_cast h_lt_hyp_742 α) hle)
  have J₀ : ∀ α, w.ConvexMeasureNs1206 sc (Q₀ α) ((P α).convex_measure_eq_lem_2594 h η) := fun α =>
    Classical.choice ((hsup (P α) (h_step_hyp_2238 α)).1 (Q₀ α) (h_log_le_hyp_406 α).1 (by linarith [(h_log_le_hyp_406 α).2, h_log_height_hyp_12]))
  have h0 : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988) s.y (δ * Real.sqrt M) :=
    h_step_hyp_52972 Q₀ h_step_hyp_52600 h_log_le_hyp_406 J₀
  let K : ∀ α, ConvexMeasureNs1988 w (ZMod (Q₀ α)) := fun α => if MatrixLinearNs134 P α then mvpoly_poly_eq_lem_20 else (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988
  have hK : MatrixLinearExpansionNs (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 K) (b * Real.sqrt M) := by
    rw [← hsq]
    refine MatrixLinearExpansionNs.coreArithmeticDef_34 fun α X hX => ?_
    by_cases hα : MatrixLinearNs134 P α
    · simp only [K, hα, ↓reduceIte]
      exact h_step_hyp_47216 _ _ (((J₀ α).abs_le_of_zmod_lem w hX).trans he) (h_step_hyp_36206 α hα)
    · simp only [K, hα, ↓reduceIte, dist_self]
      exact polynomial_rings_eq_lem_496
  have h_step_hyp_24360 : ∀ Z Z' : towerBound → (∀ α, ZMod (Q₀ α)), (∀ o α, ¬ MatrixLinearNs134 P α → Z o α = Z' o α) →
      (ConvexMeasureNs1988.coreArithmeticDef_34 K).Y Z = (ConvexMeasureNs1988.coreArithmeticDef_34 K).Y Z' := by
    intro Z Z' IsConvexMeasureExistsPred82
    show ConvexMeasureNs1988.IsConvexMeasureEqPred134 K Z = ConvexMeasureNs1988.IsConvexMeasureEqPred134 K Z'
    unfold ConvexMeasureNs1988.IsConvexMeasureEqPred134
    congr 1
    funext α
    by_cases hα : MatrixLinearNs134 P α
    · simp only [K, hα, ↓reduceIte]
      rfl
    · rw [show (fun o => Z o α) = (fun o => Z' o α) from funext fun o => IsConvexMeasureExistsPred82 o α hα]
  let h_zmod_eq_hyp_18 : (∀ α, ZMod (Q₀ α)) → Box q → (∀ α, ZMod (Q₀ α)) := fun a d α =>
    if MatrixLinearNs134 P α then a α else a α + ((d α).val : ZMod (Q₀ α))
  let convexMeasureDef_382 : (∀ α, ZMod (Q₀ α)) → Box (convexMeasureDef_510 P q q₂) → (∀ α, ZMod (Q₀ α)) := fun a d α =>
    if MatrixLinearNs134 P α then a α else a α + ((d α).val : ZMod (Q₀ α))
  have hbq : ∀ d, Function.Bijective fun a => h_zmod_eq_hyp_18 a d := by
    intro d
    have e : (fun a => h_zmod_eq_hyp_18 a d) =
        fun a => a + (fun α => if MatrixLinearNs134 P α then 0 else ((d α).val : ZMod (Q₀ α))) := by
      funext a α
      by_cases hα : MatrixLinearNs134 P α <;> simp [h_zmod_eq_hyp_18, hα]
    rw [e]
    exact (Equiv.addRight _).bijective
  have matrix_linear_le_lem_250 : ∀ d : Box (convexMeasureDef_510 P q q₂), Function.Bijective fun a : (∀ α, ZMod (Q₀ α)) => IsZmodZmodEqPred20 a d :=
    fun d => (Equiv.addRight (fun α => ((d α).val : ZMod (Q₀ α)))).bijective
  have h1 := convex_measure_prop_lem_472 h0 hK
  have h2 : Le h_zmod_eq_hyp_18 (ConvexMeasureNs1988.coreArithmeticDef_34 K) s.y (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) :=
    core_arithmetic_eq_lem_9008 h1 hbq (fun A X => h_step_hyp_24360 _ _ (fun o α hα => by simp [IsZmodZmodEqPred20, h_zmod_eq_hyp_18, hα]))
  have h3 := convex_measure_eq_lem_6596 h2 (convex_measure_prop_lem_1026 (q := q) (q₂ := q₂) P)
  have h4 : Le convexMeasureDef_382 (ConvexMeasureNs1988.coreArithmeticDef_34 K) (convexMeasureDef_526 P q₂ s.y) (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) := by
    refine convex_measure_prop_lem_1648 (h_step_hyp_41042 := convexMeasureDef_382) ?_ h3
    intro a p
    funext α
    by_cases hα : MatrixLinearNs134 P α
    · simp [h_zmod_eq_hyp_18, convexMeasureDef_382, hα]
    · have hlt : (p.1 α).val < q α := lt_of_lt_of_eq (ZMod.val_lt _) (h_step_hyp_36754 α hα).symm
      have hm : zmodDef_210 P p α = (((p.1 α).val : ℕ) : ZMod (q α)) := by
        simp only [zmodDef_210, hα, ↓reduceIte]
      simp only [h_zmod_eq_hyp_18, convexMeasureDef_382, hα, ↓reduceIte]
      rw [hm, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have h5 : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 K) (convexMeasureDef_526 P q₂ s.y) (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) :=
    core_arithmetic_eq_lem_9008 h4 matrix_linear_le_lem_250 (fun A X => h_step_hyp_24360 _ _ (fun o α hα => by simp [IsZmodZmodEqPred20, convexMeasureDef_382, hα]))
  have hKs : MatrixLinearExpansionNs (ConvexMeasureNs1988.coreArithmeticDef_34 K) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988) (b * Real.sqrt M) := fun X hX => by
    rw [dist_comm]
    exact hK X hX
  have core_arithmetic_eq_lem_23628 := convex_measure_prop_lem_472 h5 hKs
  have h7 : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988) (convexMeasureDef_526 P q₂ s.y) ((δ + 4 * b) * Real.sqrt M) :=
    polynomial_rings_prop_lem_1776 core_arithmetic_eq_lem_23628 (le_of_eq (by ring))
  have h_dvd_hyp_98 := ConvexMeasureNs1482.computable_abs_le_lem (p := convexMeasureDef_770 h η P) hT hσ (convexMeasureDef_526 P q₂ s.y) (Q₀ := Q₀) (Q := Q)
    (fun α => le_trans (h_log_le_hyp_406 α).2 (by linarith [hUT, h_log_height_hyp_12])) J₀ h7
    (fun α => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (Nat.cast_nonneg _))
      (hQq α)) h_step_hyp_14082 J
  refine polynomial_rings_prop_lem_1776 h_dvd_hyp_98 (mul_le_mul_of_nonneg_right ?_ h_step_hyp_40234)
  unfold o₁ ConvexMeasureNs1482.tendstoDef
  linarith [hnum]

end ArtinDedekindLSeries.CoreArithmeticNs2200
