module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.CoreArithmeticNs32PrimeZmod54
public import Proofs.MatrixLinear.CoreArithmeticNs32MatrixLinearEq
public import Proofs.ConvexMeasure.IsSaturatedConvexMeasure896
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2154ConvexMeasure376
public import Proofs.ConvexMeasure.ConvexMeasureNs828ConvexMeasure716

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.ConvexMeasureNs828

theorem convex_measure_ne_zero_of_log_exp_lem_2 : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ r → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.absDef_114 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q q' : ℕ) [NeZero Q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q →
      Real.log Q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ (J₁ : ∀ α, w.ConvexMeasureNs1206 sc Q (IsConvexMeasureLtPred32 g f r k α)) (MatrixLinearNs476 : ∀ α, w.ConvexMeasureNs1206 sc Q (IsZmodLtPred12 g f r m α)),
      IsLinearRecurrenceExistsPred2 sc (sc.τ / sc.T) (zmodDef_282 r k m J₁ MatrixLinearNs476 q' ϖ R)
        (fun P E => primeZmodDef_58 sc.n ϖ m k g f P (zmodPrimeZmodDef_6 k m E)) (20 * ConvexMeasureNs1482.tendstoDef sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc g h_card_lt_hyp h_mem_hyp_2032 mvpoly_poly_supp_mem_lem_114 h_le_hyp_8320 Θ r m k hr artin_galois_eq_lem_782 hrn h_le_hyp_2382 hΘ prop_fld_1586 h_le_hyp_15186 h_step_hyp_40198 hη ϖ i₀ hi₀ hϖ f matrix_eq_lem_224 hft R hR1 h_le_hyp_668
    Q q' _ _ hQ h_log_hyp_64 hq' J₁ MatrixLinearNs476
  let J : ∀ i α, w.ConvexMeasureNs1206 sc Q (convexMeasureDef_716 g f r m k i α) :=
    @Fin.cons 2 (fun i => ∀ α, w.ConvexMeasureNs1206 sc Q (convexMeasureDef_716 g f r m k i α)) MatrixLinearNs476 (fun _ => J₁)
  have h_mem_hyp_2010 : zmodDef_282 r k m J₁ MatrixLinearNs476 q' ϖ R = ConvexMeasureNs1988.smul 3 (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R fun i =>
      ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (r + 1) => q') (injAbsDef_2 i) 0
        (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => Q) 0 (J i)))) := by
    unfold zmodDef_282 convexMeasureDef_876
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [h_mem_hyp_2010]
  classical
  have matrix_linear_exists_lem_288 : PolynomialRingsNs52.IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
    refine ⟨by norm_num, fun v => ?_⟩
    fin_cases v <;> simp
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_mem_hyp_2636 : ((3 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := convex_measure_le_lem_2812 hΘ prop_fld_1586
    norm_num
    linarith
  have log_height_finrank_log_le_lem_8 : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := convex_measure_le_lem_2812 hΘ prop_fld_1586
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp; linarith
    · simp; linarith
  have htT : sc.T ≤ ϖ := by
    obtain ⟨-, -, hβ, -⟩ := h_card_lt_hyp.2
    have val_fld_6406 : sc.T ^ 2 ≤ sc.T ^ 3000 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    have he : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.val_fld_6058; positivity)
    have h_ne_zero_hyp_1696 : 0 < g.β := g.val_fld_5168
    have hbe : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right h_ne_zero_hyp_1696.le he
    have h_le_hyp_11280 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.artin_galois_le_lem_1846]
    rw [hϖ]
    linarith [sc.artin_galois_le_lem_1846]
  have h_le_hyp_7066 : (ϖ : ℝ) ≤ sc.G := by
    obtain ⟨-, matrix_linear_eq_lem_5150, hβ, -⟩ := h_card_lt_hyp.2
    have hi : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right _ _).trans hi₀
    have he : Real.exp (i₀ * g.η) ≤ sc.T :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi g.val_fld_6058.le)).trans matrix_linear_eq_lem_5150
    have h_ne_zero_hyp_1696 : 0 < g.β := g.val_fld_5168
    have h_le_hyp_5008 : 1 ≤ g.β * sc.T := by
      have : (1 : ℝ) ≤ sc.T ^ 3000 := one_le_pow₀ val_fld_5822
      nlinarith
    have deriv_coeff_nat_deg_le_lem_6 : g.β * sc.T ≤ (g.β * sc.T) ^ 3000 := le_self_pow₀ h_le_hyp_5008 (by norm_num)
    rw [hϖ]
    nlinarith
  have hΛ : sc.G ^ 100 ≤ sc.ω.Λ := by
    have val_fld_2938 : 1 ≤ sc.G := val_fld_5822.trans sc.polynomial_rings_le_lem_1844
    exact (pow_le_pow_right₀ val_fld_2938 (by norm_num)).trans h_le_hyp_8320
  have hnd : ∀ i (u : ℤ), injAbsDef_2 i = some u → |u| ≤ 2 := by
    intro i u h
    fin_cases i <;> simp [injAbsDef_2] at h <;> subst h <;> norm_num
  have hc : ∀ i, ((mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ≥0) : ℝ) + r + ((0 : Fin 3 → ℝ≥0) i : ℝ≥0) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := convex_measure_le_lem_2812 hΘ prop_fld_1586
    intro i
    have h_step_hyp_22396 : ((mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [mvpolyPolyDef_574, injAbsDef_2] <;> norm_num
    simp only [Pi.zero_apply, NNReal.coe_zero, add_zero]
    linarith
  have hst : ∀ i α, ConvexMeasureNs1910 sc.n (convexMeasureDef_716 g f r m k i α) := by
    intro i α
    rcases convex_measure_eq_zero_lem_558 g f r m k i α with h | h <;> rw [h]
    · exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
    · exact convex_measure_lt_lem_14 g f matrix_eq_lem_224
  have hg : ∀ i α j μ, convexMeasureDef_716 g f r m k i α j μ ≤ 1 := by
    intro i α j μ
    rcases convex_measure_eq_zero_lem_558 g f r m k i α with h | h <;> rw [h]
    · simp
    · rw [convex_measure_eq_lem_6538]
      unfold IsSaturated.propIndicator
      split_ifs <;> simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := convex_measure_le_lem_2812 hΘ prop_fld_1586
    rw [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have diff_on_diff_exists_lem_8 : ∀ (i : Fin 3) (α : Unit × Fin (r + 1)), Real.log (((fun _ _ => Q) : Fin 3 → Unit × Fin (r + 1) → ℕ) i α) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    intro i α
    have : 0 ≤ Real.log (q' : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q'))
    simp only
    linarith
  have h_le_hyp_13352 : ∀ (i : Fin 3) (α β : Unit × Fin (r + 1)), 3 ^ r * (r + 1) * (((fun _ => q') : Unit × Fin (r + 1) → ℕ) β : ℝ) *
      sc.T ^ 10 ≤ ((fun _ _ => Q) : Fin 3 → Unit × Fin (r + 1) → ℕ) i α := by
    intro i α β
    simp only
    calc (3 : ℝ) ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 10 = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ (Q : ℝ) := hQ
  have hQ' : ∀ α : Unit × Fin (r + 1), 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (((fun _ => q') : Unit × Fin (r + 1) → ℕ) α) :=
    fun _ => hq'
  have ho : ∀ i, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (r + 1) => q') (injAbsDef_2 i)
      ((0 : Fin 3 → ℝ≥0) i) (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => Q) ((0 : Fin 3 → ℝ≥0) i) (J i)))) (R / ϖ) (ConvexMeasureNs1482.tendstoDef sc 5) := by
    intro i
    have h_ne_zero_hyp_1776 : (0 : ℝ) < ϖ := by linarith [sc.artin_galois_le_lem_1846]
    refine ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2154.convex_measure_prop_lem_376 (CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_26 mvpoly_poly_supp_mem_lem_114 (injAbsDef_2 i) (hnd i) _ _ (hc i) (J i)
      hQ' (fun _ => h_log_hyp_64) hnm) ?_
    rw [le_div_iff₀ h_ne_zero_hyp_1776]
    linarith [hR1]
  have S0 := CoreArithmeticNs32.convex_measure_prop_of_inj_abs_lem_6 (Φ := Unit) mvpoly_poly_supp_mem_lem_114 inj_eq_lem_582 (by norm_num) h_mem_hyp_2636 matrix_linear_exists_lem_288 log_height_finrank_log_le_lem_8 ϖ htT h_le_hyp_7066 R h_le_hyp_668 hΛ injAbsDef_2
    hnd (fun i => mvpolyPolyDef_574 (injAbsDef_2 i)) 0 hc hst hg hnm diff_on_diff_exists_lem_8 J h_le_hyp_13352 hQ' ho
  have h_step_hyp_49914 : 1 < 3 * (ϖ : ℝ) := by linarith [sc.artin_galois_le_lem_1846]
  have h_lt_hyp_1414 : ∀ P ∈ sc.ω.S, r < (P : ℕ) ∧ 4 * (ϖ : ℝ) < ((P : ℕ) : ℝ) := by
    obtain ⟨-, matrix_linear_eq_lem_5150, hβ, hlo, -, h_step_hyp_18584, h_step_hyp_14172, -⟩ := h_card_lt_hyp.2
    intro P hP
    have h_lt_hyp_416 : sc.lo + 1 ≤ ((P : ℕ) : ℝ) := by
      have h := (h_step_hyp_14172 P hP).1
      rw [h_step_hyp_18584]
      exact_mod_cast h
    have hi : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right _ _).trans hi₀
    have he : Real.exp (i₀ * g.η) ≤ sc.T :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi g.val_fld_6058.le)).trans matrix_linear_eq_lem_5150
    have h_ne_zero_hyp_1696 : 0 < g.β := g.val_fld_5168
    have val_fld_5644 : sc.T ≤ sc.T ^ 3000 := le_self_pow₀ val_fld_5822 (by norm_num)
    have h_le_hyp_2086 : 100 ≤ g.β := by linarith [sc.artin_galois_le_lem_1846]
    have h_mem_hyp_3552 : 100 * 100 ≤ g.β * sc.T := mul_le_mul h_le_hyp_2086 sc.artin_galois_le_lem_1846 (by norm_num) h_ne_zero_hyp_1696.le
    have h_step_hyp_55652 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) (by linarith)
    have h_step_hyp_56404 : 2 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hsq : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ 3000 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
    have h_le_hyp_2796 : (r : ℝ) ≤ sc.T := by
      have : Θ ≤ Θ ^ 3000 := le_self_pow₀ h_le_hyp_10286 (by norm_num)
      linarith
    have h4 : 4 * (ϖ : ℝ) ≤ 8 / 5 * (g.β * sc.T) := by
      rw [hϖ]
      have := mul_le_mul_of_nonneg_left he h_ne_zero_hyp_1696.le
      linarith
    refine ⟨?_, ?_⟩
    · have : (r : ℝ) < ((P : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    · linarith
  have h_sum_hyp_174 : ∀ j μ, IsSumLtPred18 g f j μ = IsSaturated.propIndicator (absSumZmodDef g f) j μ := convex_measure_eq_lem_6538 g f
  have h_step_hyp_50300 : ∀ P ∈ sc.ω.S, IsSaturated.CoreArithmeticNs2290 (P : ℕ) sc.n ϖ (absSumZmodDef g f) := by
    intro P hP
    have h_step_hyp_47430 : PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.matrix_linear_mem_lem_64.1 P
    refine ⟨?_, convex_measure_le_lem_2724 g f matrix_eq_lem_224, fun μ hμ => ?_, ?_⟩
    · classical
      unfold absSumZmodDef
      refine Finset.measurable_sum _ fun i _ => ?_
      exact Measurable.ite measurableSet_Ioc measurable_const measurable_const
    · by_cases h : ∃ i₀ < g.K, μ ∈ g.absDef_114 i₀
      · obtain ⟨i₀, hi₀, hμ'⟩ := h
        rw [convex_measure_eq_lem_4600 g f hi₀ hμ']
        by_contra coeff_ne_zero_of_val_lem
        exact hμ ((hft i₀ coeff_ne_zero_of_val_lem).2 hμ')
      · simp only [not_exists, not_and] at h
        exact convex_measure_eq_zero_lem_806 g f h
    · rw [h_step_hyp_47430]
      intro μ hμ
      exact ⟨by linarith [hμ.1], by linarith [hμ.2, (h_lt_hyp_1414 P hP).2]⟩
  have h_eq_hyp_322 : ∀ P ∈ sc.ω.S, ∀ E : towerBound → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E →
      primeZmodDef_58 sc.n ϖ m k g f P (zmodPrimeZmodDef_6 k m E) = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
        zmodDef_6 (P : ℕ) (Finset.univ.image fun i => Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
          (CoreArithmeticNs32.zmodPrimeZmodDef_4 (w := w) P sc.n ![0, 1, 2] injAbsDef_2 ϖ (fun i => mvpolyPolyDef_574 (injAbsDef_2 i)) 0 (convexMeasureDef_716 g f r m k) E)
          (CoreArithmeticNs32.primeZmodDef_54 (P : ℕ) (1, 0))) :=
    fun P hP E hE => convex_measure_eq_of_prime_zmod_lem_14 artin_galois_eq_lem_782 sc.core_arithmetic_le_lem_838 (by
      intro h0; rw [h0] at h_step_hyp_49914; norm_num at h_step_hyp_49914) P (sc.ω.prop_fld_2172 P hP) (h_lt_hyp_1414 P hP).1 (h_step_hyp_50300 P hP) h_sum_hyp_174 hst E hE
  have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc 6 + 10 * ConvexMeasureNs1482.tendstoDef sc 5 ≤ 20 * ConvexMeasureNs1482.tendstoDef sc 6 ∧
      3 * (ConvexMeasureNs1482.tendstoDef sc 6 + 10 * ConvexMeasureNs1482.tendstoDef sc 5) ≤ 20 * ConvexMeasureNs1482.tendstoDef sc 6 := by
    have h3 := convex_measure_le_lem_2812 hΘ prop_fld_1586
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have h5 := convex_measure_le_lem_3122 sc h2
    have core_arithmetic_eq_lem_23628 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
    constructor <;> linarith
  intro X hX
  have hM := S0 X hX
  unfold ConvexMeasureNs10.ConvexMeasureNs2124 at hM ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hM.trans h_sum_hyp_8.1)
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun tensorLiouvilleDef_128 => hP.2 ?_⟩
    intro E hE h_eq_hyp_4374
    have h1 := tensorLiouvilleDef_128 E hE h_eq_hyp_4374
    rw [h_eq_hyp_322 P hP.1 E hE]
    show dist (w.A.primeDef_126 P ((3 : ℝ≥0) • _)) _ ≤ _
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, (w.core P).convex_measure_eq_zero_lem_566, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
    rw [h3]
    calc (3 : ℝ) * dist _ _ ≤ 3 * (ConvexMeasureNs1482.tendstoDef sc 6 + 10 * ConvexMeasureNs1482.tendstoDef sc 5) := by
          gcongr
          exact h1
      _ ≤ 20 * ConvexMeasureNs1482.tendstoDef sc 6 := h_sum_hyp_8.2
  · intro P _ _
    exact sc.ω.nonneg P

end ArtinDedekindLSeries.Full
