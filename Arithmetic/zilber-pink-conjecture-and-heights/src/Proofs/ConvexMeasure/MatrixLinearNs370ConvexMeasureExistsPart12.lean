module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472Part6
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart38
import Proofs.CoreArithmetic.CoreArithmeticNs3364CardLeSumPart2
import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs24ArtinGaloisNs38Part3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs24

theorem ConvexMeasureNs2124.convex_measure_exists_lem_100 {C₀ : ℕ} {J ε ε' : ℝ} {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ
    → PolynomialRingsNs922 C₀ J → ℝ)
    {m B₀ B τ : ℝ} (h₀ : ∀ θ, -m ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 <
        ε) (hτ : 0 < τ)
    (hB0 : 0 ≤ B) (hB : ConvexMeasureNs2124 ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ B₀ + τ * B ∧ ConvexMeasureNs2124 (ε + ε') fun p => f θ p ≤ (B + (B₀ + m) / τ) / ε := by
  classical
  have := Fintype.ofFinite (PolynomialRingsNs922 C₀ J)
  set good := Finset.univ.filter fun p : PolynomialRingsNs922 C₀ J => (𝔼 θ, f θ p) ≤ B
  have e₁ : (𝔼 θ, (f₀ θ + m) / τ) ≤ (B₀ + m) / τ := by
    rw [← Finset.expect_div, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
    gcongr
  have e₂ : (𝔼 θ, (∑ p ∈ good, f θ p) / good.card) ≤ B := by
    rw [← Finset.expect_div, Finset.expect_sum_comm]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hB0 ?_
    rw [mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty
    ((Finset.expect_add_distrib ..).trans_le (add_le_add e₁ e₂))
  have u₀ : 0 ≤ (f₀ θ + m) / τ := div_nonneg (by linarith [h₀ θ]) hτ.le
  have v₀ : 0 ≤ (∑ p ∈ good, f θ p) / good.card :=
    div_nonneg (Finset.sum_nonneg fun p _ => h θ p) (Nat.cast_nonneg _)
  refine ⟨θ, ?_, ?_⟩
  · have : (f₀ θ + m) / τ ≤ B + (B₀ + m) / τ := by linarith
    rw [div_le_iff₀ hτ, add_mul, div_mul_cancel₀ _ hτ.ne'] at this
    linarith
  set M := B + (B₀ + m) / τ
  have M₀ : 0 ≤ M := by linarith
  have core_arithmetic_eq_lem_15176 : ∑ p ∈ good, f θ p ≤ M / ε * (ε * good.card) := by
    rw [show M / ε * (ε * good.card) = M * good.card by field_simp]
    rcases (Nat.cast_nonneg (α := ℝ) good.card).eq_or_lt with h₁ | h₁
    · rw [← h₁, Nat.cast_eq_zero.1 h₁.symm |> Finset.card_eq_zero.1]
      simp
    · rw [← div_le_iff₀ h₁]
      linarith
  have card := CoreArithmeticNs3364.card_le_of_sum_lem good (f θ) (fun p _ => h θ p) (div_nonneg M₀ hε.le)
    (by positivity) core_arithmetic_eq_lem_15176
  refine ((ConvexMeasureNs2124.card_eq_lem_258 (Q := fun p => p ∈ good → f θ p ≤ M / ε) (good.filter fun p => M / ε < f
      θ p)
    (card.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)).core_arithmetic_eq_lem_264
        hB).mono
    le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)
  gcongr
  exact PolynomialRingsNs922.card_le_of_matrix_lem_2 good
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ} (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem convex_measure_le_lem_830 (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : convexMeasureDef_764 s n C₀ j) (G : A.M.F), ConvexMeasureNs2 d 𝒮 B G (s.coreArithmeticDef_1504 a) (s.lam ^ c) → dist G (absDef_484 B.Y G) ≤ 3 *
        s.coreArithmeticDef_1504 a := by
  filter_upwards [convex_measure_le_lem_290 hA h₀ 1, zmod_le_lem_88 n (C₀ := C₀) (by omega), ArtinGaloisNs1154.hat, convex_measure_lt_lem_312 h₀,
      convex_measure_le_lem_3816 2 1,
    convex_measure_le_lem_3066 1 c, convex_measure_eventually_lem_42 1, convex_measure_eventually_lem_10 4, convex_measure_le_lem_2824 1 a, convex_measure_lt_lem_288] with s sum_ne_zero_of_abs_lem submoduleDef_50 hat IsPrimeCardLePred hl matrix_eq_zero_lem_168 hJ₁ ht convexMeasureDef_126
        ⟨_, anti, _⟩
    𝒮 j hj B G hG
  have hY := (convex_measure_iff_lem_102.1 (B.deriv_norm_eventually_lem (s.convex_measure_le_lem_1610 _ _ _) (s.convex_measure_le_lem_1610 _ _ _))).2.1
  have artinGaloisDef_670 := submoduleDef_50 _ B.Y ((Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)) hY
  have e₁ : s.coreArithmeticDef_1504 a ≤ 1 / 4 := (anti ha).trans (by rw [Sc.coreArithmeticDef_1504, pow_one, inv_eq_one_div]; gcongr)
  have hR : s.t + 1 ≤ s.lam ^ 1 := by rw [pow_one] at hl ⊢; linarith
  have hB : s.lam ^ c ≤ s.J ^ 3 := by linarith [le_self_pow₀ hJ₁ (show 3 ≠ 0 by norm_num)]
  refine convex_measure_le_lem_968 B.Y G fun g hg => ?_
  have keep : convex_measure_eq_lem_1760 g (core_arithmetic_iff_lem_206 B.Y) = core_arithmetic_iff_lem_206 B.Y := by rw [show convex_measure_eq_lem_1760 g (core_arithmetic_iff_lem_206 B.Y) = core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 g B.Y) from rfl, hg]
  have L := keep ▸ hG.lift.g (fun p => ((𝒮 p).T.convex_measure_le_lem_3974 j hj.le).eqv) (hY.1.comp fun x => (x.val :
      ℤ)) g
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((L.core_arithmetic_eq_lem_264 hG.lift).core_arithmetic_eq_lem_264 (sum_ne_zero_of_abs_lem _ _ _ _ (hG.rat.g hA g) hG.rat hR
      hB)).core_arithmetic_eventually_of_abs_lem
    (by linarith) IsPrimeCardLePred
  obtain ⟨E, hE⟩ := hat artinGaloisDef_670 p
  linarith [dist_triangle_right (A.primeDef_126 p.1 (g • G)) (A.primeDef_126 p.1 G) ((𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G j E)), h₁
      E hE,
    h₂ E hE]
omit hA h₀ in
set_option linter.unusedVariables false in
theorem logDef_16 {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (hq : 2 ≤ q) (hq' : 2 ≤ q') {y G
    z₀ u : A.M.F}
    {ϱ : ℝ≥0} {κ ε m : ℝ} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hG : G.integrable_integral_eq_of_tendsto_lem = 0) (h_step_hyp_50516 : dist y (absDef_484 B.X y) ≤ κ)
    (h_step_hyp_59642 : dist G (absDef_484 B.Y G) ≤ ε) (off : ∃ I, ConvexMeasureConeNs26 I G ∧ val_iff_lem_8 q B.val_fld_4726 ∉ I) (hz : dist z₀ (y ⊞₂ ϱ •
        G) ≤ κ)
    (pos : tensorLiouvilleDef_126 z₀ (absDef_484 B.Y G) ≤ tensorLiouvilleDef_126 u (absDef_484 B.Y G)) (hu : |u.integrable_integral_eq_of_tendsto_lem| ≤ κ) (hκ : κ ≤ 1) (hm : norm_integral_eq_of_measurable_lem y + ϱ *
        norm_integral_eq_of_measurable_lem G + 1 ≤ m) :
    norm_integral_eq_of_measurable_lem (absDef_484 B.X u) ^ 2 ≤ norm_integral_eq_of_measurable_lem y ^ 2 - (norm_integral_eq_of_measurable_lem z₀ ^ 2 - norm_integral_eq_of_measurable_lem u ^ 2) + ϱ ^ 2 * ε ^ 2 + 20 * κ * m := by
  obtain ⟨-, -, ind⟩ := convex_measure_iff_lem_102.1 (B.deriv_norm_eventually_lem hq hq')
  obtain ⟨I, hI, h_diff_on_diff_hyp_36⟩ := off
  have inf_place_fld_8 : 0 ≤ κ := (abs_nonneg _).trans hu
  have h_step_hyp_9558 : (0 : ℝ) ≤ ϱ := ϱ.2
  have mvpoly_poly_coeff_le_lem_128 := closed_abs_eq_lem_2 (X := A.M.F) B.X
  have abelianHeightsDef_244 := closed_abs_eq_lem_2 (X := A.M.F) B.Y
  have c₀ := closed_abs_eq_lem (X := A.M.F)
  set g := absDef_484 B.Y G
  have mvpolyPolyDef_312 : ConvexMeasureConeNs2 B.Y g := (convex_measure_le_of_closed_lem abelianHeightsDef_244.1 abelianHeightsDef_244.2 G).1
  have logSuppCoeffDef : tensorLiouvilleDef_126 G g = norm_integral_eq_of_measurable_lem g ^ 2 := (convex_measure_le_of_closed_lem abelianHeightsDef_244.1 abelianHeightsDef_244.2 G).2.1
  have hN : ConvexMeasureConeNs14 (absDef_484 B.X y) := convex_measure_mem_lem_406 A.prod (core_arithmetic_eq_zero_lem_502 B.X hy)
  have i₀ : tensorLiouvilleDef_126 (absDef_484 B.X y) g = 0 := by
    simpa using (convex_measure_eq_lem_7626 ind hN (x' := 0) (y := 0) (fun p _ => (convex_measure_eq_zero_lem_578 p).le)
        (by simpa using hN)
      (convex_measure_le_lem_1530 B.X y) mvpoly_poly_coeff_le_lem_128.1.zero abelianHeightsDef_244.1.zero mvpolyPolyDef_312).2.1
  have i₁ : tensorLiouvilleDef_126 (absDef_484 B.X y) G = 0 :=
    convex_measure_eq_zero_of_disjoint_lem_2 (Finset.disjoint_singleton_left.2 h_diff_on_diff_hyp_36) hN (convex_measure_prop_lem_712 (zmod_le_lem_72 q B.val_fld_4726) y) hI
  have split : norm_integral_eq_of_measurable_lem (absDef_484 B.X u) ^ 2 + norm_integral_eq_of_measurable_lem (absDef_484 B.Y u) ^ 2 ≤ norm_integral_eq_of_measurable_lem u ^ 2 + norm_integral_eq_of_measurable_lem (absDef_564 u) ^ 2 :=
    IsCoreArithmeticEqPred2 c₀.1 c₀.2 mvpoly_poly_coeff_le_lem_128.1 mvpoly_poly_coeff_le_lem_128.2 abelianHeightsDef_244.1 abelianHeightsDef_244.2 (fun v core_arithmetic_eq_lem_15176 => by
      change absDef_484 B.X v ∈ _
      rw [disjoint_abs_eq_lem_4 ind core_arithmetic_eq_lem_15176]
      exact (convex_measure_le_of_closed_lem c₀.1 c₀.2 v).1) u
  have p₀ : norm_integral_eq_of_measurable_lem (absDef_564 u) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) ((convex_measure_le_lem_900 u).trans hu) 2
  have h_eq_hyp_6718 := convex_measure_eq_zero_lem_728 g
  have d₁ := convex_measure_le_lem_66 g (y ⊞₂ ϱ • G) z₀
  have d₂ := convex_measure_le_lem_66 g (absDef_484 B.X y) y
  have d₃ := convex_measure_le_lem_3684 g y (ϱ • G)
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_500 g G, logSuppCoeffDef] at d₃
  rw [dist_comm] at d₁ d₂
  have low : (ϱ : ℝ) * norm_integral_eq_of_measurable_lem g ^ 2 - 2 * κ * norm_integral_eq_of_measurable_lem g ≤ tensorLiouvilleDef_126 u g := by
    linarith [convex_measure_eq_lem_500 g z₀, convex_measure_eq_lem_500 g (absDef_484 B.X y), mul_le_mul_of_nonneg_left hz h_eq_hyp_6718,
      mul_le_mul_of_nonneg_left h_step_hyp_50516 h_eq_hyp_6718]
  have sq : (ϱ : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem g ^ 2 - 2 * (2 * κ) * ϱ * norm_integral_eq_of_measurable_lem g ≤ norm_integral_eq_of_measurable_lem (absDef_484 B.Y u) ^ 2 :=
    core_arithmetic_le_of_closed_lem_2 abelianHeightsDef_244.1 abelianHeightsDef_244.2 mvpolyPolyDef_312 h_step_hyp_9558 (by linarith) low
  have norm_eq_zero_lem_44 : (ϱ : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem g ^ 2 = ϱ ^ 2 * norm_integral_eq_of_measurable_lem G ^ 2 - ϱ ^ 2 * dist G g ^ 2 := by
    rw [show norm_integral_eq_of_measurable_lem g ^ 2 = norm_integral_eq_of_measurable_lem G ^ 2 - dist G g ^ 2 from core_arithmetic_eq_of_closed_lem_4 abelianHeightsDef_244.1 abelianHeightsDef_244.2 G]
    ring
  have normSumDef_16 := convex_measure_le_lem_3988 y (ϱ • G)
  rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_5064] at normSumDef_16
  have h_step_hyp_7414 : tensorLiouvilleDef_126 y G ≤ κ * norm_integral_eq_of_measurable_lem G := by
    linarith [convex_measure_le_lem_66 G y (absDef_484 B.X y), convex_measure_eq_lem_500 G y, convex_measure_eq_lem_500 G (absDef_484 B.X y),
      mul_le_mul_of_nonneg_left h_step_hyp_50516 (convex_measure_eq_zero_lem_728 G)]
  have polynomial_rings_le_lem_1686 : norm_integral_eq_of_measurable_lem (y ⊞₂ ϱ • G) ≤ norm_integral_eq_of_measurable_lem y + ϱ * norm_integral_eq_of_measurable_lem G := (convex_measure_le_lem_1508 y _).trans_eq (by rw [convex_measure_eq_lem_6884])
  have core_arithmetic_le_lem_1202 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _)
    (show norm_integral_eq_of_measurable_lem z₀ ≤ norm_integral_eq_of_measurable_lem (y ⊞₂ ϱ • G) + κ by linarith [combinatorics_graph_le_lem_1850 z₀ (y ⊞₂ ϱ • G)]) 2
  have ideal_le_lem_56 : (ϱ : ℝ) * norm_integral_eq_of_measurable_lem g ≤ ϱ * norm_integral_eq_of_measurable_lem G := mul_le_mul_of_nonneg_left (core_arithmetic_le_of_closed_lem abelianHeightsDef_244.1 abelianHeightsDef_244.2 G) h_step_hyp_9558
  have m₁ : 1 ≤ m := by linarith [convex_measure_eq_zero_lem_728 y, mul_nonneg h_step_hyp_9558 (convex_measure_eq_zero_lem_728 G)]
  have t₁ : ϱ * norm_integral_eq_of_measurable_lem G ≤ m := by linarith [convex_measure_eq_zero_lem_728 y]
  nlinarith [mul_le_mul_of_nonneg_left (ideal_le_lem_56.trans t₁) inf_place_fld_8, mul_le_mul_of_nonneg_left t₁ inf_place_fld_8,
    mul_le_mul_of_nonneg_left (polynomial_rings_le_lem_1686.trans (show norm_integral_eq_of_measurable_lem y + ϱ * norm_integral_eq_of_measurable_lem G ≤ m by linarith)) inf_place_fld_8,
        mul_le_mul_of_nonneg_left (hκ.trans m₁) inf_place_fld_8,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h_step_hyp_59642 2) (sq_nonneg (ϱ : ℝ)),
    mul_le_mul_of_nonneg_left h_step_hyp_7414 (by positivity : (0 : ℝ) ≤ 2 * ϱ), mul_nonneg inf_place_fld_8
        (zero_le_one.trans m₁)]
omit hA in
private theorem inj_exists_lem_14 : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (r : ℕ) (z : Fin (s.convexMeasureDef_254 C₀ + 1) → A.M.F)
    (err : PolynomialRingsNs922 C₀ s.J → (Fin (2 * r) → Fin (s.convexMeasureDef_254 C₀ + 1)) → ℝ), (r : ℝ) * s.mvpolyPolyDef_720 16 ≤ s.lam ^ 4 →
    (∀ i, IsConvexMeasureEqPred84 (z i) (s.mvpolyPolyDef_720 16) (r * s.mvpolyPolyDef_720 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.mvpolyPolyDef_720 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (zmodDef_310 ℚ ∘ σ) ∧
      norm_integral_eq_of_measurable_lem (injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r z σ 0) ^ 2 -
        (𝔼 i, tensorLiouvilleDef_126 (z i) (injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r z σ (zmodDef_310 ℚ i))) ≤ 1 ∧
      ConvexMeasureNs2124 (s.convexMeasureDef_126 1) fun p => err p σ ≤ 1 ∧ Function.Injective (zmodDef_310 (PrimeZmodPrimeStruct p.1) ∘ σ) ∧
        ∀ v, zmodDef_310 (PrimeZmodPrimeStruct p.1) (σ v) ≠ 0 := by
  filter_upwards [convex_measure_le_lem_858 h₀, convex_measure_eventually_lem_46 100, convex_measure_lt_lem_288] with s sizes hl ⟨_, _, i₀, _⟩ r z err hr
      hz e₀ e₁
  obtain ⟨-, -, matrix_linear_mem_of_mvpoly_poly_lem_134, prim⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = s.lam⁻¹ := ⟨_, rfl⟩
  have x₀ : 0 < x := hx ▸ inv_pos.2 l₀
  have xl : ∀ k : ℕ, s.lam ^ k * x ^ k = 1 := fun k => by
    rw [hx, ← mul_pow, mul_inv_cancel₀ l₀.ne', one_pow]
  have x₁ : x ≤ 1 / 100 := by rw [hx, inv_eq_one_div]; gcongr
  have mvpolyPolyDef_720 : (s.mvpolyPolyDef_720 16 : ℝ) = x ^ 16 := by rw [hx]; exact convex_measure_eq_lem_2516 l₀.le 16
  have h_le_hyp_11124 : (r : ℝ) * x ^ 20 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg x₀.le 4)
    rw [mvpolyPolyDef_720, xl] at this
    linarith [show (r : ℝ) * x ^ 20 = r * x ^ 16 * x ^ 4 by ring]
  have sq₁ : ((r : ℝ) * x ^ 20) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h_le_hyp_11124
  have x₂ := pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 2 ≤ 10 by norm_num)
  have h_le_hyp_13808 := pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 2 ≤ 12 by norm_num)
  have matrixDef_400 : x ^ 2 ≤ x / 100 := by nlinarith
  have small : (r : ℝ) * (s.mvpolyPolyDef_720 16 : ℝ) ^ 2 ≤ x ^ 12 := by
    rw [mvpolyPolyDef_720]; nlinarith [pow_pos x₀ 12, show (r : ℝ) * (x ^ 16) ^ 2 = r * x ^ 20 * x ^ 12 by ring]
  have r₁ : (r : ℝ) ≤ r ^ 2 ∧ (r : ℝ) ^ 2 ≤ r ^ 3 := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp
    · have : (1 : ℝ) ≤ r := by exact_mod_cast h
      constructor <;> nlinarith
  have hν := card_lt_of_inj_lem (ν := zmodDef_310 ℚ) (ι := Fin (s.convexMeasureDef_254 C₀ + 1)) fun i j h =>
    Fin.ext (by simpa [zmodDef_310] using h)
  rw [Fintype.card_fin, Nat.cast_succ] at hν
  have N₀ : (0 : ℝ) < s.convexMeasureDef_254 C₀ + 1 := by positivity
  have h_step_hyp_47282 : 0 < s.mvpolyPolyDef_720 16 := by rw [← NNReal.coe_pos, mvpolyPolyDef_720]; positivity
  have lo := convex_measure_le_lem_1826 A.mass h_step_hyp_47282 hν (by rw [mul_one_div, div_le_one N₀]; exact matrix_linear_mem_of_mvpoly_poly_lem_134) hz
  have IsMvpolyPolyCardExistsPred10 := ConvexMeasureNs2096.core_arithmetic_le_lem_3548 hν (r := r)
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : (Fin (2 * r) → Fin (s.convexMeasureDef_254 C₀ + 1)) → ℝ, ∀ σ, f₀ σ =
      norm_integral_eq_of_measurable_lem (injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r z σ 0) ^ 2 -
        (𝔼 i, tensorLiouvilleDef_126 (z i) (injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r z σ (zmodDef_310 ℚ i))) +
        injDef_38 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r z σ + ConvexMeasureNs2096.schemes_curves_prop_lem_1272 (zmodDef_310 ℚ) σ := ⟨_, fun _ => rfl⟩
  have h_step_hyp_53768 : ∀ σ : Fin (2 * r) → Fin (s.convexMeasureDef_254 C₀ + 1), 0 ≤ ConvexMeasureNs2096.schemes_curves_prop_lem_1272 (zmodDef_310 ℚ) σ := fun σ => by
    unfold ConvexMeasureNs2096.schemes_curves_prop_lem_1272; split_ifs <;> norm_num
  have h_eq_hyp_2516 := fun σ => inj_le_lem_34 A.mass (ν := zmodDef_310 ℚ) (ϑ := s.mvpolyPolyDef_720 16) (r := r) (z := z) σ
  have low : ∀ σ, -((r : ℝ) * s.mvpolyPolyDef_720 16) ^ 2 ≤ f₀ σ := fun σ => by
    have : (𝔼 i, tensorLiouvilleDef_126 (z i) (injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r z σ (zmodDef_310 ℚ i))) ≤
        ((r : ℝ) * s.mvpolyPolyDef_720 16) * ((r : ℝ) * s.mvpolyPolyDef_720 16) :=
      Finset.expect_le Finset.univ_nonempty fun i _ => (le_abs_self _).trans ((abs_le_lem_606 _ _).trans
        (mul_le_mul ((hz i).2.abs_le_lem_2132 A.mass).1 (ConvexMeasureNs2096.inj_sum_le_lem_2 A.mass σ _) (convex_measure_eq_zero_lem_728 _)
            (by positivity)))
    rw [hf₀]
    nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem (injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r z σ 0)), h_eq_hyp_2516 σ, h_step_hyp_53768 σ]
  have h_le_hyp_622 : (𝔼 σ, f₀ σ) ≤ 1 / 8 := by
    simp only [hf₀, Finset.expect_add_distrib] at lo ⊢
    have : 2 * (r : ℝ) ^ 2 * (1 / (s.convexMeasureDef_254 C₀ + 1)) ≤ 1 / 40 := by
      rw [mul_one_div, div_le_iff₀ N₀]; linarith [r₁.2]
    linarith [pow_le_of_le_one x₀.le (show x ≤ 1 by linarith) (show 12 ≠ 0 by norm_num)]
  have mean : ConvexMeasureNs2124 0 fun p => (𝔼 σ, (err p σ + 2 * IsInjNeZeroPred8 (zmodDef_310 (PrimeZmodPrimeStruct p.1)) σ)) ≤ 6 * x ^ 12 :=
    ConvexMeasureNs2124.core_arithmetic_eq_lem_180 le_rfl fun p => by
    have P₀ : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
    have hP : 16 * (r : ℝ) ^ 2 ≤ (p.1 : ℕ) * x ^ 12 := by
      have := mul_le_mul_of_nonneg_right (prim p).1 (pow_nonneg x₀.le 52)
      rw [mul_assoc, xl] at this
      refine le_of_mul_le_mul_right ?_ (pow_pos x₀ 40)
      linarith [show (r : ℝ) ^ 2 * x ^ 40 = (r * x ^ 20) ^ 2 by ring]
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    refine add_le_add (e₁ p) (mul_le_mul_of_nonneg_left ((core_arithmetic_le_lem_4940 (ν := zmodDef_310 (PrimeZmodPrimeStruct p.1))
      (core_arithmetic_eq_lem_11140 (p.1 : ℕ) p.1.2.pos (by have := (prim p).2; omega)) (2 * r)).trans
      (?_ : _ ≤ x ^ 12 / 2)) zero_le_two) |>.trans (by linarith)
    rw [mul_div_assoc', div_le_div_iff₀ P₀ two_pos]
    push_cast
    linarith [r₁.1]
  obtain ⟨σ, h_step_hyp_41162, hσ⟩ := ConvexMeasureNs2124.convex_measure_exists_lem_100 f₀ (fun σ p => err p σ + 2 * IsInjNeZeroPred8 (zmodDef_310 (PrimeZmodPrimeStruct p.1)) σ) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg zero_le_two (inj_ne_zero_lem_6 σ))) h_le_hyp_622 (i₀ 1)
        (pow_pos l₀ 10)
    (by positivity) mean
  rw [show s.lam ^ 10 * (6 * x ^ 12) = 6 * x ^ 2 by linear_combination (6 * x ^ 2) * xl 10] at h_step_hyp_41162
  have good : Function.Injective (zmodDef_310 ℚ ∘ σ) := by
    by_contra h
    have : f₀ σ = 1 := by
      rw [hf₀]; simp [ConvexMeasureNs2096.inj_eq_zero_lem_30 A.mass h, ConvexMeasureNs2096.inj_eq_zero_lem_10 A.mass h, ConvexMeasureNs2096.schemes_curves_prop_lem_1272, h]
    linarith
  refine ⟨σ, good, by linarith [hf₀ σ, h_eq_hyp_2516 σ, h_step_hyp_53768 σ], hσ.mono (add_zero _).le fun p hp => ?_⟩
  have hp' : err p σ + 2 * IsInjNeZeroPred8 (zmodDef_310 (PrimeZmodPrimeStruct p.1)) σ ≤ 1 := hp.trans (by
    rw [show s.convexMeasureDef_126 1 = x by rw [hx]; exact pow_one _, div_le_one x₀, mvpolyPolyDef_720,
      div_eq_mul_one_div _ (s.lam ^ 10), show 1 / s.lam ^ 10 = x ^ 10 by
      rw [hx, inv_pow, one_div]]
    nlinarith [mul_le_of_le_one_left (sq_nonneg x) sq₁, show ((r : ℝ) * x ^ 16) ^ 2 * x ^ 10 =
      (r * x ^ 20) ^ 2 * x ^ 2 by ring])
  have := inj_ne_zero_lem_6 (ν := zmodDef_310 (PrimeZmodPrimeStruct p.1)) σ
  exact ⟨by linarith [e₀ p σ], inj_ne_zero_lem_24 (ν := zmodDef_310 (PrimeZmodPrimeStruct p.1)) (by linarith [e₀ p σ])⟩
set_option maxHeartbeats 800000 in
theorem convex_measure_eventually_lem_118 (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (j :
    ℕ), j < n →
    ∀ (B : convexMeasureDef_764 s n C₀ j) (G y : A.M.F) (R D ε : ℝ), ConvexMeasureNs2 d 𝒮 B G (s.coreArithmeticDef_1504 a) (s.lam ^ c) → MatrixLinearStateNs d 𝒮
        B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → norm_integral_eq_of_measurable_lem y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ MatrixLinearStateNs d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.coreArithmeticDef_1504
        a') ∧
      norm_integral_eq_of_measurable_lem y' ^ 2 ≤ norm_integral_eq_of_measurable_lem y ^ 2 - Ψ + s.coreArithmeticDef_1504 a' * s.lam ^ 2 ∧ ConvexMeasureNs1152 B y G (s.coreArithmeticDef_1504 a') (3 * √Ψ + 1) := by
  refine ⟨a' + 1, fun c => ?_⟩
  obtain ⟨C₁, label⟩ := ideal_mem_lem_230 hA h₀ c
  obtain ⟨C₂, proj⟩ := convex_measure_eventually_lem_98 (n := n) hA h₀ 16
  refine ⟨C₁ + C₂ + 42 + 1, ?_⟩
  filter_upwards [label, proj, inj_exists_lem_14 h₀, zmod_lt_lem_20 n h₀ a', inj_le_lem_44 hA h₀, convex_measure_le_lem_830 hA h₀
      (a' + 1) c
    (by omega), convex_measure_le_lem_858 h₀, convex_measure_eventually_lem_10 40, convex_measure_le_lem_3816 200 1, convex_measure_le_lem_3066 1 (C₁ + C₂ + 42), convex_measure_eventually_lem_42 4, convex_measure_le_lem_2824 6 a',
    convex_measure_eventually_lem_138 (a' + 1), convex_measure_eventually_lem_116 40 0 a', convex_measure_lt_lem_288] with s label proj nodes loc card_prod_le_lem_2 sum_ne_zero_of_abs_lem sizes ht
        hl matrix_eq_zero_lem_168 h_step_hyp_6854 hti one hE
    ⟨e₀, anti, i₀, h_step_hyp_62962⟩ 𝒮 j hj B G y R D ε hG hy hR hD hε hny
  rw [pow_one] at hl
  have l₀ : 0 < s.lam := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = s.lam⁻¹ := ⟨_, rfl⟩
  have x₀ : 0 < x := hx ▸ inv_pos.2 l₀
  have xl : x * s.lam = 1 := by rw [hx, inv_mul_cancel₀ l₀.ne']
  have idealDef_134 : ∀ k, s.convexMeasureDef_126 k = x ^ k := fun k => by rw [hx]; rfl
  have x₈ : x ≤ 1 / 8000 := by
    linarith [mul_le_mul_of_nonneg_left (show 8000 ≤ s.lam by linarith) x₀.le]
  have x₁ : ∀ k, k ≠ 0 → x ^ k ≤ x := fun k => pow_le_of_le_one x₀.le (by linarith)
  have x₃ : x ^ 16 ≤ x ^ 2 / 8000 := by
    linarith [pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 3 ≤ 16 by norm_num),
      mul_le_mul_of_nonneg_right x₈ (sq_nonneg x)]
  have matrixDef_400 := mul_le_mul_of_nonneg_left x₈ x₀.le
  have h_step_hyp_12106 : 40 * s.coreArithmeticDef_1504 (a' + 1) ≤ s.coreArithmeticDef_1504 a' := by simpa using hE
  have h_eq_hyp_8128 := mul_le_mul_of_nonneg_right hti l₀.le
  rw [idealDef_134, pow_one, mul_assoc, xl] at h_eq_hyp_8128
  have tensorPower : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ (by linarith) h
  have lt : 160 ≤ s.lam * s.t := by nlinarith
  have h_le_hyp_1872 : (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam : ℝ) ≤ 2 * s.lam := convex_measure_le_lem_2288 l₀.le (by linarith)
  have t₁ : s.convexMeasureDef_126 1 ≤ 1 / 8000 := by rw [idealDef_134, pow_one]; exact x₈
  have h_eq_hyp_2658 : s.convexMeasureDef_126 16 ≤ s.convexMeasureDef_126 1 := h_step_hyp_62962 (by norm_num)
  have h_le_hyp_3774 : s.convexMeasureDef_126 21 ≤ s.convexMeasureDef_126 1 := h_step_hyp_62962 (by norm_num)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have h_le_hyp_194 : (r : ℝ) * s.mvpolyPolyDef_720 16 ≤ s.lam ^ 4 := by
    have : s.lam ^ 3 * 5 ≤ s.lam ^ 4 := by
      rw [show s.lam ^ 4 = s.lam ^ 3 * s.lam by ring]; gcongr; linarith
    nlinarith [hz.high, one_le_pow₀ (n := 3) (show 1 ≤ s.lam by linarith), tensorPower (show 2 ≤ 3
        by norm_num)]
  obtain ⟨b, hb, tac_step_4⟩ := (hy.shadow.core_arithmetic_eq_lem_264 hG.lift).core_arithmetic_eq_lem_264 hz.red
  have pick : ∀ p : PolynomialRingsNs922 C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (e : (Fin (2 * r) → Fin (s.convexMeasureDef_254 C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ e σ) ∧ (𝔼 σ, e σ) ≤ 5 * r * (s.mvpolyPolyDef_720 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ b →
      ConvexMeasureExactNs u (R + 2 * s.lam * s.t) ∧ PolynomialRingsNs1658 (𝒮 p).T j (ε * s.lam + s.coreArithmeticDef_1504 a' * s.lam) (IsConvexMeasureIffPred24 B.X (absDef_484
          B.X u)) ∧
        ∀ σ, Function.Injective (zmodDef_310 (PrimeZmodPrimeStruct p.1) ∘ σ) →
          dist (injDef_116 (A.res p.1).mass (zmodDef_310 _) (s.mvpolyPolyDef_720 16) r (fun i => B.g (i + 1) • A.primeDef_126 p.1 z₀)
              σ 0)
            ((𝒮 p).convexMeasureDef_4 u) ≤ √(e σ) + (ε * s.lam + convexMeasureDef_912 s.IsConvexMeasureLePred s.lam * s.coreArithmeticDef_1504 (a' + 1) + 3 * s.convexMeasureDef_126 16) +
                1) := fun p => by
    by_cases hp : p.1.1 ∈ b
    · exact ⟨0, 0, fun _ => le_rfl,
        by simp only [Pi.zero_apply, Finset.expect_const_zero]; positivity,
        fun h => (h hp).elim⟩
    obtain ⟨⟨⟨yo, sh, polynomial_rings_eq_lem_3886, d⟩, lift⟩, red⟩ := tac_step_4 p hp
    have n₁ := combinatorics_graph_le_lem_1850 ((𝒮 p).convexMeasureDef_4 (yo B.X)) (A.primeDef_126 p.1 y)
    rw [((𝒮 p).convex_measure_eq_zero_lem_978 _).2, (convex_measure_eq_lem_1674 p.1 y).2, dist_comm] at n₁
    obtain ⟨u, e, e₀, e₁, h⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + convexMeasureDef_912 s.IsConvexMeasureLePred s.lam * s.coreArithmeticDef_1504 (a' + 1) + 3 * s.convexMeasureDef_126 16) r _ sh polynomial_rings_eq_lem_3886
      (by nlinarith [mul_le_mul_of_nonneg_right hε l₀.le,
            mul_nonneg (sub_nonneg.2 ht) (mul_nonneg (by linarith : (0 : ℝ) ≤ s.t) l₀.le)])
      hz.low h_le_hyp_194 ((convex_measure_prop_lem_1016 p.1).2 hz.IsConvexMeasureLePred64) fun E hE => by
        rw [ConvexMeasureIncNs.convex_measure_eq_lem_510, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566]
        have box := convex_measure_eq_lem_7224 (A.primeDef_126 p.1 y) (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • A.primeDef_126 p.1 G) ((𝒮 p).convexMeasureDef_4 (yo B.X))
          (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • (𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G j E))
        rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem] at box
        exact ((dist_triangle _ _ _).trans (add_le_add red (box.trans (add_le_add d
          (mul_le_mul_of_nonneg_left (lift E hE) (NNReal.coe_nonneg _)))))).trans_eq (by ring)
    exact ⟨u, e, e₀, e₁, fun _ => h⟩
  choose u err h_step_hyp_3376 e₁' sh using pick
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err h_le_hyp_194 (fun i => (convex_measure_prop_lem_1528
      _).2 hz.IsConvexMeasureLePred64)
    h_step_hyp_3376 e₁'
  have hC₁ := tensorPower (show C₁ ≤ C₁ + C₂ + 42 by omega)
  have h₄₂ := tensorPower (show 42 ≤ C₁ + C₂ + 42 by omega)
  obtain ⟨fin, h_step_hyp_40714, fib⟩ := card_prod_le_lem_2 r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.IsConvexMeasureLePred64 h_le_hyp_194
      (by nlinarith [hz.ht]) inj
  have h_step_hyp_47282 : 0 < s.mvpolyPolyDef_720 16 := by rw [← NNReal.coe_pos, convex_measure_eq_lem_2516 l₀.le]; exact i₀ 16
  have h_eq_hyp_8354 := convex_measure_eq_of_inj_lem_36 A.mass (z := fun i : Fin (s.convexMeasureDef_254 C₀ + 1) => B.g (i + 1) • z₀) h_step_hyp_47282 inj z₀
      hz.IsConvexMeasureLePred64
    (fun i a => by
      have e := congrArg FilteredRingGrading.integrable_integral_eq_of_tendsto_lem (core_arithmetic_eq_lem_21240 (B.g (i + 1)) z₀ a)
      rwa [ConvexMeasureNs210.convex_measure_eq_lem_14 (y := FilteredRingGrading.propIndicator (z₀.step a)), ConvexMeasureNs210.convex_measure_eq_lem_6816, FilteredRingGrading.convex_measure_eq_lem_3758,
          FilteredRingGrading.convex_measure_eq_lem_3758] at e) 0
  have hpos := convex_measure_le_of_inj_lem_2 A.mass (z := fun i : Fin (s.convexMeasureDef_254 C₀ + 1) => B.g (i + 1) • z₀) h_step_hyp_47282 inj z₀ (absDef_484
      B.Y G)
    hz.IsConvexMeasureLePred64 (fun i a => by conv_lhs => rw [core_arithmetic_eq_lem_21240, ← convex_measure_le_lem_1530 B.Y G _ (B.mvpolyPolyDef_312 (i + 1)), convex_measure_eq_lem_3466]) 0
  have core_arithmetic_eq_lem_15176 := IsRat.matrix_linear_eq_lem_3254 hA fin (convex_measure_eq_lem_3816 A.mass σ 0)
  have h_eq_hyp_3796 := core_arithmetic_prop_lem_2522 (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r (fun i : Fin (s.convexMeasureDef_254 C₀ + 1) => B.g (i + 1)) z₀ σ
  dsimp only at h_eq_hyp_3796
  set ξ := injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r (fun i : Fin (s.convexMeasureDef_254 C₀ + 1) => B.g (i + 1) • z₀) σ
  have m₀ : |(ξ 0).integrable_integral_eq_of_tendsto_lem| ≤ 2 * s.convexMeasureDef_126 16 := by rw [h_eq_hyp_8354]; exact hz.mean
  have nu : norm_integral_eq_of_measurable_lem (ξ 0) ≤ s.lam ^ 4 := (ConvexMeasureNs2096.inj_sum_le_lem_2 A.mass σ 0).trans h_le_hyp_194
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = 𝔼 i : Fin (s.convexMeasureDef_254 C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (zmodDef_310 ℚ i)) ^ 2 :=
      ⟨_, rfl⟩
  obtain ⟨w, hw, h_ideal_mem_hyp_12, hwP⟩ := proj 𝒮 B.X _ _ _ u
    (convex_measure_iff_lem_102.1 (B.deriv_norm_eventually_lem (s.convex_measure_le_lem_1610 _ _ _) (s.convex_measure_le_lem_1610 _ _ _))).1.1 core_arithmetic_eq_lem_15176 (by
      have : s.lam ^ 4 * 2 ≤ s.lam ^ 5 := by
        rw [show s.lam ^ 5 = s.lam ^ 4 * s.lam by ring]; gcongr; linarith
      linarith [tensorPower (show 5 ≤ 16 by norm_num), one_le_pow₀ (n := 4) (show 1 ≤ s.lam by linarith)])
    (by nlinarith [hz.ht])
  refine ⟨w, Ψ, hΨ ▸ Finset.expect_nonneg fun i _ => sq_nonneg _, ⟨hw.mono (by linarith [hz.high])
      ?_,
    (CoreArithmeticNs176.convex_measure_le_lem_2912 ((closed_abs_eq_lem_2 B.X).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 B.X).2) w (convex_measure_le_lem_1530 B.X _)).trans
      (h_ideal_mem_hyp_12.trans (h_step_hyp_62962 (by norm_num))), ?_⟩, ?_, ?_⟩
  · linarith [hz.ht, tensorPower (show C₂ ≤ C₁ + C₂ + 42 by omega), pow_succ s.lam (C₁ + C₂ + 42),
      mul_le_mul_of_nonneg_left (show 3 ≤ s.lam by linarith) (pow_nonneg l₀.le (C₁ + C₂ + 42))]
  · refine ((ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ⟨b, hb, sh⟩ hwP).core_arithmetic_eq_lem_264 (good.core_arithmetic_eq_lem_264 fib)).mono (by linarith [e₀ a']) fun p hp => ?_
    obtain ⟨⟨⟨polynomial_rings_eq_lem_3886, matrix_linear_exists_lem_1506, sum_ne_zero_of_abs_lem⟩, hw'⟩, ⟨h_step_hyp_31080, h_step_hyp_28704, nz⟩, h_step_hyp_42176⟩ := hp
    have convexMeasureDef_652 : IsConvexMeasureIffPred24 B.X (absDef_484 B.X (u p)) B.X = absDef_484 B.X (u p) := by
      unfold IsConvexMeasureIffPred24
      split_ifs with h
      exacts [convex_measure_le_lem_1530 B.X (u p) _ h.choose_spec, rfl]
    refine ⟨IsConvexMeasureIffPred24 B.X (absDef_484 B.X (u p)), by rw [add_mul]; exact matrix_linear_exists_lem_1506,
      by rw [convexMeasureDef_652]; exact (ConvexMeasureExactNs.absDef_484 B.X polynomial_rings_eq_lem_3886).mono (by nlinarith), ?_⟩
    rw [convexMeasureDef_652]
    have d₂ := h_step_hyp_42176 h_step_hyp_28704 0 fun v h => nz v (by rw [← h, Nat.cast_zero])
    simp only [Nat.cast_zero] at d₂
    have := (dist_triangle4 _ _ _ _).trans (add_le_add_three ((convex_measure_le_lem_2554 p.1 (ξ 0).matrix_linear_eq_lem_3254 (ξ 0)).trans
      ((abs_le_lem_2408 _).trans_le m₀)) d₂ (sum_ne_zero_of_abs_lem σ h_step_hyp_28704))
    linarith [Real.sqrt_le_one.mpr h_step_hyp_31080, mul_le_mul_of_nonneg_right h_le_hyp_1872 (e₀ (a' + 1)).le,
      mul_le_mul_of_nonneg_left h_step_hyp_12106 l₀.le]
  ·
    have h_le_hyp_672 := (hG.rat.range.abs_le_lem_2132 A.mass).1
    have tensorLiouvilleDef_76 := logDef_16 B (s.convex_measure_le_lem_1610 _ _ _) (s.convex_measure_le_lem_1610 _ _ _) hy.rat.mean hG.rat.mean hy.prop_fld_452
      (sum_ne_zero_of_abs_lem 𝒮 j hj B G hG) hG.off (hz.sum_ne_zero_of_abs_lem.trans (by rw [idealDef_134, idealDef_134]; linarith [sq_nonneg x])) hpos
      (by rw [h_eq_hyp_8354, idealDef_134]; exact hz.mean.trans (by rw [idealDef_134]; linarith [sq_nonneg x]))
          (by rw [idealDef_134]; linarith) le_rfl
    have h_eq_hyp_4662 : norm_integral_eq_of_measurable_lem w ≤ norm_integral_eq_of_measurable_lem (absDef_484 B.X (ξ 0)) + 3 * s.convexMeasureDef_126 16 := by
      linarith [combinatorics_graph_le_lem_1850 w (absDef_484 B.X (ξ 0)), dist_triangle w (absDef_484 B.X (ξ 0).matrix_linear_eq_lem_3254) (absDef_484 B.X (ξ
          0)),
        (core_arithmetic_le_lem_4532 B.X (ξ 0).matrix_linear_eq_lem_3254 (ξ 0)).trans_eq (abs_le_lem_2408 (ξ 0))]
    have prop_fld_2348 : norm_integral_eq_of_measurable_lem (absDef_484 B.X (ξ 0)) ≤ s.lam ^ 4 := (core_arithmetic_le_of_closed_lem (closed_abs_eq_lem_2 B.X).1 (closed_abs_eq_lem_2 B.X).2
        _).trans nu
    have T₁ := mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) h_le_hyp_1872 2)
      (show (3 * s.coreArithmeticDef_1504 (a' + 1)) ^ 2 ≤ s.coreArithmeticDef_1504 (a' + 1) / 4 by
        nlinarith [e₀ (a' + 1), anti (Nat.zero_le a'), show s.coreArithmeticDef_1504 0 = 1 from pow_zero _]) (sq_nonneg
            _) (by positivity)
    have m₁ : norm_integral_eq_of_measurable_lem y + convexMeasureDef_912 s.IsConvexMeasureLePred s.lam * norm_integral_eq_of_measurable_lem G + 1 ≤ 4 * s.t * s.lam + 2 * s.lam + 1 := by
      linarith [mul_le_mul h_le_hyp_1872 h_le_hyp_672 (convex_measure_eq_zero_lem_728 G) (by linarith : (0 : ℝ) ≤ 2 * s.lam)]
    have T₂ : 20 * s.convexMeasureDef_126 2 * (norm_integral_eq_of_measurable_lem y + convexMeasureDef_912 s.IsConvexMeasureLePred s.lam * norm_integral_eq_of_measurable_lem G + 1) ≤ 1 := by
      rw [idealDef_134]
      have e : x ^ 2 * (4 * s.t * s.lam + 2 * s.lam + 1) = 4 * (x * s.t) + 2 * x + x ^ 2 := by
        linear_combination (4 * s.t * x + 2 * x) * xl
      linarith [mul_le_mul_of_nonneg_left m₁ (sq_nonneg x), mul_le_mul_of_nonneg_left hl x₀.le]
    have T₃ : s.convexMeasureDef_126 16 * norm_integral_eq_of_measurable_lem (absDef_484 B.X (ξ 0)) ≤ 1 / 6 := by
      have := mul_le_mul_of_nonneg_left prop_fld_2348 (pow_nonneg x₀.le 16)
      rw [show x ^ 16 * s.lam ^ 4 = x ^ 12 * (x * s.lam) ^ 4 by ring, xl, one_pow, mul_one, ← idealDef_134]
          at this
      linarith [x₁ 12 (by norm_num)]
    have h_le_hyp_3978 := mul_le_mul one (show 1 ≤ s.lam by linarith) zero_le_one (by linarith)
    have h_le_hyp_13242 : s.convexMeasureDef_126 16 ^ 2 ≤ 1 := pow_le_one₀ (by rw [idealDef_134]; positivity) (by linarith)
    linarith [pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) h_eq_hyp_4662 2, mul_le_mul_of_nonneg_right h_step_hyp_12106 (sq_nonneg
        s.lam),
      show Ψ ≤ norm_integral_eq_of_measurable_lem z₀ ^ 2 - norm_integral_eq_of_measurable_lem (ξ 0) ^ 2 + 2 by rw [hΨ, h_eq_hyp_3796]; linarith [Q₁]]
  · refine (hz.red.core_arithmetic_eq_lem_264 (good.core_arithmetic_eq_lem_264 fib)).mono (by linarith [e₀ a']) fun p hp => ?_
    obtain ⟨red, ⟨-, h_step_hyp_28704, -⟩, h_step_hyp_42176⟩ := hp
    obtain ⟨card_le_of_mvpoly_poly_lem_20, -, -, prim⟩ := sizes r h_le_hyp_194
    have := core_arithmetic_le_of_prime_lem_26 p.1 (k := 2 * r) ((Nat.cast_le (α := ℝ)).1 (by
      push_cast; linarith [(prim p).1, tensorPower (show 20 ≤ 52 by norm_num)])) (prim p).2 B.g_add z₀ ξ _
      (zmodDef_310 (PrimeZmodPrimeStruct p.1) ∘ σ) (h_step_hyp_42176 h_step_hyp_28704)
    rw [← hΨ] at this
    refine (dist_triangle4 _ (B.g p.1 • A.primeDef_126 p.1 z₀) (A.primeDef_126 p.1 z₀) _).trans ?_
    rw [_root_.dist_smul, dist_comm _ (A.primeDef_126 p.1 z₀)]
    linarith
end PlacedTensorLiouville.MatrixLinearNs370
