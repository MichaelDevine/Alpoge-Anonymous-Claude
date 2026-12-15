module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart12
import Proofs.CoreArithmetic.CoreArithmeticNs3364CardLeSum
import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs24ArtinGaloisNs38Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs24

theorem ConvexMeasureNs2124.convex_measure_exists_lem_100 {C₀ : ℕ} {J ε ε' : ℝ} {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → PolynomialRingsNs922 C₀ J → ℝ)
    {m B₀ B τ : ℝ} (h₀ : ∀ θ, -m ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 < ε) (hτ : 0 < τ)
    (hB0 : 0 ≤ B) (hB : ConvexMeasureNs2124 ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ B₀ + τ * B ∧ ConvexMeasureNs2124 (ε + ε') fun p => f θ p ≤ (B + (B₀ + m) / τ) / ε := by
  classical
  have := Fintype.ofFinite (PolynomialRingsNs922 C₀ J)
  set good : Finset (PolynomialRingsNs922 C₀ J) := Finset.univ.filter fun p => (𝔼 θ, f θ p) ≤ B
  let F : Θ → ℝ := fun θ => 𝔼 p ∈ good, f θ p
  have F₀ : ∀ θ, 0 ≤ F θ := fun θ => Finset.expect_nonneg fun p _ => h θ p
  have mean : (𝔼 θ, F θ) ≤ B := by
    rw [Finset.expect_comm]
    rcases good.eq_empty_or_nonempty with hg | hg
    · simpa [hg] using hB0
    · exact Finset.expect_le hg fun p hp => (Finset.mem_filter.1 hp).2
  have both : (𝔼 θ, (f₀ θ + τ * F θ)) ≤ B₀ + τ * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    gcongr
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty both
  refine ⟨θ, by linarith [mul_nonneg hτ.le (F₀ θ)], ?_⟩
  have small : F θ ≤ B + (B₀ + m) / τ := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hτ]
    linarith [h₀ θ]
  have card : ((good.filter fun p => (B + (B₀ + m) / τ) / ε < f θ p).card : ℝ) ≤ ε * good.card := by
    refine CoreArithmeticNs3364.card_le_of_sum_lem _ _ (fun p _ => h θ p) (div_nonneg ((F₀ θ).trans small) hε.le) (by positivity) ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hε.ne', ← Finset.card_mul_expect, mul_comm]
    exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)
  have core_arithmetic_le_lem_1036 : ConvexMeasureNs2124 ε fun p => p ∈ good → f θ p ≤ (B + (B₀ + m) / τ) / ε := by
    refine card_eq_lem_258 _ (card.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)
    gcongr
    exact PolynomialRingsNs922.card_le_of_matrix_lem_2 good
  exact (core_arithmetic_le_lem_1036.core_arithmetic_eq_lem_264 hB).mono le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ} (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem convex_measure_le_lem_830 (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : convexMeasureDef_764 s n C₀ j) (G : A.M.F), ConvexMeasureNs2 d 𝒮 B G (s.coreArithmeticDef_1504 a) (s.lam ^ c) → dist G (absDef_484 B.Y G) ≤ 3 * s.coreArithmeticDef_1504 a := by
  filter_upwards [convex_measure_le_lem_290 hA h₀ 1, zmod_le_lem_88 n (le_trans (by norm_num) h₀), ArtinGaloisNs1154.hat, convex_measure_lt_lem_312 h₀, convex_measure_le_lem_2824 1 a,
    convex_measure_lt_lem_288, convex_measure_eventually_lem_10 4, convex_measure_le_lem_3816 2 1, convex_measure_le_lem_3066 1 c, convex_measure_eventually_lem_42 1] with s hd submoduleDef_50 hat hP convexMeasureDef_126 coreArithmeticDef_1504 ht hl matrix_eq_zero_lem_168 hJ₁ 𝒮 j hj B G hG
  have size : s.ArtinGaloisStruct12 n C₀ ≤ s.matrix_linear_le_lem_4 n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have deriv_norm_eventually_lem : MatrixLinearNs1134 B.Y := (convex_measure_iff_lem_102.1 (B.deriv_norm_eventually_lem (s.convex_measure_le_lem_1610 ..) (s.convex_measure_le_lem_1610 ..))).2.1
  have h_eq_hyp_9430 := submoduleDef_50 _ B.Y size deriv_norm_eventually_lem
  refine convex_measure_le_lem_968 B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.convex_measure_le_lem_3974 j hj.le).eqv) h_eq_hyp_9430.1 g
  rw [show convex_measure_eq_lem_1760 g (core_arithmetic_iff_lem_206 B.Y) = core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have abelian_heights_le_lem_242 : s.coreArithmeticDef_1504 a ≤ 1 / 4 := (coreArithmeticDef_1504.2.1 ha).trans (by rw [Sc.coreArithmeticDef_1504, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.core_arithmetic_eq_lem_264 hG.lift).core_arithmetic_eq_lem_264 read).core_arithmetic_eventually_of_abs_lem (by linarith) hP
  obtain ⟨E, hE⟩ := hat h_eq_hyp_9430 p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.primeDef_126 p.1 (g • G)) (A.primeDef_126 p.1 G) ((𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G j E))]
omit hA h₀ in
set_option linter.unusedVariables false in
theorem logDef_16 {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (hq : 2 ≤ q) (hq' : 2 ≤ q') {y G z₀ u : A.M.F}
    {ϱ : ℝ≥0} {κ ε m : ℝ} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hG : G.integrable_integral_eq_of_tendsto_lem = 0) (h_step_hyp_50516 : dist y (absDef_484 B.X y) ≤ κ)
    (h_step_hyp_59642 : dist G (absDef_484 B.Y G) ≤ ε) (off : ∃ I, ConvexMeasureConeNs26 I G ∧ val_iff_lem_8 q B.val_fld_4726 ∉ I) (hz : dist z₀ (y ⊞₂ ϱ • G) ≤ κ)
    (pos : tensorLiouvilleDef_126 z₀ (absDef_484 B.Y G) ≤ tensorLiouvilleDef_126 u (absDef_484 B.Y G)) (hu : |u.integrable_integral_eq_of_tendsto_lem| ≤ κ) (hκ : κ ≤ 1) (hm : norm_integral_eq_of_measurable_lem y + ϱ * norm_integral_eq_of_measurable_lem G + 1 ≤ m) :
    norm_integral_eq_of_measurable_lem (absDef_484 B.X u) ^ 2 ≤ norm_integral_eq_of_measurable_lem y ^ 2 - (norm_integral_eq_of_measurable_lem z₀ ^ 2 - norm_integral_eq_of_measurable_lem u ^ 2) + ϱ ^ 2 * ε ^ 2 + 20 * κ * m := by
  have indep : Indep B.X B.Y := (convex_measure_iff_lem_102.1 (B.deriv_norm_eventually_lem hq hq')).2.2
  have inf_place_fld_8 : 0 ≤ κ := dist_nonneg.trans hz
  have h_step_hyp_9558 : (0 : ℝ) ≤ ϱ := ϱ.2
  obtain ⟨mvpoly_poly_coeff_le_lem_128, h_step_hyp_52436⟩ := closed_abs_eq_lem_2 (X := A.M.F) B.X
  obtain ⟨abelianHeightsDef_244, h_step_hyp_6378⟩ := closed_abs_eq_lem_2 (X := A.M.F) B.Y
  have matrix_linear_eq_zero_lem_1342 : ∀ x : A.M.F, tensorLiouvilleDef_126 x (absDef_484 B.X y) = 0 → |tensorLiouvilleDef_126 x y| ≤ norm_integral_eq_of_measurable_lem x * κ := fun x hx => by
    simpa [hx] using (abs_le_lem_896 x y (absDef_484 B.X y)).trans (mul_le_mul_of_nonneg_left h_step_hyp_50516 (convex_measure_eq_zero_lem_728 x))
  have h_mem_hyp_4320 : |tensorLiouvilleDef_126 G y| ≤ norm_integral_eq_of_measurable_lem G * κ := by
    obtain ⟨I, hI, hX⟩ := off
    exact matrix_linear_eq_zero_lem_1342 G (convex_measure_eq_zero_of_disjoint_lem_2 (Finset.disjoint_singleton_right.2 hX) (convex_measure_eq_lem_3976 hG) hI
      (convex_measure_prop_lem_712 (zmod_le_lem_72 q B.val_fld_4726) y))
  have h_eq_hyp_1066 := matrix_linear_eq_zero_lem_1342 _ (convex_measure_eq_zero_lem_192 indep.symm (convex_measure_eq_lem_3976 (core_arithmetic_eq_zero_lem_502 B.Y hG)) (convex_measure_le_lem_1530 _ _) (convex_measure_le_lem_1530 _ _))
  have norm_eq_zero_lem_44 : norm_integral_eq_of_measurable_lem (absDef_484 B.Y G) ^ 2 = norm_integral_eq_of_measurable_lem G ^ 2 - dist G (absDef_484 B.Y G) ^ 2 := core_arithmetic_eq_of_closed_lem_4 abelianHeightsDef_244 h_step_hyp_6378 G
  have short : norm_integral_eq_of_measurable_lem (absDef_484 B.Y G) ≤ norm_integral_eq_of_measurable_lem G := core_arithmetic_le_of_closed_lem abelianHeightsDef_244 h_step_hyp_6378 G
  have low : ϱ * norm_integral_eq_of_measurable_lem (absDef_484 B.Y G) ^ 2 - 2 * κ * norm_integral_eq_of_measurable_lem (absDef_484 B.Y G) ≤ tensorLiouvilleDef_126 u (absDef_484 B.Y G) := by
    have self : tensorLiouvilleDef_126 G (absDef_484 B.Y G) = norm_integral_eq_of_measurable_lem (absDef_484 B.Y G) ^ 2 := (convex_measure_le_of_closed_lem abelianHeightsDef_244 h_step_hyp_6378 G).2.1
    have box := convex_measure_le_lem_3684 (absDef_484 B.Y G) y (ϱ • G)
    have IsSumZmodLePred8 := (convex_measure_le_lem_66 (absDef_484 B.Y G) (y ⊞₂ ϱ • G) z₀).trans
      (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hz) (convex_measure_eq_zero_lem_728 _))
    rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_500 _ G, self] at box
    rw [convex_measure_eq_lem_500 _ z₀] at IsSumZmodLePred8
    linarith [(abs_le.1 h_eq_hyp_1066).1]
  have IsConvexMeasureExistsPred106 : _ ≤ norm_integral_eq_of_measurable_lem (absDef_484 B.Y u) ^ 2 := core_arithmetic_le_of_closed_lem_2 abelianHeightsDef_244 h_step_hyp_6378 (convex_measure_le_lem_1530 B.Y G) h_step_hyp_9558 (by positivity) low
  have split : norm_integral_eq_of_measurable_lem (absDef_484 B.X u) ^ 2 + norm_integral_eq_of_measurable_lem (absDef_484 B.Y u) ^ 2 ≤ norm_integral_eq_of_measurable_lem u ^ 2 + norm_integral_eq_of_measurable_lem (absDef_564 u) ^ 2 :=
    IsCoreArithmeticEqPred2 closed_abs_eq_lem.1 closed_abs_eq_lem.2 mvpoly_poly_coeff_le_lem_128 h_step_hyp_52436 abelianHeightsDef_244 h_step_hyp_6378 (fun x hx => by
      rw [show CoreArithmeticNs176.proj _ x = absDef_564 x from disjoint_abs_eq_lem_4 indep hx]
      exact (convex_measure_le_of_closed_lem closed_abs_eq_lem.1 closed_abs_eq_lem.2 x).1) u
  have inv : norm_integral_eq_of_measurable_lem (absDef_564 u) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) ((convex_measure_le_lem_900 u).trans hu) 2
  have h_eq_hyp_2142 := convex_measure_le_lem_3988 y (ϱ • G)
  have h_eq_hyp_2106 := convex_measure_le_lem_1508 y (ϱ • G)
  rw [convex_measure_eq_lem_6884] at h_eq_hyp_2142 h_eq_hyp_2106
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_500 y] at h_eq_hyp_2142
  have up : norm_integral_eq_of_measurable_lem z₀ ^ 2 ≤ (norm_integral_eq_of_measurable_lem (y ⊞₂ ϱ • G) + κ) ^ 2 :=
    pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) ((combinatorics_graph_le_lem_1850 _ _).trans (add_le_add_right hz _)) 2
  have hε : dist G (absDef_484 B.Y G) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ dist_nonneg h_step_hyp_59642 2
  have y₀ := convex_measure_eq_zero_lem_728 y
  have G₀ : 0 ≤ ϱ * norm_integral_eq_of_measurable_lem G := mul_nonneg h_step_hyp_9558 (convex_measure_eq_zero_lem_728 G)
  have e₁ : κ * (ϱ * norm_integral_eq_of_measurable_lem (absDef_484 B.Y G)) ≤ κ * m := by gcongr; nlinarith
  have e₂ : κ * norm_integral_eq_of_measurable_lem (y ⊞₂ ϱ • G) ≤ κ * m := by gcongr; linarith
  have e₃ : ϱ * tensorLiouvilleDef_126 G y ≤ κ * m := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 h_mem_hyp_4320).2 h_step_hyp_9558
    have : κ * (ϱ * norm_integral_eq_of_measurable_lem G) ≤ κ * m := by gcongr; linarith
    linarith
  have e₄ : κ * κ ≤ κ * m := by gcongr; linarith
  have e₅ := mul_le_mul_of_nonneg_left hε (sq_nonneg (ϱ : ℝ))
  have e₆ : 0 ≤ κ * m := le_trans (mul_self_nonneg κ) e₄
  rw [norm_eq_zero_lem_44] at IsConvexMeasureExistsPred106
  linarith
omit hA in
private theorem inj_exists_lem_14 : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (r : ℕ) (z : Fin (s.convexMeasureDef_254 C₀ + 1) → A.M.F)
    (err : PolynomialRingsNs922 C₀ s.J → (Fin (2 * r) → Fin (s.convexMeasureDef_254 C₀ + 1)) → ℝ), (r : ℝ) * s.mvpolyPolyDef_720 16 ≤ s.lam ^ 4 →
    (∀ i, IsConvexMeasureEqPred84 (z i) (s.mvpolyPolyDef_720 16) (r * s.mvpolyPolyDef_720 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.mvpolyPolyDef_720 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (zmodDef_310 ℚ ∘ σ) ∧
      norm_integral_eq_of_measurable_lem (injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r z σ 0) ^ 2 -
        (𝔼 i, tensorLiouvilleDef_126 (z i) (injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r z σ (zmodDef_310 ℚ i))) ≤ 1 ∧
      ConvexMeasureNs2124 (s.convexMeasureDef_126 1) fun p => err p σ ≤ 1 ∧ Function.Injective (zmodDef_310 (PrimeZmodPrimeStruct p.1) ∘ σ) ∧
        ∀ v, zmodDef_310 (PrimeZmodPrimeStruct p.1) (σ v) ≠ 0 := by
  filter_upwards [convex_measure_le_lem_858 h₀, convex_measure_eventually_lem_46 11, convex_measure_lt_lem_312 h₀, convex_measure_lt_lem_288] with s sizes hl hP anti r z err hr hz e₀ e₁
  obtain ⟨count, -, many, prime⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have pos : 0 < s.mvpolyPolyDef_720 16 := by rw [← NNReal.coe_pos, convex_measure_eq_lem_2516 l₀.le]; exact anti.2.2.1 16
  have inj : Function.Injective (zmodDef_310 ℚ : Fin (s.convexMeasureDef_254 C₀ + 1) → ℚ) := fun i i' e =>
    Fin.ext (Nat.succ_injective (Nat.cast_injective e))
  have IsConvexMeasureLePred64 : 5 * r * (s.mvpolyPolyDef_720 16 : ℝ) ^ 2 ≤ 5 * s.convexMeasureDef_126 12 :=
    calc 5 * r * (s.mvpolyPolyDef_720 16 : ℝ) ^ 2 = 5 * (s.mvpolyPolyDef_720 16 * (r * s.mvpolyPolyDef_720 16)) := by ring
      _ ≤ 5 * (s.mvpolyPolyDef_720 16 * s.lam ^ 4) := by gcongr
      _ = 5 * s.convexMeasureDef_126 12 := by rw [convex_measure_eq_lem_2516 l₀.le, core_arithmetic_le_lem_4428 l₀ 12 4]
  have convex_measure_eq_lem_6174 := (convex_measure_le_lem_1826 A.mass pos (card_lt_of_inj_lem inj) (by
    rw [Fintype.card_fin, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast many) hz).trans IsConvexMeasureLePred64
  have low : ∀ σ, -s.lam ^ 8 ≤ norm_integral_eq_of_measurable_lem (injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r z σ 0) ^ 2 -
      (𝔼 i, tensorLiouvilleDef_126 (z i) (injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r z σ (zmodDef_310 ℚ i))) +
      injDef_38 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r z σ := fun σ => by
    have : (𝔼 i, tensorLiouvilleDef_126 (z i) (injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r z σ (zmodDef_310 ℚ i))) ≤ s.lam ^ 4 * s.lam ^ 4 :=
      Finset.expect_le Finset.univ_nonempty fun i _ => ((le_abs_self _).trans (abs_le_lem_606 _ _)).trans
        (mul_le_mul (((hz i).2.abs_le_lem_2132 A.mass).1.trans hr) (((convex_measure_eq_lem_3816 A.mass σ _).abs_le_lem_2132 A.mass).1.trans hr)
          (convex_measure_eq_zero_lem_728 _) (by positivity))
    linarith [inj_le_lem_34 A.mass (ν := zmodDef_310 ℚ) (ϑ := s.mvpolyPolyDef_720 16) (z := z) σ,
      sq_nonneg (norm_integral_eq_of_measurable_lem (injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r z σ 0))]
  have mean : ∀ p : PolynomialRingsNs922 C₀ s.J, (𝔼 σ, (err p σ + 2 * IsInjNeZeroPred8 (zmodDef_310 (PrimeZmodPrimeStruct p.1)) σ)) ≤ 6 * s.convexMeasureDef_126 12 := fun p => by
    have p₀ : (0 : ℝ) < (p.1 : ℕ) := Nat.cast_pos.2 p.1.2.pos
    have h_step_hyp_59786 : (𝔼 σ : Fin (2 * r) → Fin (s.convexMeasureDef_254 C₀ + 1), IsInjNeZeroPred8 (zmodDef_310 (PrimeZmodPrimeStruct p.1)) σ) ≤ _ :=
      core_arithmetic_le_lem_4940 (core_arithmetic_eq_lem_11140 (K := PrimeZmodPrimeStruct p.1) p.1 p.1.2.pos (by have := (prime p).2; omega)) (2 * r)
    have nodes : (((2 * r : ℕ) : ℝ) ^ 2 / 2 + (2 * r : ℕ)) * (2 / (p.1 : ℕ)) ≤ s.convexMeasureDef_126 12 / 2 := by
      have h₁ : (r : ℝ) ^ 2 ≤ s.lam ^ 40 := (pow_le_pow_left₀ r.cast_nonneg count 2).trans_eq (by ring)
      have h₂ : (r : ℝ) ≤ s.lam ^ 40 := count.trans (pow_le_pow_right₀ l₁ (by norm_num))
      have h₃ : s.convexMeasureDef_126 12 * s.lam ^ 52 = s.lam ^ 40 := by unfold Sc.convexMeasureDef_126; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (prime p).1 (anti.2.2.1 12).le
      rw [← mul_div_assoc, div_le_iff₀ p₀]
      push_cast
      linarith
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    linarith [(e₁ p).trans IsConvexMeasureLePred64, h_step_hyp_59786.trans nodes]
  obtain ⟨σ, h₁, h₂⟩ := ConvexMeasureNs2124.convex_measure_exists_lem_100 _ (fun σ p => err p σ + 2 * IsInjNeZeroPred8 (zmodDef_310 (PrimeZmodPrimeStruct p.1)) σ) (τ := s.lam ^ 11) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg two_pos.le (inj_ne_zero_lem_6 σ))) convex_measure_eq_lem_6174 (anti.2.2.1 1) (by positivity)
    (mul_nonneg (by norm_num) (anti.2.2.1 12).le) (ConvexMeasureNs2124.core_arithmetic_eq_lem_180 le_rfl mean)
  have t₁ : s.convexMeasureDef_126 12 * s.lam ^ 11 = s.convexMeasureDef_126 1 := core_arithmetic_le_lem_4428 l₀ 1 11
  have t₂ : s.convexMeasureDef_126 1 * s.lam = 1 := by rw [Sc.convexMeasureDef_126, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₃ : s.convexMeasureDef_126 12 ≤ s.convexMeasureDef_126 1 := anti.2.2.2 (by norm_num)
  have t₄ : 11 * s.convexMeasureDef_126 1 ≤ 1 := by nlinarith [anti.2.2.1 1]
  have small : (6 * s.convexMeasureDef_126 12 + (5 * s.convexMeasureDef_126 12 + s.lam ^ 8) / s.lam ^ 11) / s.convexMeasureDef_126 1 ≤ 1 := by
    have h₃ : s.lam ^ 8 * 11 ≤ s.lam ^ 10 := by
      rw [show s.lam ^ 10 = s.lam ^ 8 * s.lam ^ 2 by ring]
      gcongr
      nlinarith
    have h₄ : s.convexMeasureDef_126 1 * s.lam ^ 11 = s.lam ^ 10 := by rw [pow_succ', ← mul_assoc, t₂, one_mul]
    have h₅ : 1 ≤ s.lam ^ 8 := one_le_pow₀ l₁
    rw [div_le_one (anti.2.2.1 1), ← le_sub_iff_add_le', div_le_iff₀ (by positivity), sub_mul, mul_assoc, t₁, h₄]
    linarith
  have good : ConvexMeasureNs2124 (s.convexMeasureDef_126 1) fun p => err p σ ≤ 1 ∧ Function.Injective (zmodDef_310 (PrimeZmodPrimeStruct p.1) ∘ σ) ∧
      ∀ v, zmodDef_310 (PrimeZmodPrimeStruct p.1) (σ v) ≠ 0 := h₂.mono (add_zero _).le fun p hp =>
    ⟨by linarith [inj_ne_zero_lem_6 (ν := zmodDef_310 (PrimeZmodPrimeStruct p.1)) σ], inj_ne_zero_lem_24 (by linarith [e₀ p σ])⟩
  obtain ⟨p, -, hp, -⟩ := good.core_arithmetic_eventually_of_abs_lem (by linarith) hP
  refine ⟨σ, inj.comp hp.of_comp, ?_, good⟩
  linarith [inj_le_lem_34 A.mass (ν := zmodDef_310 ℚ) (ϑ := s.mvpolyPolyDef_720 16) (z := z) σ]
omit hA in
private theorem convex_measure_le_lem_3652 (a' : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : convexMeasureDef_764 s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), ConvexMeasureNs2 d 𝒮 B G ς D' → MatrixLinearStateNs d 𝒮 B y R D ε →
    ArtinGaloisNs38 d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → norm_integral_eq_of_measurable_lem y ≤ 2 * s.t * s.lam → (r : ℝ) * s.mvpolyPolyDef_720 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : PolynomialRingsNs922 C₀ s.J → (Fin (2 * r) → Fin (s.convexMeasureDef_254 C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.mvpolyPolyDef_720 16 : ℝ) ^ 2) ∧ ConvexMeasureNs2124 (ε + ς + s.convexMeasureDef_126 16) fun p =>
        ConvexMeasureExactNs (u p) (R + 2 * s.lam * s.t) ∧
        PolynomialRingsNs1658 (𝒮 p).T j (ε * s.lam + s.coreArithmeticDef_1504 a' * s.lam) (IsConvexMeasureIffPred24 B.X (absDef_484 B.X (u p))) ∧
        ∀ σ, Function.Injective (zmodDef_310 (PrimeZmodPrimeStruct p.1) ∘ σ) →
          dist (injDef_116 (A.res p.1).mass (zmodDef_310 _) (s.mvpolyPolyDef_720 16) r (fun i => B.g (i + 1) • A.primeDef_126 p.1 z₀) σ 0)
            ((𝒮 p).convexMeasureDef_4 (u p)) ≤ √(err p σ) + (ε * s.lam + convexMeasureDef_912 s.IsConvexMeasureLePred s.lam * ς + 3 * s.convexMeasureDef_126 16) + 1 := by
  classical
  filter_upwards [zmod_lt_lem_20 n h₀ a', convex_measure_eventually_lem_10 3, convex_measure_eventually_lem_46 0] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  obtain ⟨schemes_curves_prop_lem_1272, card, good⟩ := (hy.shadow.core_arithmetic_eq_lem_264 hG.lift).core_arithmetic_eq_lem_264 hz.red
  have one : ∀ p : PolynomialRingsNs922 C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.convexMeasureDef_254 C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.mvpolyPolyDef_720 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ schemes_curves_prop_lem_1272 →
        ConvexMeasureExactNs u (R + 2 * s.lam * s.t) ∧ PolynomialRingsNs1658 (𝒮 p).T j (ε * s.lam + s.coreArithmeticDef_1504 a' * s.lam) (IsConvexMeasureIffPred24 B.X (absDef_484 B.X u)) ∧
        ∀ σ, Function.Injective (zmodDef_310 (PrimeZmodPrimeStruct p.1) ∘ σ) →
          dist (injDef_116 (A.res p.1).mass (zmodDef_310 _) (s.mvpolyPolyDef_720 16) r (fun i => B.g (i + 1) • A.primeDef_126 p.1 z₀) σ 0)
            ((𝒮 p).convexMeasureDef_4 u) ≤ √(err σ) + (ε * s.lam + convexMeasureDef_912 s.IsConvexMeasureLePred s.lam * ς + 3 * s.convexMeasureDef_126 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ schemes_curves_prop_lem_1272
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, sum_ne_zero_of_abs_lem⟩, lift⟩, red⟩ := good p hp
    have size : norm_integral_eq_of_measurable_lem (yo B.X) ≤ s.t ^ 2 * s.lam := by
      have h₁ := combinatorics_graph_le_lem_1850 ((𝒮 p).convexMeasureDef_4 (yo B.X)) (A.primeDef_126 p.1 y)
      rw [((𝒮 p).convex_measure_eq_zero_lem_978 _).2, (convex_measure_eq_lem_1674 p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * s.t + ε) * s.lam ≤ s.t ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + convexMeasureDef_912 s.IsConvexMeasureLePred s.lam * ς + 3 * s.convexMeasureDef_126 16) r (A.primeDef_126 p.1 z₀) sh range size hz.low hr
      ((convex_measure_prop_lem_1016 p.1).2 hz.IsConvexMeasureLePred64) fun E hE => by
        have box := convex_measure_eq_lem_7224 (A.primeDef_126 p.1 y) (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • A.primeDef_126 p.1 G) ((𝒮 p).convexMeasureDef_4 (yo B.X))
          (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • (𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G j E))
        rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem] at box
        rw [(𝒮 p).convex_measure_eq_lem_510, (𝒮 p).convex_measure_eq_zero_lem_566]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, schemes_curves_prop_lem_1272, card, e₂⟩
private theorem convex_measure_lt_lem_364 (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : convexMeasureDef_764 s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), ConvexMeasureNs2 d 𝒮 B G (s.coreArithmeticDef_1504 a) (s.lam ^ c) →
    MatrixLinearStateNs d 𝒮 B y R D ε → ArtinGaloisNs38 d C₀ s y G R D' r z₀ → norm_integral_eq_of_measurable_lem y ≤ 2 * s.t * s.lam → norm_integral_eq_of_measurable_lem u ≤ s.lam ^ 4 →
    u.integrable_integral_eq_of_tendsto_lem = z₀.integrable_integral_eq_of_tendsto_lem → tensorLiouvilleDef_126 z₀ (absDef_484 B.Y G) ≤ tensorLiouvilleDef_126 u (absDef_484 B.Y G) → dist y' (absDef_484 B.X u.matrix_linear_eq_lem_3254) ≤ s.convexMeasureDef_126 16 →
    Ψ ≤ norm_integral_eq_of_measurable_lem z₀ ^ 2 - norm_integral_eq_of_measurable_lem u ^ 2 + 2 → norm_integral_eq_of_measurable_lem y' ^ 2 ≤ norm_integral_eq_of_measurable_lem y ^ 2 - Ψ + 40 * s.coreArithmeticDef_1504 a * s.lam ^ 2 := by
  filter_upwards [convex_measure_le_lem_830 hA h₀ a c ha, convex_measure_eventually_lem_10 3, convex_measure_le_lem_3816 140 1, convex_measure_eventually_lem_46 10, convex_measure_eventually_lem_138 a, convex_measure_lt_lem_288]
    with s convex_measure_exists_lem_262 ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos sum_ne_zero_of_abs_lem hΨ
  have l₀ : 0 < s.lam := by linarith
  have ϱ := convex_measure_le_lem_2288 l₀.le (by linarith)
  have t₁ : s.convexMeasureDef_126 1 * s.lam = 1 := by rw [Sc.convexMeasureDef_126, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₂ : s.convexMeasureDef_126 2 * s.lam = s.convexMeasureDef_126 1 := by simpa using core_arithmetic_le_lem_4428 l₀ 1 1
  have t₃ : s.convexMeasureDef_126 3 * s.lam = s.convexMeasureDef_126 2 := by simpa using core_arithmetic_le_lem_4428 l₀ 2 1
  have t₄ : s.convexMeasureDef_126 16 ≤ s.convexMeasureDef_126 3 := anti.2.2.2 (by norm_num)
  have t₅ : s.convexMeasureDef_126 16 * s.lam ^ 4 ≤ s.convexMeasureDef_126 1 := (core_arithmetic_le_lem_4428 l₀ 12 4).trans_le (anti.2.2.2 (by norm_num))
  have p₁ := anti.2.2.1 1
  have p₃ := anti.2.2.1 3
  have h_eq_hyp_1370 := anti.2.2.1 16
  have h_le_hyp_4126 : 10 * s.convexMeasureDef_126 1 ≤ 1 := by nlinarith
  have IsConvexMeasureLePred64 : 3 * s.convexMeasureDef_126 16 ≤ s.convexMeasureDef_126 2 := by nlinarith
  have h_le_hyp_672 : norm_integral_eq_of_measurable_lem G ≤ s.t + 1 := (hG.rat.range.abs_le_lem_2132 A.mass).1
  have total : norm_integral_eq_of_measurable_lem y + convexMeasureDef_912 s.IsConvexMeasureLePred s.lam * norm_integral_eq_of_measurable_lem G + 1 ≤ 7 * s.t * s.lam := by
    have := mul_le_mul ϱ h_le_hyp_672 (convex_measure_eq_zero_lem_728 G) (by positivity)
    nlinarith
  have tensorLiouvilleDef_76 := logDef_16 B (s.convex_measure_le_lem_1610 ..) (s.convex_measure_le_lem_1610 ..) hy.rat.mean hG.rat.mean hy.prop_fld_452 (convex_measure_exists_lem_262 𝒮 j hj B G hG)
    hG.off (hz.sum_ne_zero_of_abs_lem.trans IsConvexMeasureLePred64) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.convexMeasureDef_126 2 * (7 * s.t * s.lam) ≤ 1 :=
    calc 20 * s.convexMeasureDef_126 2 * (7 * s.t * s.lam) = s.convexMeasureDef_126 2 * s.lam * (140 * s.t ^ 1) := by ring
      _ ≤ s.convexMeasureDef_126 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam : ℝ) ^ 2 * (3 * s.coreArithmeticDef_1504 a) ^ 2 ≤ 36 * s.coreArithmeticDef_1504 a * s.lam ^ 2 :=
    have := anti.1 a
    calc _ = (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam : ℝ) ^ 2 * (9 * s.coreArithmeticDef_1504 a * s.coreArithmeticDef_1504 a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * s.coreArithmeticDef_1504 a * 1) := by gcongr; exact anti.2.1          (Nat.zero_le a)
      _ = 36 * s.coreArithmeticDef_1504 a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ s.coreArithmeticDef_1504 a * s.lam ^ 2 := by nlinarith
  have close : norm_integral_eq_of_measurable_lem y' ≤ norm_integral_eq_of_measurable_lem (absDef_484 B.X u) + 3 * s.convexMeasureDef_126 16 := by
    have h₁ := (core_arithmetic_le_lem_4532 B.X u.matrix_linear_eq_lem_3254 u).trans_eq (abs_le_lem_2408 u)
    rw [mean] at h₁
    linarith [combinatorics_graph_le_lem_1850 y' (absDef_484 B.X u.matrix_linear_eq_lem_3254), combinatorics_graph_le_lem_1850 (absDef_484 B.X u.matrix_linear_eq_lem_3254) (absDef_484 B.X u), hz.mean]
  have short : norm_integral_eq_of_measurable_lem (absDef_484 B.X u) ≤ s.lam ^ 4 := (core_arithmetic_le_of_closed_lem (closed_abs_eq_lem_2 B.X).1 (closed_abs_eq_lem_2 B.X).2 u).trans hu
  have e₄ := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) close 2
  have e₅ := mul_le_mul_of_nonneg_left short h_eq_hyp_1370.le
  have e₆ : s.convexMeasureDef_126 16 * s.convexMeasureDef_126 16 ≤ s.convexMeasureDef_126 1 * s.convexMeasureDef_126 1 :=
    mul_self_le_mul_self h_eq_hyp_1370.le (anti.2.2.2 (by norm_num))
  have e₇ : s.convexMeasureDef_126 1 * (10 * s.convexMeasureDef_126 1) ≤ s.convexMeasureDef_126 1 * 1 := by gcongr
  linarith
theorem convex_measure_eventually_lem_118 (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : convexMeasureDef_764 s n C₀ j) (G y : A.M.F) (R D ε : ℝ), ConvexMeasureNs2 d 𝒮 B G (s.coreArithmeticDef_1504 a) (s.lam ^ c) → MatrixLinearStateNs d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → norm_integral_eq_of_measurable_lem y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ MatrixLinearStateNs d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.coreArithmeticDef_1504 a') ∧
      norm_integral_eq_of_measurable_lem y' ^ 2 ≤ norm_integral_eq_of_measurable_lem y ^ 2 - Ψ + s.coreArithmeticDef_1504 a' * s.lam ^ 2 ∧ ConvexMeasureNs1152 B y G (s.coreArithmeticDef_1504 a') (3 * √Ψ + 1) := by
  refine ⟨a' + 1, fun c => ?_⟩
  obtain ⟨C₁, label⟩ := ideal_mem_lem_230 hA h₀ c
  obtain ⟨C₂, proj⟩ := convex_measure_eventually_lem_98 (n := n) hA h₀ 16
  refine ⟨C₁ + C₂ + 43, ?_⟩
  filter_upwards [label, proj, convex_measure_le_lem_3652 (d := d) (n := n) h₀ a', inj_exists_lem_14 (A := A) h₀, inj_le_lem_44 hA h₀,
    convex_measure_lt_lem_364 (n := n) hA h₀ (a' + 1) c (by omega), convex_measure_le_lem_858 h₀, convex_measure_eventually_lem_10 2, convex_measure_le_lem_3816 4 1, convex_measure_eventually_lem_46 10, convex_measure_le_lem_3066 3 (C₁ + 42),
    convex_measure_eventually_lem_42 2, convex_measure_lt_lem_288, convex_measure_eventually_lem_116 40 0 a', convex_measure_eventually_lem_138 (a' + 1), convex_measure_le_lem_2824 4 (a' + 1)]
    with s label proj h_step_hyp_20470 nodes card_prod_le_lem_2 drop sizes ht hl hl' matrix_eq_zero_lem_168 hJ' anti coreArithmeticDef_1504 one convexMeasureDef_126
      𝒮 j hj B G y R D ε hG hy hR hD hε hn
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have tensorPower : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have pos : 0 < s.mvpolyPolyDef_720 16 := by rw [← NNReal.coe_pos, convex_measure_eq_lem_2516 l₀.le]; exact anti.2.2.1 16
  have h_le_hyp_4126 : ∀ k, 1 ≤ k → s.convexMeasureDef_126 k ≤ 1 / 10 := fun k hk =>
    (anti.2.2.2 hk).trans (by rw [Sc.convexMeasureDef_126, pow_one, one_div]; gcongr)
  have h_eq_hyp_2658 := h_le_hyp_4126 16 (by norm_num)
  have lt : 20 ≤ s.lam * s.t := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at coreArithmeticDef_1504 hl
  have h_eq_hyp_510 := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.mvpolyPolyDef_720 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * s.t) ≤ s.lam ^ 2 := by rw [sq]; gcongr
    have h₂ : s.lam ^ 3 * 10 ≤ s.lam ^ 4 := by rw [pow_succ _ 3]; gcongr
    linarith [hz.high, tensorPower (show 2 ≤ 3 by norm_num), pow_nonneg l₀.le 3]
  have hr' : (r : ℝ) * s.mvpolyPolyDef_720 16 ≤ s.lam ^ 4 := by linarith
  obtain ⟨uo, err, e₀, e₁, shadow⟩ := h_step_hyp_20470 𝒮 j hj B G y z₀ R D _ _ ε _ r hG hy hz hε hn hr'
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err hr'
    (fun i => (convex_measure_prop_lem_1528 _).2 hz.IsConvexMeasureLePred64) e₀ e₁
  have c₁ := tensorPower (show C₁ ≤ C₁ + 42 by omega)
  have c₂ := tensorPower (show 42 ≤ C₁ + 42 by omega)
  have J₂ : s.J * 2 ≤ s.J ^ 2 := by rw [sq]; gcongr
  obtain ⟨fin, height, red⟩ := card_prod_le_lem_2 r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.IsConvexMeasureLePred64 hr'
    (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)]) inj
  have psi := core_arithmetic_prop_lem_2522 (W := A.toConvexMeasureNs210) (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r (fun i => B.g (i + 1)) z₀ σ
  set ξ := injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r (fun i => B.g (i + 1) • z₀) σ
  have mean : (ξ 0).integrable_integral_eq_of_tendsto_lem = z₀.integrable_integral_eq_of_tendsto_lem := convex_measure_eq_of_inj_lem_36 A.mass pos inj z₀ hz.IsConvexMeasureLePred64 (fun i a => A.prop_fld_1460 _ _ _) 0
  have small : |(ξ 0).integrable_integral_eq_of_tendsto_lem| ≤ 2 * s.convexMeasureDef_126 16 := mean ▸ hz.mean
  have range : ConvexMeasureExactNs (ξ 0) (r * s.mvpolyPolyDef_720 16) := convex_measure_eq_lem_3816 A.mass σ 0
  obtain ⟨y', rat, sum_ne_zero_of_abs_lem, lift⟩ := proj 𝒮 B.X (ξ 0).matrix_linear_eq_lem_3254 _ _ uo ⟨_, zmod_le_lem_72 _ _⟩ (IsRat.matrix_linear_eq_lem_3254 hA fin range)
    (by linarith [tensorPower (show 4 ≤ 16 by norm_num)]) (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)])
  refine ⟨y', 𝔼 i : Fin (s.convexMeasureDef_254 C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (zmodDef_310 ℚ i)) ^ 2,
    Finset.expect_nonneg fun _ _ => sq_nonneg _, ⟨rat.mono (by linarith [hz.high]) ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h₁ : s.lam ^ (C₁ + C₂ + 42) * 10 ≤ s.lam ^ (C₁ + C₂ + 43) := by rw [pow_succ _ (C₁ + C₂ + 42)]; gcongr
    linarith [hz.ht, tensorPower (show C₁ + 42 ≤ C₁ + C₂ + 42 by omega), tensorPower (show C₂ ≤ C₁ + C₂ + 42 by omega),
      pow_nonneg l₀.le C₂]
  · exact (CoreArithmeticNs176.convex_measure_le_lem_2912 ((closed_abs_eq_lem_2 B.X).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 B.X).2) y' (convex_measure_le_lem_1530 B.X _)).trans
      (sum_ne_zero_of_abs_lem.trans (anti.2.2.2 (by norm_num)))
  ·
    have deriv_norm_eventually_lem : MatrixLinearNs1134 B.X := (convex_measure_iff_lem_102.1 (B.deriv_norm_eventually_lem (s.convex_measure_le_lem_1610 ..) (s.convex_measure_le_lem_1610 ..))).1
    refine (((shadow.core_arithmetic_eq_lem_264 good).core_arithmetic_eq_lem_264 red).core_arithmetic_eq_lem_264 lift).mono ?_ fun p ⟨⟨⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩, h₇⟩, h₈⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num)]
    have read := (convex_measure_eq_lem_4758 deriv_norm_eventually_lem (convex_measure_le_lem_1530 B.X (uo p))).2
    refine ⟨_, h₂.mono (add_mul _ _ _).ge, ?_, ?_⟩ <;> rw [read]
    · exact (h₁.absDef_484 B.X).mono (by linarith)
    have d₁ := (convex_measure_le_lem_2554 p.1 (ξ 0).matrix_linear_eq_lem_3254 (ξ 0)).trans_eq (abs_le_lem_2408 _)
    have d₂ := h₇ h₅ 0 fun v => Nat.cast_zero.trans_ne (h₆ v).symm
    have d₃ := h₃ σ h₅
    have h_step_hyp_28846 : √(err p σ) ≤ 1 := Real.sqrt_le_one.2 h₄
    have h_eq_hyp_7308 := mul_le_mul_of_nonneg_right (convex_measure_le_lem_2288 l₀.le (by linarith)) h_eq_hyp_510.le
    have h_eq_hyp_1488 := mul_le_mul_of_nonneg_right coreArithmeticDef_1504 l₀.le
    rw [Nat.cast_zero, Nat.cast_zero] at d₂
    have chain := (dist_triangle4 _ _ _ _).trans (add_le_add_three (d₁.trans small) d₂ d₃)
    refine (h₈.trans (add_le_add_left chain _)).trans ?_
    linarith [h_le_hyp_4126 21 (by norm_num)]
  ·
    have product : tensorLiouvilleDef_126 z₀ (absDef_484 B.Y G) ≤ tensorLiouvilleDef_126 (ξ 0) (absDef_484 B.Y G) :=
      convex_measure_le_of_inj_lem_2 A.mass pos inj z₀ _ hz.IsConvexMeasureLePred64 (fun i a => by
        rw [core_arithmetic_eq_lem_21240, ← convex_measure_eq_lem_3466 (B.g (i + 1)) (FilteredRingGrading.propIndicator (z₀.step a)), convex_measure_le_lem_1530 B.Y G _ (B.mvpolyPolyDef_312 _)]) 0
    refine (drop 𝒮 j hj B G y z₀ (ξ 0) y' R D _ ε _ r hG hy hz hn ((range.abs_le_lem_2132 A.mass).1.trans hr') mean product
      sum_ne_zero_of_abs_lem (psi.trans_le (by linarith))).trans ?_
    linarith [mul_le_mul_of_nonneg_right coreArithmeticDef_1504 (sq_nonneg s.lam)]
  ·
    obtain ⟨count, -, -, prime⟩ := sizes r hr'
    refine ((good.core_arithmetic_eq_lem_264 red).core_arithmetic_eq_lem_264 hz.red).mono ?_ fun p ⟨⟨⟨_, h₁, _⟩, h₂⟩, h₃⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num), anti.2.2.1 1]
    have abs_sum_le_of_matrix_det_lem : 8 * (2 * r) ≤ (p.1 : ℕ) := by
      have : ((8 * (2 * r) : ℕ) : ℝ) ≤ (p.1 : ℕ) := by
        push_cast
        linarith [(prime p).1, tensorPower (show 20 ≤ 52 by norm_num)]
      exact_mod_cast this
    have move := core_arithmetic_le_of_prime_lem_26 p.1 abs_sum_le_of_matrix_det_lem (prime p).2 B.g_add z₀ ξ _ _ (h₂ h₁)
    refine (dist_triangle4 _ (B.g p.1 • A.primeDef_126 p.1 z₀) (A.primeDef_126 p.1 z₀) _).trans ?_
    rw [_root_.dist_smul, dist_comm _ (A.primeDef_126 p.1 z₀)]
    linarith [h_le_hyp_4126 21 (by norm_num)]

end PlacedTensorLiouville.MatrixLinearNs370
