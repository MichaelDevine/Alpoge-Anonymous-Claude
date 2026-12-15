module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2604
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ExpMem20
import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEq
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart6
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart4
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart3
import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegral
import Proofs.ConvexMeasure.CombinatoricsGraphNs618AbsLeZmodPart2
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart14
import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmetic3102
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart22
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure346
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLt
import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogLeZmod
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart6
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart10

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

theorem exp_prime_le_lem_6 (hH : IsExpGaloisExistsPred) (hR : IsPrimeCardExistsPred2) :
    ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (sc sc₁ : CoreArithmeticNs3364) (g : CoreArithmeticNs2422),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → ConvexMeasureNs326 c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (L : ℕ) (scheme_eq_lem_284 : TowerConstants g L) (iA artinGaloisDef_970 : ℕ), g.K ≤ 2 * L → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      L ≤ iA → iA ≤ artinGaloisDef_970 → artinGaloisDef_970 ≤ g.K → (∀ i, iA ≤ i → i < artinGaloisDef_970 → scheme_eq_lem_284.scheme_eq_lem_284 i = 1) → (∀ i, artinGaloisDef_970 ≤ i → scheme_eq_lem_284.scheme_eq_lem_284 i = 0) →
      scheme_eq_lem_284.n ≤ sc.n →
    ∀ (n' b k : ℕ) (z : ℝ), scheme_eq_lem_284.n ≤ n' → n' + b ≤ k → sc.T ^ c ≤ (q₀ : ℝ) ^ b →
      sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n' → k * Real.log q₀ ≤ z → z ≤ sc.T →
    ∀ (sumDef_204 matrix_linear_exists_lem_1364 : ℕ) [NeZero sumDef_204] [NeZero matrix_linear_exists_lem_1364], sumDef_204 = (q₀ : ℕ) ^ (n' + b) → matrix_linear_exists_lem_1364 = (q₀ : ℕ) ^ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ matrix_linear_exists_lem_1364 →
    ∀ (prop_fld_1008 : w.ConvexMeasureNs1206 sc₁ sumDef_204 (g.sumDef_520 iA artinGaloisDef_970)) (JB : w.ConvexMeasureNs1206 sc matrix_linear_exists_lem_1364 (scheme_eq_lem_284.IsSumLtPred4 iA)),
    ∃ S : (towerBound → ZMod matrix_linear_exists_lem_1364) → w.A.M.F, Eqv S ∧
      (∀ X, MatrixLinearNs1134 X → (S X).integrable_integral_eq_of_tendsto_lem = 0) ∧
      (∀ X, MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (S X) ≤ 2 * Real.sqrt (2 * sc.T)) ∧
      (∀ X, MatrixLinearNs1134 X → ∀ (Δ : Type) [Fintype Δ] (Z : towerBound → Δ) (κ : Δ → ℤ), Indep X Z → Loc Z →
        H Z ≤ sc.T ^ 10 → (∀ d, |(κ d : ℝ)| ≤ sc.T) →
        dist (S (mvpolyPolyDef_12 X (κ ∘ Z)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) (S X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ≤ (sc.T ^ 20)⁻¹) ∧
      (∀ X, MatrixLinearNs1134 X → ∀ (Δ : Type) (Z : towerBound → Δ), Loc Z → H Z ≤ sc.T ^ 10 →
        -(sc.T ^ 20)⁻¹ ≤ tensorLiouvilleDef_126 (S X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z)) ∧
      (∀ X, MatrixLinearNs1134 X → tensorLiouvilleDef_126 (S X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ≤ (sc.T ^ 20)⁻¹) ∧
      ∀ X, MatrixLinearNs1134 X →
        dist ((prop_fld_1008.Y (fun ω => ((X ω).val : ZMod sumDef_204)) ⊞₂
              (⌈sc.T ^ 3⌉₊ : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ⊞₂
            (JB.Y X ⊞₂ (⌈sc.T ^ 3⌉₊ : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (X ω).val / (q₀ : ℕ) ^ n')))
          (S X ⊞₂ (2 * ⌈sc.T ^ 3⌉₊ : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ≤
          (sc.T ^ 3)⁻¹ := by
  obtain ⟨cH, h_le_hyp_11060⟩ := log_card_le_of_galois_lem hH
  obtain ⟨cF, hcF⟩ := artinGaloisDef_14 hH hR
  obtain ⟨m, h_step_hyp_22828⟩ : ∃ m : ℕ, m = 20 * cF + 60 := ⟨_, rfl⟩
  obtain ⟨c, h_step_hyp_53444⟩ : ∃ c : ℕ, c = 1000 * (m + 1) * (cH + 1) * (cF + 1) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc sc₁ g h_mem_hyp_3100 h_ne_zero_hyp_1156 h_ideal_le_hyp_20 h_step_hyp_19634 h_deriv_norm_le_hyp h_le_hyp_9454 h_step_hyp_28314 h_step_hyp_47854 h_card_lt_hyp q₀ hq₀ L scheme_eq_lem_284 iA artinGaloisDef_970 hK h_le_hyp_3356 h_eq_hyp_4546 h_step_hyp_3272 htA h_finite_hyp_210 h_ne_zero_hyp_1426
    h_le_hyp_7762 n' b k z hn' hk hb h_step_hyp_14734 h_step_hyp_56120 h_eq_hyp_6356 sumDef_204 matrix_linear_exists_lem_1364 _ _ h_mem_hyp_18 h_step_hyp_45578 prod_prop_lem prop_fld_1008 JB
  obtain ⟨h_le_hyp_13692, val_fld_5822, val_fld_2864, h_ne_zero_hyp_1696, hce, hc1, h_le_hyp_7268, h_le_hyp_148, matrix_eq_lem_588, h_le_hyp_14762, h_le_hyp_2972, hX1, h_le_hyp_286, h_le_hyp_2482, h_step_hyp_19836, h_mvpoly_poly_eq_hyp_38, h_step_hyp_49234, h_le_hyp_11400,
    h_log_le_hyp_338, h_log_le_hyp_372, he0, h_step_hyp_14776, hm1, h_le_hyp_2342, polynomial_rings_exists_lem_126, h_lt_hyp_1408, hTm, hee, h_le_hyp_2396, h_le_hyp_3652, h_step_hyp_11512, h_le_hyp_11368, h_le_hyp_8126, h_eq_hyp_7066, h_le_hyp_8398, h_log_le_hyp_174, h_lt_hyp_2300,
    h_exp_le_hyp_60, h_step_hyp_32994, h_step_hyp_61986, val_fld_5644, h_eq_hyp_6070, h_step_hyp_23674, hTY, h_log_le_hyp_1104, h_le_hyp_2138, h_log_le_hyp_1056, h_le_hyp_5600, h_le_hyp_2944, h_le_hyp_9950, h_le_hyp_3564, h_eq_hyp_2328, h_le_hyp_5538, h_le_hyp_14196,
    h_le_hyp_6120, h_cont_hyp_180, h_le_hyp_6288, h_le_hyp_12522, h_step_hyp_21116, h_step_hyp_28238, h_step_hyp_59512, h_eq_hyp_76, h_le_hyp_10822, h_le_hyp_2362, h_le_hyp_12282, h_eq_hyp_3814, h_le_hyp_330, h_le_hyp_12366, h_le_hyp_7812,
    h_le_hyp_2522, h_le_hyp_7958, hτ', h_eq_hyp_8132⟩ :=
    core_arithmetic_prop_of_exp_prime_lem cH cF m c h_step_hyp_22828 h_step_hyp_53444 sc g h_card_lt_hyp q₀ hq₀ L scheme_eq_lem_284 iA artinGaloisDef_970 hK h_le_hyp_3356 h_eq_hyp_4546 h_step_hyp_3272 htA h_finite_hyp_210 h_ne_zero_hyp_1426 h_le_hyp_7762 n' b k
      z hn' hk hb h_step_hyp_14734 h_step_hyp_56120 h_eq_hyp_6356 sumDef_204 matrix_linear_exists_lem_1364 h_mem_hyp_18 h_step_hyp_45578 prod_prop_lem
  set T := sc.T with h_step_hyp_60652
  set artin_galois_eq_lem_8148 : ℝ := (T ^ m)⁻¹ with h_step_hyp_53952
  set PolynomialRingsNs442 : ℝ := max sc.G ((g.β * T ^ m) ^ cH) with h_step_hyp_59874
  have h_eq_hyp_5988 := h_card_lt_hyp
  obtain ⟨⟨he, h_step_hyp_38728⟩, h_abs_le_hyp_20, h_le_hyp_7728, h_step_hyp_55652, h_le_hyp_3202, h_le_hyp_9506, h_step_hyp_57014, h_step_hyp_14172, h_mem_hyp_2592⟩ := h_eq_hyp_5988
  let matrix_linear_eq_lem_7046 : CoreArithmeticNs3364 :=
    { ω := sc.ω, n := 1, T := T, e := artin_galois_eq_lem_8148, τ := g.β⁻¹, G := PolynomialRingsNs442, lo := sc.lo, Y := sc.Y, computable_exists_lem_38 := sc.computable_exists_lem_38,
      core_arithmetic_le_lem_838 := le_rfl, log_le_fld_60 := by simpa using h_log_le_hyp_338, artin_galois_le_lem_1846 := sc.artin_galois_le_lem_1846, polynomial_rings_le_lem_1844 := h_le_hyp_2396, polynomial_rings_lt_lem_40 := h_lt_hyp_1408,
      tot_deg_le_lem_36 := by rw [one_div]; exact inv_anti₀ val_fld_2864 hTm, core_arithmetic_lt_lem_244 := inv_pos.mpr h_ne_zero_hyp_1696, prop_fld_2020 := h_cont_hyp_180,
      prop_fld_1558 := by rw [h_step_hyp_53952, div_inv_eq_mul]; exact h_le_hyp_6120 }
  have h_step_hyp_60158 : Nonempty (w.ConvexMeasureNs1206 matrix_linear_eq_lem_7046 matrix_linear_exists_lem_1364 (g.sumDef_520 iA artinGaloisDef_970)) :=
    h_le_hyp_11060 w matrix_linear_eq_lem_7046 g (T ^ m) hTm le_rfl
      ⟨h_abs_le_hyp_20.trans hTm, h_le_hyp_7728.trans hTm, h_le_hyp_6288, h_le_hyp_9950.trans (h_le_hyp_12522.trans h_le_hyp_3202), h_le_hyp_9950.trans (h_le_hyp_12522.trans h_le_hyp_9506),
        h_step_hyp_57014, h_step_hyp_21116 (inv_anti₀ (by positivity)
          (by rw [← pow_mul]; exact h_step_hyp_19836 h_le_hyp_14762)), h_mem_hyp_2592⟩
      (le_max_right _ _) (inv_anti₀ (by positivity) h_le_hyp_6288) le_rfl _ matrix_linear_exists_lem_1364
      h_step_hyp_28238 h_step_hyp_59512 h_eq_hyp_76
      (by
        show sc.Y ^ 1 * (g.β * T ^ m) ^ cH ≤ matrix_linear_exists_lem_1364
        rw [pow_one]
        exact (mul_le_mul_of_nonneg_left (h_le_hyp_9950.trans (h_mvpoly_poly_eq_hyp_38 le_rfl)) (by positivity)).trans
          (h_step_hyp_61986 h_le_hyp_14762))
      h_exp_le_hyp_60
  obtain ⟨h_step_hyp_19542⟩ := h_step_hyp_60158
  obtain ⟨h_step_hyp_25600, h_step_hyp_57488⟩ := CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w prop_fld_1008 (sc' := matrix_linear_eq_lem_7046) h_ne_zero_hyp_1156.symm h_mem_hyp_3100.symm h_step_hyp_28314.symm h_step_hyp_47854.symm h_ideal_le_hyp_20.le
    (h_step_hyp_19634.le.trans hee) (h_le_hyp_9454.le.trans (le_max_left _ _)) (h_step_hyp_38728.trans h_deriv_norm_le_hyp.symm.le)
    (by
      show 10 * sc.Y ^ 1 ≤ g.β⁻¹ * sumDef_204
      rw [pow_one, ← div_eq_inv_mul, le_div_iff₀ h_ne_zero_hyp_1696]
      linarith only [h_le_hyp_330])
  set V : (towerBound → ZMod matrix_linear_exists_lem_1364) → towerBound → ℕ := fun X ω => (X ω).val / (q₀ : ℕ) ^ n' with hV
  set r : ℝ≥0 := (⌈T ^ 3⌉₊ : ℝ≥0) with hr
  have hr1 : 1 ≤ r := by
    have h : 0 < ⌈T ^ 3⌉₊ := Nat.ceil_pos.mpr (by positivity)
    simp only [hr]
    exact_mod_cast h
  have h_step_hyp_10702 : ∀ X : towerBound → ZMod matrix_linear_exists_lem_1364, MatrixLinearNs1134 X →
      dist (prop_fld_1008.Y (fun ω => ((X ω).val : ZMod sumDef_204)) ⊞₂ r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (V X))
        (h_step_hyp_19542.Y X ⊞₂ r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (V X)) ≤ 50 * artin_galois_eq_lem_8148 := by
    intro X hX
    have h := CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_8 w (sc := matrix_linear_eq_lem_7046) (q := matrix_linear_exists_lem_1364) (qc := sumDef_204) (Ω := (q₀ : ℕ) ^ n')
      (u := (q₀ : ℕ) ^ b) (v' := (q₀ : ℕ) ^ (k - (n' + b)))
      (by rw [h_step_hyp_45578, h_mem_hyp_18, ← pow_add]; congr 1; omega) (by rw [h_mem_hyp_18, pow_add]) rfl h_step_hyp_19542 h_step_hyp_25600 hX
      (c := fun ω => ((X ω).val : ZMod sumDef_204)) (fun ω => by rw [ZMod.val_natCast])
      (by
        show 10 * sc.Y ≤ g.β⁻¹ * (((q₀ : ℕ) ^ n' : ℕ) : ℝ)
        push_cast
        rw [← div_eq_inv_mul, le_div_iff₀ h_ne_zero_hyp_1696]
        linarith only [h_le_hyp_12282]) hr1
    rw [h_step_hyp_57488] at h
    exact h
  obtain ⟨h_step_hyp_34386, h_step_hyp_34032⟩ := CombinatoricsGraphNs232.ArtinGaloisNs814.core_arithmetic_prop_lem_18 w h_step_hyp_28238 h_step_hyp_19542.toArtinGaloisNs814
    (n := sc.n) sc.core_arithmetic_le_lem_838
  obtain ⟨h_step_hyp_2406, h_step_hyp_24942⟩ := CombinatoricsGraphNs232.ArtinGaloisNs814.mono w JB.toArtinGaloisNs814 (R' := PolynomialRingsNs442) (B' := PolynomialRingsNs442) (e' := artin_galois_eq_lem_8148) (τ' := g.β⁻¹)
    (ε' := artin_galois_eq_lem_8148) (le_max_left _ _) (le_max_left _ _) hee h_step_hyp_38728 hee
  set e' : ℝ := 120 * artin_galois_eq_lem_8148 with matrix_linear_eq_zero_lem_1192
  set G' : ℝ := 10 ^ 6 * T ^ 20 * PolynomialRingsNs442 with hG'
  let sc' : CoreArithmeticNs3364 :=
    { ω := sc.ω, n := sc.n, T := T ^ 20, e := e', τ := g.β⁻¹, G := G', lo := sc.lo, Y := sc.Y,
      computable_exists_lem_38 := sc.computable_exists_lem_38, core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838, log_le_fld_60 := sc.log_le_fld_60.trans h_le_hyp_12366, artin_galois_le_lem_1846 := h_le_hyp_13692.trans h_le_hyp_12366,
      polynomial_rings_le_lem_1844 := h_le_hyp_7812, polynomial_rings_lt_lem_40 := by positivity, tot_deg_le_lem_36 := h_le_hyp_7958, core_arithmetic_lt_lem_244 := inv_pos.mpr h_ne_zero_hyp_1696, prop_fld_2020 := hτ',
      prop_fld_1558 := h_eq_hyp_8132 }
  set a : Fin 2 → ℕ → ℝ → ℝ≥0 := ![g.sumDef_520 iA artinGaloisDef_970, scheme_eq_lem_284.IsSumLtPred4 iA] with ha
  let J : ∀ i : Fin 2, w.ArtinGaloisNs814 sc'.ω matrix_linear_exists_lem_1364 sc'.n (a i) PolynomialRingsNs442 PolynomialRingsNs442 artin_galois_eq_lem_8148 sc'.τ artin_galois_eq_lem_8148 :=
    Fin.cases (motive := fun i => w.ArtinGaloisNs814 sc'.ω matrix_linear_exists_lem_1364 sc'.n (a i) PolynomialRingsNs442 PolynomialRingsNs442 artin_galois_eq_lem_8148 sc'.τ artin_galois_eq_lem_8148)
      h_step_hyp_34386
      (Fin.cases (motive := fun i => w.ArtinGaloisNs814 sc'.ω matrix_linear_exists_lem_1364 sc'.n (a i.succ) PolynomialRingsNs442 PolynomialRingsNs442 artin_galois_eq_lem_8148 sc'.τ artin_galois_eq_lem_8148)
        h_step_hyp_2406 finZeroElim)
  have h_sum_eq_hyp_50 : (fun m μ => ∑ i : Fin 2, (fun _ => (1 : ℝ≥0)) i * a i m μ) = (scheme_eq_lem_284.trunc scheme_eq_lem_284.n).convex_measure_eq_lem_2594 := by
    rw [TowerConstants.core_arithmetic_lt_lem_216, ← convex_measure_eq_lem_4688 scheme_eq_lem_284 hK h_eq_hyp_4546 h_step_hyp_3272 htA h_finite_hyp_210 h_ne_zero_hyp_1426]
    funext m μ
    simp [a, Fin.sum_univ_two]
  obtain ⟨S', hS'⟩ := CombinatoricsGraphNs232.convex_measure_prop_of_log_card_lem w (sc := sc') Finset.univ (N := 2) (by simp) (by norm_num) a (fun _ => 1) J
    h_lt_hyp_1408.le
    (by
      intro i _
      fin_cases i
      · exact ⟨h_step_hyp_28238.1, h_step_hyp_28238.2.1, h_step_hyp_28238.2.2.1, fun m hm => h_step_hyp_28238.2.2.2 m (sc.core_arithmetic_le_lem_838.trans hm)⟩
      · exact JB.convex_measure_eq_lem_2594)
    (by
      intro i _
      fin_cases i
      · exact h_step_hyp_19542.supp
      · exact JB.supp)
    (fun _ _ => le_rfl)
    (fun m μ => (congrFun (congrFun h_sum_eq_hyp_50 m) μ).le.trans (WittSubspaceNs8.convex_measure_le_lem_1214 _ m μ))
    h_lt_hyp_1408
    (by
      show ((2 : ℕ) : ℝ) * artin_galois_eq_lem_8148 + e' / 2 ≤ e'
      rw [matrix_linear_eq_zero_lem_1192]; push_cast; linarith only [h_lt_hyp_1408])
    (by
      show 60 * ((2 : ℕ) : ℝ) * artin_galois_eq_lem_8148 ≤ e'
      rw [matrix_linear_eq_zero_lem_1192]; push_cast; linarith only [h_lt_hyp_1408])
    h_le_hyp_3652
    (by
      show Real.log (PolynomialRingsNs442 / artin_galois_eq_lem_8148) ≤ T ^ 20
      rw [h_step_hyp_53952, div_inv_eq_mul]
      have h1 : (PolynomialRingsNs442 * T ^ m) ^ 20 ≤ sc.Y ^ 2 := h_le_hyp_6120.trans sc.combinatorics_graph_le_lem_1502
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      linarith only [h2, h_log_le_hyp_338, h_le_hyp_12366, val_fld_2864])
    (by
      show ((2 : ℕ) : ℝ) ≤ Real.exp (T ^ 20)
      have := Real.add_one_le_exp (T ^ 20)
      push_cast
      linarith only [this, h_le_hyp_13692, h_le_hyp_12366])
    (by
      show 10 ^ 5 * ((2 : ℕ) : ℝ) ^ 2 * T ^ 20 * PolynomialRingsNs442 ≤ G'
      rw [hG']
      push_cast
      calc 10 ^ 5 * (2 : ℝ) ^ 2 * T ^ 20 * PolynomialRingsNs442 = 4 * 10 ^ 5 * (T ^ 20 * PolynomialRingsNs442) := by ring
        _ ≤ 10 ^ 6 * (T ^ 20 * PolynomialRingsNs442) := mul_le_mul_of_nonneg_right (by norm_num) (by     positivity)
        _ = 10 ^ 6 * T ^ 20 * PolynomialRingsNs442 := by ring)
    (by
      show 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * matrix_linear_exists_lem_1364
      rw [← div_eq_inv_mul, le_div_iff₀ h_ne_zero_hyp_1696]
      have h1 : (g.β * T) ^ c ≤ (g.β * T) ^ (c * (sc.n + 1)) :=
        h_mvpoly_poly_eq_hyp_38 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      calc 10 * sc.Y ^ sc.n * g.β = sc.Y ^ sc.n * (10 * g.β) := by ring
        _ ≤ sc.Y ^ sc.n * (g.β * T) ^ (c * (sc.n + 1)) :=
            mul_le_mul_of_nonneg_left (h_le_hyp_10822.trans h1) (by positivity)
        _ ≤ matrix_linear_exists_lem_1364 := prod_prop_lem)
    (h_log_le_hyp_174.trans h_le_hyp_12366)
  obtain ⟨S'', hS''⟩ := CombinatoricsGraphNs232.ConvexMeasureNs1206.core_arithmetic_eq_lem_30 w h_sum_eq_hyp_50 S'
  have h_sum_eq_hyp_14 : ∀ X, S'.Y X = h_step_hyp_19542.Y X ⊞₂ JB.Y X := by
    intro X
    rw [hS', core_arithmetic_eq_lem_20874]
    simp only [one_smul]
    congr 1
    · show h_step_hyp_34386.Y X = h_step_hyp_19542.Y X
      rw [h_step_hyp_34032]
    · show h_step_hyp_2406.Y X = JB.Y X
      rw [h_step_hyp_24942]
  have h_step_hyp_29060 : ∀ X : towerBound → ZMod matrix_linear_exists_lem_1364, MatrixLinearNs1134 X → Loc (V X) :=
    fun X hX => Loc.comp' hX.1 (fun x : ZMod matrix_linear_exists_lem_1364 => x.val / (q₀ : ℕ) ^ n')
  have val_fld_5230 : ∀ X : towerBound → ZMod matrix_linear_exists_lem_1364, MatrixLinearNs1134 X → H (V X) ≤ T := fun X hX => (log_le_of_zmod_lem_8 hX _).trans h_log_le_hyp_174
  have h_le_hyp_7576 : g.β * T ^ 20 ≤ (g.β * T) ^ 20 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_hyp_2972 (by norm_num)) (by positivity)
  have h_le_hyp_8972 : 20 * cF ≤ c := h_le_hyp_148 (by omega)
  have h_le_hyp_15160 : (T ^ 20) ^ cF ≤ T ^ c := by rw [← pow_mul]; exact h_step_hyp_19836 h_le_hyp_8972
  have h_le_hyp_15024 : (g.β * T ^ 20) ^ cF ≤ (g.β * T) ^ c := by
    calc (g.β * T ^ 20) ^ cF ≤ ((g.β * T) ^ 20) ^ cF := pow_le_pow_left₀ (by positivity) h_le_hyp_7576 cF
      _ = (g.β * T) ^ (20 * cF) := (pow_mul _ _ _).symm
      _ ≤ (g.β * T) ^ c := h_mvpoly_poly_eq_hyp_38 h_le_hyp_8972
  have h_step_hyp_58594 : ConvexMeasureNs326 cF sc' g := by
    refine ⟨⟨?_, le_rfl⟩, h_abs_le_hyp_20.trans h_le_hyp_12366, h_le_hyp_7728.trans h_le_hyp_12366, h_le_hyp_15160.trans h_step_hyp_55652, h_le_hyp_15024.trans h_le_hyp_3202, h_le_hyp_15024.trans h_le_hyp_9506,
      h_step_hyp_57014, h_step_hyp_21116 (inv_anti₀ (by positivity) h_le_hyp_15160), h_mem_hyp_2592⟩
    show 120 * artin_galois_eq_lem_8148 ≤ ((T ^ 20) ^ cF)⁻¹
    have h1 : T ^ (20 * cF + 60) ≤ T ^ m := h_step_hyp_19836 polynomial_rings_exists_lem_126
    have h2 : (120 : ℝ) ≤ T ^ 60 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_hyp_13692 60)
    have h3 : 120 * T ^ (20 * cF) ≤ T ^ m := by
      calc 120 * T ^ (20 * cF) ≤ T ^ 60 * T ^ (20 * cF) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = T ^ (20 * cF + 60) := by ring
        _ ≤ T ^ m := h1
    rw [h_step_hyp_53952, ← pow_mul, inv_eq_one_div, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h3]
  have h_step_hyp_22042 : ∀ X : towerBound → ZMod matrix_linear_exists_lem_1364, MatrixLinearNs1134 X → tensorLiouvilleDef_126 (S'.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (V X)) ≤ (T ^ 20)⁻¹ := by
    intro X hX
    have key : ∀ (q : ℕ) [NeZero q], q = (q₀ : ℕ) ^ k → ∀ (J : w.ConvexMeasureNs1206 sc' q (scheme_eq_lem_284.trunc scheme_eq_lem_284.n).convex_measure_eq_lem_2594)
        (X : towerBound → ZMod q), MatrixLinearNs1134 X →
        tensorLiouvilleDef_126 (J.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ 1 / sc'.T := by
      intro q _ hq J X hX
      subst hq
      refine hcF w sc' g h_step_hyp_58594 q₀ (hq₀.trans h_le_hyp_12366) L scheme_eq_lem_284 h_le_hyp_7762 ?_ k n' hn' (by omega) ?_ ?_ J X hX
      · refine h_le_hyp_3356.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have : 1 / T ^ 20 ≤ 1 / T := one_div_le_one_div_of_le val_fld_2864 h_le_hyp_12366
        show 1 - 1 / T ≤ 1 - 1 / T ^ 20
        linarith only [this]
      · show sc.Y ^ sc.n * (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k
        have h1 : (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ (g.β * T) ^ (c * (sc.n + 1)) := by
          rw [pow_mul, pow_mul]
          exact pow_le_pow_left₀ (by positivity) h_le_hyp_15024 _
        calc sc.Y ^ sc.n * (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ sc.Y ^ sc.n * (g.β * T) ^ (c * (sc.n + 1)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ matrix_linear_exists_lem_1364 := prod_prop_lem
          _ = ((q₀ : ℕ) : ℝ) ^ k := by rw [h_eq_hyp_7066]
      · show ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp (T ^ 20)
        rw [← h_eq_hyp_7066]
        exact h_exp_le_hyp_60.trans (Real.exp_le_exp.mpr h_le_hyp_12366)
    have h := key matrix_linear_exists_lem_1364 h_step_hyp_45578 S'' X hX
    rw [hS''] at h
    simpa [one_div] using h
  refine ⟨S'.Y, S'.eqv, fun X hX => S'.mean X hX, ?_, ?_, ?_, h_step_hyp_22042, ?_⟩
  ·
    intro X hX
    have h := CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w S' hX
    have h_step_hyp_9926 : sumIntegralDef sc'.n (fun m μ => ∑ i ∈ Finset.univ, (fun _ => (1 : ℝ≥0)) i * a i m μ)
        (fun m μ => ∑ i ∈ Finset.univ, (fun _ => (1 : ℝ≥0)) i * a i m μ) ≤ T := by
      rw [h_sum_eq_hyp_50]
      exact (convex_measure_le_of_measurable_lem_44 (WittSubspaceNs8.convex_measure_le_lem_3280 _) (WittSubspaceNs8.convex_measure_le_lem_1214 _) S''.convex_measure_eq_lem_2594.1).trans h_le_hyp_2138
    have h_sum_hyp_8 : 100 * sc'.e * sc'.T ≤ 1 := by
      show 100 * e' * T ^ 20 ≤ 1
      rw [matrix_linear_eq_zero_lem_1192, show 100 * (120 * artin_galois_eq_lem_8148) * T ^ 20 = 12000 * artin_galois_eq_lem_8148 * T ^ 20 by ring]
      exact h_step_hyp_23674 (by omega) (by norm_num) (by norm_num) h_lt_hyp_1408.le le_rfl
    have h2 : norm_integral_eq_of_measurable_lem (S'.Y X) ^ 2 ≤ 8 * T := by
      have := (abs_le.mp h).2
      linarith only [this, h_step_hyp_9926, h_sum_hyp_8, val_fld_5822]
    have h3 : Real.sqrt (8 * T) = 2 * Real.sqrt (2 * T) := by
      rw [show (8 : ℝ) * T = 2 ^ 2 * (2 * T) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [← h3, ← Real.sqrt_sq (convex_measure_eq_zero_lem_728 (S'.Y X))]
    exact Real.sqrt_le_sqrt h2
  ·
    intro X hX Δ _ Z κ hXZ IsConvexMeasureExistsPred82 h_mem_hyp_2262 hκ
    have hq4 : 4 * T * g.β ≤ matrix_linear_exists_lem_1364 := by
      have h1 : (g.β * T) ^ 2 ≤ (g.β * T) ^ c := h_mvpoly_poly_eq_hyp_38 (by omega)
      have h2 : sc.Y * (g.β * T) ^ c ≤ matrix_linear_exists_lem_1364 := h_step_hyp_61986 le_rfl
      have h3 : (g.β * T) ^ c ≤ sc.Y * (g.β * T) ^ c := le_mul_of_one_le_left (by positivity) h_le_hyp_11368
      have h4 : 4 * T * g.β ≤ (g.β * T) ^ 2 := by
        rw [sq]; nlinarith only [hX1, h_le_hyp_286, h_le_hyp_13692, h_ne_zero_hyp_1696, h_le_hyp_2482]
      linarith only [h1, h2, h3, h4]
    have h := CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_abs_zmod_lem w S' hX IsConvexMeasureExistsPred82 hXZ
      (h_mem_hyp_2262.trans ((h_step_hyp_19836 (show 10 ≤ 20 by norm_num)).trans h_le_hyp_7812)) κ (fun d => by
        refine (hκ d).trans ?_
        show T ≤ g.β⁻¹ * matrix_linear_exists_lem_1364 / 4
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), ← div_eq_inv_mul, le_div_iff₀ h_ne_zero_hyp_1696]
        linarith only [hq4])
    refine h.trans ?_
    show 50 * e' ≤ (T ^ 20)⁻¹
    rw [inv_eq_one_div, le_div_iff₀ (by positivity), matrix_linear_eq_zero_lem_1192,
      show 50 * (120 * artin_galois_eq_lem_8148) * T ^ 20 = 6000 * artin_galois_eq_lem_8148 * T ^ 20 by ring]
    exact h_step_hyp_23674 (by omega) (by norm_num) (by norm_num) h_lt_hyp_1408.le le_rfl
  ·
    intro X hX Δ Z IsConvexMeasureExistsPred82 h_mem_hyp_2262
    have h := CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_148 w S' hX IsConvexMeasureExistsPred82 (h_mem_hyp_2262.trans (h_step_hyp_19836 (show 10 ≤ 20 by norm_num)))
    refine le_trans ?_ h
    apply neg_le_neg
    show 100 * e' * T ^ 20 ≤ (T ^ 20)⁻¹
    rw [inv_eq_one_div, le_div_iff₀ (by positivity), matrix_linear_eq_zero_lem_1192,
      show 100 * (120 * artin_galois_eq_lem_8148) * T ^ 20 * T ^ 20 = 12000 * artin_galois_eq_lem_8148 * T ^ 40 by ring]
    exact h_step_hyp_23674 (by omega) (by norm_num) (by norm_num) h_lt_hyp_1408.le le_rfl
  ·
    intro X hX
    have hA2 : norm_integral_eq_of_measurable_lem (h_step_hyp_19542.Y X) ^ 2 ≤ T + 1 := by
      have h := (abs_le.mp (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w h_step_hyp_19542 hX)).2
      have hg : sumIntegralDef matrix_linear_eq_lem_7046.n (g.sumDef_520 iA artinGaloisDef_970) (g.sumDef_520 iA artinGaloisDef_970) ≤ T := by
        refine (convex_measure_le_of_measurable_lem_44 h_step_hyp_59512 h_eq_hyp_76 h_step_hyp_28238.1).trans ?_
        show ((1 : ℕ) : ℝ) * (g.K * g.η) ≤ T
        rw [Nat.cast_one, one_mul]; exact h_log_le_hyp_1056
      have h_sum_hyp_8 : 100 * matrix_linear_eq_lem_7046.e * matrix_linear_eq_lem_7046.T ≤ 1 := by
        show 100 * artin_galois_eq_lem_8148 * T ≤ 1
        have := h_step_hyp_23674 (j := 1) (C := 100) (by omega) (by norm_num) (by norm_num) h_lt_hyp_1408.le le_rfl
        simpa using this
      linarith only [h, hg, h_sum_hyp_8]
    have val_fld_2436 : norm_integral_eq_of_measurable_lem (JB.Y X) ^ 2 ≤ T + 1 := by
      have h := (abs_le.mp (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w JB hX)).2
      have h_step_hyp_32502 : g.CoreArithmeticNs2604 (scheme_eq_lem_284.IsSumLtPred4 iA) := by
        rw [← scheme_eq_lem_284.convex_measure_eq_lem_3608 (h_step_hyp_3272.trans htA)]; exact WittSubspaceNs8.convex_measure_le_lem_3280 _
      have h_eq_hyp_8844 : ∀ m μ, scheme_eq_lem_284.IsSumLtPred4 iA m μ ≤ 1 := by
        rw [← scheme_eq_lem_284.convex_measure_eq_lem_3608 (h_step_hyp_3272.trans htA)]; exact WittSubspaceNs8.convex_measure_le_lem_1214 _
      have hg : sumIntegralDef sc.n (scheme_eq_lem_284.IsSumLtPred4 iA) (scheme_eq_lem_284.IsSumLtPred4 iA) ≤ T :=
        (convex_measure_le_of_measurable_lem_44 h_step_hyp_32502 h_eq_hyp_8844 JB.convex_measure_eq_lem_2594.1).trans h_le_hyp_2138
      have h_sum_hyp_8 : 100 * sc.e * sc.T ≤ 1 := by
        have := h_step_hyp_23674 (j := 1) (C := 100) (by omega) (by norm_num) (by norm_num) he0.le he
        simpa using this
      linarith only [h, hg, h_sum_hyp_8]
    have hΔ : tensorLiouvilleDef_126 (h_step_hyp_19542.Y X ⊞₂ JB.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (V X)) - tensorLiouvilleDef_126 (h_step_hyp_19542.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (V X)) -
        tensorLiouvilleDef_126 (JB.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (V X)) ≤ 3 * (T ^ 20)⁻¹ := by
      have h1 : tensorLiouvilleDef_126 (h_step_hyp_19542.Y X ⊞₂ JB.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (V X)) ≤ (T ^ 20)⁻¹ := by
        rw [← h_sum_eq_hyp_14 X]; exact h_step_hyp_22042 X hX
      have h2 := CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_148 w h_step_hyp_19542 hX (h_step_hyp_29060 X hX) (val_fld_5230 X hX)
      have h3 := CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_148 w JB hX (h_step_hyp_29060 X hX) (val_fld_5230 X hX)
      have h2' : 100 * matrix_linear_eq_lem_7046.e * matrix_linear_eq_lem_7046.T ≤ (T ^ 20)⁻¹ := by
        show 100 * artin_galois_eq_lem_8148 * T ≤ (T ^ 20)⁻¹
        rw [inv_eq_one_div, le_div_iff₀ (by positivity),
          show 100 * artin_galois_eq_lem_8148 * T * T ^ 20 = 100 * artin_galois_eq_lem_8148 * T ^ 21 by ring]
        exact h_step_hyp_23674 (by omega) (by norm_num) (by norm_num) h_lt_hyp_1408.le le_rfl
      have h_eq_hyp_9622 : 100 * sc.e * sc.T ≤ (T ^ 20)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ (by positivity),
          show 100 * sc.e * T * T ^ 20 = 100 * sc.e * T ^ 21 by ring]
        exact h_step_hyp_23674 (h_le_hyp_148 (by omega)) (by norm_num) (by norm_num) he0.le he
      linarith only [h1, h2, h3, h2', h_eq_hyp_9622]
    have hM := core_arithmetic_le_lem_1914 (h_step_hyp_19542.Y X) (JB.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (V X)) h_le_hyp_13692 hA2 val_fld_2436 hΔ
    have hC := h_step_hyp_10702 X hX
    rw [h_sum_eq_hyp_14 X]
    have hsplit : dist ((prop_fld_1008.Y (fun ω => ((X ω).val : ZMod sumDef_204)) ⊞₂ r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (V X)) ⊞₂
          (JB.Y X ⊞₂ r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (V X)))
        ((h_step_hyp_19542.Y X ⊞₂ r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (V X)) ⊞₂ (JB.Y X ⊞₂ r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (V X))) ≤ 50 * artin_galois_eq_lem_8148 := by
      refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
      rw [dist_self, add_zero]; exact hC
    have h_le_hyp_7904 : 50 * artin_galois_eq_lem_8148 ≤ (T ^ 3)⁻¹ / 2 := by
      rw [inv_eq_one_div, div_div, le_div_iff₀ (by positivity),
        show 50 * artin_galois_eq_lem_8148 * (T ^ 3 * 2) = 100 * artin_galois_eq_lem_8148 * T ^ 3 by ring]
      exact h_step_hyp_23674 (by omega) (by norm_num) (by norm_num) h_lt_hyp_1408.le le_rfl
    calc _ ≤ _ := dist_triangle _ ((h_step_hyp_19542.Y X ⊞₂ r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (V X)) ⊞₂
            (JB.Y X ⊞₂ r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (V X))) _
      _ ≤ 50 * artin_galois_eq_lem_8148 + (T ^ 3)⁻¹ / 2 := add_le_add hsplit hM
      _ ≤ (T ^ 3)⁻¹ := by linarith only [h_le_hyp_7904]

end AnalyticZeroFree
