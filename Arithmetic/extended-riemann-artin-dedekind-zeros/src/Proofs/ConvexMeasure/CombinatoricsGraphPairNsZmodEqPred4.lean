module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.MatrixLinear.AnalyticZeroFreeArtinGaloisMatrix
public import Proofs.ConvexMeasure.ConvexMeasureNs1508Log12
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ConvexMeasureLogPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ArtinGaloisLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ArtinGaloisLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90
public import Proofs.CoreArithmetic.CoreArithmeticNs3434CoreArithmetic676
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphPairNs

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def IsZmodEqPred4 (e : CombinatoricsGraphPairNs Unit Empty σ) {Q : σ → ℕ} (a : ℕ) (X' : Box (e.matrix_linear_prop_lem_860 a Q)) : ZMod (e.matrix_linear_prop_lem_860 a Q (e.up ())) :=
  X' (e.up ())

theorem convex_measure_prop_lem_1014 (e : CombinatoricsGraphPairNs Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (ha : e.MatrixLinearNs364 a Q) : CoreArithmeticNs118 (e.IsZmodEqPred4 (Q := Q) a) := by
  exact CoreArithmeticNs3434.core_arithmetic_prop_lem_1512 (Q := e.matrix_linear_prop_lem_860 a Q) (e.up ())

def IsZmodEqPred38 (e : CombinatoricsGraphPairNs Unit Empty σ) {Q : σ → ℕ} (a : ℕ) (X' : Box (e.matrix_linear_prop_lem_860 a Q)) : ZMod (Q (e.lo ())) :=
  ((e.convexMeasureDef_160 a X' () : ℕ) : ZMod (Q (e.lo ())))

theorem convex_measure_prop_lem_1780 (e : CombinatoricsGraphPairNs Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (ha : e.MatrixLinearNs364 a Q) : CoreArithmeticNs118 (e.IsZmodEqPred38 (Q := Q) a) := by
  exact CoreArithmeticNs3434.core_arithmetic_prop_lem_2238 e ha ()

set_option maxHeartbeats 800000 in
open Classical in
theorem convex_measure_prop_of_log_inj_lem_24 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} (e : CombinatoricsGraphPairNs Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (ha : e.MatrixLinearNs364 a Q), a ≤ 2 →
    ∀ {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → ∀ {Hn : ℝ},
    (∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) → ∀ wi : ℤ, 0 ≤ wi → (wi : ℝ) ≤ Hn →
    (∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) → Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ) →
    Hn * sc.T ^ 4 * Q (e.lo ()) ≤ Q (e.up ()) → ∀ t : ℝ≥0, 1 ≤ t → ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → ∀ R : ℕ, (t : ℝ) * (2 * sc.G + 1) + 4 ≤ R →
    ∀ {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {X Y : ℕ → ℝ → ℝ≥0}
      (IsIdealCoeffSumIffPred : w.ConvexMeasureNs1206 sc (e.matrix_linear_prop_lem_860 a Q (e.up ())) X) (h_step_hyp_48312 : w.ConvexMeasureNs1206 sc (Q (e.lo ())) Y) (δ₀ : ℝ),
    sc.ω.ConvexMeasureNs2124 (1 / 8) (fun P =>
      ∀ E₁ E₂ : towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) →
        (Function.Injective fun v => ((ν v : ℤ) : PrimeZmodPrimeStruct P)) → ((a : ℕ) : PrimeZmodPrimeStruct P) ≠ 0 →
        (∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : PrimeZmodPrimeStruct P) ≠ 0) →
        ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F,
          (∀ v, z (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) =
            t • (w.cone_2 P sc.n (st (e.up ())) (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
              w.cone_2 P sc.n (st (e.lo ())) E₂)) →
          dist (((k : ℝ≥0) * t)⁻¹ • convexMeasureDef_844 (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) z
              ((((wi : ℤ) : PrimeZmodPrimeStruct P) + ((a : ℕ) : PrimeZmodPrimeStruct P)⁻¹ : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)))
            (w.cone_2 P sc.n X (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.cone_2 P sc.n Y E₂) ≤ δ₀) →
    sc.e ≤ (sc.T ^ c)⁻¹ →
      MatrixLinearExpansionNs (tensorLiouvilleDef_10 (e.ex a wi) (e.convex_measure_prop_lem_310 ha wi)
          (polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
            tensorLiouvilleDef_10 (e.wittSubspaceDef_454 (ν v)) (e.core_arithmetic_prop_lem_1088 (ν v)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)))
        (add (tensorLiouvilleDef_10 (e.IsZmodEqPred4 a) (e.convex_measure_prop_lem_1014 ha) IsIdealCoeffSumIffPred.toArtinGaloisNs814.toConvexMeasureNs1988)
          (tensorLiouvilleDef_10 (e.IsZmodEqPred38 a) (e.convex_measure_prop_lem_1780 ha) h_step_hyp_48312.toArtinGaloisNs814.toConvexMeasureNs1988))
        (δ₀ + sc.T ^ (-((1 / 3 : ℝ) ^ 5)) + 30 / t) := by
  refine ⟨1000, ?_⟩
  intro w sc e Q _ a _ ha matrix_linear_eq_lem_2406 k ν hν prop_fld_1940 h_mem_hyp_2636 Hn h_step_hyp_12624 wi hw0 hwH hoff h_log_hyp_368 hQ t ht hΛ R hR st J core_arithmetic_eq_lem_17984 sY IsIdealCoeffSumIffPred h_step_hyp_48312 δ₀
    hyp he X' hX'
  open ConvexMeasureNs1508 in
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have val_fld_2864 : 0 < sc.T := by linarith
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h_lt_hyp_462 : 0 < t := lt_of_lt_of_le one_pos ht
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  have polynomial_rings_lt_lem_106 : 1 ≤ a := ha.1
  have h_le_hyp_1782 : 1 ≤ Hn := le_trans (by exact_mod_cast (h_step_hyp_12624 ⟨0, core_arithmetic_exists_lem_758⟩).1) (h_step_hyp_12624 ⟨0, core_arithmetic_exists_lem_758⟩).2
  have h_step_hyp_58010 : sc.T ^ 2 ≤ sc.T ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have matrix_linear_eq_lem_6442 : sc.e ≤ (sc.T ^ 2)⁻¹ := he.trans (inv_anti₀ (by positivity) h_step_hyp_58010)
  obtain ⟨h_le_hyp_3414, -, -, h_eq_hyp_8792⟩ := core_arithmetic_le_lem_104 hT h_step_hyp_47444 core_arithmetic_eq_lem_1284 hΛ
  set zmodDef_102 : towerBound → Box Q := fun o => e.ex a wi (X' o) with h_step_hyp_57364
  have h_step_hyp_14060 : MatrixLinearNs1134 zmodDef_102 := convex_measure_eq_lem_5558 (e.convex_measure_prop_lem_310 ha wi) X' hX'
  obtain ⟨h_step_hyp_15314, polynomial_rings_le_of_mvpoly_poly_lem_152, h_eq_hyp_636, h_step_hyp_55576⟩ := convex_measure_eq_lem_7050 e ha matrix_linear_eq_lem_2406 hw0 h_le_hyp_1782 hwH (T := sc.T) (by linarith) hQ hX'
  set z : Fin k → ConvexMeasureNs1988 w (Box Q) := fun v =>
    tensorLiouvilleDef_10 (e.wittSubspaceDef_454 (ν v)) (e.core_arithmetic_prop_lem_1088 (ν v)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) with h_step_hyp_5108
  set pt : ℤ × ℤ := ((a : ℤ) * wi + 1, (a : ℤ)) with h_step_hyp_26048
  have matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt :=
    ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by simp [h_step_hyp_26048]; ring⟩,
      fun v h => hoff v (by simp only [h_step_hyp_26048] at h; linear_combination h)⟩
  set S₁ : ℝ := sc.G * sc.T ^ 2 with hS₁
  have h_le_hyp_5406 : sc.T ^ 3 ≤ S₁ := by rw [hS₁, pow_succ']; nlinarith [pow_pos val_fld_2864 2]
  have h_le_hyp_1568 : 100 ≤ S₁ := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 3]
  have h_le_hyp_14480 : sc.G ≤ S₁ := by rw [hS₁]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 2]
  set R₁ : ℝ := sc.G + sc.G + 1 / S₁ with hR₁
  set D₁ : ℝ := sc.G + sc.G + 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S₁ with h_le_hyp_11480
  set o : ℝ := sc.e + sc.e + 1 / S₁ with ho
  have h_step_hyp_39224 : ∀ {h_mvpoly_poly_eq_hyp_28 h_mvpoly_poly_hyp_6 : ℕ} [NeZero h_mvpoly_poly_eq_hyp_28] [NeZero h_mvpoly_poly_hyp_6] {a' c' : ℕ → ℝ → ℝ≥0} (MatrixLinearNs1768 : w.ConvexMeasureNs1206 sc h_mvpoly_poly_eq_hyp_28 a')
      (matrixDef_326 : w.ConvexMeasureNs1206 sc h_mvpoly_poly_hyp_6 c') {B : towerBound → ZMod h_mvpoly_poly_eq_hyp_28} {V : towerBound → ZMod h_mvpoly_poly_hyp_6}, MatrixLinearNs1134 B → MatrixLinearNs1134 V →
      w.ConvexMeasureNs14 (MatrixLinearNs1768.Y B ⊞₂ matrixDef_326.Y V) R₁ D₁ o := by
    intro h_mvpoly_poly_eq_hyp_28 h_mvpoly_poly_hyp_6 _ _ a' c' MatrixLinearNs1768 matrixDef_326 B V hB hV
    exact log_prop_lem_12 sc.ω h_le_hyp_1568 h_le_hyp_14480 h_le_hyp_14480 h_le_hyp_14480 h_le_hyp_14480 (h_le_hyp_3414.trans' (by rw [hS₁])) (MatrixLinearNs1768.approx _ hB) (matrixDef_326.approx _ hV)
  have val_fld_5684 : ∀ X : towerBound → Box Q, MatrixLinearNs1134 X → ∀ v, w.ConvexMeasureNs14 ((z v).Y X) R₁ D₁ o := by
    intro X hX v
    rw [h_step_hyp_5108, core_arithmetic_ne_zero_lem_216 e J (ν v) X]
    exact h_step_hyp_39224 (J _) (J _) (convex_measure_eq_lem_5760 (convex_measure_eq_lem_5558 (e.core_arithmetic_prop_lem_1088 (ν v)) X hX) _)
      (convex_measure_eq_lem_5760 hX _)
  have h_lt_hyp_1084 : 0 < S₁ := by linarith
  have h_le_hyp_7682 : 1 / S₁ ≤ (sc.T ^ 2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by rw [hS₁]; exact le_mul_of_one_le_left (by positivity) (by linarith))
  have h_le_hyp_15438 : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by
    rw [one_div]; refine inv_anti₀ (by norm_num) ?_
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 2; norm_num at this ⊢; linarith
  have h_le_hyp_4576 : 0 ≤ 1 / S₁ := by positivity
  have h_le_hyp_1724 : 0 ≤ o := by rw [ho]; linarith
  have h_le_hyp_2198 : o ≤ 3 * (sc.T ^ 2)⁻¹ := by rw [ho]; linarith
  have h_le_hyp_1830 : o ≤ 1 := by linarith
  have h_le_hyp_12184 : 1 ≤ R₁ := by rw [hR₁]; linarith
  have h_log_le_hyp_1036 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have h_le_hyp_13018 : 0 ≤ D₁ := by
    rw [h_le_hyp_11480]; have : 0 ≤ 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S₁ := mul_nonneg (by linarith) h_log_le_hyp_1036
    linarith
  have h_le_hyp_13170 : R₁ + o ≤ 2 * sc.G + 1 := by
    have h1 : sc.e ≤ 1 / 100 := sc.tot_deg_le_lem_36.trans (by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT)
    rw [hR₁, ho]; linarith
  set R₀ : ℕ := ⌈(t : ℝ) * (R₁ + o) + 4⌉₊ with hR₀
  have h_le_hyp_7686 : (t : ℝ) * (R₁ + o) + 4 ≤ R₀ := Nat.le_ceil _
  have h_le_hyp_446 : (R₀ : ℝ) ≤ t * (R₁ + o) + 5 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (t : ℝ) * (R₁ + o) + 4); linarith
  have h_le_hyp_12428 : R₀ ≤ R := by
    apply Nat.ceil_le.2
    have : (t : ℝ) * (R₁ + o) ≤ t * (2 * sc.G + 1) := mul_le_mul_of_nonneg_left h_le_hyp_13170 (by positivity)
    linarith
  have h_step_hyp_2664 : ∀ v, WittSubspaceNs982 (z v) ((R₀ : ℝ) / t) o := by
    intro v Z IsConvexMeasureExistsPred82
    obtain ⟨u, hu, hdu⟩ := val_fld_5684 Z IsConvexMeasureExistsPred82 v
    refine ⟨u, ConvexMeasureExactNs.mono hu.range ?_, hdu⟩
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < t)]
    have h1 : (0 : ℝ) ≤ t * o := mul_nonneg (by positivity) h_le_hyp_1724
    linarith
  have h_eq_hyp_22 := convex_measure_prop_of_inj_lem_2 hν matrix_linear_exists_lem_288 core_arithmetic_exists_lem_758 h_lt_hyp_462 h_le_hyp_12428 z h_step_hyp_2664 zmodDef_102 h_step_hyp_14060
  set u : ℝ := sc.T ^ (1 / 100 : ℝ) with hu
  have hu3 : 3 ≤ u := le_trans (by exact_mod_cast prop_fld_1940) h_mem_hyp_2636
  have h_le_hyp_13306 : u ^ (100 : ℕ) = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have h_le_hyp_6540 : (100 : ℝ) ≤ u ^ (99 : ℕ) := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hu3 99)
  have h_step_hyp_98 : 100 * u ≤ sc.T := by
    rw [← h_le_hyp_13306, show (100 : ℕ) = 99 + 1 from rfl, pow_succ]
    have := mul_le_mul_of_nonneg_right h_le_hyp_6540 (by linarith : (0 : ℝ) ≤ u); linarith
  have h_le_hyp_11818 : (k : ℝ) ≤ sc.T := by linarith
  set MatrixLinearNs1458 : ℝ := 3 * Hn with h_le_hyp_768
  have h_le_hyp_2720 : 1 ≤ MatrixLinearNs1458 := by rw [h_le_hyp_768]; linarith
  have h_abs_hyp_86 : ∀ v, |(ν v : ℝ)| ≤ MatrixLinearNs1458 := fun v => by
    have h0 : (0 : ℝ) ≤ ν v := by exact_mod_cast (by linarith [(h_step_hyp_12624 v).1] : (0 : ℤ) ≤ ν v)
    rw [abs_of_nonneg h0, h_le_hyp_768]; linarith [(h_step_hyp_12624 v).2]
  have h_log_le_hyp_354 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h_log_le_hyp_464 : Real.log MatrixLinearNs1458 ≤ sc.T := by
    rw [h_le_hyp_768, Real.log_mul (by norm_num) (by linarith)]; linarith
  have h_weighted_homog_hyp_8 : (0 : ℝ) ≤ wi := by exact_mod_cast hw0
  have h_le_hyp_6916 : (1 : ℝ) ≤ a := by exact_mod_cast polynomial_rings_lt_lem_106
  have h_ideal_hyp_156 : (a : ℝ) ≤ 2 := by exact_mod_cast matrix_linear_eq_lem_2406
  have h_abs_hyp_172 : |(pt.1 : ℝ)| ≤ MatrixLinearNs1458 ∧ |(pt.2 : ℝ)| ≤ MatrixLinearNs1458 := by
    have h_le_hyp_5528 : (0 : ℝ) ≤ a * wi := mul_nonneg (by linarith) h_weighted_homog_hyp_8
    have h_le_hyp_1656 : (a : ℝ) * wi ≤ 2 * Hn := (mul_le_mul_of_nonneg_right h_ideal_hyp_156 h_weighted_homog_hyp_8).trans (by linarith)
    show |((((a : ℤ) * wi + 1 : ℤ)) : ℝ)| ≤ 3 * Hn ∧ |(((a : ℤ)) : ℝ)| ≤ 3 * Hn
    push_cast
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨r, h_step_hyp_55262, hr1, norm_le_lem_480⟩ := convex_measure_prop_of_log_inj_lem_8 (w := w) (sc := sc) (Γ := Box Q) core_arithmetic_exists_lem_758 h_le_hyp_11818 hν h_le_hyp_2720 h_abs_hyp_86
    h_log_le_hyp_464 matrix_linear_exists_lem_288 h_abs_hyp_172 ht h_le_hyp_12184 h_le_hyp_13018 h_le_hyp_1724 h_le_hyp_1830 h_le_hyp_7686 h_le_hyp_446 (core_arithmetic_le_lem_104 hT h_step_hyp_47444 core_arithmetic_eq_lem_1284 hΛ).2.1 z zmodDef_102 h_step_hyp_14060 (val_fld_5684 zmodDef_102 h_step_hyp_14060)
  have hUp : MatrixLinearNs1134 fun o => e.IsZmodEqPred4 a (X' o) := convex_measure_eq_lem_5558 (e.convex_measure_prop_lem_1014 ha) X' hX'
  have h_le_hyp_4390 : MatrixLinearNs1134 fun o => e.IsZmodEqPred38 a (X' o) := convex_measure_eq_lem_5558 (e.convex_measure_prop_lem_1780 ha) X' hX'
  set tgt := IsIdealCoeffSumIffPred.Y (fun o => e.IsZmodEqPred4 a (X' o)) ⊞₂ h_step_hyp_48312.Y (fun o => e.IsZmodEqPred38 a (X' o)) with h_mem_hyp_44
  have h_step_hyp_22600 : w.ConvexMeasureNs14 tgt R₁ D₁ o := h_step_hyp_39224 IsIdealCoeffSumIffPred h_step_hyp_48312 hUp h_le_hyp_4390
  have h_eq_hyp_7142 : (fun o => e.IsZmodEqPred38 a (X' o)) = fun o => zmodDef_102 o (e.lo ()) := funext fun o => polynomial_rings_le_of_mvpoly_poly_lem_152 o
  have hB : ∀ v, MatrixLinearNs1134 fun o => e.wittSubspaceDef_454 (ν v) (zmodDef_102 o) (e.up ()) := fun v =>
    convex_measure_eq_lem_5760 (convex_measure_eq_lem_5558 (e.core_arithmetic_prop_lem_1088 (ν v)) zmodDef_102 h_step_hyp_14060) _
  have h_step_hyp_16900 : MatrixLinearNs1134 fun o => zmodDef_102 o (e.lo ()) := convex_measure_eq_lem_5760 h_step_hyp_14060 _
  have h_step_hyp_61964 := sc.ω.matrix_linear_mem_lem_1724 Finset.univ (fun _ => 3 / sc.T) _ (fun v _ =>
    zmod_ne_lem_62 matrix_linear_eq_lem_6442 (J (e.up ())) (J (e.lo ())) (hB v) h_step_hyp_16900)
  have h_step_hyp_15548 := zmod_ne_lem_62 matrix_linear_eq_lem_6442 IsIdealCoeffSumIffPred h_step_hyp_48312 hUp h_le_hyp_4390
  have h_le_hyp_8008 := log_inj_ne_of_abs_lem sc.ω hν h_le_hyp_1782 h_step_hyp_12624 polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 hw0 hwH hoff
  have hτ : sc.τ ≤ (sc.T ^ 4)⁻¹ / 16 := by
    have h_le_hyp_2690 : sc.e ≤ 1 / 2 := sc.tot_deg_le_lem_36.trans (by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by linarith))
    have h1 : sc.e / sc.T ≤ 1 / (2 * sc.T) := by
      rw [div_le_div_iff₀ val_fld_2864 (by positivity)]; nlinarith only [h_le_hyp_2690, val_fld_2864]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.prop_fld_2020
      _ ≤ (1 / (2 * sc.T)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = (sc.T ^ 4)⁻¹ / 16 := by field_simp; ring
  have val_fld_1524 : 0 ≤ (sc.T ^ 4)⁻¹ := by positivity
  haveI : Nonempty (Fin k) := ⟨⟨0, core_arithmetic_exists_lem_758⟩⟩
  have h_step_hyp_55342 := ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω
      (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω norm_le_lem_480 hyp) h_step_hyp_61964) h_step_hyp_15548) h_le_hyp_8008) le_rfl (Q' := fun P =>
      dist (w.A.primeDef_126 P r) (w.A.primeDef_126 P tgt) ≤ 15 / sc.T + o + 10 / t + δ₀) (by
    rintro P h_step_hyp_36616 ⟨⟨⟨⟨hP1, hP2⟩, h_eq_hyp_1636⟩, h_step_hyp_23492⟩, hinj, h_supp_mem_hyp_66, h_not_hyp_98⟩
    obtain ⟨E₁, E₂, hE, h_step_hyp_23638, h_step_hyp_29610⟩ := zmod_ne_of_prime_lem e J h_step_hyp_14060 h_step_hyp_36616
    have h_step_hyp_19514 : MatrixLinearNs1134 E₂ := convex_measure_eq_lem_7358 hE
    set y : Fin k → (w.A.res P).M.F := fun v =>
      w.cone_2 P sc.n (st (e.up ())) (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
        w.cone_2 P sc.n (st (e.lo ())) E₂ with hy
    have hyv : ∀ v, dist (w.A.primeDef_126 P ((z v).Y zmodDef_102)) (y v) ≤ 5 / sc.T := by
      intro v
      have h_step_hyp_11432 := core_arithmetic_ne_zero_lem_216 e J (ν v) zmodDef_102
      rw [show (z v).Y zmodDef_102 = _ from h_step_hyp_11432]
      refine h_eq_hyp_1636 v (Finset.mem_univ _) _ E₂ ?_ h_step_hyp_19514 ?_ (h_step_hyp_29610.trans (by linarith))
      · have := sum_zmod_eq_lem_24 hE (c₁ := 1) ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) isUnit_one
        simpa only [one_mul] using this
      · have h1 := zmod_ne_lem_66 (M := (P : ℕ) ^ sc.n) (E₁ := E₁) (E₂ := E₂) (V₁ := core_arithmetic_iff_lem_206 fun o => zmodDef_102 o (e.up ()))
          (V₂ := core_arithmetic_iff_lem_206 fun o => zmodDef_102 o (e.lo ())) (W := core_arithmetic_iff_lem_206 fun o => e.wittSubspaceDef_454 (ν v) (zmodDef_102 o) (e.up ())) 1 (ν v)
        have h3 : card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => e.wittSubspaceDef_454 (ν v) (zmodDef_102 o) (e.up ())) o ≠
            1 * core_arithmetic_iff_lem_206 (fun o => zmodDef_102 o (e.up ())) o + ν v * core_arithmetic_iff_lem_206 (fun o => zmodDef_102 o (e.lo ())) o) ≤ (sc.T ^ 4)⁻¹ := by
          simp only [one_mul]
          exact h_step_hyp_55576 (ν v) (by linarith [(h_step_hyp_12624 v).1]) (h_step_hyp_12624 v).2
        simp only [Int.cast_one, one_mul] at h1 h3
        linarith
    have h_eq_hyp_8354 : ∀ v, |(y v).integrable_integral_eq_of_tendsto_lem| ≤ 5 / sc.T := by
      intro v
      have h0 : (w.A.primeDef_126 P ((z v).Y zmodDef_102)).integrable_integral_eq_of_tendsto_lem = 0 := by
        rw [CoreArithmeticNs3434.core_arithmetic_eq_of_prime_lem_36]; exact (z v).mean zmodDef_102 h_step_hyp_14060
      have := FilteredRingGrading.abs_le_lem_2170 (L := (w.A.res P).M.Sub Unit) (by exact (w.A.res P).mass)
        (w.A.primeDef_126 P ((z v).Y zmodDef_102)) (y v)
      rw [h0, zero_sub, abs_neg] at this
      exact this.trans (hyv v)
    have h_inj_hyp_128 : Function.Injective fun v : Fin k => (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) :=
      fun v v' h => hinj (OnePoint.coe_injective h)
    set z' : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F := fun p =>
      t • y (Function.invFun (fun v : Fin k => (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) p) with hz'
    have h_step_hyp_21096 : ∀ v, z' (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) = t • y v := fun v =>
      congrArg (fun x => t • y x) (Function.leftInverse_invFun h_inj_hyp_128 v)
    set s : PrimeZmodPrimeStruct P := ((wi : ℤ) : PrimeZmodPrimeStruct P) + ((a : ℕ) : PrimeZmodPrimeStruct P)⁻¹ with hs
    have h_sum_hyp_34 : ∀ v, s ≠ ((ν v : ℤ) : PrimeZmodPrimeStruct P) := by
      intro v h
      apply h_not_hyp_98 v
      push_cast
      rw [← h, hs]
      field_simp
      ring
    have h_ideal_hyp_36 : s * (pt.2 : PrimeZmodPrimeStruct P) = (pt.1 : PrimeZmodPrimeStruct P) := by
      rw [h_step_hyp_26048, hs]; push_cast; field_simp
    have hA := hP1 hinj s h_sum_hyp_34 h_ideal_hyp_36 y z' h_step_hyp_21096
    have hH := hP2 E₁ E₂ hE hinj h_supp_mem_hyp_66 h_not_hyp_98 z' h_step_hyp_21096
    have hunit : IsUnit ((a : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := by
      have hnd : ¬ (P : ℕ) ∣ a := fun hd => h_supp_mem_hyp_66 ((CharP.cast_eq_zero_iff (PrimeZmodPrimeStruct P) (P : ℕ) a).2 hd)
      have hcop : Nat.Coprime a ((P : ℕ) ^ sc.n) :=
        Nat.Coprime.pow_right sc.n ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd).symm
      rw [Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime a _).2 hcop
    have h_step_hyp_42726 : MatrixLinearNs1134 fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
        (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω := by
      have := sum_zmod_eq_lem_24 hE (((a : ℤ) * wi + 1 : ℤ) : ZMod ((P : ℕ) ^ sc.n)) hunit
      convert this using 2 with ω
      push_cast; ring
    have h_step_hyp_30986 : card_abs_prod_le_lem (fun o => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
        (E₁ o + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o) + E₂ o ≠
          matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 fun o => e.IsZmodEqPred4 a (X' o)) o) ≤ 3 * (sc.T ^ 4)⁻¹ := by
      have h1 := zmod_ne_lem_66 (M := (P : ℕ) ^ sc.n) (E₁ := E₁) (E₂ := E₂) (V₁ := core_arithmetic_iff_lem_206 fun o => zmodDef_102 o (e.up ()))
        (V₂ := core_arithmetic_iff_lem_206 fun o => zmodDef_102 o (e.lo ())) (W := core_arithmetic_iff_lem_206 fun o => e.IsZmodEqPred4 a (X' o)) (a : ℤ) ((a : ℤ) * wi + 1)
      have h3 : card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => e.IsZmodEqPred4 a (X' o)) o ≠ (a : ℤ) * core_arithmetic_iff_lem_206 (fun o => zmodDef_102 o (e.up ())) o +
          ((a : ℤ) * wi + 1) * core_arithmetic_iff_lem_206 (fun o => zmodDef_102 o (e.lo ())) o) ≤ 2 * (sc.T ^ 4)⁻¹ := by
        refine le_of_eq_of_le ?_ h_eq_hyp_636
        congr 1; funext o; congr 1; simp only [core_arithmetic_iff_lem_206, CombinatoricsGraphPairNs.IsZmodEqPred4]; ring
      have h2 : card_abs_prod_le_lem (fun o => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
          (E₁ o + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o) + E₂ o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 fun o => e.IsZmodEqPred4 a (X' o)) o) =
          card_abs_prod_le_lem (fun o => ((a : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₁ o +
            (((a : ℤ) * wi + 1 : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 fun o => e.IsZmodEqPred4 a (X' o)) o) := by
        congr 1; funext o; congr 1; push_cast; ring
      rw [h2]; linarith
    have h_step_hyp_28424 : card_abs_prod_le_lem (fun o => E₂ o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 fun o => e.IsZmodEqPred38 a (X' o)) o) ≤ 3 * (sc.T ^ 4)⁻¹ := by
      rw [h_eq_hyp_7142]; linarith
    have hT' := h_step_hyp_23492 _ E₂ h_step_hyp_42726 h_step_hyp_19514 h_step_hyp_30986 h_step_hyp_28424
    have hsum : (∑ v, (dist (w.A.primeDef_126 P ((z v).Y zmodDef_102)) (y v) + |(y v).integrable_integral_eq_of_tendsto_lem|)) / k ≤ 10 / sc.T := by
      have h_le_hyp_568 : (0 : ℝ) < k := by exact_mod_cast core_arithmetic_exists_lem_758
      rw [div_le_iff₀ h_le_hyp_568]
      calc (∑ v, (dist (w.A.primeDef_126 P ((z v).Y zmodDef_102)) (y v) + |(y v).integrable_integral_eq_of_tendsto_lem|)) ≤ ∑ _v : Fin k, 10 / sc.T :=
            Finset.sum_le_sum fun v _ => (add_le_add (hyv v) (h_eq_hyp_8354 v)).trans_eq (by ring)
        _ = 10 / sc.T * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc dist (w.A.primeDef_126 P r) (w.A.primeDef_126 P tgt)
        ≤ dist (w.A.primeDef_126 P r) (((k : ℝ≥0) * t)⁻¹ • convexMeasureDef_844 (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) z' (s : OnePoint (PrimeZmodPrimeStruct P))) +
            dist (((k : ℝ≥0) * t)⁻¹ • convexMeasureDef_844 (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) z' (s : OnePoint (PrimeZmodPrimeStruct P)))
              (w.cone_2 P sc.n core_arithmetic_eq_lem_17984 (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.cone_2 P sc.n sY E₂) +
            dist (w.cone_2 P sc.n core_arithmetic_eq_lem_17984 (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.cone_2 P sc.n sY E₂)
              (w.A.primeDef_126 P tgt) := dist_triangle4 _ _ _ _
      _ ≤ (10 / sc.T + o + 10 / t) + δ₀ + 5 / sc.T := by
          rw [dist_comm _ (w.A.primeDef_126 P tgt)]
          gcongr
          exact hA.trans (by linarith)
      _ = 15 / sc.T + o + 10 / t + δ₀ := by ring)
  have h_le_hyp_6862 : 0 < sc.ω.Λ := by have core_arithmetic_eq_lem_23628 := pow_pos val_fld_2864 6; linarith
  have h_step_hyp_34028 : 1 / sc.T + 1 / 8 + ∑ _v : Fin k, 3 / sc.T + 3 / sc.T +
      ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / sc.ω.Λ ≤ 1 / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : 1 / sc.T ≤ 1 / 100 := by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    have h2 : (k : ℝ) * (3 / sc.T) ≤ 3 / 100 := by
      have h_le_hyp_5760 : (k : ℝ) * 100 ≤ sc.T := by linarith only [h_mem_hyp_2636, h_step_hyp_98]
      rw [mul_div_assoc', div_le_div_iff₀ val_fld_2864 (by norm_num)]; linarith only [h_le_hyp_5760]
    have h_eq_hyp_1320 : Real.log (6 * Hn) ≤ sc.T := by
      rw [Real.log_mul (by norm_num) (by linarith only [h_le_hyp_1782])]
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6), h_log_hyp_368, h_step_hyp_98, hu3]
    have h_le_hyp_9492 : 0 ≤ Real.log (6 * Hn) := Real.log_nonneg (by linarith only [h_le_hyp_1782])
    have h3 : ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) ≤ sc.ω.Λ / 100 := by
      have schemes_curves_mem_lem_272 : ((k : ℝ) + 1) ^ 2 ≤ (2 * sc.T) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [h_mem_hyp_2636, h_step_hyp_98, hT, hu3]) 2
      have h_eq_hyp_9418 : (4 : ℝ) ≤ sc.T ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3; norm_num at this; linarith
      have val_fld_5644 : 4 * sc.T ^ 3 ≤ sc.T ^ 6 := by
        calc 4 * sc.T ^ 3 ≤ sc.T ^ 3 * sc.T ^ 3 := mul_le_mul_of_nonneg_right h_eq_hyp_9418 (by positivity)
          _ = sc.T ^ 6 := by ring
      calc ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) ≤ (2 * sc.T) ^ 2 * sc.T := by gcongr
        _ = 4 * sc.T ^ 3 := by ring
        _ ≤ sc.ω.Λ / 100 := val_fld_5644.trans h_eq_hyp_8792
    have h4 : ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / sc.ω.Λ ≤ 1 / 100 := by
      rw [div_le_iff₀ h_le_hyp_6862]; linarith only [h3]
    have h5 : 3 / sc.T ≤ 3 / 100 := by rw [div_le_div_iff₀ val_fld_2864 (by norm_num)]; linarith only [hT]
    calc _ ≤ (1 / 100 + 1 / 8 + 3 / 100 + 3 / 100 + 1 / 100 : ℝ) := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have h_step_hyp_39036 : R₁ + o + 10 + 2 * (1 / sc.T) ≤ 3 * sc.G := by
    have : 1 / sc.T ≤ 1 / 100 := by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    have h1 : 1 / S₁ ≤ 1 := by linarith only [h_le_hyp_7682, h_le_hyp_15438]
    have h2 : sc.e ≤ 1 := sc.tot_deg_le_lem_36.trans (by linarith only [this])
    rw [hR₁, ho]; linarith only [this, h1, h2, hT, h_step_hyp_47444]
  have hSt : R₁ + 2 * (1 / sc.T) ≤ 3 * sc.G := by linarith only [h_step_hyp_39036, h_le_hyp_1724]
  have hfin := AnalyticZeroFree.CombinatoricsGraphNs232.sqrt_le_of_card_lem (w := w) (x := r) (x' := tgt) (e := 0) ⟨r, h_step_hyp_55262, (dist_self r).le⟩ h_step_hyp_22600
    (one_div_pos.2 val_fld_2864) h_step_hyp_39036 hSt
    (inv_pos.2 (mul_pos (mul_pos (by norm_num) (by linarith only [hT, h_step_hyp_47444])) (pow_pos val_fld_2864 2)))
    sc.ω h_step_hyp_55342 ((add_le_add h_step_hyp_34028 (core_arithmetic_le_lem_104 hT h_step_hyp_47444 core_arithmetic_eq_lem_1284 hΛ).2.2.1).trans_lt (by norm_num))
  have h_nonempty_hyp_28 : sc.G ≠ 0 := by linarith only [hT, h_step_hyp_47444]
  have h_ne_zero_hyp_318 : sc.T ≠ 0 := val_fld_2864.ne'
  have hsq : Real.sqrt (8 * (3 * sc.G) * (8 * (3 * sc.G) * sc.T ^ 2)⁻¹) = 1 / sc.T := by
    rw [show 8 * (3 * sc.G) * (8 * (3 * sc.G) * sc.T ^ 2)⁻¹ = (1 / sc.T) ^ 2 by field_simp]
    exact Real.sqrt_sq (one_div_pos.2 val_fld_2864).le
  rw [hsq] at hfin
  have h_step_hyp_47216 := tensor_liouville_le_lem_172 hT
  have h_eq_hyp_2874 : 8 * o ≤ 6 / sc.T := by
    have h4 : (sc.T ^ 2)⁻¹ ≤ (4 * sc.T)⁻¹ :=
      inv_anti₀ (by positivity) (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) val_fld_2864.le)
    have core_arithmetic_eq_lem_23628 : (24 : ℝ) * (4 * sc.T)⁻¹ = 6 / sc.T := by field_simp; ring
    linarith only [h_le_hyp_2198, h4, core_arithmetic_eq_lem_23628]
  have h_step_hyp_12766 : 24 / (t : ℝ) ≤ 30 / t := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  show dist ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z).Y zmodDef_102) tgt ≤ _
  calc dist ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z).Y zmodDef_102) tgt
      ≤ dist ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z).Y zmodDef_102) ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R₀ z).Y zmodDef_102) + dist ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R₀ z).Y zmodDef_102) r +
          dist r tgt := dist_triangle4 _ _ _ _
    _ ≤ (4 * o + 4 / t) + (o + 10 / t) + (15 / sc.T + o + 10 / t + δ₀ + 2 * (0 + o + 4 * (1 / sc.T)) + 1 / sc.T) := by
        rw [dist_comm, dist_comm _ r]
        gcongr
    _ ≤ δ₀ + sc.T ^ (-((1 / 3 : ℝ) ^ 5)) + 30 / t := by
        have : 24 / (t : ℝ) = 4 / t + 10 / t + 10 / t := by ring
        have h2 : 24 / sc.T + 8 * o ≤ 30 / sc.T := by
          have h7 : (24 : ℝ) / sc.T + 6 / sc.T = 30 / sc.T := by ring
          linarith only [h_eq_hyp_2874, h7]
        have h3 : 15 / sc.T + 8 * (1 / sc.T) + 1 / sc.T = 24 / sc.T := by ring
        linarith only [this, h2, h3, h_step_hyp_47216, h_step_hyp_12766]

end ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphPairNs
