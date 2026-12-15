import Proofs.CombinatoricsGraph.MatrixLinearNs110ProdMem338
import Proofs.CoreArithmetic.MatrixLinearNs110MvpolyPolyEq
import Proofs.CombinatoricsGraph.MatrixLinearNs110MvpolyPolyCoeff
import Proofs.ArtinGalois.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLePart2
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLe
import Proofs.CombinatoricsGraph.MatrixLinearNs110CombinatoricsGraphLe
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEq
import Proofs.PolynomialRings.MatrixLinearNs110InjProdExists
import Proofs.CombinatoricsGraph.MatrixLinearNs110InjProdExists
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsEqPart2
import Proofs.PolynomialRings.MatrixLinearNs110CoeffNatDeg
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticLe
import Proofs.CoreArithmetic.MatrixLinearNs110DerivProdMem
import Proofs.ArtinGalois.MatrixLinearNs110IdealNormIdeal
import Proofs.WittSubspace.MatrixLinearNs110WittSubspaceIff
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110SumLeFin
import Proofs.ArtinGalois.MatrixLinearNs110LePrimeSpectrum
import Proofs.CoreArithmetic.CurvesWittSubspaceLe
import Proofs.PolynomialRings.CurvesMvpolyPolyCard
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart58
import Proofs.WittSubspace.PolynomialRingsNs966WittSubspaceNs38

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open NumberField Height Module Polynomial Arithmetic2.V.EffectiveForm
open MatrixLinearNs110

theorem polynomial_rings_le_lem_1714 (G : ℕ → ℕ) (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem polynomial_rings_le_lem_52 (G : ℕ → ℕ) (hG : CoreArithmeticNs3170 G) (b : ℕ) : 2 ^ b ≤ G b :=
  ((Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
    (hG.2 b)

theorem polynomial_rings_le_lem_1150 (G : ℕ → ℕ) (hG : CoreArithmeticNs3170 G) (b : ℕ) : b * b ≤ G b := by
  have h1 : b * b ≤ (b + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  exact (h1.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 b)

theorem polynomial_rings_le_lem_246 (G : ℕ → ℕ) (hG : CoreArithmeticNs3170 G) (g d : ℕ) (matrix_linear_eq_lem_5466 : d ≤ g) (hd : 3 ≤ d) :
    2 * d * (g + 1) ≤ G g ∧ (d + 2) ^ 3 * (6 * d) ≤ G g := by
  have h5 : (g + 2) ^ 5 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega : 5 ≤ g + 2)).trans (hG.2 g)
  constructor
  · calc 2 * d * (g + 1) ≤ (g + 2) * (g + 2) * (g + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = (g + 2) ^ 3 := by ring
      _ ≤ (g + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := h5
  · calc (d + 2) ^ 3 * (6 * d) ≤ (g + 2) ^ 3 * ((g + 2) * (g + 2)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 3) (by nlinarith)
      _ = (g + 2) ^ 5 := by ring
      _ ≤ G g := h5

theorem polynomial_rings_le_lem_1158 (G G' : ℕ → ℕ) (hl : Lift G G') (g d : ℕ) (matrix_linear_eq_lem_5466 : d ≤ g)
    (hd : 3 ≤ d) : (G (G g) : ℝ) * convexMeasureDef_696 d ^ (6 * d) ≤ G' g := by
  obtain ⟨hG, core_arithmetic_le_of_exp_norm_lem⟩ := hl
  have hE := (polynomial_rings_le_lem_246 G hG g d matrix_linear_eq_lem_5466 hd).2
  have h_step_hyp_36490 : convexMeasureDef_696 d ^ (6 * d) = ((2 ^ ((d + 2) ^ 3 * (6 * d)) : ℕ) : ℝ) := by
    unfold convexMeasureDef_696; push_cast; rw [← pow_mul]
  rw [h_step_hyp_36490]
  have hA : 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G (G g) :=
    (Nat.pow_le_pow_right (by norm_num) hE).trans (polynomial_rings_le_lem_52 G hG _)
  have h3 : G (G g) * 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G (G (G g)) :=
    (Nat.mul_le_mul_left _ hA).trans (polynomial_rings_le_lem_1150 G hG _)
  have hmono : Monotone (fun n => G^[n] g) := monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']
    exact polynomial_rings_le_lem_1714 G hG _
  have h_step_hyp_53004 : G^[3] g ≤ G^[99] g := hmono (by norm_num)
  have hfin : G (G g) * 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G' g := h3.trans (h_step_hyp_53004.trans (core_arithmetic_le_of_exp_norm_lem g))
  exact_mod_cast hfin

theorem polynomial_rings_prop_lem_1338 {d : ℕ} {ε B B' : ℝ} (h : IsMvpolyPolyCoprimeNeZeroPred d ε B) (hB : B ≤ B') :
    IsMvpolyPolyCoprimeNeZeroPred d ε B' := by
  intro G L hG hsq hL x y H hxy hV0 hH
  have h1 := h G L hG hsq hL x y H hxy hV0 hH
  have h_le_hyp_4022 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have h_ne_zero_hyp_280 : 0 ≤ H := by rw [hH]; exact (abs_nonneg _).trans (le_max_left _ _)
  have hr : 0 ≤ sum_mem_of_ideal_lem_10 (MvPolynomial.eval ![x, y] G) := by
    linarith [abs_ne_zero_lem_166 (MvPolynomial.eval ![x, y] G)]
  have hp : 0 ≤ (H * L) ^ ε := Real.rpow_nonneg (mul_nonneg h_ne_zero_hyp_280 h_le_hyp_4022) _
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_right _ hp
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg h_le_hyp_4022 _)
  exact mul_le_mul_of_nonneg_right hB hr

set_option maxHeartbeats 800000 in
theorem polynomial_rings_prop_lem_1950 (hsize : IsCoreArithmeticLePred398) (h_eventually_hyp_76 : IsMvpolyPolyDiscrExistsPred10) {d : ℕ} (hd : 3 ≤ d)
    {ε e coreArithmeticDef_2398 : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hde : 2 * d * e ≤ ε) (h_le_hyp_10226 : 0 ≤ coreArithmeticDef_2398)
    (h_step_hyp_45672 : IsMvpolyPolyDiscrNeZeroPred2 d e coreArithmeticDef_2398) : IsMvpolyPolyCoprimeNeZeroPred d ε (coreArithmeticDef_2398 * convexMeasureDef_696 d ^ (6 * d)) := by
  intro G L hG hsq hL x y H hxy hV0 hH
  set V := MvPolynomial.eval ![x, y] G with h_step_hyp_56340
  obtain ⟨f, t, ht, core_arithmetic_eq_zero_lem_46, hfd, hD0, matrix_eq_lem_1888, hfG⟩ := h_eventually_hyp_76 d G L hG hsq hL
  have hcop : IsCoprime x (y - t * x) := by
    have := hxy.add_mul_left_right (-(t : ℤ))
    convert this using 1
    ring
  have h_cont_hyp_40 : V = MvPolynomial.eval ![x, y - t * x] (f.homogenize d) := (hfG x y).symm
  have hT := h_step_hyp_45672 f hfd hD0 x (y - t * x) V hcop h_cont_hyp_40 hV0
  obtain ⟨h_step_hyp_52604, -, -, h_step_hyp_15584⟩ := hsize d f core_arithmetic_eq_zero_lem_46 hfd
  have hS1 : 1 ≤ size f := nat_deg_le_lem_2 f core_arithmetic_eq_zero_lem_46
  set c := convexMeasureDef_696 d with hc
  clear_value c
  set S := size f
  set D := f.discr
  set H1 : ℝ := max |(x : ℝ)| |((y - t * x : ℤ) : ℝ)| with h_le_hyp_1782
  have ht' : (t : ℝ) ≤ d := by exact_mod_cast ht
  have polynomial_rings_le_lem_1006 : ((y - t * x : ℤ) : ℝ) = (y : ℝ) - t * x := by push_cast; ring
  have h_abs_hyp_124 : |(x : ℝ)| ≤ H1 := le_max_left _ _
  have h_abs_hyp_94 : |((y - t * x : ℤ) : ℝ)| ≤ H1 := le_max_right _ _
  have hxH : |(x : ℝ)| ≤ H := hH ▸ le_max_left _ _
  have h_eq_hyp_1518 : |(y : ℝ)| ≤ H := hH ▸ le_max_right _ _
  have h_le_hyp_1636 : 0 ≤ H1 := (abs_nonneg _).trans h_abs_hyp_124
  have h_le_hyp_4650 : H ≤ ((d : ℝ) + 1) * H1 := by
    rw [hH]
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · have : (y : ℝ) = ((y - t * x : ℤ) : ℝ) + t * x := by rw [polynomial_rings_le_lem_1006]; ring
      rw [this]
      calc |((y - t * x : ℤ) : ℝ) + t * x|
          ≤ |((y - t * x : ℤ) : ℝ)| + |(t : ℝ) * x| := abs_add_le _ _
        _ = |((y - t * x : ℤ) : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H1 + d * H1 := by gcongr
        _ = ((d : ℝ) + 1) * H1 := by ring
  have h_le_hyp_4574 : H1 ≤ ((d : ℝ) + 1) * H := by
    have h_ne_zero_hyp_280 : 0 ≤ H := (abs_nonneg _).trans hxH
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · rw [polynomial_rings_le_lem_1006]
      calc |(y : ℝ) - t * x| ≤ |(y : ℝ)| + |(t : ℝ) * x| := abs_sub _ _
        _ = |(y : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H + d * H := by gcongr
        _ = ((d : ℝ) + 1) * H := by ring
  have h_le_hyp_12766 : 1 ≤ H := by
    by_cases hx : x = 0
    · subst hx
      have hu : IsUnit y := isCoprime_zero_left.mp hxy
      rcases Int.isUnit_iff.mp hu with h | h <;> subst h <;> simp at h_eq_hyp_1518 <;> linarith
    · have : (1 : ℝ) ≤ |(x : ℝ)| := by
        have := Int.one_le_abs hx
        exact_mod_cast this
      linarith
  have h_ne_zero_hyp_1506 : G ≠ 0 := by
    rintro rfl
    exact hV0 (by simp [h_step_hyp_56340])
  have val_fld_5668 : 1 ≤ L := by
    obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp h_ne_zero_hyp_1506
    have : (1 : ℝ) ≤ |(G.coeff s : ℝ)| := by
      have := Int.one_le_abs hs
      exact_mod_cast this
    exact this.trans (hL s)
  have val_fld_5846 : S ≤ c * L := matrix_eq_lem_1888
  have hS0 : 0 ≤ S := by linarith
  have hc1 : 1 ≤ c := by rw [hc]; unfold convexMeasureDef_696; exact one_le_pow₀ (by norm_num)
  have hc0 : 0 ≤ c := by linarith
  have h_le_hyp_5492 : min (sum_mem_of_ideal_lem_10 D) √|(D : ℝ)| * S ^ (d - 2) ≤ √c * c ^ (2 * d - 3) * L ^ (2 * d - 3) := by
    have hsq : √|(D : ℝ)| ≤ √c * S ^ (d - 1) := by
      calc √|(D : ℝ)| ≤ √(c * S ^ (2 * d - 2)) := Real.sqrt_le_sqrt h_step_hyp_52604
        _ = √c * S ^ (d - 1) := by
          rw [Real.sqrt_mul hc0]
          congr 1
          have : S ^ (2 * d - 2) = (S ^ (d - 1)) ^ 2 := by
            rw [← pow_mul]; congr 1; omega
          rw [this, Real.sqrt_sq (pow_nonneg hS0 _)]
    calc min (sum_mem_of_ideal_lem_10 D) √|(D : ℝ)| * S ^ (d - 2) ≤ √c * S ^ (d - 1) * S ^ (d - 2) := by
          gcongr
          exact (min_le_right _ _).trans hsq
      _ = √c * S ^ (2 * d - 3) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ √c * (c * L) ^ (2 * d - 3) := by gcongr
      _ = √c * c ^ (2 * d - 3) * L ^ (2 * d - 3) := by rw [mul_pow]; ring
  set K : ℝ := c ^ 2 * c ^ (2 * d - 1) * ((d : ℝ) + 1) ^ d with hK
  have hK0 : 0 ≤ K := by positivity
  have hR : sum_mem_of_ideal_lem_10 (V * D) ^ e ≤ K ^ e * (H * L) ^ ε := by
    have h_step_hyp_26468 : sum_mem_of_ideal_lem_10 (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := by
      have h1 := combinatorics_graph_eq_zero_lem_248 V D
      have h2 := abs_prod_le_lem_6 V hV0
      have h3 := abs_prod_le_lem_6 D hD0
      have h4 := abs_ne_zero_lem_166 D
      calc sum_mem_of_ideal_lem_10 (V * D) ≤ sum_mem_of_ideal_lem_10 V * sum_mem_of_ideal_lem_10 D := h1
        _ ≤ |(V : ℝ)| * |(D : ℝ)| := mul_le_mul h2 h3 (by linarith) (abs_nonneg _)
    have h_abs_hyp_88 : |(V : ℝ)| ≤ c * S * H1 ^ d := by
      have := h_step_hyp_15584 x (y - t * x)
      rw [← h_cont_hyp_40] at this
      simpa [h_le_hyp_1782] using this
    have hbound : sum_mem_of_ideal_lem_10 (V * D) ≤ K * (H * L) ^ (2 * d) := by
      have h_le_hyp_4022 : 0 ≤ L := by linarith
      calc sum_mem_of_ideal_lem_10 (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := h_step_hyp_26468
        _ ≤ (c * S * H1 ^ d) * (c * S ^ (2 * d - 2)) := by
          apply mul_le_mul h_abs_hyp_88 h_step_hyp_52604 (abs_nonneg _); positivity
        _ = c ^ 2 * S ^ (2 * d - 1) * H1 ^ d := by
          have : S ^ (2 * d - 1) = S * S ^ (2 * d - 2) := by
            rw [← pow_succ']; congr 1; omega
          rw [this]; ring
        _ ≤ c ^ 2 * (c * L) ^ (2 * d - 1) * (((d : ℝ) + 1) * H) ^ d := by gcongr
        _ = K * (L ^ (2 * d - 1) * H ^ d) := by rw [hK, mul_pow, mul_pow]; ring
        _ ≤ K * (L ^ (2 * d) * H ^ (2 * d)) := by
          gcongr
          · omega
          · omega
        _ = K * (H * L) ^ (2 * d) := by rw [mul_pow]; ring
    have hr0 : 0 ≤ sum_mem_of_ideal_lem_10 (V * D) := by linarith [abs_ne_zero_lem_166 (V * D)]
    have hHL : 1 ≤ H * L := by nlinarith
    have h_le_hyp_9400 : 0 ≤ H * L := by linarith
    calc sum_mem_of_ideal_lem_10 (V * D) ^ e ≤ (K * (H * L) ^ (2 * d)) ^ e := Real.rpow_le_rpow hr0 hbound he0
      _ = K ^ e * (H * L) ^ ((2 * d : ℕ) * e) := by
        rw [Real.mul_rpow hK0 (pow_nonneg h_le_hyp_9400 _), ← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_9400]
      _ ≤ K ^ e * (H * L) ^ ε := by
        gcongr
        push_cast
        linarith
  have h_le_hyp_13622 : 0 ≤ sum_mem_of_ideal_lem_10 V := by linarith [abs_ne_zero_lem_166 V]
  have hm0 : 0 ≤ min (sum_mem_of_ideal_lem_10 D) √|(D : ℝ)| * S ^ (d - 2) := by
    have : 0 ≤ min (sum_mem_of_ideal_lem_10 D) √|(D : ℝ)| :=
      le_min (by linarith [abs_ne_zero_lem_166 D]) (Real.sqrt_nonneg _)
    positivity
  have h_step_hyp_16610 : 0 ≤ sum_mem_of_ideal_lem_10 (V * D) ^ e :=
    Real.rpow_nonneg (by linarith [abs_ne_zero_lem_166 (V * D)]) _
  have hT' : H1 ^ (d - 2) ≤ coreArithmeticDef_2398 * sum_mem_of_ideal_lem_10 V * (min (sum_mem_of_ideal_lem_10 D) √|(D : ℝ)| * S ^ (d - 2)) *
      sum_mem_of_ideal_lem_10 (V * D) ^ e := by
    calc H1 ^ (d - 2) ≤ coreArithmeticDef_2398 * sum_mem_of_ideal_lem_10 V * min (sum_mem_of_ideal_lem_10 D) √|(D : ℝ)| * S ^ (d - 2) * sum_mem_of_ideal_lem_10 (V * D) ^ e := hT
      _ = coreArithmeticDef_2398 * sum_mem_of_ideal_lem_10 V * (min (sum_mem_of_ideal_lem_10 D) √|(D : ℝ)| * S ^ (d - 2)) * sum_mem_of_ideal_lem_10 (V * D) ^ e := by ring
  have h_ne_zero_hyp_280 : 0 ≤ H := by linarith
  have hdc : (d : ℝ) + 1 ≤ c := by
    have h1 : d + 1 < 2 ^ (d + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (d + 1) ≤ 2 ^ ((d + 2) ^ 3) :=
      Nat.pow_le_pow_right (by norm_num) ((Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _))
    have h3 : d + 1 ≤ 2 ^ ((d + 2) ^ 3) := by omega
    rw [hc]; unfold convexMeasureDef_696; exact_mod_cast h3
  have hK1 : 1 ≤ K := by
    rw [hK]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) (one_le_pow₀ hc1))
      (one_le_pow₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]))
  have witt_subspace_eq_lem_1574 : K ^ e ≤ K := by
    calc K ^ e ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 he1
      _ = K := Real.rpow_one K
  have hKc : K ≤ c ^ 2 * c ^ (2 * d - 1) * c ^ d := by rw [hK]; gcongr
  have h_eq_hyp_5976 : √c ≤ c := by
    calc √c ≤ √(c ^ 2) := Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_left hc0 hc1)
      _ = c := Real.sqrt_sq hc0
  have hconst : ((d : ℝ) + 1) ^ (d - 2) * coreArithmeticDef_2398 * (√c * c ^ (2 * d - 3)) * K ^ e ≤
      coreArithmeticDef_2398 * c ^ (6 * d) := by
    calc ((d : ℝ) + 1) ^ (d - 2) * coreArithmeticDef_2398 * (√c * c ^ (2 * d - 3)) * K ^ e
        ≤ c ^ (d - 2) * coreArithmeticDef_2398 * (c * c ^ (2 * d - 3)) * (c ^ 2 * c ^ (2 * d - 1) * c ^ d) := by
          gcongr
          exact witt_subspace_eq_lem_1574.trans hKc
      _ = coreArithmeticDef_2398 * c ^ (6 * d - 3) := by
          rw [show 6 * d - 3 = (d - 2) + 1 + (2 * d - 3) + 2 + (2 * d - 1) + d by omega]
          simp only [pow_add, pow_one]
          ring
      _ ≤ coreArithmeticDef_2398 * c ^ (6 * d) := by
          gcongr
          omega
  have hp : 0 ≤ (H * L) ^ ε := Real.rpow_nonneg (by nlinarith) _
  have h_le_hyp_9174 : 0 ≤ K ^ e := Real.rpow_nonneg hK0 _
  calc H ^ (d - 2) ≤ (((d : ℝ) + 1) * H1) ^ (d - 2) := pow_le_pow_left₀ h_ne_zero_hyp_280 h_le_hyp_4650 _
    _ = ((d : ℝ) + 1) ^ (d - 2) * H1 ^ (d - 2) := mul_pow _ _ _
    _ ≤ ((d : ℝ) + 1) ^ (d - 2) * (coreArithmeticDef_2398 * sum_mem_of_ideal_lem_10 V * (√c * c ^ (2 * d - 3) * L ^ (2 * d - 3)) *
        (K ^ e * (H * L) ^ ε)) := by
      gcongr ((d : ℝ) + 1) ^ (d - 2) * ?_
      exact hT'.trans (by gcongr)
    _ = (((d : ℝ) + 1) ^ (d - 2) * coreArithmeticDef_2398 * (√c * c ^ (2 * d - 3)) * K ^ e) * sum_mem_of_ideal_lem_10 V *
        L ^ (2 * d - 3) * (H * L) ^ ε := by ring
    _ ≤ coreArithmeticDef_2398 * c ^ (6 * d) * sum_mem_of_ideal_lem_10 V * L ^ (2 * d - 3) * (H * L) ^ ε := by
      apply mul_le_mul_of_nonneg_right _ hp
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
      exact mul_le_mul_of_nonneg_right hconst h_le_hyp_13622

theorem polynomial_rings_eq_lem_1248 : IsWittSubspaceLePred110 := by
  intro hsize h_eventually_hyp_76 G G' hlift hP g d matrix_linear_eq_lem_5466 hd
  have hB := polynomial_rings_le_lem_1158 G G' hlift g d matrix_linear_eq_lem_5466 hd
  have h_le_hyp_13138 : 2 * d * (g + 1) ≤ G g := (polynomial_rings_le_lem_246 G hlift.1 g d matrix_linear_eq_lem_5466 hd).1
  have h_le_hyp_6002 : d ≤ G g := by nlinarith
  have hT := hP (G g) d h_le_hyp_6002 hd
  have he1 : 1 / ((G g : ℕ) + 1 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]
  have hde : 2 * (d : ℝ) * (1 / ((G g : ℕ) + 1 : ℝ)) ≤ 1 / ((g : ℝ) + 1) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * d * (g + 1) : ℝ) ≤ G g := by exact_mod_cast h_le_hyp_13138
    nlinarith
  exact polynomial_rings_prop_lem_1338
    (polynomial_rings_prop_lem_1950 hsize h_eventually_hyp_76 hd (by positivity) he1 hde (by positivity) hT) hB

end Arithmetic2.MilnorWood.PolynomialRingsNs966
