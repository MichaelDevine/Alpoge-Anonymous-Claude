module
public import Proofs.CombinatoricsGraph.CurveReductionMvpolyPolyEq
public import Proofs.CombinatoricsGraph.CurveReductionCoeffEq530
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart23
public import Proofs.CoreArithmetic.CurveReductionDerivEq402

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm NumberField Polynomial
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} {E : F[X][Y]}
  (hE : ArtinGaloisNs1122 x y E) (h_step_hyp_53932 : (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size E ≤ G^[i] b)
include hG hE h_step_hyp_53932

omit hG hE h_step_hyp_53932 in
private theorem core_arithmetic_prop_lem_1280 (d : Derivation F K K) (n : ℕ) :
    CombinatoricsGraphNs782 F J x y n (d x / d x) := by
  by_cases h0 : d x = 0
  · rw [h0, div_zero]
    exact CombinatoricsGraphNs782.mvpoly_poly_eq_lem_20
  · rw [div_self h0]
    exact CombinatoricsGraphNs782.mvpoly_poly_eq_lem

omit hG hE h_step_hyp_53932 [NumberField F] in
private theorem deriv_eq_lem_120 (d : Derivation F K K) (R : F[X][Y]) :
    d (aevalAeval x y R) / d x =
      aevalAeval x y (polynomial_rings_eq_lem_2266 R) * (d x / d x) + aevalAeval x y (derivative R) * (d y / d x) := by
  rw [deriv_eq_lem_266, add_div, mul_div_assoc, mul_div_assoc]

omit hE h_step_hyp_53932 in
private theorem core_arithmetic_prop_lem_870 (d : Derivation F K K) {j : ℕ} {R : F[X][Y]}
    (hR : (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size R ≤ G^[j] b) (hy : CombinatoricsGraphNs782 F J x y (G^[j + 18] b) (d y / d x)) :
    CombinatoricsGraphNs782 F J x y (G^[j + 20] b) (d (aevalAeval x y R) / d x) := by
  rw [deriv_eq_lem_120]
  have h_le_hyp_5738 : CombinatoricsGraphNs782 F J x y (G^[j + 18] b) (aevalAeval x y (polynomial_rings_eq_lem_2266 R)) :=
    CombinatoricsGraphNs782.eval (hG.up ((coreArithmeticDef_1356 F J).combinatorics_graph_le_lem_368 hG hR) (by omega))
  have h_step_hyp_4348 : CombinatoricsGraphNs782 F J x y (G^[j + 18] b) (aevalAeval x y (derivative R)) :=
    CombinatoricsGraphNs782.eval (hG.up ((coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG hR) (by omega))
  exact CombinatoricsGraphNs782.add hG (CombinatoricsGraphNs782.mul hG h_le_hyp_5738 (core_arithmetic_prop_lem_1280 d _))
    (CombinatoricsGraphNs782.mul hG h_step_hyp_4348 hy)

theorem ArtinGaloisNs1122.core_arithmetic_prop_lem_1566 (d : Derivation F K K) {w : K}
    (hw : CombinatoricsGraphNs782 F J x y (G^[i] b) w) : CombinatoricsGraphNs782 F J x y (G^[i + 26] b) (d w / d x) := by
  have h_step_hyp_43178 : aevalAeval x y (derivative E) ≠ 0 := fun h0 => by
    have hd := hE.artin_galois_eq_zero_of_deg_nat_deg_lem_2 (by
      rw [← degree_eq_natDegree hE.monic.ne_zero]
      exact degree_derivative_lt hE.monic.ne_zero) h0
    exact hE.nat_deg_lt_lem.ne' (derivative_eq_zero.1 hd)
  have hdy : d y / d x = -(aevalAeval x y (polynomial_rings_eq_lem_2266 E) / aevalAeval x y (derivative E)) * (d x / d x) := by
    have hc := deriv_eq_lem_266 d x y E
    rw [hE.aeval_eq_zero, map_zero] at hc
    have h2 : aevalAeval x y (derivative E) * (aevalAeval x y (polynomial_rings_eq_lem_2266 E) / aevalAeval x y (derivative E)) =
        aevalAeval x y (polynomial_rings_eq_lem_2266 E) := mul_div_cancel₀ _ h_step_hyp_43178
    have h3 : d y = -(aevalAeval x y (polynomial_rings_eq_lem_2266 E) / aevalAeval x y (derivative E)) * d x := by
      apply mul_left_cancel₀ h_step_hyp_43178
      linear_combination (-1 : K) * hc + d x * h2
    rw [h3, mul_div_assoc]
  have h_step_hyp_42726 : CombinatoricsGraphNs782 F J x y (G^[i + 16] b) (aevalAeval x y (polynomial_rings_eq_lem_2266 E)) :=
    CombinatoricsGraphNs782.eval ((coreArithmeticDef_1356 F J).combinatorics_graph_le_lem_368 hG h_step_hyp_53932)
  have h_step_hyp_27626 : CombinatoricsGraphNs782 F J x y (G^[i + 16] b) (aevalAeval x y (derivative E)) :=
    CombinatoricsGraphNs782.eval (hG.up ((coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG h_step_hyp_53932) (by omega))
  have hy : CombinatoricsGraphNs782 F J x y (G^[i + 18] b) (d y / d x) := by
    rw [hdy]
    exact CombinatoricsGraphNs782.mul hG (CombinatoricsGraphNs782.mvpoly_poly_eq_lem_14 (CombinatoricsGraphNs782.core_arithmetic_eq_lem_300 hG h_step_hyp_42726 h_step_hyp_27626))
      (core_arithmetic_prop_lem_1280 d _)
  obtain ⟨P, Q, hP, hQ, h_ne_zero_hyp_604, h_step_hyp_29846⟩ := hw
  have hw' : CombinatoricsGraphNs782 F J x y (G^[i] b) w := ⟨P, Q, hP, hQ, h_ne_zero_hyp_604, h_step_hyp_29846⟩
  have hdP := core_arithmetic_prop_lem_870 hG d hP hy
  have h_step_hyp_3190 := core_arithmetic_prop_lem_870 hG d hQ hy
  have h_eq_hyp_322 : d w / d x = (d (aevalAeval x y P) / d x - w * (d (aevalAeval x y Q) / d x)) / aevalAeval x y Q := by
    rw [eq_div_iff h_ne_zero_hyp_604, ← h_step_hyp_29846, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  rw [h_eq_hyp_322]
  have hsub := CombinatoricsGraphNs782.core_arithmetic_prop_lem_12 hG (hdP.up hG (j := i + 21) (by omega)) (CombinatoricsGraphNs782.mul hG (hw'.up hG (j := i + 20) (by omega)) h_step_hyp_3190)
  have hQs : CombinatoricsGraphNs782 F J x y (G^[i] b) (aevalAeval x y Q) := CombinatoricsGraphNs782.eval hQ
  exact (CombinatoricsGraphNs782.core_arithmetic_eq_lem_300 hG (hsub.up hG (j := i + 22) (by omega)) (hQs.up hG (by omega))).up hG (by omega)

end Arithmetic2.CurveReduction
