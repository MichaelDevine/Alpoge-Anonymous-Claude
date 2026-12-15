import Proofs.PolynomialRings.PolynomialRingsNs1960CombinatoricsGraphEq
import Proofs.PolynomialRings.PolynomialRingsNs1820NormLe182

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.Log2.ComplexAnalyticNs32

open Arithmetic2.Hyperbolic.PolynomialRingsNs1856 (mvpolyPolyMatrixDef_26)
open Arithmetic2.Hyperbolic.PolynomialRingsNs1820 Arithmetic2.Hyperbolic.Log2.PolynomialRingsNs1960

variable {N n : ℕ}

private theorem matrix_linear_eq_lem_9574 {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun t => star (f t)) z := by
  have h := (Complex.conjCLE.toContinuousLinearMap.analyticAt (f z)).comp hf
  convert h using 1
  funext t
  simp

private theorem sum_mem_lem_92 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) z) : AnalyticAt ℝ (fun t => ∑ i ∈ s, f i t) z := by
  have h := Finset.analyticAt_sum s hf
  simpa [Finset.sum_fn] using h

private theorem mvpoly_poly_eq_lem_776 {ι : Type} {g : ι → ℂ → ℂ} {z : ℂ} (hg : ∀ i, AnalyticAt ℝ (g i) z)
    (p : MvPolynomial ι ℂ) : AnalyticAt ℝ (fun t => MvPolynomial.eval (fun i => g i t) p) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : ℂ => a) z)
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (hg i)

private theorem convex_measure_eq_lem_7596 (y : Space2 N) : ((matrixNormSumDef y : ℝ) : ℂ) = ∑ l, y l * star (y l) := by
  simp only [matrixNormSumDef, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private theorem norm_le_lem_182 (a : ℂ) (y : Space2 N) : matrixNormSumDef (a • y) = ‖a‖ ^ 2 * matrixNormSumDef y := by
  simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem tensor_liouville_lt_lem_26 {y : Space2 N} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩

private theorem matrix_linear_lt_lem_438 {y : Space2 N} (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ matrixNormSumDef (((r⁻¹ : ℝ) : ℂ) • y) = 1 := by
  have hp := tensor_liouville_lt_lem_26 hy
  refine ⟨Real.sqrt (matrixNormSumDef y), Real.sqrt_pos.mpr hp, ?_⟩
  rw [norm_le_lem_182, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hp), inv_pow,
    Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private theorem inj_prop_lem_230 {C : Pair N n} {T : ℝ} {X : ℂ → Space2 N} {c : ℂ → Fin n → Space2 C.R}
    {L : ℂ → Fin (n + 1) → Space2 C.P} (hX : C.IsMatrixLinearMemPred36 T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    Function.Injective (combinatorics_graph_eq_of_finrank_lem C.value L X z).mulVec := by
  have witt_subspace_eq_zero_lem_174 : ∀ w : Fin n → ℂ, (combinatorics_graph_eq_of_finrank_lem C.value L X z).mulVec w = 0 → w = 0 := by
    intro w hw
    set ℓ : Space2 C.P := ∑ a, w a • L z a.succ with h_step_hyp_52982
    have hℓ : ∀ i, ℓ ⬝ᵥ (fun l => MvPolynomial.eval (X z) (C.value i l)) = 0 := by
      intro i
      have hi := congrFun hw i
      simp only [Matrix.mulVec, combinatorics_graph_eq_of_finrank_lem, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
      rw [h_step_hyp_52982, sum_dotProduct]
      simp only [smul_dotProduct, smul_eq_mul]
      rw [← hi]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [dotProduct]
      ring
    funext b
    have h_step_hyp_57016 : ℓ ⬝ᵥ schemes_curves_prop_lem_8 C.value (X z) (c z b) = 0 := by
      simp only [schemes_curves_prop_lem_8, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := hℓ i
      simp only [dotProduct] at this
      calc ∑ l, ℓ l * (c z b i * MvPolynomial.eval (X z) (C.value i l))
          = c z b i * ∑ l, ℓ l * MvPolynomial.eval (X z) (C.value i l) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [this, mul_zero]
    have h_sum_hyp_218 : ∀ a, L z a.succ ⬝ᵥ schemes_curves_prop_lem_8 C.value (X z) (c z b) = if a = b then 1 else 0 := by
      intro a
      have h := (hX.1 z hz).2 a.succ b.succ
      simpa [Pair.mvpolyPolyCoeffDef, Fin.succ_inj] using h
    rw [h_step_hyp_52982, sum_dotProduct] at h_step_hyp_57016
    simp only [smul_dotProduct, h_sum_hyp_218, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h_step_hyp_57016
    simpa using h_step_hyp_57016
  intro w w' h
  have := witt_subspace_eq_zero_lem_174 (w - w') (by rw [Matrix.mulVec_sub, h, sub_self])
  exact sub_eq_zero.mp this

theorem analytic_matrix_mem_of_mvpoly_poly_lem_2 (h_step_hyp_47220 : IsMvpolyPolyCompactIffPred) {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.IsMvpolyPolyPropPred76 δ φ h) {T : ℝ}
    {X : ℂ → Space2 N} {c : ℂ → Fin n → Space2 C.R} {L : ℂ → Fin (n + 1) → Space2 C.P} (hX : C.IsMatrixLinearMemPred36 T X c L) :
    AnalyticOnNhd ℝ (mvpolyPolyDef_576 C.value h L X) (sphere 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (mvpolyPolyDef_576 C.value h L X z)).PosDef := by
  have h_step_hyp_5936 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X z := hX.2.1.1
  have h_le_hyp_5712 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L z := hX.2.2.2.1
  constructor
  · intro z hz
    have deriv_card_coeff_prop_lem : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have h_card_eq_hyp_30 : ∀ l, AnalyticAt ℝ (fun t => X t l) z := fun l =>
      (((ContinuousLinearMap.proj l : Space2 N →L[ℂ] ℂ).analyticAt _).comp (h_step_hyp_5936 z deriv_card_coeff_prop_lem)).restrictScalars
    have hLc : ∀ a l, AnalyticAt ℝ (fun t => L t a l) z := fun a l =>
      (((ContinuousLinearMap.proj l : Space2 C.P →L[ℂ] ℂ).analyticAt _).comp
        (((ContinuousLinearMap.proj a : (Fin (n + 1) → Space2 C.P) →L[ℂ] Space2 C.P).analyticAt _).comp
          (h_le_hyp_5712 z deriv_card_coeff_prop_lem))).restrictScalars
    have h_step_hyp_10212 : ∀ i a, AnalyticAt ℝ (fun t => combinatorics_graph_eq_of_finrank_lem C.value L X t i a) z := fun i a => by
      simp only [combinatorics_graph_eq_of_finrank_lem, Matrix.of_apply, dotProduct]
      exact sum_mem_lem_92 _ fun l _ =>
        (hLc _ l).fun_mul (mvpoly_poly_eq_lem_776 (g := fun m t => X t m) h_card_eq_hyp_30 (C.value i l))
    have h_step_hyp_41780 : AnalyticAt ℝ (fun t => ((matrixNormSumDef (X t) : ℝ) : ℂ)) z := by
      simp only [convex_measure_eq_lem_7596]
      exact sum_mem_lem_92 _ fun l _ => (h_card_eq_hyp_30 l).fun_mul (matrix_linear_eq_lem_9574 (h_card_eq_hyp_30 l))
    have coeff_ne_zero_of_val_lem : ((matrixNormSumDef (X z) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (tensor_liouville_lt_lem_26 (hX.1 z deriv_card_coeff_prop_lem).1.1).ne'
    have matrix_linear_exists_lem_288 : ∀ p : Fin N × Fin N,
        AnalyticAt ℝ (fun t => X t p.1 * star (X t p.2) / ((matrixNormSumDef (X t) : ℝ) : ℂ)) z := fun p =>
      ((h_card_eq_hyp_30 p.1).fun_mul (matrix_linear_eq_lem_9574 (h_card_eq_hyp_30 p.2))).fun_div h_step_hyp_41780 coeff_ne_zero_of_val_lem
    have h_eq_hyp_6184 : ∀ i k, AnalyticAt ℝ (fun t => mvpolyPolyMatrixDef_26 h (X t) i k) z := by
      intro i k
      have h := mvpoly_poly_eq_lem_776 (g := fun p t => X t p.1 * star (X t p.2) / ((matrixNormSumDef (X t) : ℝ) : ℂ)) matrix_linear_exists_lem_288 (h i k)
      beta_reduce at h
      unfold mvpolyPolyMatrixDef_26
      simp only [Matrix.of_apply]
      exact h
    refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
    simp only [mvpolyPolyDef_576, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact sum_mem_lem_92 _ fun k _ =>
      (sum_mem_lem_92 _ fun i _ => (matrix_linear_eq_lem_9574 (h_step_hyp_10212 i a)).fun_mul (h_eq_hyp_6184 i k)).fun_mul (h_step_hyp_10212 k b)
  · intro z hz
    have hy : X z ∈ C.matrix_linear_nonempty_lem_12 := (hX.1 z hz).1
    obtain ⟨r, hr, h_eq_hyp_2426⟩ := matrix_linear_lt_lem_438 hy.1
    have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
    have hu : ((r⁻¹ : ℝ) : ℂ) • X z ∈ C.matrix_linear_nonempty_lem_12 := (((h_step_hyp_47220 N n C.toCone).2.2 _ hy).1 _ hr0).1
    have hpos := (hc _ hu h_eq_hyp_2426).1
    have h_step_hyp_61688 : mvpolyPolyMatrixDef_26 h (X z) = Matrix.of fun i j =>
        MvPolynomial.eval (fun p => (((r⁻¹ : ℝ) : ℂ) • X z) p.1 * star ((((r⁻¹ : ℝ) : ℂ) • X z) p.2)) (h i j) := by
      rw [← polynomial_rings_eq_of_mvpoly_poly_lem_832 h hr0 (X z), mvpoly_poly_matrix_eq_lem_20 h h_eq_hyp_2426]
    have hP := Matrix.PosDef.conjTranspose_mul_mul_same (h_step_hyp_61688 ▸ hpos) (inj_prop_lem_230 hX hz)
    convert hP using 1
    ext a b
    rfl

end Arithmetic2.Hyperbolic.Log2.ComplexAnalyticNs32
