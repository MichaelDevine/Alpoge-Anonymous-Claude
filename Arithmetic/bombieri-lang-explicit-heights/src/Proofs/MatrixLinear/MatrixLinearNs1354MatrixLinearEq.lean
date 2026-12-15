import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs1856CombinatoricsGraphEq

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.MatrixLinearNs1354

open PolynomialRingsNs1856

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

theorem analytic_matrix_mem_of_mvpoly_poly_lem {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ} {R e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.IsMvpolyPolyPropPred76 δ φ e σ c) {T : ℝ} {X : ℂ → Space2 N}
    {B : ℂ → Fin n → Space2 N} {L : ℂ → Fin (n + 1) → Space2 N} (hX : C.IsMatrixLinearEqPred736 T X B L)
    (h1 : ∀ z ∈ sphere (0 : ℂ) 1, matrixNormSumDef (X z) = 1) :
    AnalyticOnNhd ℝ (mvpolyPolyDef_576 σ c L X) (sphere 0 1) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (mvpolyPolyDef_576 σ c L X z)).PosDef := by
  have h_step_hyp_5936 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X z := hX.2.1.1
  have h_le_hyp_5712 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L z := hX.2.2.2.1
  constructor
  · intro z hz
    have deriv_card_coeff_prop_lem : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have h_card_eq_hyp_30 : ∀ l, AnalyticAt ℝ (fun t => X t l) z := fun l =>
      (((ContinuousLinearMap.proj l : Space2 N →L[ℂ] ℂ).analyticAt _).comp (h_step_hyp_5936 z deriv_card_coeff_prop_lem)).restrictScalars
    have hLc : ∀ a l, AnalyticAt ℝ (fun t => L t a l) z := fun a l =>
      (((ContinuousLinearMap.proj l : Space2 N →L[ℂ] ℂ).analyticAt _).comp
        (((ContinuousLinearMap.proj a : (Fin (n + 1) → Space2 N) →L[ℂ] Space2 N).analyticAt _).comp
          (h_le_hyp_5712 z deriv_card_coeff_prop_lem))).restrictScalars
    have h_step_hyp_10212 : ∀ i a, AnalyticAt ℝ (fun t => combinatorics_graph_eq_of_finrank_lem σ L X t i a) z := fun i a => by
      simp only [combinatorics_graph_eq_of_finrank_lem, Matrix.of_apply, dotProduct]
      exact sum_mem_lem_92 _ fun l _ => (hLc _ l).fun_mul (mvpoly_poly_eq_lem_776 (g := fun m t => X t m) h_card_eq_hyp_30 (σ i l))
    have h_step_hyp_41780 : AnalyticAt ℝ (fun t => ((matrixNormSumDef (X t) : ℝ) : ℂ)) z := by
      simp only [convex_measure_eq_lem_7596]
      exact sum_mem_lem_92 _ fun l _ => (h_card_eq_hyp_30 l).fun_mul (matrix_linear_eq_lem_9574 (h_card_eq_hyp_30 l))
    have coeff_ne_zero_of_val_lem : ((matrixNormSumDef (X z) : ℝ) : ℂ) ≠ 0 := by simp [h1 z hz]
    have matrix_linear_exists_lem_288 : ∀ p : Fin N × Fin N,
        AnalyticAt ℝ (fun t => X t p.1 * star (X t p.2) / ((matrixNormSumDef (X t) : ℝ) : ℂ)) z := fun p =>
      ((h_card_eq_hyp_30 p.1).fun_mul (matrix_linear_eq_lem_9574 (h_card_eq_hyp_30 p.2))).fun_div h_step_hyp_41780 coeff_ne_zero_of_val_lem
    have h_eq_hyp_6184 : ∀ i k, AnalyticAt ℝ (fun t => mvpolyPolyMatrixDef_26 c (X t) i k) z := by
      intro i k
      have h := mvpoly_poly_eq_lem_776 (g := fun p t => X t p.1 * star (X t p.2) / ((matrixNormSumDef (X t) : ℝ) : ℂ)) matrix_linear_exists_lem_288 (c i k)
      beta_reduce at h
      unfold mvpolyPolyMatrixDef_26
      simp only [Matrix.of_apply]
      exact h
    refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
    simp only [mvpolyPolyDef_576, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact sum_mem_lem_92 _ fun k _ =>
      (sum_mem_lem_92 _ fun i _ => (matrix_linear_eq_lem_9574 (h_step_hyp_10212 i a)).fun_mul (h_eq_hyp_6184 i k)).fun_mul (h_step_hyp_10212 k b)
  · intro z hz
    have deriv_card_coeff_prop_lem : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hfr := hX.1 z deriv_card_coeff_prop_lem
    obtain ⟨_, h_mem_hyp_2074, hpos, _⟩ := hc.2 (X z) hfr.1.1 (h1 z hz)
    have h_step_hyp_61688 : mvpolyPolyMatrixDef_26 c (X z) =
        Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (c i j) := by
      ext i j
      simp [mvpolyPolyMatrixDef_26, h1 z hz]
    have witt_subspace_eq_zero_lem_174 : ∀ w : Fin n → ℂ, (combinatorics_graph_eq_of_finrank_lem σ L X z).mulVec w = 0 → w = 0 := by
      intro w hw
      set ℓ : Space2 N := ∑ a, w a • L z a.succ with h_step_hyp_52982
      have hℓ : ∀ i, ℓ ⬝ᵥ (fun l => MvPolynomial.eval (X z) (σ i l)) = 0 := by
        intro i
        have hi := congrFun hw i
        simp only [Matrix.mulVec, combinatorics_graph_eq_of_finrank_lem, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
        rw [h_step_hyp_52982, sum_dotProduct]
        simp only [smul_dotProduct, smul_eq_mul]
        rw [← hi]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [dotProduct]
        ring
      have h_submodule_mem_hyp_46 : ∀ V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (σ i l)),
          ℓ ⬝ᵥ V = 0 := by
        intro V hV
        induction hV using Submodule.span_induction with
        | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hℓ i
        | zero => simp
        | add x y _ _ hx hy => simp [dotProduct_add, hx, hy]
        | smul a x _ hx => simp [dotProduct_smul, hx]
      funext b
      have htan : C.ConvexMeasureConeNs6 (X z) (B z b) := by
        simpa using hfr.1.2.1 b.succ
      have h0 := h_submodule_mem_hyp_46 _ (h_mem_hyp_2074 _ htan)
      rw [h_step_hyp_52982, sum_dotProduct] at h0
      have h_sum_hyp_218 : ∀ a, L z a.succ ⬝ᵥ B z b = if a = b then 1 else 0 := by
        intro a
        simpa [Fin.succ_inj] using hfr.2 a.succ b.succ
      simp only [smul_dotProduct, h_sum_hyp_218, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      simpa using h0
    have hinj : Function.Injective (combinatorics_graph_eq_of_finrank_lem σ L X z).mulVec := by
      intro w w' h
      have := witt_subspace_eq_zero_lem_174 (w - w') (by rw [Matrix.mulVec_sub, h, sub_self])
      exact sub_eq_zero.mp this
    have hP := Matrix.PosDef.conjTranspose_mul_mul_same (h_step_hyp_61688 ▸ hpos) hinj
    convert hP using 1
    ext a b
    rfl


end Arithmetic2.Hyperbolic.MatrixLinearNs1354
