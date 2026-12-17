import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureMvpolyMatrix26

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.MeasureMvpolyNs18

open MeasureMvpolyNs26

variable {N n : ℕ}


private theorem analytic_of_complex_lem_7 {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun t => star (f t)) z := by
  have h := (Complex.conjCLE.toContinuousLinearMap.analyticAt (f z)).comp hf
  convert h using 1
  funext t
  simp

private theorem analytic_sum_mem_of_complex_lem {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) z) : AnalyticAt ℝ (fun t => ∑ i ∈ s, f i t) z := by
  have h := Finset.analyticAt_sum s hf
  simpa [Finset.sum_fn] using h

private theorem aux_sym_3368 {ι : Type} {g : ι → ℂ → ℂ} {z : ℂ} (hg : ∀ i, AnalyticAt ℝ (g i) z)
    (p : MvPolynomial ι ℂ) : AnalyticAt ℝ (fun t => MvPolynomial.eval (fun i => g i t) p) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : ℂ => a) z)
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (hg i)

private theorem complex_eq_lem_744 (y : AuxStruct22 N) : ((aux_sym_1914 y : ℝ) : ℂ) = ∑ l, y l * star (y l) := by
  simp only [aux_sym_1914, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem matrix_complex_mem_of_mvpoly_lem_2 {C : aux_sym_1527 N n} {δ : ℝ} {φ : AuxStruct22 N → ℝ} {R e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.mvpolyMatrixComplexDef_14 δ φ e σ c) {T : ℝ} {X : ℂ → AuxStruct22 N}
    {B : ℂ → Fin n → AuxStruct22 N} {L : ℂ → Fin (n + 1) → AuxStruct22 N} (hX : C.auxDef_5547 T X B L)
    (h1 : ∀ z ∈ sphere (0 : ℂ) 1, aux_sym_1914 (X z) = 1) :
    AnalyticOnNhd ℝ (mvpolyComplexDef_12 σ c L X) (sphere 0 1) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (mvpolyComplexDef_12 σ c L X z)).PosDef := by
  have h_step_5195 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X z := hX.2.1.1
  have h_step_20551 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L z := hX.2.2.2.1
  constructor
  · intro z hz
    have aux_sym_1439 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have h_step_18364 : ∀ l, AnalyticAt ℝ (fun t => X t l) z := fun l =>
      (((ContinuousLinearMap.proj l : AuxStruct22 N →L[ℂ] ℂ).analyticAt _).comp (h_step_5195 z aux_sym_1439)).restrictScalars
    have hLc : ∀ a l, AnalyticAt ℝ (fun t => L t a l) z := fun a l =>
      (((ContinuousLinearMap.proj l : AuxStruct22 N →L[ℂ] ℂ).analyticAt _).comp
        (((ContinuousLinearMap.proj a : (Fin (n + 1) → AuxStruct22 N) →L[ℂ] AuxStruct22 N).analyticAt _).comp
          (h_step_20551 z aux_sym_1439))).restrictScalars
    have h_step_8983 : ∀ i a, AnalyticAt ℝ (fun t => aux_sym_313 σ L X t i a) z := fun i a => by
      simp only [aux_sym_313, Matrix.of_apply, dotProduct]
      exact analytic_sum_mem_of_complex_lem _ fun l _ => (hLc _ l).fun_mul (aux_sym_3368 (g := fun m t => X t m) h_step_18364 (σ i l))
    have h_step_36865 : AnalyticAt ℝ (fun t => ((aux_sym_1914 (X t) : ℝ) : ℂ)) z := by
      simp only [complex_eq_lem_744]
      exact analytic_sum_mem_of_complex_lem _ fun l _ => (h_step_18364 l).fun_mul (analytic_of_complex_lem_7 (h_step_18364 l))
    have aux_sym_8036 : ((aux_sym_1914 (X z) : ℝ) : ℂ) ≠ 0 := by simp [h1 z hz]
    have aux_sym_2202 : ∀ p : Fin N × Fin N,
        AnalyticAt ℝ (fun t => X t p.1 * star (X t p.2) / ((aux_sym_1914 (X t) : ℝ) : ℂ)) z := fun p =>
      ((h_step_18364 p.1).fun_mul (analytic_of_complex_lem_7 (h_step_18364 p.2))).fun_div h_step_36865 aux_sym_8036
    have h_step_35614 : ∀ i k, AnalyticAt ℝ (fun t => mvpolyMatrixComplexDef_7 c (X t) i k) z := by
      intro i k
      have h := aux_sym_3368 (g := fun p t => X t p.1 * star (X t p.2) / ((aux_sym_1914 (X t) : ℝ) : ℂ)) aux_sym_2202 (c i k)
      beta_reduce at h
      unfold mvpolyMatrixComplexDef_7
      simp only [Matrix.of_apply]
      exact h
    refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
    simp only [mvpolyComplexDef_12, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact analytic_sum_mem_of_complex_lem _ fun k _ =>
      (analytic_sum_mem_of_complex_lem _ fun i _ => (analytic_of_complex_lem_7 (h_step_8983 i a)).fun_mul (h_step_35614 i k)).fun_mul (h_step_8983 k b)
  · intro z hz
    have aux_sym_1439 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hfr := hX.1 z aux_sym_1439
    obtain ⟨_, h_step_26873, hpos, _⟩ := hc.2 (X z) hfr.1.1 (h1 z hz)
    have h_step_54585 : mvpolyMatrixComplexDef_7 c (X z) =
        Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (c i j) := by
      ext i j
      simp [mvpolyMatrixComplexDef_7, h1 z hz]
    have aux_sym_6647 : ∀ w : Fin n → ℂ, (aux_sym_313 σ L X z).mulVec w = 0 → w = 0 := by
      intro w hw
      set ℓ : AuxStruct22 N := ∑ a, w a • L z a.succ with h_step_46911
      have hℓ : ∀ i, ℓ ⬝ᵥ (fun l => MvPolynomial.eval (X z) (σ i l)) = 0 := by
        intro i
        have hi := congrFun hw i
        simp only [Matrix.mulVec, aux_sym_313, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
        rw [h_step_46911, sum_dotProduct]
        simp only [smul_dotProduct, smul_eq_mul]
        rw [← hi]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [dotProduct]
        ring
      have h_step_33310 : ∀ V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (σ i l)),
          ℓ ⬝ᵥ V = 0 := by
        intro V hV
        induction hV using Submodule.span_induction with
        | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hℓ i
        | zero => simp
        | add x y _ _ hx hy => simp [dotProduct_add, hx, hy]
        | smul a x _ hx => simp [dotProduct_smul, hx]
      funext b
      have htan : C.AuxNs410 (X z) (B z b) := by
        simpa using hfr.1.2.1 b.succ
      have h0 := h_step_33310 _ (h_step_26873 _ htan)
      rw [h_step_46911, sum_dotProduct] at h0
      have h_step_35907 : ∀ a, L z a.succ ⬝ᵥ B z b = if a = b then 1 else 0 := by
        intro a
        simpa [Fin.succ_inj] using hfr.2 a.succ b.succ
      simp only [smul_dotProduct, h_step_35907, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      simpa using h0
    have hinj : Function.Injective (aux_sym_313 σ L X z).mulVec := by
      intro w w' h
      have := aux_sym_6647 (w - w') (by rw [Matrix.mulVec_sub, h, sub_self])
      exact sub_eq_zero.mp this
    have hP := Matrix.PosDef.conjTranspose_mul_mul_same (h_step_54585 ▸ hpos) hinj
    convert hP using 1
    ext a b
    rfl


end aux_sym_5167.AuxNs5459.MeasureMvpolyNs18
