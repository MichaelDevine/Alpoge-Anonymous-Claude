import Proofs.MvPolynomial.MvpolyMatrixComplex43
import Proofs.Measure.MeasureMvpolyMatrixEq8

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs376.MeasureMvpolyNs5

open aux_sym_5167.AuxNs5459.MeasureMvpolyNs26 (mvpolyMatrixComplexDef_7)
open aux_sym_5167.AuxNs5459.MeasureMvpolyNs25 aux_sym_5167.AuxNs5459.AuxNs376.MvpolyMatrixNs41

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

private theorem aux_eq_lem_2454 (a : ℂ) (y : AuxStruct22 N) : aux_sym_1914 (a • y) = ‖a‖ ^ 2 * aux_sym_1914 y := by
  simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem aux_lt_lem_788 {y : AuxStruct22 N} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩

private theorem complex_lt_lem_28 {y : AuxStruct22 N} (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ aux_sym_1914 (((r⁻¹ : ℝ) : ℂ) • y) = 1 := by
  have hp := aux_lt_lem_788 hy
  refine ⟨Real.sqrt (aux_sym_1914 y), Real.sqrt_pos.mpr hp, ?_⟩
  rw [aux_eq_lem_2454, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hp), inv_pow,
    Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private theorem matrix_injective_of_complex_dist_lem {C : Pair N n} {T : ℝ} {X : ℂ → AuxStruct22 N} {c : ℂ → Fin n → AuxStruct22 C.R}
    {L : ℂ → Fin (n + 1) → AuxStruct22 C.P} (hX : C.complexDistDef_11 T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    Function.Injective (aux_sym_313 C.value L X z).mulVec := by
  have aux_sym_6647 : ∀ w : Fin n → ℂ, (aux_sym_313 C.value L X z).mulVec w = 0 → w = 0 := by
    intro w hw
    set ℓ : AuxStruct22 C.P := ∑ a, w a • L z a.succ with h_step_46911
    have hℓ : ∀ i, ℓ ⬝ᵥ (fun l => MvPolynomial.eval (X z) (C.value i l)) = 0 := by
      intro i
      have hi := congrFun hw i
      simp only [Matrix.mulVec, aux_sym_313, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
      rw [h_step_46911, sum_dotProduct]
      simp only [smul_dotProduct, smul_eq_mul]
      rw [← hi]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [dotProduct]
      ring
    funext b
    have h_step_50466 : ℓ ⬝ᵥ aux_decl_119 C.value (X z) (c z b) = 0 := by
      simp only [aux_decl_119, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := hℓ i
      simp only [dotProduct] at this
      calc ∑ l, ℓ l * (c z b i * MvPolynomial.eval (X z) (C.value i l))
          = c z b i * ∑ l, ℓ l * MvPolynomial.eval (X z) (C.value i l) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [this, mul_zero]
    have h_step_35907 : ∀ a, L z a.succ ⬝ᵥ aux_decl_119 C.value (X z) (c z b) = if a = b then 1 else 0 := by
      intro a
      have h := (hX.1 z hz).2 a.succ b.succ
      simpa [Pair.aux_sym_77, Fin.succ_inj] using h
    rw [h_step_46911, sum_dotProduct] at h_step_50466
    simp only [smul_dotProduct, h_step_35907, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h_step_50466
    simpa using h_step_50466
  intro w w' h
  have := aux_sym_6647 (w - w') (by rw [Matrix.mulVec_sub, h, sub_self])
  exact sub_eq_zero.mp this

theorem matrix_complex_mem_of_mvpoly_lem_4 (h_step_41740 : complexDef_582) {C : aux_sym_1527 N n} {δ : ℝ} {φ : AuxStruct22 N → ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.mvpolyMatrixComplexDef_14 δ φ h) {T : ℝ}
    {X : ℂ → AuxStruct22 N} {c : ℂ → Fin n → AuxStruct22 C.R} {L : ℂ → Fin (n + 1) → AuxStruct22 C.P} (hX : C.complexDistDef_11 T X c L) :
    AnalyticOnNhd ℝ (mvpolyComplexDef_12 C.value h L X) (sphere 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (mvpolyComplexDef_12 C.value h L X z)).PosDef := by
  have h_step_5195 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X z := hX.2.1.1
  have h_step_20551 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L z := hX.2.2.2.1
  constructor
  · intro z hz
    have aux_sym_1439 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have h_step_18364 : ∀ l, AnalyticAt ℝ (fun t => X t l) z := fun l =>
      (((ContinuousLinearMap.proj l : AuxStruct22 N →L[ℂ] ℂ).analyticAt _).comp (h_step_5195 z aux_sym_1439)).restrictScalars
    have hLc : ∀ a l, AnalyticAt ℝ (fun t => L t a l) z := fun a l =>
      (((ContinuousLinearMap.proj l : AuxStruct22 C.P →L[ℂ] ℂ).analyticAt _).comp
        (((ContinuousLinearMap.proj a : (Fin (n + 1) → AuxStruct22 C.P) →L[ℂ] AuxStruct22 C.P).analyticAt _).comp
          (h_step_20551 z aux_sym_1439))).restrictScalars
    have h_step_8983 : ∀ i a, AnalyticAt ℝ (fun t => aux_sym_313 C.value L X t i a) z := fun i a => by
      simp only [aux_sym_313, Matrix.of_apply, dotProduct]
      exact analytic_sum_mem_of_complex_lem _ fun l _ =>
        (hLc _ l).fun_mul (aux_sym_3368 (g := fun m t => X t m) h_step_18364 (C.value i l))
    have h_step_36865 : AnalyticAt ℝ (fun t => ((aux_sym_1914 (X t) : ℝ) : ℂ)) z := by
      simp only [complex_eq_lem_744]
      exact analytic_sum_mem_of_complex_lem _ fun l _ => (h_step_18364 l).fun_mul (analytic_of_complex_lem_7 (h_step_18364 l))
    have aux_sym_8036 : ((aux_sym_1914 (X z) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (aux_lt_lem_788 (hX.1 z aux_sym_1439).1.1).ne'
    have aux_sym_2202 : ∀ p : Fin N × Fin N,
        AnalyticAt ℝ (fun t => X t p.1 * star (X t p.2) / ((aux_sym_1914 (X t) : ℝ) : ℂ)) z := fun p =>
      ((h_step_18364 p.1).fun_mul (analytic_of_complex_lem_7 (h_step_18364 p.2))).fun_div h_step_36865 aux_sym_8036
    have h_step_35614 : ∀ i k, AnalyticAt ℝ (fun t => mvpolyMatrixComplexDef_7 h (X t) i k) z := by
      intro i k
      have h := aux_sym_3368 (g := fun p t => X t p.1 * star (X t p.2) / ((aux_sym_1914 (X t) : ℝ) : ℂ)) aux_sym_2202 (h i k)
      beta_reduce at h
      unfold mvpolyMatrixComplexDef_7
      simp only [Matrix.of_apply]
      exact h
    refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
    simp only [mvpolyComplexDef_12, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact analytic_sum_mem_of_complex_lem _ fun k _ =>
      (analytic_sum_mem_of_complex_lem _ fun i _ => (analytic_of_complex_lem_7 (h_step_8983 i a)).fun_mul (h_step_35614 i k)).fun_mul (h_step_8983 k b)
  · intro z hz
    have hy : X z ∈ C.aux_sym_8060 := (hX.1 z hz).1
    obtain ⟨r, hr, h_step_13830⟩ := complex_lt_lem_28 hy.1
    have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
    have hu : ((r⁻¹ : ℝ) : ℂ) • X z ∈ C.aux_sym_8060 := (((h_step_41740 N n C.toCone).2.2 _ hy).1 _ hr0).1
    have hpos := (hc _ hu h_step_13830).1
    have h_step_54585 : mvpolyMatrixComplexDef_7 h (X z) = Matrix.of fun i j =>
        MvPolynomial.eval (fun p => (((r⁻¹ : ℝ) : ℂ) • X z) p.1 * star ((((r⁻¹ : ℝ) : ℂ) • X z) p.2)) (h i j) := by
      rw [← eq_of_mvpoly_complex_lem_26 h hr0 (X z), mvpoly_matrix_eq_of_complex_lem h h_step_13830]
    have hP := Matrix.PosDef.conjTranspose_mul_mul_same (h_step_54585 ▸ hpos) (matrix_injective_of_complex_dist_lem hX hz)
    convert hP using 1
    ext a b
    rfl

end aux_sym_5167.AuxNs5459.AuxNs376.MeasureMvpolyNs5
