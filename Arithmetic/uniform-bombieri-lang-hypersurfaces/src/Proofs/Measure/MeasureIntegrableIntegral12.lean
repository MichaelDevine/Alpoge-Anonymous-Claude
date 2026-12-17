import Proofs.General.AuxLemmas649
import Proofs.MvPolynomial.MvpolyMatrixComplex43
import Proofs.Measure.MeasureMvpolyMatrix26
import Proofs.MvPolynomial.MvpolyComplexEval6
import Proofs.Measure.MeasureMvpolyMatrixEq8
import Proofs.Measure.MeasureIntegrableIntegral22

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs376.MeasureIntegrableNs37

open aux_sym_5167.AuxNs5459.MeasureMvpolyNs26 aux_sym_5167.AuxNs5459.MvpolyComplexNs5 aux_sym_5167.AuxNs5459.MeasureMvpolyNs25 MvpolyMatrixNs41

variable {N n R : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem aux_lem_2878 {k : ℕ} : ContDiff ℝ 2 (aux_sym_1914 : AuxStruct22 k → ℝ) := by
  unfold aux_sym_1914
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem aux_lt_lem_788 {y : AuxStruct22 N} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

private theorem aux_lem_7265 {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 2 (fun y => star (f y)) x :=
  conjCLE.contDiff.contDiffAt.comp x hf

private theorem mvpoly_eval_of_complex_lem_11 {m : ℕ} (p : MvPolynomial (Fin m) ℂ) {f : E → Fin m → ℂ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 2 (fun y => MvPolynomial.eval (f y) p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiffAt_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiffAt_pi.1 hf i)

private theorem aux_lem_9983 {k : ℕ} {f g : E → AuxStruct22 k} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) : ContDiffAt ℝ 2 (fun y => f y ⬝ᵥ g y) x := by
  unfold dotProduct
  exact ContDiffAt.sum fun i _ => (contDiffAt_pi.1 hf i).mul (contDiffAt_pi.1 hg i)

private theorem of_complex_lem_880 {k : ℕ} {M : E → Matrix (Fin k) (Fin k) ℂ} {v : E → AuxStruct22 k} {x : E}
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun y => M y i j) x) (aux_sym_6589 : ContDiffAt ℝ 2 v x) :
    ContDiffAt ℝ 2 (fun y => aux_sym_1413 (M y) (v y)) x := by
  unfold aux_sym_1413
  have hs : ContDiffAt ℝ 2 (fun y => star (v y)) x := contDiffAt_pi.2 fun i => aux_lem_7265 (contDiffAt_pi.1 aux_sym_6589 i)
  have hm : ContDiffAt ℝ 2 (fun y => (M y).mulVec (v y)) x := by
    refine contDiffAt_pi.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffAt.sum fun j _ => (hM i j).mul (contDiffAt_pi.1 aux_sym_6589 j)
  exact reCLM.contDiff.contDiffAt.comp x (aux_lem_9983 hs hm)

private theorem of_mvpoly_complex_lem_43 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : AuxStruct22 N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (aux_sym_257 σ c) y := by
  have hc : ContDiffAt ℝ 2 (fun y : AuxStruct22 N => fun i j => mvpolyMatrixComplexDef_7 c y i j) y :=
    ((of_mvpoly_complex_lem_18 c).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
  have h_step_27785 : ∀ i j, ContDiffAt ℝ 2 (fun y => mvpolyMatrixComplexDef_7 c y i j) y := fun i j =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hc i) j
  have hn : ContDiffAt ℝ 2 (fun y : AuxStruct22 N => (aux_sym_1914 y : ℂ)) y := ofRealCLM.contDiff.contDiffAt.comp y aux_lem_2878.contDiffAt
  have h_step_23906 : ∀ l, ContDiffAt ℝ 2 (fun y : AuxStruct22 N => complexDef_585 y l) y := by
    intro l
    unfold complexDef_585
    refine contDiffAt_pi.2 fun k => contDiffAt_const.sub ?_
    simp only [div_eq_mul_inv]
    refine (((contDiff_apply ℝ ℂ l).contDiffAt).mul (aux_lem_7265 (contDiff_apply ℝ ℂ k).contDiffAt)).mul (hn.inv ?_)
    exact_mod_cast (aux_lt_lem_788 hy).ne'
  unfold aux_sym_257
  refine ContDiffAt.div (ContDiffAt.sum fun l _ => of_complex_lem_880 h_step_27785 ?_) aux_lem_2878.contDiffAt (aux_lt_lem_788 hy).ne'
  exact contDiffAt_pi.2 fun i => aux_lem_9983 (h_step_23906 l)
    (contDiffAt_pi.2 fun k => mvpoly_eval_of_complex_lem_11 _ contDiffAt_id)

private theorem aux_lem_11275 {f g : E → AuxStruct22 N} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (aux_sym_8036 : f x ≠ 0) : ContDiffAt ℝ 2 (fun y => aux_decl_566 (f y) (g y)) x := by
  unfold aux_decl_566
  have hs : ContDiffAt ℝ 2 (fun y => star (f y)) x := contDiffAt_pi.2 fun i => aux_lem_7265 (contDiffAt_pi.1 hf i)
  exact ContDiffAt.div (((aux_lem_2878.contDiffAt.comp x hf).mul (aux_lem_2878.contDiffAt.comp x hg)).sub
      ((contDiff_norm_sq ℝ).contDiffAt.comp x (aux_lem_9983 hs hg)))
    ((aux_lem_2878.contDiffAt.comp x hf).pow 2) (pow_ne_zero 2 (aux_lt_lem_788 aux_sym_8036).ne')

private theorem eq_of_complex_lem_241 (y V : AuxStruct22 N) (a : ℂ) : aux_decl_566 y (a • V) = ‖a‖ ^ 2 * aux_decl_566 y V := by
  unfold aux_decl_566 aux_sym_1914
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, dotProduct_smul, ← Finset.mul_sum]
  ring

private theorem sum_eq_lem_153 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℝ} {z : ℂ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) z) : aux_sym_3547 (fun t => ∑ i ∈ s, f i t) z 1 = ∑ i ∈ s, aux_sym_3547 (f i) z 1 := by
  have aux_sym_398 : fderiv ℝ (fun t => ∑ i ∈ s, f i t) =ᶠ[𝓝 z] fun t => ∑ i ∈ s, fderiv ℝ (f i) t := by
    have h : ∀ᶠ t in 𝓝 z, ∀ i ∈ s, ContDiffAt ℝ 2 (f i) t :=
      (eventually_all_finset s).2 fun i hi => (hf i hi).eventually (by simp)
    filter_upwards [h] with t ht
    exact fderiv_fun_sum fun i hi => (ht i hi).differentiableAt (by norm_num)
  have hd : ∀ i ∈ s, DifferentiableAt ℝ (fderiv ℝ (f i)) z := fun i hi =>
    ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold aux_sym_3547
  rw [aux_sym_398.fderiv_eq, fderiv_fun_sum hd]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [← Finset.sum_add_distrib, Finset.sum_div]

private theorem integrable_complex_lem_7 {u : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    IntegrableOn (fun z => aux_sym_3547 u z 1) (ball (0 : ℂ) 1) := by
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set ball_subset_closedBall
  intro z hz
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
    (((hu z hz).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have : ContinuousAt (fun x => aux_sym_3547 u x 1) z := by
    unfold aux_sym_3547
    exact (((h2.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((h2.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 4
  exact this.continuousWithinAt

theorem integral_complex_le_of_mvpoly_lem (hG : integralComplexDistDef) {C : Pair N n} {T : ℝ}
    (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ)
    {X : ℂ → AuxStruct22 N} {c : ℂ → Fin n → AuxStruct22 C.R} {L : ℂ → Fin (n + 1) → AuxStruct22 C.P} (hX : C.complexDistDef_11 T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} (hU : AnalyticOnNhd ℂ U (closedBall 0 1)) {β : ℕ}
    (aux_sym_7472 : ∀ z ∈ ball (0 : ℂ) 1,
      aux_sym_1914 (X z) ^ β * aux_sym_257 C.field h (X z) ≤ ∑ j, aux_decl_566 (X z) (aux_decl_119 C.field (X z) (auxDef_4436 U c z j)))
    (hon : ∀ z ∈ sphere (0 : ℂ) 1,
      aux_sym_1914 (X z) ^ β * aux_sym_257 C.field h (X z) = ∑ j, aux_decl_566 (X z) (aux_decl_119 C.field (X z) (auxDef_4436 U c z j))) :
    ∑ j, ∫ z in ball (0 : ℂ) 1, aux_sym_3547 (fun t => aux_decl_566 (X t) (t • aux_decl_119 C.field (X t) (auxDef_4436 U c t j))) z 1 ≤
      ∫ z in ball (0 : ℂ) 1, aux_sym_3547 (fun t => ‖t‖ ^ 2 * (aux_sym_1914 (X t) ^ β * aux_sym_257 C.field h (X t))) z 1 := by
  have h_step_46345 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hX.1 z hz).1.1
  have h_step_37235 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 X z := fun z hz =>
    ((hX.2.1.1 z hz).contDiffAt).restrict_scalars ℝ
  have hcd : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 c z := fun z hz =>
    ((hX.2.2.1.1 z hz).contDiffAt).restrict_scalars ℝ
  have aux_sym_6465 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 U z := fun z hz => ((hU z hz).contDiffAt).restrict_scalars ℝ
  have aux_sym_7917 : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => t • aux_decl_119 C.field (X t) (auxDef_4436 U c t j)) z := by
    intro j z hz
    refine contDiffAt_id.smul ?_
    unfold aux_decl_119 auxDef_4436
    refine contDiffAt_pi.2 fun l => ContDiffAt.sum fun i _ => ?_
    refine ContDiffAt.mul ?_ (mvpoly_eval_of_complex_lem_11 _ (h_step_37235 z hz))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact ContDiffAt.sum fun a _ =>
      (contDiffAt_pi.1 (contDiffAt_pi.1 (aux_sym_6465 z hz) j) a).mul (contDiffAt_pi.1 (contDiffAt_pi.1 (hcd z hz) a) i)
  have hF : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => aux_decl_566 (X t) (t • aux_decl_119 C.field (X t) (auxDef_4436 U c t j))) z :=
    fun j z hz => aux_lem_11275 (h_step_37235 z hz) (aux_sym_7917 j z hz) (h_step_46345 z hz)
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      aux_sym_3547 (fun t => ∑ j, aux_decl_566 (X t) (t • aux_decl_119 C.field (X t) (auxDef_4436 U c t j))) z 1 =
        ∑ j, aux_sym_3547 (fun t => aux_decl_566 (X t) (t • aux_decl_119 C.field (X t) (auxDef_4436 U c t j))) z 1 := fun z hz =>
    sum_eq_lem_153 Finset.univ fun j _ => hF j z (ball_subset_closedBall hz)
  rw [← integral_finsetSum _ fun j _ => integrable_complex_lem_7 (hF j),
    ← setIntegral_congr_fun measurableSet_ball hsum]
  refine MeasureIntegrableNs32.integral_complex_le_lem_16 hG (fun z hz => ContDiffAt.sum fun j _ => hF j z hz) (fun z hz => ?_)
    (fun z hz => ?_) (fun z hz => ?_)
  · exact (contDiff_norm_sq ℝ).contDiffAt.mul (((aux_lem_2878.contDiffAt.comp z (h_step_37235 z hz)).pow β).mul
      ((of_mvpoly_complex_lem_43 C.field h (h_step_46345 z hz)).comp z (h_step_37235 z hz)))
  · simp only [eq_of_complex_lem_241, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (aux_sym_7472 z hz) (sq_nonneg _)
  · simp only [eq_of_complex_lem_241, ← hon z hz, mem_sphere_zero_iff_norm.1 hz, one_pow, one_mul]

end aux_sym_5167.AuxNs5459.AuxNs376.MeasureIntegrableNs37
