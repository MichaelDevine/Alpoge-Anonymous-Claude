import Proofs.General.AuxLemmas407

noncomputable section

open Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2622.ComplexDerivNs4

open aux_sym_5167.AuxNs5459

variable {n : ℕ}

theorem aux_sym_6697 (v : AuxStruct22 n) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem complex_eq_lem_647 (c : ℝ) (w : AuxStruct22 n) : aux_sym_1914 (fun j => (c : ℂ) * w j) = c ^ 2 * aux_sym_1914 w := by
  unfold aux_sym_1914
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem aux_lem_2878 : ContDiff ℝ ∞ (aux_sym_1914 : AuxStruct22 n → ℝ) := by
  unfold aux_sym_1914
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem aux_eq_lem_15540 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    aux_sym_3547 (fun z => f z + g z) y v = aux_sym_3547 f y v + aux_sym_3547 g y v := by
  have aux_sym_398 : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz h_step_5611
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (h_step_5611.differentiableAt (by norm_num))
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold aux_sym_3547
  have hs : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    (hf1.hasFDerivAt.add hg1.hasFDerivAt).fderiv
  rw [aux_sym_398.fderiv_eq, hs]
  simp only [add_apply]
  ring

theorem complex_eq_of_deriv_norm_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℝ} {χ : ℝ → ℝ}
    {y : E} {c : ℝ} (hf : DifferentiableAt ℝ f y) (hχ : HasDerivAt χ c (f y)) (v : E) :
    aux_sym_310 (fun z => (χ (f z) : ℂ)) y v = c * aux_sym_310 (fun z => (f z : ℂ)) y v := by
  have h1 : fderiv ℝ (fun z => (χ (f z) : ℂ)) y = ofRealCLM.comp (c • fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y (hχ.comp_hasFDerivAt y hf.hasFDerivAt)).fderiv
  have h2 : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y hf.hasFDerivAt).fderiv
  unfold aux_sym_310
  rw [h1, h2]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, ofRealCLM_apply,
    ofReal_mul]
  ring

theorem continuous_of_complex_lem_16 {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {f : AuxStruct22 n → ℂ}
    (hf : ContDiffOn ℝ ∞ f Ω) :
    ContinuousOn (fun y => aux_sym_1914 fun j => aux_sym_310 f y (aux_decl_1015 j)) Ω ∧
      ContinuousOn (fun y => aux_sym_1914 fun j => aux_sym_1609 f y (aux_decl_1015 j)) Ω := by
  have hd : ContinuousOn (fderiv ℝ f) Ω := hf.continuousOn_fderiv_of_isOpen h_step_54887 (by simp)
  have aux_sym_6589 : ∀ w : AuxStruct22 n, ContinuousOn (fun y => fderiv ℝ f y w) Ω := fun w =>
    hd.clm_apply continuousOn_const
  unfold aux_sym_1914 aux_sym_310 aux_sym_1609
  constructor
  · exact continuousOn_finsetSum _ fun j _ =>
      ((((aux_sym_6589 _).sub (continuousOn_const.mul (aux_sym_6589 _))).div_const 2).norm).pow 2
  · exact continuousOn_finsetSum _ fun j _ =>
      ((((aux_sym_6589 _).add (continuousOn_const.mul (aux_sym_6589 _))).div_const 2).norm).pow 2

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2622.ComplexDerivNs4
