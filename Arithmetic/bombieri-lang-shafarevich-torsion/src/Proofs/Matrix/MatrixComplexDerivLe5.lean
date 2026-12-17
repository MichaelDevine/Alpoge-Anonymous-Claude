import Mathlib
import Proofs.Metric.ComplexDistNormEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.K

open Metric Set Module

noncomputable section

namespace aux_sym_8014

open aux_sym_2033

theorem aux_sym_2433 (h0 : aux_sym_9461) (hd : complexDerivNormDef_4) (a : ℝ) :
    ∃ D, aux_sym_8100 D ∧ {z : ℂ | |z.re - a| ≤ 1 / 8 ∧ 20 ≤ z.im} ⊆ D.U := by
  set c0 := Complex.exp (complexDef_343 * a / 3) with hc0
  let O : Set ℂ := {z | |z.re - a| < 1 ∧ 12 < z.im}
  let K : Set ℂ := {z | |z.re - a| ≤ 1 ∧ 12 ≤ z.im}
  let h : ℂ → ℝ := fun z => (aux_decl_48 z * c0).re - 2 * Real.exp (8 * Real.pi)
  let nn : ℂ → ℝ := fun z => (aux_decl_48 z).re * (aux_decl_48 z).re + (aux_decl_48 z).im * (aux_decl_48 z).im
  have h_step_20434 : Continuous fun z : ℂ => |z.re - a| :=
    continuous_abs.comp (Complex.continuous_re.sub continuous_const)
  have hO : IsOpen O := (isOpen_lt h_step_20434 continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hK : IsClosed K :=
    (isClosed_le h_step_20434 continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)
  have aux_sym_7050 : O ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have aux_sym_8569 : ∀ z ∈ K, z ∈ aux_sym_1422.AuxNs14 := fun z hz => show 0 < z.im by linarith [hz.2]
  have cg : ContinuousOn aux_decl_48 K :=
    fun z hz => ((h0.1 z (aux_sym_8569 z hz)).2.2.2.2.2.1).continuousAt.continuousWithinAt
  have ch : ContinuousOn h K :=
    (Complex.continuous_re.comp_continuousOn (cg.mul continuousOn_const)).sub continuousOn_const
  have cn : ContinuousOn nn K := by
    have a1 := Complex.continuous_re.comp_continuousOn cg
    have aux_sym_8407 := Complex.continuous_im.comp_continuousOn cg
    exact (a1.mul a1).add (aux_sym_8407.mul aux_sym_8407)
  let U : Set ℂ := {z | z ∈ O ∧ 0 < h z}
  have hU : IsOpen U := aux_sym_10587 hO (ch.mono aux_sym_7050)
  have h_step_36109 : U ⊆ aux_sym_1422.AuxNs14 := fun z hz => aux_sym_8569 z (aux_sym_7050 hz.1)
  have hinj : InjOn aux_decl_48 U := fun z hz w hw e => aux_sym_8014.inj h0 hz.1.2 hw.1.2 (by
    have aux_sym_5336 := abs_lt.1 hz.1.1
    have aux_sym_5555 := abs_lt.1 hw.1.1
    rw [abs_lt]
    constructor <;> linarith) e
  have aux_sym_6544 : ∀ z ∈ U, aux_decl_48 z ≠ 0 := fun z hz => (aux_decl_53 h0 hz.1.2.le).2.2.1
  have aux_sym_1186 : ∀ z ∈ U, aux_sym_8244 z ≠ 0 := by
    intro z hz
    obtain ⟨-, -, a3, -⟩ := aux_sym_6827 h0 hz.1.2.le
    have s0 := (aux_decl_53 h0 hz.1.2.le).1
    have q := norm_le_of_complex_lem_185 hz.1.2.le
    have k := norm_le_of_complex_lem_109 a3
    have aux_sym_6612 : aux_sym_3783 z ≠ 0 := norm_pos_iff.1 (by linarith)
    exact div_ne_zero aux_sym_6612 (pow_ne_zero 3 s0)
  have pre := of_complex_lem_362 h0 hd hU h_step_36109 hinj aux_sym_6544 aux_sym_1186
  have aux_sym_5283 : (complexDef_454 U).G ⊆ ((complexDef_454 U).aux_decl_76 aux_sym_9820).G :=
    fun g hg => mem_insert_of_mem _ (mem_insert_of_mem _ hg)
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, aux_sym_7951 (complexDef_454 U) d f → aux_sym_7951 ((complexDef_454 U).aux_decl_76 aux_sym_9820) d f :=
    fun hf => aux_sym_2033.up (C := complexDef_454 U) (D := (complexDef_454 U).aux_decl_76 aux_sym_9820) subset_rfl aux_sym_5283 hf
  have p2' : normDef_36 ((complexDef_454 U).aux_decl_76 aux_sym_9820) 1 aux_decl_48 := fun l => u (aux_decl_287 U l)
  have h_step_9620 : normDef_36 ((complexDef_454 U).aux_decl_76 aux_sym_9820) 1 aux_sym_8244 := fun l => u (aux_sym_838 U l)
  have aux_sym_874 : normDef_36 ((complexDef_454 U).aux_decl_76 aux_sym_9820) 1 aux_sym_9820 :=
    aux_lem_32826.2 ⟨aux_sym_7951.gen (mem_insert _ _), aux_sym_7951.gen (mem_insert_of_mem _ (mem_insert _ _))⟩
  obtain ⟨aux_sym_8744, gi⟩ := aux_lem_32826.1 p2'
  obtain ⟨aux_sym_3459, aux_sym_2279⟩ := aux_lem_32826.1 aux_sym_874
  obtain ⟨hr, -⟩ := aux_lem_32826.1 (aux_decl_219 p2' (of_complex_lem_337 0 c0))
  have h_step_23115 : aux_sym_7951 ((complexDef_454 U).aux_decl_76 aux_sym_9820) 2 h := aux_sym_60 (hr.mono (by norm_num)) (aux_sym_2745 2 _)
  have aux_sym_2030 : aux_sym_7951 ((complexDef_454 U).aux_decl_76 aux_sym_9820) 2 nn := (aux_sym_8744.mul aux_sym_8744).add (gi.mul gi)
  have c := aux_sym_1588 (O := O) (K := K) (h := h) (nn := nn) hK aux_sym_7050 ch cn
    (fun z hz k => aux_sym_249 h0 a hz.1 hz.2 k)
    (fun R => (isBounded_closedBall (x := (a : ℂ)) (r := 1 + R)).subset fun z hz => by
      rw [mem_closedBall, dist_eq_norm]
      have aux_sym_5336 : (aux_decl_48 z).re * (aux_decl_48 z).re + (aux_decl_48 z).im * (aux_decl_48 z).im ≤ R := hz.2
      have aux_sym_5555 := aux_sym_6823 h0 hz.1.2
      have aux_sym_3657 := aux_sym_3384 a hz.1.2 hz.1.1
      linarith)
  have aux_sym_1596 : ∀ z ∈ U, HasDerivAt aux_sym_9820 (complexDef_343 * aux_sym_8567 z * (aux_sym_8244 z * aux_sym_9820 z * aux_sym_9820 z / 3)) z :=
    fun z hz => deriv_of_complex_lem_29 h0 (h_step_36109 hz) (aux_sym_6544 z hz)
  have ex : aux_sym_2678 ((complexDef_454 U).aux_decl_76 aux_sym_9820) := by
    refine ⟨fun z => aux_sym_8244 z * aux_sym_9820 z, fun z => aux_sym_9820 z * aux_sym_9820 z, fun z => aux_decl_48 z * aux_decl_48 z, (a : ℂ),
      ![fun z => (aux_decl_48 z * (starRingEnd ℂ) (aux_sym_9820 z)).re, fun z => (aux_decl_48 z * (starRingEnd ℂ) (aux_sym_9820 z)).im,
        fun z => (aux_sym_9820 z * (starRingEnd ℂ) (aux_sym_9820 z)).re],
      aux_decl_219 h_step_9620 aux_sym_874, aux_decl_219 aux_sym_874 aux_sym_874, aux_decl_219 p2' p2', ?_, ?_, ?_, fun z hz => ?_⟩
    · intro z hz
      exact ((h0.1 z (h_step_36109 hz)).2.2.2.2.2.2.1.differentiableAt.mul
        (aux_sym_1596 z hz).differentiableAt).differentiableWithinAt
    · intro z hz
      exact ((aux_sym_1596 z hz).differentiableAt.mul (aux_sym_1596 z hz).differentiableAt).differentiableWithinAt
    · intro i
      fin_cases i
      · show aux_sym_7951 _ 2 (fun z => (aux_decl_48 z * (starRingEnd ℂ) (aux_sym_9820 z)).re)
        exact aux_decl_23 (fun z => by simp [Complex.mul_re]) ((aux_sym_8744.mul aux_sym_3459).add (gi.mul aux_sym_2279))
      · show aux_sym_7951 _ 2 (fun z => (aux_decl_48 z * (starRingEnd ℂ) (aux_sym_9820 z)).im)
        exact aux_decl_23 (fun z => by simp [Complex.mul_im]; try ring) (aux_sym_60 (gi.mul aux_sym_3459) (aux_sym_8744.mul aux_sym_2279))
      · show aux_sym_7951 _ 2 (fun z => (aux_sym_9820 z * (starRingEnd ℂ) (aux_sym_9820 z)).re)
        exact aux_decl_23 (fun z => by simp [Complex.mul_re]) ((aux_sym_3459.mul aux_sym_3459).add (aux_sym_2279.mul aux_sym_2279))
    have h1 : 12 ≤ z.im := hz.1.2.le
    have h2 : |z.re - a| ≤ 1 := hz.1.1.le
    obtain ⟨c1, c2, aux_sym_10146⟩ := aux_decl_449 h0 a h1 h2
    obtain ⟨-, -, aux_sym_6713, hc, -⟩ := aux_decl_53 h0 h1
    obtain ⟨-, -, -, -, -, n1, -⟩ := aux_sym_8801 h0 h1
    have h_step_46635 : ‖aux_decl_48 z * (starRingEnd ℂ) (aux_sym_9820 z)‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, ← norm_mul, hc, norm_one]
    refine ⟨by linear_combination (aux_decl_48 z * aux_sym_9820 z + 1) * hc, c1, ?_, c2, fun e => ?_⟩
    · intro i
      fin_cases i
      · exact (Complex.abs_re_le_norm _).trans h_step_46635.le
      · exact (Complex.abs_im_le_norm _).trans h_step_46635.le
      · show |(aux_sym_9820 z * (starRingEnd ℂ) (aux_sym_9820 z)).re| ≤ 1
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj, ← sq]
        exact n1
    beta_reduce
    refine (aux_sym_10146 e).trans ?_
    have hg := (h0.1 z (h_step_36109 hz)).2.2.2.2.2.1
    have hzt : HasDerivAt aux_sym_9820 (-((complexDef_343 * aux_sym_8567 z * (-aux_sym_8244 z / 3)) * aux_sym_9820 z ^ 2)) z :=
      (aux_sym_1596 z hz).congr_deriv (by ring)
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [complex_deriv_lem_159 hg hzt, complex_deriv_lem_180 hg hzt, complex_deriv_lem_159 hzt hzt, complex_norm_lem_6]
    have aux_sym_6175 := complex_le_lem_5 (d := complexDef_343 * aux_sym_8567 z * (-aux_sym_8244 z / 3)) (e := e) hc
    have k : |-2 * ‖aux_sym_9820 z‖ ^ 2 * (complexDef_343 * aux_sym_8567 z * (-aux_sym_8244 z / 3) * e * aux_sym_9820 z).re| =
        2 * ‖aux_sym_9820 z‖ ^ 2 * |(complexDef_343 * aux_sym_8567 z * (-aux_sym_8244 z / 3) * e * aux_sym_9820 z).re| := by
      rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖aux_sym_9820 z‖ ^ 2)]
    rw [k]
    linarith
  obtain ⟨D', hD', aux_sym_1682⟩ := aux_decl_17 h0 hd pre (by norm_num) h_step_23115 aux_sym_2030 (fun z hz => hz.2)
    (fun z => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) c ex
  refine ⟨D', hD', fun z hz => ?_⟩
  rw [aux_sym_1682]
  exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, complex_exp_lt_lem_2 h0 a hz.1 hz.2⟩

end aux_sym_8014

open aux_sym_8014 in
theorem aux_decl_689 : aux_sym_9461 → AuxNs249 → complexDerivNormDef_4 → aux_sym_8014 := fun h0 _ hd a => aux_sym_2433 h0 hd a

end

end AuxNs1566.K
