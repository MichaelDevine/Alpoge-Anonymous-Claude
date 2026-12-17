import Mathlib
import Proofs.Calculus.ComplexDerivFilterLe
import Proofs.Topology.ComplexContinuousSqrt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.K.AuxNs5645

open Metric Set Module AuxNs2291 FinrankLinearMapNs2 MatrixDetNs42 AuxNs4438

theorem deriv_lt_lem_3 (t : ℝ) : aux_sym_1703 t ^ 2 < 1 ∧ t = aux_sym_1703 t * (1 - aux_sym_1703 t * aux_sym_1703 t)⁻¹ ∧
    HasDerivAt aux_sym_1703 ((1 - aux_sym_1703 t * aux_sym_1703 t) * (1 - aux_sym_1703 t * aux_sym_1703 t) * (1 + aux_sym_1703 t * aux_sym_1703 t)⁻¹) t := by
  have h0 : 0 < 1 + 4 * t ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have hss := Real.mul_self_sqrt h0.le
  have hd : HasDerivAt (fun t : ℝ => 1 + 4 * t ^ 2) (8 * t) t :=
    (((hasDerivAt_pow 2 t).const_mul 4).const_add 1).congr_deriv (by simp; ring)
  have aux_sym_2511 := ((hasDerivAt_id t).const_mul 2).div ((hd.sqrt h0.ne').const_add 1) (by positivity)
  unfold aux_sym_1703
  refine ⟨?_, ?_, aux_sym_2511.congr_deriv ?_⟩ <;> generalize Real.sqrt (1 + 4 * t ^ 2) = s at *
  all_goals
    have e1 : 2 * t / (1 + s) * (2 * t / (1 + s)) = (s - 1) / (s + 1) := by
      rw [add_comm 1 s]; field_simp; linear_combination (-1 : ℝ) * hss
  · rw [sq, e1, div_lt_one (by positivity)]; linarith
  · rw [e1, show 1 - (s - 1) / (s + 1) = 2 / (s + 1) by field_simp; ring]; field_simp; ring
  · rw [e1, show 1 - (s - 1) / (s + 1) = 2 / (s + 1) by field_simp; ring,
      show 1 + (s - 1) / (s + 1) = 2 * s / (s + 1) by field_simp; ring, add_comm 1 s]
    simp only [id]
    field_simp
    linear_combination (2 : ℝ) * hss

theorem deriv_lt_lem (u : ℝ) : 0 < aux_sym_10145 u ∧ u = aux_sym_10145 u + (-1) * (aux_sym_10145 u)⁻¹ ∧
    HasDerivAt aux_sym_10145 (aux_sym_10145 u * aux_sym_10145 u * (1 + aux_sym_10145 u * aux_sym_10145 u)⁻¹) u := by
  have h0 : 0 < u ^ 2 + 4 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have hss := Real.mul_self_sqrt h0.le
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * u) u :=
    ((hasDerivAt_pow 2 u).add_const 4).congr_deriv (by simp)
  have aux_sym_2511 := ((hasDerivAt_id u).add (hd.sqrt h0.ne')).div_const 2
  unfold aux_sym_10145
  refine ⟨?_, ?_, aux_sym_2511.congr_deriv ?_⟩ <;> generalize Real.sqrt (u ^ 2 + 4) = s at *
  all_goals have hp : 0 < u + s := by nlinarith
  · positivity
  · field_simp; linear_combination (-1 : ℝ) * hss
  · rw [show 1 + (u + s) / 2 * ((u + s) / 2) = s * ((u + s) / 2) by linear_combination (-1 / 4 : ℝ) * hss]
    field_simp
    ring

theorem aux_eq_lem_1387 (t u : ℝ) : (aux_sym_4812 t u).re = aux_sym_1703 t := by simp [aux_sym_4812]
theorem aux_eq_lem_15357 (t u : ℝ) : (aux_sym_4812 t u).im = 3 / 4 + aux_sym_10145 u := by simp [aux_sym_4812]

theorem aux_sym_1188 (t u : ℝ) : |(aux_sym_4812 t u).re| < 1 ∧ 3 / 4 < (aux_sym_4812 t u).im := by
  rw [aux_eq_lem_1387, aux_eq_lem_15357]
  exact ⟨(sq_lt_one_iff_abs_lt_one _).1 (deriv_lt_lem_3 t).1, by linarith [(deriv_lt_lem u).1]⟩

theorem aux_lem_18140 (k : ℕ) : ContDiff ℝ k (fun p : ℝ × ℝ => aux_sym_4812 p.1 p.2) := by
  have h1 : ContDiff ℝ k aux_sym_1703 := by
    unfold aux_sym_1703
    exact ContDiff.div (by fun_prop) (contDiff_const.add (ContDiff.sqrt (by fun_prop)
      fun t => by positivity)) fun t => by positivity
  have h2 : ContDiff ℝ k aux_sym_10145 := by
    unfold aux_sym_10145
    exact (contDiff_id.add (ContDiff.sqrt (by fun_prop) fun t => by positivity)).div_const 2
  unfold aux_sym_4812
  exact (Complex.ofRealCLM.contDiff.comp (h1.comp contDiff_fst)).add
    ((contDiff_const.add (Complex.ofRealCLM.contDiff.comp (h2.comp contDiff_snd))).mul contDiff_const)

theorem aux_lt_lem_1096 : range (fun p : ℝ × ℝ => aux_sym_4812 p.1 p.2) = {z | |z.re| < 1 ∧ 3 / 4 < z.im} := by
  ext z
  refine ⟨by rintro ⟨p, rfl⟩; exact aux_sym_1188 _ _, fun ⟨h1, h2⟩ => ?_⟩
  have hx : 0 < 1 - z.re ^ 2 := by linarith [(sq_lt_one_iff_abs_lt_one _).2 h1]
  have hy : 0 < z.im - 3 / 4 := by linarith
  refine ⟨(z.re / (1 - z.re ^ 2), (z.im - 3 / 4) - 1 / (z.im - 3 / 4)), Complex.ext ?_ ?_⟩
  · show (aux_sym_4812 _ _).re = _
    rw [aux_eq_lem_1387, aux_sym_1703, show 1 + 4 * (z.re / (1 - z.re ^ 2)) ^ 2 = ((1 + z.re ^ 2) / (1 - z.re ^ 2)) ^ 2 by
      field_simp; ring, Real.sqrt_sq (by positivity),
      show 1 + (1 + z.re ^ 2) / (1 - z.re ^ 2) = 2 / (1 - z.re ^ 2) by field_simp; ring]
    field_simp
  · show (aux_sym_4812 _ _).im = _
    rw [aux_eq_lem_15357, aux_sym_10145]
    generalize hY : z.im - 3 / 4 = Y at hy
    rw [show (Y - 1 / Y) ^ 2 + 4 = (Y + 1 / Y) ^ 2 by field_simp; ring, Real.sqrt_sq (by positivity)]
    linarith

noncomputable def aux_sym_3875 : List (ℂ → ℂ) := [id, aux_sym_2418, aux_sym_1855, aux_sym_3783, fun z => (aux_sym_9486 z)⁻¹]
noncomputable def aux_decl_69 (z : ℂ) : ℝ := (1 + z.re * z.re)⁻¹
noncomputable def aux_decl_116 (z : ℂ) : ℝ := (1 + (z.im - 3 / 4) * (z.im - 3 / 4))⁻¹
noncomputable def aux_sym_5566 : List (ℂ → ℝ) :=
  aux_decl_69 :: aux_decl_116 :: (aux_sym_3875.map (fun f z => (f z).re) ++ aux_sym_3875.map (fun f z => (f z).im))

theorem aux_sym_674 {h : ℂ → ℝ} : h ∈ aux_sym_5566 ↔ h = aux_decl_69 ∨ h = aux_decl_116 ∨ (∃ f ∈ aux_sym_3875, (fun z => (f z).re) = h) ∨
    ∃ f ∈ aux_sym_3875, (fun z => (f z).im) = h := by
  simp only [aux_sym_5566, List.mem_cons, List.mem_append, List.mem_map]

theorem aux_sym_4308 {f : ℂ → ℂ} : f ∈ aux_sym_3875 ↔ f = id ∨ f = aux_sym_2418 ∨ f = aux_sym_1855 ∨ f = aux_sym_3783 ∨ f = fun z => (aux_sym_9486 z)⁻¹ := by
  simp only [aux_sym_3875, List.mem_cons, List.not_mem_nil, or_false]

theorem aux_lem_25555 : IsOpen aux_sym_1422.AuxNs14 := isOpen_lt continuous_const Complex.continuous_im

theorem aux_sym_3037 (aux_sym_3336 : aux_sym_9461) {z : ℂ} (hz : z ∈ aux_sym_1422.AuxNs14) :
    HasDerivAt (fun z => (aux_sym_9486 z)⁻¹) (-complexDef_343 * (aux_sym_2418 z * (aux_sym_9486 z)⁻¹)) z := by
  obtain ⟨a1, a2, -, -, a3, -⟩ := aux_sym_3336.1 z hz
  refine (((a3.fun_pow 6).fun_inv (pow_ne_zero _ a1)).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.mem_of_superset (aux_lem_25555.mem_nhds hz) fun w hw => ?_)
  · rw [← a2, aux_sym_74]; push_cast; field_simp
  · show (aux_sym_9486 w)⁻¹ = (aux_sym_8567 w ^ 6)⁻¹
    rw [(aux_sym_3336.1 w hw).2.1]

theorem of_complex_lem_253 (aux_sym_3336 : aux_sym_9461) {f : ℂ → ℂ} (hf : f ∈ aux_sym_3875) (k : ℕ) : ContDiffOn ℝ k f aux_sym_1422.AuxNs14 := by
  have : DifferentiableOn ℂ f aux_sym_1422.AuxNs14 := fun z hz => by
    obtain ⟨-, -, -, -, -, -, -, -, a1, a2, a3⟩ := aux_sym_3336.1 z hz
    rcases aux_sym_4308.1 hf with rfl | rfl | rfl | rfl | rfl
    exacts [differentiableWithinAt_id, a1.differentiableAt.differentiableWithinAt,
      a2.differentiableAt.differentiableWithinAt, a3.differentiableAt.differentiableWithinAt,
      (aux_sym_3037 aux_sym_3336 hz).differentiableAt.differentiableWithinAt]
  exact (this.contDiffOn aux_lem_25555).restrict_scalars ℝ

theorem of_complex_lem_243 (aux_sym_3336 : aux_sym_9461) {h : ℂ → ℝ} (hh : h ∈ aux_sym_5566) (k : ℕ) : ContDiffOn ℝ k h aux_sym_1422.AuxNs14 := by
  have c1 : ContDiff ℝ k (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have c2 : ContDiff ℝ k (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  rcases aux_sym_674.1 hh with rfl | rfl | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact ((contDiff_const.add (c1.mul c1)).inv fun z => by
      have := mul_self_nonneg z.re; positivity).contDiffOn
  · exact ((contDiff_const.add ((c2.sub contDiff_const).mul (c2.sub contDiff_const))).inv fun z => by
      have := mul_self_nonneg (z.im - 3 / 4); positivity).contDiffOn
  · exact c1.comp_contDiffOn (of_complex_lem_253 aux_sym_3336 hf k)
  · exact c2.comp_contDiffOn (of_complex_lem_253 aux_sym_3336 hf k)

def AuxNs280 : AuxStruct76 ℂ := ⟨aux_sym_1422.AuxNs14, {h | h ∈ aux_sym_5566}⟩

theorem of_complex_lem_61 {f : ℂ → ℂ} (hf : f ∈ aux_sym_3875) : normDef_36 AuxNs280 1 f :=
  (iff_of_complex_lem_19 _ _).2 ⟨.gen (aux_sym_674.2 (Or.inr (Or.inr (Or.inl ⟨f, hf, rfl⟩)))),
    .gen (aux_sym_674.2 (Or.inr (Or.inr (Or.inr ⟨f, hf, rfl⟩))))⟩

theorem aux_sym_828 {d e : ℕ} {f g : ℂ → ℂ} (hf : normDef_36 AuxNs280 d f) (hg : normDef_36 AuxNs280 e g) :
    normDef_36 AuxNs280 (d + e) (fun z => f z * g z) := (aux_lem_6537 ℂ AuxNs280).2.2.2.2.2.2 d e f g hf hg

theorem aux_sym_5731 {f g h : ℂ → ℂ} (hf : normDef_36 AuxNs280 2 f) (hg : normDef_36 AuxNs280 2 g) (a b : ℂ)
    (e : ∀ z ∈ aux_sym_1422.AuxNs14, h z = a * f z + b * g z) : normDef_36 AuxNs280 3 h := fun l =>
  .congr (fun z hz => by rw [e z hz, map_add]) (.mono (by omega)
    (.add (aux_sym_828 (d := 0) (f := fun _ => a) (fun _ => .const _) hf l)
      (aux_sym_828 (d := 0) (f := fun _ => b) (fun _ => .const _) hg l)))

theorem deriv_of_complex_lem_49 (aux_sym_3336 : aux_sym_9461) {f : ℂ → ℂ} (hf : f ∈ aux_sym_3875) (e : ℂ) : normDef_36 AuxNs280 3 (fun z => fderiv ℝ f z e) := by
  have fd : ∀ {f : ℂ → ℂ} {w z : ℂ}, HasDerivAt f w z → fderiv ℝ f z e = e * w := fun h => by
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]; simp
  have P := of_complex_lem_61 (aux_sym_4308.2 (Or.inr (Or.inl rfl)))
  have Q := of_complex_lem_61 (aux_sym_4308.2 (Or.inr (Or.inr (Or.inl rfl))))
  have R := of_complex_lem_61 (aux_sym_4308.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have I := of_complex_lem_61 (aux_sym_4308.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  rcases aux_sym_4308.1 hf with rfl | rfl | rfl | rfl | rfl
  · exact fun l => .congr (fun z _ => congrArg l (DFunLike.congr_fun fderiv_id e)) (.mono (Nat.zero_le _) (.const (l e)))
  · exact aux_sym_5731 (aux_sym_828 P P) (of_norm_lem_11 Q (by omega)) (e * complexDef_343 / 12) (-(e * complexDef_343 / 12)) fun z hz => by
      rw [fd (aux_sym_3336.1 z hz).2.2.2.2.2.2.2.2.1]; ring
  · exact aux_sym_5731 (aux_sym_828 P Q) (of_norm_lem_11 R (by omega)) (e * complexDef_343 / 3) (-(e * complexDef_343 / 3)) fun z hz => by
      rw [fd (aux_sym_3336.1 z hz).2.2.2.2.2.2.2.2.2.1]; ring
  · exact aux_sym_5731 (aux_sym_828 P R) (aux_sym_828 Q Q) (e * complexDef_343 / 2) (-(e * complexDef_343 / 2)) fun z hz => by
      rw [fd (aux_sym_3336.1 z hz).2.2.2.2.2.2.2.2.2.2]; ring
  · exact aux_sym_5731 (aux_sym_828 P I) (aux_sym_828 P I) (-(e * complexDef_343)) 0 fun z hz => by rw [fd (aux_sym_3037 aux_sym_3336 hz)]; ring

theorem pre : aux_sym_7951 AuxNs280 1 (fun z => z.re) := ((iff_of_complex_lem_19 _ _).1 (of_complex_lem_61 (aux_sym_4308.2 (Or.inl rfl)))).1
theorem aux_lem_21604 : aux_sym_7951 AuxNs280 1 (fun z => z.im - 3 / 4) := .congr (fun z _ => sub_eq_add_neg _ _)
  (.add ((iff_of_complex_lem_19 _ _).1 (of_complex_lem_61 (aux_sym_4308.2 (Or.inl rfl)))).2 (.mono (by omega) (.const (-(3 / 4)))))
theorem aux_lem_31441 : aux_sym_7951 AuxNs280 1 aux_decl_69 := .gen (aux_sym_674.2 (Or.inl rfl))
theorem aux_sym_7581 : aux_sym_7951 AuxNs280 1 aux_decl_116 := .gen (aux_sym_674.2 (Or.inr (Or.inl rfl)))

theorem deriv_of_complex_lem_36 (aux_sym_3336 : aux_sym_9461) {h : ℂ → ℝ} (hh : h ∈ aux_sym_5566) (e : ℂ) : aux_sym_7951 AuxNs280 3 (fun z => fderiv ℝ h z e) := by
  have key : ∀ (a : ℂ → ℝ) (l : ℂ →L[ℝ] ℝ) (z : ℂ), HasFDerivAt a l z →
      fderiv ℝ (fun z => (1 + a z * a z)⁻¹) z e =
        (-2 * l e) * (a z * (1 + a z * a z)⁻¹ * (1 + a z * a z)⁻¹) := by
    intro a l z ha
    have aux_sym_8036 : 1 + a z * a z ≠ 0 := by have := mul_self_nonneg (a z); positivity
    have := ((hasDerivAt_inv aux_sym_8036).comp_hasFDerivAt z ((ha.fun_mul ha).const_add 1)).fderiv
    show fderiv ℝ ((fun y => y⁻¹) ∘ fun z => 1 + a z * a z) z e = _
    rw [this]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul, sq, mul_inv]
    ring
  have hl : ∀ f ∈ aux_sym_3875, ∀ l : ℂ →L[ℝ] ℝ, aux_sym_7951 AuxNs280 3 fun z => fderiv ℝ (fun z => l (f z)) z e :=
    fun f hf l => .congr (fun z hz => DFunLike.congr_fun (l.hasFDerivAt.comp z
      (((of_complex_lem_253 aux_sym_3336 hf 1).differentiableOn (by simp)).differentiableAt
        (aux_lem_25555.mem_nhds hz)).hasFDerivAt).fderiv _) (deriv_of_complex_lem_49 aux_sym_3336 hf e l)
  rcases aux_sym_674.1 hh with rfl | rfl | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact .congr (fun z _ => key _ _ z Complex.reCLM.hasFDerivAt) (aux_lem_31517 (.mul (.mul pre aux_lem_31441) aux_lem_31441) _)
  · exact .congr (fun z _ => key _ _ z (Complex.imCLM.hasFDerivAt.sub_const (3 / 4)))
      (aux_lem_31517 (.mul (.mul aux_lem_21604 aux_sym_7581) aux_sym_7581) _)
  · exact hl f hf Complex.reCLM
  · exact hl f hf Complex.imCLM

theorem aux_lem_24140 (aux_sym_3336 : aux_sym_9461) : normDef_36 AuxNs280 4 aux_sym_1422.aux_sym_5590 := by
  have Q := of_complex_lem_61 (aux_sym_4308.2 (Or.inr (Or.inr (Or.inl rfl))))
  have I := of_complex_lem_61 (aux_sym_4308.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  refine fun l => .congr (fun z hz => congrArg l ?_) (aux_sym_828 (aux_sym_828 (aux_sym_828 Q Q) Q) I l)
  obtain ⟨a1, a2, -, aux_sym_6438, -⟩ := aux_sym_3336.1 z hz
  rw [aux_sym_6438, ← a2, aux_decl_48]; field_simp

end AuxNs1566.K.AuxNs5645
