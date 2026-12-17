import Mathlib
import Proofs.Topology.ComplexFilterDistLt
import Proofs.Convex.ConvexComplexDerivLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.P.AuxNs1651

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

theorem le_of_finset_lem_16 {α : Type*} (s : Finset α) (f : α → ℝ) : ∃ Y : ℝ, ∀ a ∈ s, f a ≤ Y :=
  ⟨∑ a ∈ s, |f a|, fun a ha =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |f a|) (fun _ _ => abs_nonneg _) ha)⟩

theorem ne_zero_of_complex_lem_95 (u : ℂ) : aux_sym_2758 u ≠ 0 := Complex.exp_ne_zero _

theorem complex_deriv_lem_135 : Differentiable ℂ aux_sym_2758 := fun u =>
  ((differentiableAt_id.const_mul (2 * Real.pi * Complex.I))).cexp

theorem complex_eq_lem_284 (e : ℕ) (u w : ℂ) : aux_sym_2758 ((e : ℂ) * u + w) = aux_sym_2758 u ^ e * aux_sym_2758 w := by
  unfold aux_sym_2758
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem norm_le_lem_258 {ε : ℝ} (hε : 0 < ε) : ∃ Y : ℝ, 0 ≤ Y ∧ ∀ u : ℂ, Y ≤ u.im → ‖aux_sym_2758 u‖ < ε := by
  refine ⟨|Real.log ε| + 1, by positivity, fun u hu => ?_⟩
  rw [norm_eq_lem_101]
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp (Real.log ε) := by
        apply Real.exp_lt_exp.mpr
        have h1 : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
        have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have h3 : 0 ≤ u.im := by linarith [abs_nonneg (Real.log ε)]
        nlinarith [mul_nonneg (sub_nonneg.mpr h2) h3]
    _ = ε := Real.exp_log hε

theorem ne_of_complex_lem_6 (hJ1 : aux_sym_6704) (c : ℂ) : ∃ z ∈ AuxNs14, aux_sym_5590 z ≠ c := by
  obtain ⟨aux_sym_3415, C, hY⟩ := hJ1.2.2.2.2.2
  have hm := le_max_right aux_sym_3415 (0 : ℝ)
  have hm' := le_max_left aux_sym_3415 (0 : ℝ)
  have ha := abs_nonneg C
  have hb := abs_nonneg (Real.log ‖c‖)
  set y : ℝ := max aux_sym_3415 0 + |C| + |Real.log ‖c‖| + 1 with hy
  have h_step_13914 : (Complex.I * (y : ℂ)).im = y := by simp
  have hy0 : 0 < y := by linarith
  refine ⟨Complex.I * y, by show 0 < (Complex.I * (y : ℂ)).im; rw [h_step_13914]; exact hy0, fun h => ?_⟩
  have hb2 := (hY (Complex.I * y) (by rw [h_step_13914]; linarith)).2
  rw [h, h_step_13914] at hb2
  have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [le_abs_self C, le_abs_self (Real.log ‖c‖), mul_nonneg (sub_nonneg.mpr h2) hy0.le]

theorem of_complex_lem_266 (hJ1 : aux_sym_6704) {U : Set ℂ} (hUo : IsOpen U) (h_step_54005 : U ⊆ AuxNs14)
    (aux_sym_8036 : U.Nonempty) : (aux_sym_5590 '' U).Infinite := by
  intro hfin
  obtain ⟨w, hw⟩ := aux_sym_8036
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo w hw
  have hcont : ContinuousOn aux_sym_5590 (ball w ε) := hJ1.1.1.continuousOn.mono (hball.trans h_step_54005)
  have hconst : ∀ x ∈ ball w ε, aux_sym_5590 x = aux_sym_5590 w := fun x hx =>
    (convex_ball w ε).isPreconnected.constant_of_mapsTo hfin.isDiscrete hcont
      (fun y hy => ⟨y, hball hy, rfl⟩) hx (mem_ball_self hε)
  have hA : AnalyticOnNhd ℂ (fun z => aux_sym_5590 z - aux_sym_5590 w) AuxNs14 :=
    (hJ1.1.1.sub (differentiableOn_const _)).analyticOnNhd aux_sym_1422.A.AuxNs4138.aux_lem_25555
  have aux_sym_398 : (fun z => aux_sym_5590 z - aux_sym_5590 w) =ᶠ[𝓝 w] 0 := by
    filter_upwards [ball_mem_nhds w hε] with x hx
    simp [hconst x hx]
  have heq := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    aux_sym_1422.A.AuxNs4138.aux_lem_17023 (h_step_54005 hw) aux_sym_398
  obtain ⟨z, hz, aux_sym_8036⟩ := ne_of_complex_lem_6 hJ1 (aux_sym_5590 w)
  exact aux_sym_8036 (sub_eq_zero.mp (heq hz))

theorem aux_sym_9381 {n : ℕ} (m : Fin n → ℂ → ℂ) (hm : ∀ k, MeromorphicAt (m k) 0)
    (F : MvPolynomial (Fin n) ℂ) :
    MeromorphicAt (fun q => MvPolynomial.eval (fun k => m k q) F) 0 := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using MeromorphicAt.const a 0
  | add p r hp hr =>
    have h : (fun q => MvPolynomial.eval (fun k => m k q) (p + r)) =
        (fun q => MvPolynomial.eval (fun k => m k q) p) +
          (fun q => MvPolynomial.eval (fun k => m k q) r) := by
      funext q
      simp
    rw [h]
    exact hp.add hr
  | mul_X p k hp =>
    have h : (fun q => MvPolynomial.eval (fun k => m k q) (p * MvPolynomial.X k)) =
        (fun q => MvPolynomial.eval (fun k => m k q) p) * m k := by
      funext q
      simp
    rw [h]
    exact hp.mul (hm k)

theorem complex_eval_of_mvpoly_lem_11 {n : ℕ} {U : Set ℂ} (m : Fin n → ℂ → ℂ) (hm : ∀ k, DifferentiableOn ℂ (m k) U)
    (F : MvPolynomial (Fin n) ℂ) :
    DifferentiableOn ℂ (fun q => MvPolynomial.eval (fun k => m k q) F) U := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using differentiableOn_const a
  | add p r hp hr =>
    refine (hp.add hr).congr ?_
    intro x _
    simp
  | mul_X p k hp =>
    refine (hp.mul (hm k)).congr ?_
    intro x _
    simp

theorem complex_deriv_lem_182 (hJ1 : aux_sym_6704) {n : ℕ} (P : AuxStruct203 n) (k : Fin n) :
    DifferentiableOn ℂ (fun u => aux_sym_5590 (P.β u k)) AuxNs14 := by
  intro u hu
  have hφ : DifferentiableAt ℂ (P.φ k) (aux_sym_2758 u) :=
    (P.diff k).differentiableAt (isOpen_ball.mem_nhds (complex_dist_mem_lem_9 hu))
  have h1 : DifferentiableAt ℂ (fun u => (P.e k : ℂ) * u + P.φ k (aux_sym_2758 u)) u :=
    (differentiableAt_id.const_mul _).add (hφ.comp u (complex_deriv_lem_135 u))
  have h2 : DifferentiableAt ℂ aux_sym_5590 (P.β u k) :=
    hJ1.1.1.differentiableAt (aux_sym_1422.A.AuxNs4138.aux_lem_25555.mem_nhds (mem_of_complex_lem_175 P hu k))
  exact (h2.comp u h1).differentiableWithinAt

theorem complex_le_lem_56 (hJ1 : aux_sym_6704) {n : ℕ} (P : AuxStruct203 n) (k : Fin n) :
    ∃ m : ℂ → ℂ, MeromorphicAt m 0 ∧ ∃ Y : ℝ, ∀ u : ℂ, Y ≤ u.im → aux_sym_5590 (P.β u k) = m (aux_sym_2758 u) := by
  have hφ : AnalyticAt ℂ (P.φ k) 0 :=
    (P.diff k).analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases he : P.e k = 0
  · have hH : P.φ k 0 ∈ AuxNs14 := lt_of_lt_of_le P.fld_2935 (P.complex_dist_fld k 0 h0)
    have hj : AnalyticAt ℂ aux_sym_5590 (P.φ k 0) :=
      hJ1.1.1.analyticAt (aux_sym_1422.A.AuxNs4138.aux_lem_25555.mem_nhds hH)
    refine ⟨fun q => aux_sym_5590 (P.φ k q), (hj.comp hφ).meromorphicAt, 0, fun u _ => ?_⟩
    simp [AuxStruct203.β, he]
  · obtain ⟨aux_sym_3415, C, hY⟩ := hJ1.2.2.2.2.2
    have hee : AnalyticAt ℂ aux_sym_2758 (P.φ k 0) := complex_deriv_lem_135.analyticAt _
    have aux_sym_7472 : AnalyticAt ℂ (fun q => q ^ P.e k * aux_sym_2758 (P.φ k q)) 0 :=
      (analyticAt_id.pow _).mul (hee.comp hφ)
    have h_step_5343 : (fun q : ℂ => q ^ P.e k * aux_sym_2758 (P.φ k q)) 0 = 0 := by simp [he]
    have hh : AnalyticAt ℂ (fun q => aux_sym_10283 (q ^ P.e k * aux_sym_2758 (P.φ k q))) 0 :=
      AnalyticAt.comp_of_eq (g := aux_sym_10283) hJ1.2.2.2.1 aux_sym_7472 h_step_5343
    refine ⟨fun q => (aux_sym_10283 (q ^ P.e k * aux_sym_2758 (P.φ k q)))⁻¹, hh.meromorphicAt.inv, max aux_sym_3415 1,
      fun u hu => ?_⟩
    have hu1 : 1 ≤ u.im := le_trans (le_max_right _ _) hu
    have huH : u ∈ AuxNs14 := show 0 < u.im by linarith
    have aux_sym_6739 := of_complex_lem_466 P huH k
    have hbe : (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (aux_sym_2758 u)).im := by
      simp [AuxStruct203.β, Complex.add_im, Complex.mul_im]
    have he1 : (1 : ℝ) ≤ P.e k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
    have h_step_5317 := P.complex_dist_fld k (aux_sym_2758 u) (complex_dist_mem_lem_9 huH)
    have aux_sym_1561 : aux_sym_3415 ≤ (P.β u k).im := by
      rw [hbe]
      nlinarith [le_max_left aux_sym_3415 1, P.fld_2935, mul_le_mul_of_nonneg_right he1 (by linarith : (0:ℝ) ≤ u.im)]
    have h1 := (hY (P.β u k) aux_sym_1561).1
    have h2 : aux_sym_2758 (P.β u k) = aux_sym_2758 u ^ P.e k * aux_sym_2758 (P.φ k (aux_sym_2758 u)) := complex_eq_lem_284 _ _ _
    rw [h2] at h1
    exact eq_inv_of_mul_eq_one_left h1

theorem aux_sym_8619 (hJ1 : aux_sym_6704) {n : ℕ} (P : AuxStruct203 n) (F : MvPolynomial (Fin n) ℂ) :
    (∀ u ∈ AuxNs14, MvPolynomial.eval (aux_sym_3524 (P.β u)) F = 0) ∨
      ∃ Y : ℝ, ∀ u : ℂ, Y ≤ u.im → MvPolynomial.eval (aux_sym_3524 (P.β u)) F ≠ 0 := by
  choose m hm h_step_51329 h_step_31370 using complex_le_lem_56 hJ1 P
  obtain ⟨aux_sym_6754, h_step_40752⟩ := le_of_finset_lem_16 Finset.univ h_step_51329
  have key : ∀ u : ℂ, aux_sym_6754 ≤ u.im →
      MvPolynomial.eval (aux_sym_3524 (P.β u)) F = MvPolynomial.eval (fun k => m k (aux_sym_2758 u)) F := by
    intro u hu
    rw [show aux_sym_3524 (P.β u) = fun k => m k (aux_sym_2758 u) from
      funext fun k => h_step_31370 k u ((h_step_40752 k (Finset.mem_univ _)).trans hu)]
  rcases (aux_sym_9381 m hm F).eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    obtain ⟨aux_sym_10151, _, hee⟩ := norm_le_lem_258 hε
    set Y := max (max aux_sym_6754 aux_sym_10151) 1 with h_step_47949
    have hz : ∀ u : ℂ, Y < u.im → MvPolynomial.eval (aux_sym_3524 (P.β u)) F = 0 := fun u hu => by
      have h1 : aux_sym_6754 ≤ u.im := by linarith [le_max_left aux_sym_6754 aux_sym_10151, le_max_left (max aux_sym_6754 aux_sym_10151) 1]
      have h2 : aux_sym_10151 ≤ u.im := by linarith [le_max_right aux_sym_6754 aux_sym_10151, le_max_left (max aux_sym_6754 aux_sym_10151) 1]
      rw [key u h1]
      exact hball (by rw [dist_zero_right]; exact hee u h2)
        (Set.mem_compl_singleton_iff.mpr (ne_zero_of_complex_lem_95 u))
    have hA : AnalyticOnNhd ℂ (fun u => MvPolynomial.eval (aux_sym_3524 (P.β u)) F) AuxNs14 :=
      (complex_eval_of_mvpoly_lem_11 (fun k u => aux_sym_5590 (P.β u k)) (fun k => complex_deriv_lem_182 hJ1 P k) F).analyticOnNhd
        aux_sym_1422.A.AuxNs4138.aux_lem_25555
    have h_step_38309 : (1 : ℝ) ≤ Y := le_max_right _ _
    have hu0 : (Complex.I * ((Y + 1 : ℝ) : ℂ)).im = Y + 1 := by simp
    have aux_sym_398 : (fun u => MvPolynomial.eval (aux_sym_3524 (P.β u)) F) =ᶠ[𝓝 (Complex.I * ((Y + 1 : ℝ) : ℂ))] 0 := by
      have hO : {u : ℂ | Y < u.im} ∈ 𝓝 (Complex.I * ((Y + 1 : ℝ) : ℂ)) :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by
          show Y < (Complex.I * ((Y + 1 : ℝ) : ℂ)).im
          rw [hu0]
          linarith)
      filter_upwards [hO] with u hu using hz u hu
    intro u hu
    exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero aux_sym_1422.A.AuxNs4138.aux_lem_17023
      (show 0 < (Complex.I * ((Y + 1 : ℝ) : ℂ)).im by rw [hu0]; linarith) aux_sym_398 hu
  · right
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    obtain ⟨aux_sym_10151, _, hee⟩ := norm_le_lem_258 hε
    refine ⟨max aux_sym_6754 aux_sym_10151, fun u hu => ?_⟩
    rw [key u (le_trans (le_max_left _ _) hu)]
    exact hball (by rw [dist_zero_right]; exact hee u (le_trans (le_max_right _ _) hu))
      (Set.mem_compl_singleton_iff.mpr (ne_zero_of_complex_lem_95 u))

theorem complex_le_of_mvpoly_finset_lem (hJ1 : aux_sym_6704) {n : ℕ} (B : Finset (AuxStruct203 n))
    (G : Finset (MvPolynomial (Fin n) ℂ)) :
    ∃ Y : ℝ, ∀ P ∈ B, ∀ u : ℂ, Y ≤ u.im → aux_sym_3524 (P.β u) ∈ mvpolyComplexFinsetDef_5 G →
      ∀ u' ∈ AuxNs14, aux_sym_3524 (P.β u') ∈ mvpolyComplexFinsetDef_5 G := by
  have h : ∀ (P : AuxStruct203 n) (F : MvPolynomial (Fin n) ℂ), ∃ Y : ℝ,
      (∀ u ∈ AuxNs14, MvPolynomial.eval (aux_sym_3524 (P.β u)) F = 0) ∨
        ∀ u : ℂ, Y ≤ u.im → MvPolynomial.eval (aux_sym_3524 (P.β u)) F ≠ 0 := by
    intro P F
    rcases aux_sym_8619 hJ1 P F with h | ⟨Y, hY⟩
    exacts [⟨0, Or.inl h⟩, ⟨Y, Or.inr hY⟩]
  choose aux_sym_9424 h_step_39829 using h
  obtain ⟨Y, hY⟩ := le_of_finset_lem_16 (B ×ˢ G) (fun p => aux_sym_9424 p.1 p.2)
  refine ⟨Y, fun P hP u hu hV u' hu' F hF => ?_⟩
  rcases h_step_39829 P F with h | h
  · exact h u' hu'
  · exact absurd (hV F hF) (h u ((hY (P, F) (Finset.mem_product.mpr ⟨hP, hF⟩)).trans hu))

theorem aux_lem_6010 {n : ℕ} (V : AuxStruct209 n) (P : AuxStruct203 n) (i : Fin n)
    (hconst : ∀ k, k ∉ V.S → P.e k = 0 ∧ ∃ z : ℂ, ∀ u ∈ AuxNs14, P.β u k = z)
    (hinf : (aux_sym_5590 '' ((fun u => P.β u i) '' AuxNs14)).Infinite)
    (hV : ∀ u ∈ AuxNs14, aux_sym_3524 (P.β u) ∈ V.V) : Over P V := by
  refine ⟨hV, hconst, fun k hk ⟨w, hw⟩ => hinf ?_⟩
  refine ((V.fibre k hk (aux_sym_5590 w)).image (fun x => x i)).subset ?_
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨aux_sym_3524 (P.β u), ⟨hV u hu, by simp [aux_sym_3524, hw u hu]⟩, rfl⟩

end aux_sym_1422.P.AuxNs1651
