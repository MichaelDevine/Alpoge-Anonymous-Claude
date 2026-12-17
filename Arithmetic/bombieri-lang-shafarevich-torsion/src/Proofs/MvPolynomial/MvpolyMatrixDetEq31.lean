import Proofs.Measure.MeasurableMeasureIntegral13
import Proofs.Matrix.MatrixDetLinearMapEq7
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
namespace AuxNs760
variable {m n r N : ℕ}

theorem aux_sym_378 (B : E n →L[ℂ] E n) (w : E n) (b : Fin n) : B w b = ∑ k, w k * B (Pi.single k 1) b := by
  conv_lhs => rw [pi_eq_sum_univ' w]
  simp [map_sum, Finset.sum_apply]

theorem aux_sym_7739 (A : Fin r → E (r * n) →L[ℂ] E n) (B : Fin r → E n →L[ℂ] E n) (D : E (r * n) →L[ℝ] E (r * n))
    (hD : ∀ w, D w = aux_sym_229 fun i => A i w) :
    (Matrix.of fun a b : Fin r × Fin n => B b.1 (A b.1 (Pi.single (finProdFinEquiv a) 1)) b.2).det =
      (∏ i, (Matrix.of fun a b => B i (Pi.single a 1) b).det) * (aux_sym_211 D).det := by
  rw [← det_blockDiagonal, ← det_submatrix_equiv_self (Equiv.prodComm (Fin r) (Fin n)) (blockDiagonal _),
    ← det_transpose (aux_sym_211 D), ← det_submatrix_equiv_self finProdFinEquiv (aux_sym_211 D)ᵀ, mul_comm (_ : ℂ), ← det_mul]
  congr 1
  ext a b
  rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b.1, of_apply, aux_sym_378]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [aux_sym_211, hD, aux_sym_229, blockDiagonal_apply, -finProdFinEquiv_symm_apply]
  · intro i _ h
    simp [blockDiagonal_apply, h]
  · simp

theorem complex_deriv_eq_of_analytic_lem_9 {τ : Fin r → E (r * n) → E n} {y : E (r * n)} (h : ∀ i, AnalyticAt ℂ (τ i) y) (w : E (r * n)) :
    fderiv ℝ (fun y => aux_sym_229 fun i => τ i y) y w = aux_sym_229 fun i => fderiv ℂ (τ i) y w := by
  have d : HasFDerivAt (fun y => aux_sym_229 fun i => τ i y) _ y := hasFDerivAt_pi.2 fun a =>
    hasFDerivAt_pi'.1 ((h (finProdFinEquiv.symm a).1).differentiableAt.hasFDerivAt.restrictScalars ℝ)
      (finProdFinEquiv.symm a).2
  rw [d.fderiv]
  rfl

theorem complex_deriv_eq_of_analytic_lem {F : E m → E N} {τ : E m → E n} {κ : E n → E n} {y : E m} {j : Fin N} {b : Fin n} (aux_sym_624 : AnalyticAt ℂ F y)
    (h_step_39366 : AnalyticAt ℂ τ y) (h_step_1952 : AnalyticAt ℂ κ (τ y)) (e : ∀ᶠ z in 𝓝 y, F z j = κ (τ z) b) (k : Fin m) :
    aux_decl_36 F y k j = fderiv ℂ κ (τ y) (fderiv ℂ τ y (Pi.single k 1)) b :=
  congrArg (· (Pi.single k 1)) ((hasFDerivAt_pi'.1 aux_sym_624.differentiableAt.hasFDerivAt j).unique
    ((hasFDerivAt_pi'.1 (h_step_1952.differentiableAt.hasFDerivAt.comp y h_step_39366.differentiableAt.hasFDerivAt) b).congr_of_eventuallyEq e))

theorem aux_lem_18745 (g : aux_sym_5046 N) {p : E n → E N} {y : E n} (h : AnalyticAt ℂ p y) (j : Fin N) :
    AnalyticAt ℂ (fun z => (g *ᵥ p z) j) y :=
  analyticAt_pi_iff.1 (((LinearMap.toContinuousLinearMap g.mulVecLin).analyticAt _).comp h) j

theorem aux_sym_5461 {p : E n → E N} {y : E n} (h : AnalyticAt ℂ p y) (f : aux_sym_7951 N) : AnalyticAt ℂ (fun z => eval (p z) f) y :=
  AnalyticAt.comp (g := fun x => eval x f) (AnalyticOnNhd.eval_mvPolynomial f _ (Set.mem_univ _)) h

end AuxNs760

open AuxNs760 in
theorem aux_lem_26125 : AuxStruct47 → auxDef_6473 → detRingHomComplexDef → detDef_5 := by
  intro o t1 aux_sym_1112 σ J J' G G' P Z ε hP pj G₁ X ε₁ g Ω h_step_30257 aux_sym_6713 hg h_step_54887
  obtain ⟨⟨e, he⟩, hl⟩ := aux_sym_1112 σ J J' G G' P Z ε hP pj g⁻¹ (isUnit_nonsing_inv_det g (Ne.isUnit aux_sym_6713)).ne_zero
  obtain ⟨aux_sym_2961, aux_sym_7560⟩ := hl e he
  have gg : ∀ x, g *ᵥ (g⁻¹ *ᵥ x) = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit aux_sym_6713), one_mulVec]
  have ex : ∀ i z, ∃ x, ε₁ x = e i z := fun i z => by
    obtain ⟨x, m, r⟩ := pj.lines.2.le ⟨z, rfl⟩
    obtain ⟨⟨β, b⟩, h⟩ := hP.aux_sym_8060 ℂ (RingHom.id ℂ) x ((o.AuxNs3458 _ _ _ _).1.2 m)
    refine h_step_30257.lines.2.ge ⟨_, (hg _).2 ?_, (he x m β z i b r.symm).symm⟩
    rw [gg]
    exact (o.AuxNs3458 _ _ _ _).1.1 ((h β b).1 i)
  choose ψ hψ using ex
  obtain rfl : (fun i z => ε₁ (ψ i z)) = e := funext fun i => funext (hψ i)
  have h_step_27512 : ∀ i, Continuous (ψ i) := fun i => h_step_30257.lines.1.continuous_iff.2 (continuous_iff_continuousAt.2 fun z => by
    obtain ⟨c, q, -, m, h⟩ := aux_sym_2961 i z
    have h0 := h.self_of_nhds
    have : ContinuousAt (fun x => aux_sym_3763 (q (c x))) z := ContinuousAt.comp (g := aux_sym_3763) (f := fun x => q (c x))
      ((o.AuxNs3458 _ J G _).2.2.2.1 h0.2.1).1 (ContinuousAt.comp (g := q) h0.1.continuousAt (c.continuousAt m))
    refine this.congr ?_
    filter_upwards [(c.continuousAt m).eventually h, c.open_source.mem_nhds m] with x a b
    rw [a.2.2, c.left_inv b]
    rfl)
  refine ⟨ψ, he, h_step_27512, fun z => ?_⟩
  obtain ⟨c, p₀, hc, hp⟩ : ∃ (c : AuxStruct121 (σ.r * σ.n) Z.M), ∃ p₀, complexDerivDef_28 c ∧ aux_sym_5591 G' ε c p₀ z :=
    ((pj.aux_sym_5811 _).1 (Z.aux_sym_5811 z) z (mem_chart_source _ z)).elim fun p h => ⟨_, p, Z.aux_sym_5811 z, h⟩
  have ex : ∀ i, ∃ (c' : AuxStruct121 σ.n X.M), ∃ p₁, complexDerivDef_28 c' ∧ aux_sym_5591 G₁ ε₁ c' p₁ (ψ i z) := fun i =>
    ((h_step_30257.aux_sym_5811 _).1 (X.aux_sym_5811 (ψ i z)) _ (mem_chart_source _ _)).elim fun p h => ⟨_, p, X.aux_sym_5811 _, h⟩
  choose c' p₁ hc' hp₁ using ex
  have h0 := hp.2.self_of_nhds
  obtain ⟨β, hβ⟩ : ∃ β, eval (p₀ (c z)) (P.h β) ≠ 0 := (hP.aux_sym_8060 ℂ (RingHom.id ℂ) _ ((o.AuxNs3458 _ _ _ _).1.2 h0.2.1)).1
  have aux_sym_8600 := (aux_sym_5461 h0.1.1 (P.h β)).continuousAt.eventually_ne hβ
  let κ : Fin σ.r → E σ.n → E σ.n := fun i u b => (g *ᵥ p₁ i u) (σ.S β i b) / (g *ᵥ p₁ i u) (σ.l β i)
  have k : ∀ i, AnalyticAt ℂ (aux_decl_969 (ψ i) c (c' i)) (c z) ∧ AnalyticAt ℂ (κ i) (aux_decl_969 (ψ i) c (c' i) (c z)) ∧
      ∀ᶠ y in 𝓝 (c z), ∀ b, P.aux_sym_283 (RingHom.id ℂ) β (p₀ y) i (σ.S β i b) = κ i (aux_decl_969 (ψ i) c (c' i) y) b := fun i => by
    have h_step_23458 : aux_decl_969 (ψ i) c (c' i) (c z) = c' i (ψ i z) := congrArg (fun x => c' i (ψ i x)) (c.left_inv hp.1)
    have aux_sym_1771 : Tendsto (fun y => ψ i (c.symm y)) (𝓝 (c z)) (𝓝 (ψ i z)) :=
      (h_step_27512 i).continuousAt.tendsto.comp (c.tendsto_symm hp.1)
    have aux_sym_8299 : Tendsto (aux_decl_969 (ψ i) c (c' i)) (𝓝 (c z)) (𝓝 (c' i (ψ i z))) :=
      ((c' i).continuousAt (hp₁ i).1).tendsto.comp aux_sym_1771
    have im : auxDef_8270 (p₁ i) (aux_decl_969 (ψ i) c (c' i) (c z)) := by
      rw [h_step_23458]
      exact (hp₁ i).2.self_of_nhds.1
    have hq := (aux_sym_7560 c p₀ z β i hc hp hβ).2.2
    obtain ⟨h_step_39366, s, -, aux_sym_4847⟩ := (o.AuxNs2062 _ _ _ (p₁ i) _ _ _ im hq.self_of_nhds.1).1 (by rw [ContinuousAt, h_step_23458]; exact aux_sym_8299)
      hq.self_of_nhds.2.1 (by
        filter_upwards [hq, aux_sym_8299.eventually (hp₁ i).2, aux_sym_1771.eventually ((c' i).open_source.mem_nhds (hp₁ i).1)] with y a b l
        exact a.2.2.trans (b.2.2.1.trans (congrArg ε₁ ((c' i).left_inv l))).symm)
    have e2 : ∀ᶠ y in 𝓝 (c z), s y * (g *ᵥ p₁ i (aux_decl_969 (ψ i) c (c' i) y)) (σ.l β i) = 1 ∧
        ∀ j, P.aux_sym_283 (RingHom.id ℂ) β (p₀ y) i j = s y * (g *ᵥ p₁ i (aux_decl_969 (ψ i) c (c' i) y)) j := by
      filter_upwards [aux_sym_4847, aux_sym_8600] with y a b
      have t := congrArg (g *ᵥ ·) a.2
      simp only [gg, mulVec_smul] at t
      refine ⟨(congrFun t _).symm.trans ?_, congrFun t⟩
      rw [AuxNs4935.aux_sym_283, ((hP.hom β).2.2 i).1]
      exact div_self b
    refine ⟨h_step_39366, analyticAt_pi_iff.2 fun b => (aux_lem_18745 g im.1 _).div (aux_lem_18745 g im.1 _)
      (right_ne_zero_of_mul_eq_one e2.self_of_nhds.1), e2.mono fun y a b => ?_⟩
    rw [a.2, eq_inv_of_mul_eq_one_left a.1, inv_mul_eq_div]
  refine ⟨c, c', fun y => eval (p₀ y) (P.u β) / eval (p₀ y) (P.h β) *
    ∏ i, (Matrix.of fun a b => fderiv ℂ (κ i) (aux_decl_969 (ψ i) c (c' i) y) (Pi.single a 1) b).det, hc, hp.1,
    (AnalyticAt.eventually_analyticAt ?_).mono fun _ h => h.differentiableAt,
    fun i => ⟨hc' i, (hp₁ i).1, (k i).1.eventually_analyticAt.mono fun _ h => h.differentiableAt⟩, ?_⟩
  · refine ((aux_sym_5461 h0.1.1 _).div (aux_sym_5461 h0.1.1 _) hβ).mul (Finset.analyticAt_fun_prod _ fun i _ => ?_)
    refine (aux_sym_2679.det_lem_42 (k := ω) fun a b => AnalyticAt.contDiffAt ?_).analyticAt
    exact analyticAt_pi_iff.1 (AnalyticAt.comp (g := fun u => aux_decl_36 (κ i) u a) (aux_sym_2679.complex_analytic_lem_119 (k i).2.1 a) (k i).1) b
  · filter_upwards [((o.aux_sym_8729 _ _ 0 _ _ G' ε c c p₀ p₀ z).1 hp).2, c.eventually_right_inverse' hp.1, aux_sym_8600, hp.2,
      eventually_all.2 fun i => (k i).1.eventually_analyticAt,
      eventually_all.2 fun i => (k i).1.continuousAt.eventually (k i).2.1.eventually_analyticAt,
      eventually_all.2 fun i => (k i).2.2.eventually_nhds] with y a b h1 h2 h3 h4 h5
    have t := h_step_54887.2 c p₀ _ β hc a (by rw [b]; exact h1)
    rw [b] at t
    obtain ⟨u1, aux_sym_8753⟩ := (t1 σ J J' G G' P Z ε hP pj).2.2 p₀ y β h2.1.1 h1
    rw [t, aux_sym_8753, mul_assoc, ← aux_sym_7739 _ _ _ (complex_deriv_eq_of_analytic_lem_9 h3)]
    congr 2
    ext a b
    exact complex_deriv_eq_of_analytic_lem (u1 b.1) (h3 b.1) (h4 b.1) ((h5 b.1).mono fun _ h => h b.2) _

end aux_sym_7646.aux_sym_8701
