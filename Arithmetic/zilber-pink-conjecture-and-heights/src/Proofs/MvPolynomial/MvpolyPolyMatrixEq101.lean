import Proofs.MvPolynomial.MvpolyMatrixDetDefs3

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_6671.aux_sym_298
open aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475

private lemma mvpoly_poly_eq_of_complex_lem_6 {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ)
    (y : ℂ) : aux_sym_7206 P w y = Polynomial.eval₂RingHom (MvPolynomial.eval w) y P := by
  simp [aux_sym_7206, Polynomial.eval_map]

private lemma mvpoly_eq_of_poly_complex_lem {d1 d2 : Type} (P : Polynomial (MvPolynomial d1 ℂ))
    (w : d1 ⊕ d2 → ℂ) (y : ℂ) :
    aux_sym_7206 (P.map (MvPolynomial.rename Sum.inl).toRingHom) w y = aux_sym_7206 P (fun i => w (.inl i)) y := by
  simp only [aux_sym_7206, Polynomial.map_map]
  congr 2
  exact RingHom.ext fun q => MvPolynomial.eval_rename _ _ _

private lemma of_complex_lem_272 {E d1 d2 : Type} {D : Set E} {a : E → d1 ⊕ d2 → ℂ} {φ : E → ℂ}
    (h : AuxNs1017 D (fun w i => a w (.inl i)) φ) : AuxNs1017 D a φ := by
  obtain ⟨P, hP, hz⟩ := h
  refine ⟨P.map (MvPolynomial.rename Sum.inl).toRingHom, ?_, fun w hw => ?_⟩
  · exact (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ Sum.inl_injective)).2 hP
  · rw [mvpoly_eq_of_poly_complex_lem]
    exact hz w hw

private lemma eq_zero_of_mvpoly_poly_lem_11 {d : Type} {P R : Polynomial (MvPolynomial d ℂ)} {n : ℕ}
    (hn : 0 < n) (hd : P ∣ R ^ n) {w : d → ℂ} {y : ℂ} (h : aux_sym_7206 P w y = 0) : aux_sym_7206 R w y = 0 := by
  rw [mvpoly_poly_eq_of_complex_lem_6] at h ⊢
  have := map_dvd (Polynomial.eval₂RingHom (MvPolynomial.eval w) y) hd
  rw [h, map_pow, zero_dvd_iff] at this
  exact (pow_eq_zero_iff hn.ne').1 this

private lemma aux_ne_zero_lem_676 {d ι : Type} (Q : AuxNs2290 d ι) (j : ι) : Q.P j ≠ 0 := by
  intro h0
  have := Q.lc j
  rw [h0, Polynomial.leadingCoeff_zero, zero_dvd_iff] at this
  exact Q.ne this

private lemma poly_ne_zero_of_mvpoly_complex_lem_2 {d ι : Type} (Q : AuxNs2290 d ι) (j : ι) {w : d → ℂ} {y : ℂ}
    (hw : MvPolynomial.eval w Q.h ≠ 0) (hy : aux_sym_7206 (Q.P j) w y = 0) :
    aux_sym_7206 (Polynomial.derivative (Q.P j)) w y ≠ 0 := by
  obtain ⟨u, v, huv⟩ := Q.sep j
  intro h0
  apply hw
  rw [mvpoly_poly_eq_of_complex_lem_6] at hy h0
  have := congrArg (Polynomial.eval₂RingHom (MvPolynomial.eval w) y) huv
  rw [map_add, map_mul, map_mul, hy, h0, mul_zero, mul_zero, add_zero] at this
  simpa using this.symm

private def AuxNs2290.comp {d ι κ : Type} (Q : AuxNs2290 d ι) (f : κ → ι) : AuxNs2290 d κ where
  P j := Q.P (f j)
  h := Q.h
  ne := Q.ne
  lc j := Q.lc (f j)
  sep j := Q.sep (f j)

private lemma mvpoly_complex_ne_zero_lem_6 {d : Type} [Fintype d] {ρ : ℝ} (hρ : 0 < ρ)
    {a : ℂ → d → ℂ} (ha : AnalyticOnNhd ℂ a (ball 0 ρ)) (hG : ∀ u ∈ ball (0 : ℂ) ρ, mvpolyComplexEventuallyDef_8 u a)
    {h : MvPolynomial d ℂ} (hh : h ≠ 0) (i0 : d) :
    ∃ u1 ∈ ball (0 : ℂ) ρ, MvPolynomial.eval (a u1) h ≠ 0 ∧ deriv (fun t => a t i0) u1 ≠ 0 := by
  obtain ⟨aux_sym_692, hua, h_step_46259⟩ : ∃ aux_sym_692 ∈ ball (0 : ℂ) ρ, MvPolynomial.eval (a aux_sym_692) h ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hh (hG 0 (mem_ball_self hρ) h (Filter.mem_of_superset (ball_mem_nhds 0 hρ) hc))
  have hcont : ContinuousAt (fun u => MvPolynomial.eval (a u) h) aux_sym_692 :=
    (MvPolynomial.continuous_eval h).continuousAt.comp (ha aux_sym_692 hua).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hcont.eventually_ne h_step_46259).and (isOpen_ball.mem_nhds hua))
  by_contra hc
  push Not at hc
  have hconst : ∀ u ∈ ball aux_sym_692 r, a u i0 = a aux_sym_692 i0 := fun u hu =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball aux_sym_692 r).isPreconnected
      (fun v aux_sym_6589 => ((analyticAt_pi_iff.1 (ha v (hball v aux_sym_6589).2)) i0).differentiableAt.differentiableWithinAt)
      (fun v aux_sym_6589 => hc v (hball v aux_sym_6589).2 (hball v aux_sym_6589).1) hu (mem_ball_self hr)
  have h0 := hG aux_sym_692 hua (MvPolynomial.X i0 - MvPolynomial.C (a aux_sym_692 i0)) (by
    filter_upwards [ball_mem_nhds aux_sym_692 hr] with u hu
    simp [hconst u hu])
  have h1 := congrArg (MvPolynomial.eval fun _ => a aux_sym_692 i0 + 1) h0
  simp at h1

theorem aux_lem_23976 : auxDef_10598 := by
  intro aux_sym_9176 hN1 aux_sym_9013 g m d1 d2 _ _ _ U v1 C α ρ a hP
  let φ : aux_sym_6959 g ⊕ (m ⊕ aux_sym_8611 g × aux_sym_8611 g) → ℂ → ℂ := fun j u =>
    Sum.elim (α u) (Sum.elim (U.x (α u)) fun e => C.G (α u) e.1 e.2) j
  have halg : ∀ j, AuxNs1017 (ball 0 ρ) a (φ j) := by
    rintro (p | j | e)
    · exact of_complex_lem_272 (hP.dist_fld_13 p)
    · exact of_complex_lem_272 (hP.aux_sym_9447 j)
    · exact hP.dist_fld_12 e.1 e.2
  choose P hP0 hPz using halg
  obtain ⟨Q, hQ⟩ := aux_sym_9013 (d1 ⊕ d2) (aux_sym_6959 g ⊕ (m ⊕ aux_sym_8611 g × aux_sym_8611 g)) P hP0
  choose n hn hdvd using hQ
  have hQz : ∀ j, ∀ u ∈ ball (0 : ℂ) ρ, aux_sym_7206 (Q.P j) (a u) (φ j u) = 0 := fun j u hu =>
    eq_zero_of_mvpoly_poly_lem_11 (hn j) (hdvd j) (hPz j u hu)
  have hG : ∀ u ∈ ball (0 : ℂ) ρ, mvpolyComplexEventuallyDef_8 u a :=
    (hN1 (d1 ⊕ d2)).2 _ a (convex_ball 0 ρ).isPreconnected hP.aux_sym_5950 hP.ind
  obtain ⟨i0⟩ := hP.ne
  obtain ⟨u1, hu1, h_step_23650, aux_sym_1538⟩ :=
    mvpoly_complex_ne_zero_lem_6 hP.pos hP.aux_sym_5950 hG Q.ne (.inl i0)
  have aux_sym_5102 : ∀ j, ∃ y : (d1 ⊕ d2 → ℂ) → ℂ, AnalyticAt ℂ y (a u1) ∧ y (a u1) = φ j u1 ∧
      (∀ᶠ w in 𝓝 (a u1), aux_sym_7206 (Q.P j) w (y w) = 0) ∧
      ∀ᶠ q in 𝓝 (a u1, φ j u1), aux_sym_7206 (Q.P j) q.1 q.2 = 0 → q.2 = y q.1 := fun j =>
    aux_sym_9176 (d1 ⊕ d2) (Q.P j) (a u1) (φ j u1) (hQz j u1 hu1)
      (poly_ne_zero_of_mvpoly_complex_lem_2 Q j h_step_23650 (hQz j u1 hu1))
  choose y h_step_47256 _ hyz h_step_241 using aux_sym_5102
  have aux_sym_398 : ∀ᶠ w in 𝓝 (a u1), MvPolynomial.eval w Q.h ≠ 0 ∧
      ∀ j, AnalyticAt ℂ (y j) w ∧ aux_sym_7206 (Q.P j) w (y j w) = 0 :=
    ((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne h_step_23650).and
      (Filter.eventually_all.2 fun j => (h_step_47256 j).eventually_analyticAt.and (hyz j))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 aux_sym_398
  have hφc : ∀ j, ContinuousAt (φ j) u1 := by
    have h_step_49721 : ContinuousAt α u1 := (hP.complex_dist_fld_2 u1 hu1).continuousAt
    have hW : α u1 ∈ C.W := hP.mem hu1
    rintro (p | j | e)
    · exact (continuous_apply p).continuousAt.comp h_step_49721
    · exact ((analyticAt_pi_iff.1 (U.aux_sym_5420 _ (C.sub hW))) j).continuousAt.comp h_step_49721
    · have h_step_32086 : ContinuousAt (fun v => C.G v e.1 e.2) (α u1) := by
        simp only [AuxNs4271.G, Matrix.smul_apply, smul_eq_mul]
        exact ((C.complex_fld_19 _ hW).continuousAt.inv₀ (C.ne _ hW).1).mul
          (C.complex_fld_14 e.1 e.2 _ (C.sub hW)).continuousAt
      exact h_step_32086.comp h_step_49721
  have aux_sym_1515 : ∀ j, ∀ᶠ u in 𝓝 u1, φ j u = y j (a u) := by
    intro j
    have ht : Tendsto (fun u => (a u, φ j u)) (𝓝 u1) (𝓝 (a u1, φ j u1)) :=
      ((hP.aux_sym_5950 u1 hu1).continuousAt.prodMk (hφc j)).tendsto
    filter_upwards [ht.eventually (h_step_241 j), isOpen_ball.mem_nhds hu1] with u hu hu'
    exact hu (hQz j u hu')
  have hderiv : ContinuousAt (deriv fun t => a t (.inl i0)) u1 :=
    ((analyticAt_pi_iff.1 (hP.aux_sym_5950 u1 hu1)) (.inl i0)).deriv.continuousAt
  have hΔ : ∀ᶠ u in 𝓝 u1, u ∈ ball (0 : ℂ) ρ ∧ a u ∈ ball (a u1) ε ∧
      deriv (fun t => a t (.inl i0)) u ≠ 0 ∧ ∀ j, φ j u = y j (a u) :=
    Filter.Eventually.and (isOpen_ball.mem_nhds hu1)
      (((hP.aux_sym_5950 u1 hu1).continuousAt.tendsto.eventually_mem (ball_mem_nhds _ hε)).and
        ((hderiv.eventually_ne aux_sym_1538).and (Filter.eventually_all.2 aux_sym_1515)))
  obtain ⟨δ, hδ, h_step_19136⟩ := Metric.eventually_nhds_iff_ball.1 hΔ
  refine ⟨{
    Δ := ball u1 δ
    D := ball (a u1) ε
    Q := AuxNs2290.comp Q Sum.inr
    σ := fun w p => y (.inl p) w
    ξ := fun w j => y (.inr (.inl j)) w
    aux_sym_7426 := fun w => Matrix.of fun i k => y (.inr (.inr (i, k))) w
    aux_sym_8474 :=
      { fld_1737 := isOpen_ball
        conv := convex_ball _ _
        isOpen := isOpen_ball
        ne := ⟨u1, mem_ball_self hδ⟩
        aux_sym_5420 := fun u hu => hP.aux_sym_5950 u (h_step_19136 u hu).1
        maps := fun u hu => (h_step_19136 u hu).2.1
        ind := fun u hu => hG u (h_step_19136 u hu).1 }
    sub := fun u hu => (h_step_19136 u hu).1
    aux_sym_8472 := fun u hu => ⟨i0, (h_step_19136 u hu).2.2.1⟩
    complex_fld_6 := fun w hw => analyticAt_pi_iff.2 fun p => ((hball w hw).2 (.inl p)).1
    complex_fld := fun w hw => analyticAt_pi_iff.2 fun j => ((hball w hw).2 (.inr (.inl j))).1
    aux_sym_8735 := fun i k w hw => ((hball w hw).2 (.inr (.inr (i, k)))).1
    fld_1247 := fun p => ⟨Q.P (.inl p), aux_ne_zero_lem_676 Q _, fun w hw => ((hball w hw).2 (.inl p)).2⟩
    aux_sym_2835 := fun w hw => ⟨(hball w hw).1, ?_⟩
    val := fun u hu => ?_ }⟩
  · rintro (j | e)
    · exact ((hball w hw).2 (.inr (.inl j))).2
    · exact ((hball w hw).2 (.inr (.inr e))).2
  · have h := (h_step_19136 u hu).2.2.2
    refine ⟨funext fun p => (h (.inl p)).symm, funext fun j => (h (.inr (.inl j))).symm, ?_⟩
    ext i k
    exact (h (.inr (.inr (i, k)))).symm

end aux_sym_6671.aux_sym_298
