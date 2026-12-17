import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq24
import Proofs.MvPolynomial.MvpolyPolyFinrank15
import Proofs.MvPolynomial.MvpolyPolyRingHomLe4
import Proofs.MvPolynomial.MvpolyMatrixFinrankEq5

namespace AuxNs2092.K

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
  [Fintype ι] {U : Set E} {f : E → ι → ℂ}

open Filter Topology in
theorem mvpoly_complex_ne_zero_of_ideal_lem_2 (h : Cone U f) {I : Ideal (MvPolynomial ι ℂ)}
    (hI : ∀ P, P ∈ I ↔ ∀ z ∈ aux_sym_6227 U f, eval z P = 0) (hU : U.Nonempty) {s : ℕ}
    {y : Fin s → MvPolynomial ι ℂ} (hy : AuxNs4275 I y) : ∃ D : MvPolynomial (Fin s) ℂ, D ≠ 0 ∧
      ∀ z, (∀ P ∈ I, eval z P = 0) → eval (fun j => eval z (y j)) D ≠ 0 → z ∈ aux_sym_6227 U f := by
  obtain ⟨d1, d2, ⟨g, d3⟩, aux_sym_5663⟩ := hy
  have hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E + 1 := by
    by_contra c
    obtain ⟨P, P0, hP⟩ := h.aux_sym_5808 (not_le.1 c) y
    refine P0 (d1 P ((hI _).2 ?_))
    rintro _ ⟨u, hu, c, rfl⟩
    rw [aeval_eval_eq_of_mvpoly_lem_4]
    exact hP u hu c
  have aux_sym_1421 : ∀ z ∈ aux_sym_6227 U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨Q, aux_sym_4884, aux_sym_6486, aux_sym_10036, aux_sym_3210⟩ := d2 g
  obtain ⟨D₁, D1, sp⟩ := ring_hom_complex_ne_zero_of_poly_lem_3 aux_sym_4884 aux_sym_6486
  obtain ⟨u₀, h_step_22970⟩ := hU
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (h.ne u₀ h_step_22970)
  obtain ⟨D₂, D2, aux_sym_3459⟩ := aux_sym_5663 (X i₀) fun c =>
    hi₀ (by simpa using (hI _).1 c _ ⟨u₀, h_step_22970, 1, (one_smul _ _).symm⟩)
  choose D₃ G aux_sym_753 hG using fun i => d3 (X i)
  obtain ⟨D, hD⟩ : ∃ D, D = D₁ * D₂ * ∏ i, D₃ i := ⟨_, rfl⟩
  have aux_sym_1531 : D ≠ 0 := hD ▸ mul_ne_zero (mul_ne_zero D1 D2) (Finset.prod_ne_zero_iff.2 fun i _ => aux_sym_753 i)
  have fac : ∀ η, eval η D ≠ 0 → eval η D₁ ≠ 0 ∧ eval η D₂ ≠ 0 ∧ ∀ i, eval η (D₃ i) ≠ 0 :=
    fun η e => by
      rw [hD, map_mul, map_mul, map_prod, mul_ne_zero_iff, mul_ne_zero_iff,
        Finset.prod_ne_zero_iff] at e
      exact ⟨e.1.1, e.1.2, fun i => e.2 i (Finset.mem_univ i)⟩
  let Ψ : (ι → ℂ) → (Fin s → ℂ) × ℂ := fun z => (fun j => eval z (y j), eval z g)
  let Φ : (Fin s → ℂ) × ℂ → ι → ℂ := fun p i => (G i).eval₂ (eval p.1) p.2 / eval p.1 (D₃ i)
  have h_step_37098 : ∀ z, AnalyticAt ℂ Ψ z := fun z =>
    (analyticAt_pi_iff.2 fun j => complex_analytic_of_mvpoly_lem_2 (y j) z).prod (complex_analytic_of_mvpoly_lem_2 g z)
  have aux_sym_4000 : ∀ (D : MvPolynomial (Fin s) ℂ) (p : (Fin s → ℂ) × ℂ),
    AnalyticAt ℂ (fun p : (Fin s → ℂ) × ℂ => eval p.1 D) p := fun D p =>
      (complex_analytic_of_mvpoly_lem_2 D _).comp analyticAt_fst
  have aux_sym_1240 : ∀ p, eval p.1 D ≠ 0 → AnalyticAt ℂ Φ p := fun p e =>
    analyticAt_pi_iff.2 fun i => (complex_analytic_of_mvpoly_lem (G i) p).div (aux_sym_4000 _ p) ((fac _ e).2.2 i)
  have inv : ∀ z, (∀ P ∈ I, eval z P = 0) → eval (Ψ z).1 D ≠ 0 → Φ (Ψ z) = z := fun z hz e =>
    _root_.funext fun i => by
      have := hG i z hz
      rw [eval_X] at this
      exact (div_eq_iff ((fac _ e).2.2 i)).2 (this.symm.trans (mul_comm _ _))
  have pc := isPreconnected_iff_preconnectedSpace.1
    (complex_eval_ne_zero_of_mvpoly_lem_2 aux_sym_4884 aux_sym_6486 (D := D) fun η e => sp _ (fac η e).1)
  have cl : IsClopen {p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧ Q.eval₂ (eval x.1) x.2 = 0} |
      Φ p.1 ∈ aux_sym_6227 U f} := by
    have aux_sym_1771 : Continuous fun p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧
        Q.eval₂ (eval x.1) x.2 = 0} => Φ p.1 := continuous_iff_continuousAt.2 fun p =>
      (aux_sym_1240 p.1 p.2.1).continuousAt.comp continuousAt_subtype_val
    refine ⟨(aux_lem_19388 h).preimage aux_sym_1771, isOpen_iff_mem_nhds.2 ?_⟩
    rintro ⟨p, p1, p2⟩ hp
    obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_3210 _ _ p2
    obtain rfl : Ψ z = p := Prod.ext aux_sym_619 aux_sym_2634
    obtain ⟨u, hu, c, rfl⟩ : z ∈ aux_sym_6227 U f := inv z aux_sym_7014 p1 ▸ hp
    have c0 : c ≠ 0 := by
      rintro rfl
      exact (fac _ p1).2.1 (aux_sym_3459 _ aux_sym_7014 (by simp))
    have := eventually_nhds_eq_zero_of_finrank_lem_3 h hs hu c0 (h_step_37098 _) (complex_analytic_of_mvpoly_lem Q _) (by
      rw [complex_deriv_of_mvpoly_lem_17]
      exact (sp _ (fac _ p1).1).eval₂_derivative_ne_zero (RingHom.id ℂ)
        ((Polynomial.eval_map _ _).trans p2)) (aux_sym_1240 _ p1).differentiableAt
      (fun z hz => aux_sym_10036 z (aux_sym_1421 z hz)) (by
        filter_upwards [((aux_sym_4000 D _).comp (h_step_37098 _)).continuousAt.eventually_ne p1] with z a b
        exact inv z (aux_sym_1421 z b) a)
    filter_upwards [continuousAt_subtype_val.eventually this] with p hp
    obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := hp p.2.2
    show Φ p.1 ∈ aux_sym_6227 U f
    rwa [← aux_sym_619, inv z (aux_sym_1421 z aux_sym_7014) (aux_sym_619 ▸ p.2.1)]
  refine ⟨D, aux_sym_1531, fun z hz e => ?_⟩
  have ne : ∃ z ∈ aux_sym_6227 U f, eval (Ψ z).1 D ≠ 0 := by
    by_contra c
    push Not at c
    exact aux_sym_1531 (d1 D ((hI _).2 fun z hz => (aeval_eval_eq_of_mvpoly_lem_4 y z D).trans (c z hz)))
  obtain ⟨z₀, aux_sym_7014, aux_sym_619⟩ := ne
  have := cl.eq_univ ⟨⟨Ψ z₀, aux_sym_619, aux_sym_10036 z₀ (aux_sym_1421 z₀ aux_sym_7014)⟩, by
    show Φ (Ψ z₀) ∈ aux_sym_6227 U f
    rwa [inv z₀ (aux_sym_1421 z₀ aux_sym_7014) aux_sym_619]⟩
  exact inv z hz e ▸ Set.eq_univ_iff_forall.1 this ⟨Ψ z, e, aux_sym_10036 z hz⟩

open Filter Topology in
theorem Cone.aux_sym_4807 (h : Cone U f) {v : ι → ℂ} (aux_sym_6589 : v ≠ 0)
    (h0 : ∀ P : MvPolynomial ι ℂ, (∀ u ∈ U, ∀ c : ℂ, eval (c • f u) P = 0) → eval v P = 0) :
    ∃ u ∈ U, ∃ c : ℂ, v = c • f u := by
  classical
  have hU : U.Nonempty := by
    by_contra c
    simpa using h0 1 fun u hu => absurd ⟨u, hu⟩ c
  let I : Ideal (MvPolynomial ι ℂ) :=
    { carrier := {P | ∀ z ∈ aux_sym_6227 U f, eval z P = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun a b z hz => by rw [map_add, a z hz, b z hz, add_zero]
      smul_mem' := fun _ _ a z hz => by rw [smul_eq_mul, map_mul, a z hz, mul_zero] }
  have hI : ∀ P, P ∈ I ↔ ∀ z ∈ aux_sym_6227 U f, eval z P = 0 := fun _ => Iff.rfl
  have : I.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun c => by
    simpa using c _ ⟨_, hU.choose_spec, 1, rfl⟩, eval_eq_zero_of_mvpoly_complex_lem_13 h⟩
  clear_value I
  have h_step_14287 : ∀ P ∈ I, eval v P = 0 := fun P hP =>
    h0 P fun u hu c => (hI P).1 hP _ ⟨u, hu, c, rfl⟩
  have aux_sym_1421 : ∀ z ∈ aux_sym_6227 U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨s, y, hy⟩ := mvpoly_complex_exists_of_ideal_lem I
  obtain ⟨D, aux_sym_1531, hD⟩ := mvpoly_complex_ne_zero_of_ideal_lem_2 h hI hU hy
  obtain ⟨h_step_565, hη⟩ : ∃ h_step_565, h_step_565 = fun j => eval v (y j) := ⟨_, rfl⟩
  choose Q aux_sym_4884 _ aux_sym_10036 aux_sym_3210 using hy.2.1
  have aux_sym_2906 : Continuous fun z : ι → ℂ => fun j => eval z (y j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have cp : IsCompact (aux_sym_6227 U f ∩ {z | (fun j => eval z (y j)) ∈ Metric.closedBall h_step_565 1}) := by
    choose C hC using fun i => dist_norm_eq_zero_of_mvpoly_lem_2 (aux_sym_4884 (X i)) h_step_565
    refine (isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
      ((aux_lem_19388 h).inter (Metric.isClosed_closedBall.preimage aux_sym_2906)) fun z hz i _ => ?_
    have := aux_sym_10036 (X i) z (aux_sym_1421 z hz.1)
    rw [eval_X] at this
    exact mem_closedBall_zero_iff.2 (hC i _ hz.2 _ this)
  have lim : ∀ g, ∃ z ∈ aux_sym_6227 U f, (fun j => eval z (y j)) = h_step_565 ∧ eval z g = eval v g := fun g => by
    obtain ⟨z, hz, e⟩ := (cp.image (aux_sym_2906.prodMk (MvPolynomial.continuous_eval g))).isClosed.closure_subset
      (a := (h_step_565, eval v g)) (Metric.mem_closure_iff.2 fun ε hε => by
        have δ0 : 0 < min ε 1 := lt_min hε one_pos
        have aux_sym_1771 : ContinuousAt (fun η : Fin s → ℂ => ‖(Q g).eval₂ (eval η) (eval v g)‖) h_step_565 :=
          ((complex_analytic_of_mvpoly_lem (Q g) (h_step_565, eval v g)).continuousAt.comp_of_eq
            (continuous_id.prodMk continuous_const).continuousAt rfl).norm
        obtain ⟨η, a, b, c⟩ := ((frequently_nhds_ne_zero_of_mvpoly_lem aux_sym_1531 h_step_565).and_eventually (Eventually.and
          (show ∀ᶠ η in 𝓝 h_step_565, η ∈ Metric.ball h_step_565 (min ε 1) from Metric.ball_mem_nhds h_step_565 δ0) (aux_sym_1771.eventually_lt_const (u := min ε 1 ^ (Q g).natDegree) (by
            beta_reduce
            rw [hη, aux_sym_10036 g v h_step_14287, norm_zero]; positivity)))).exists
        obtain ⟨r, r1, r2⟩ := norm_eval_eq_zero_of_poly_lem_2 ((aux_sym_4884 g).map (eval η)) (t := eval v g) δ0.le
          (by rwa [Polynomial.eval_map, (aux_sym_4884 g).natDegree_map])
        obtain ⟨z, aux_sym_7014, rfl, rfl⟩ := aux_sym_3210 g η r ((Polynomial.eval_map _ _).symm.trans r1)
        refine ⟨_, ⟨z, ⟨hD z aux_sym_7014 a, (Metric.mem_ball.1 b).le.trans (min_le_right _ _)⟩, rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_comm h_step_565, dist_eq_norm (eval v g)]
        exact (max_lt b r2).trans_le (min_le_left _ _))
    exact ⟨z, hz.1, Prod.ext_iff.1 e⟩
  have fin : {z ∈ aux_sym_6227 U f | (fun j => eval z (y j)) = h_step_565}.Finite :=
    (Set.Finite.pi' fun i => (((Q (X i)).map (eval h_step_565)).roots.toFinset).finite_toSet).subset
      fun z hz i => by
        have := aux_sym_10036 (X i) z (aux_sym_1421 z hz.1)
        rw [eval_X, hz.2, ← Polynomial.eval_map] at this
        exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots ((aux_sym_4884 _).map _).ne_zero).2 this)
  by_contra c
  have ne : ∀ z : fin.toFinset, ∃ i, v i ≠ z.1 i := fun z => Function.ne_iff.1 fun e =>
    c (e ▸ (fin.mem_toFinset.1 z.2).1 : v ∈ aux_sym_6227 U f)
  choose i hi using ne
  obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := lim (∏ z : fin.toFinset, (X (i z) - C (z.1 (i z))))
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨z, fin.mem_toFinset.2 ⟨aux_sym_7014, aux_sym_619⟩⟩)
    (by simp)] at aux_sym_2634
  exact Finset.prod_ne_zero_iff.2 (fun z _ => by simpa [sub_eq_zero] using hi z) aux_sym_2634.symm

end AuxNs2092.K
