import Proofs.ComplexAnalytic.CConvexMeasureNs670

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace CoreArithmeticNs1418.C
open Filter Topology Polynomial

section
variable {R K : Type} [CommRing R] [Field K] (φ : R →+* K) {η : K}

theorem core_arithmetic_exists_of_closed_abs_lem (h : φ.IsIntegralElem η) : ∃ Q : R[X], Q.map φ ≠ 0 ∧ Q.eval₂ φ η = 0 ∧ 0 < Q.natDegree ∧
    ∀ G : R[X], G.natDegree < Q.natDegree → G.eval₂ φ η = 0 → G.map φ = 0 := by
  obtain ⟨P, h1, h2⟩ := h
  obtain ⟨Q, ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩, matrix_linear_ne_zero_lem_334⟩ := (measure natDegree).wf.has_min {G : R[X] | G.map φ ≠ 0 ∧ G.eval₂ φ η = 0}
    ⟨P, (h1.map φ).ne_zero, h2⟩
  refine ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, Nat.pos_of_ne_zero fun e => witt_subspace_eq_lem_336 ?_, fun G a b => by_contra fun c => matrix_linear_ne_zero_lem_334 G ⟨c, b⟩ a⟩
  rw [eq_C_of_natDegree_eq_zero e] at core_arithmetic_exists_lem_182 ⊢
  rw [map_C, (eval₂_C _ _).symm.trans core_arithmetic_exists_lem_182, C_0]

theorem mvpoly_poly_exists_of_ideal_prime_lem (h : φ.IsIntegralElem η) {H : R[X]} (hH : H.eval₂ φ η ≠ 0) : ∃ (Q : R[X]) (t : R), 0 < Q.natDegree ∧
    φ (Q.leadingCoeff * t) ≠ 0 ∧ ∀ (L : Type) [Field L] (ψ : R →+* L), (∀ a, φ a = 0 → ψ a = 0) →
      ψ (Q.leadingCoeff * t) ≠ 0 → ∀ θ, Q.eval₂ ψ θ = 0 →
        (∀ G : R[X], G.eval₂ φ η = 0 → G.eval₂ ψ θ = 0) ∧ H.eval₂ ψ θ ≠ 0 := by
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := core_arithmetic_exists_of_closed_abs_lem φ h
  obtain ⟨T, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := core_arithmetic_exists_of_closed_abs_lem φ (η := H.eval₂ φ η) (by
    let _ := φ.toAlgebra
    exact IsIntegral.of_mem_of_fg _ (IsIntegral.fg_adjoin_singleton h) _ (aeval_mem_adjoin_singleton R η))
  refine ⟨Q, T.coeff 0, matrix_linear_ne_zero_lem_334, ?_, fun L _ ψ h1 h2 θ h3 => ?_⟩
  · rw [map_mul]
    refine mul_ne_zero (fun e => witt_subspace_eq_lem_336 ?_) fun e => t1 ?_
    · rw [← Q.eraseLead_add_C_mul_X_pow] at core_arithmetic_exists_lem_182 ⊢
      rw [eval₂_add, eval₂_mul, eval₂_C, e, zero_mul, add_zero] at core_arithmetic_exists_lem_182
      rw [Polynomial.map_add, Polynomial.map_mul, map_C, e, C_0, zero_mul, add_zero]
      exact core_arithmetic_exists_lem_1208 _ ((eraseLead_natDegree_le Q).trans_lt (by omega)) core_arithmetic_exists_lem_182
    · rw [← divX_mul_X_add T] at t2 ⊢
      simpa [e] using matrix_linear_lt_lem_352 _ (natDegree_divX_eq_natDegree_tsub_one.trans_lt (by omega)) (by simpa [e, hH] using t2)
  rw [map_mul, mul_ne_zero_iff] at h2
  have key : ∀ n, ∀ G : R[X], G.natDegree = n → G.eval₂ φ η = 0 → G.eval₂ ψ θ = 0 := fun n => by
    induction n using Nat.strong_induction_on with | _ n ih =>
    intro G a b
    rcases lt_or_ge G.natDegree Q.natDegree with l | l
    · rw [← eval_map, show G.map ψ = 0 from Polynomial.ext fun i => by
        simpa using h1 _ (by simpa using congrArg (coeff · i) (core_arithmetic_exists_lem_1208 G l b)), eval_zero]
    simpa [cancelLeads, h3, h2.1, Nat.sub_eq_zero_of_le l] using ih _ ((
      natDegree_cancelLeads_lt_of_natDegree_le_natDegree l (matrix_linear_ne_zero_lem_334.trans_le l)).trans_eq a) _ rfl (by simp [cancelLeads, core_arithmetic_exists_lem_182, b])
  refine ⟨fun G => key _ G rfl, fun e => h2.2 ?_⟩
  have := key _ (T.comp H) rfl (by rwa [eval₂_comp])
  rwa [eval₂_comp, e, eval₂_at_zero] at this

end

variable {E F α : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {U : Ultrafilter α}

variable (U) in
def artinGaloisDef_1108 (x : α → E) : CombinatoricsGraphNs1064 E →+* Germ (U : Filter α) ℂ := (Germ.coeRingHom _).comp (Pi.ringHom fun a => IsMvpolyPolySumEqZeroPred (x a))

theorem complex_analytic_iff_lem_58 {x : α → E} {f : CombinatoricsGraphNs1064 E} : artinGaloisDef_1108 U x f = 0 ↔ ∀ᶠ a in U, IsMvpolyPolySumEqZeroPred (x a) f = 0 := Germ.coe_eq

theorem complex_analytic_iff_lem_34 {x : α → E} {y : α → ℂ} {W : (CombinatoricsGraphNs1064 E)[X]} :
    W.eval₂ (artinGaloisDef_1108 U x) (Germ.coeRingHom _ y) = 0 ↔ ∀ᶠ a in U, W.eval₂ (IsMvpolyPolySumEqZeroPred (x a)) (y a) = 0 := by
  rw [artinGaloisDef_1108, ← hom_eval₂]
  exact Germ.coe_eq.trans (eventually_congr (.of_forall fun a => Eq.congr_left
    (hom_eval₂ W _ (Pi.evalRingHom (fun _ => ℂ) a) y)))

variable (U) in
def ComplexAnalyticNs94 (x : α → E) (h : CombinatoricsGraphNs1064 E) : Prop := ∃ γ : ℂ → E, AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧
  (∀ f : CombinatoricsGraphNs1064 E, artinGaloisDef_1108 U x f = 0 → ∀ᶠ s in 𝓝 0, IsMvpolyPolySumEqZeroPred (γ s) f = 0) ∧ ¬ ∀ᶠ s in 𝓝 0, IsMvpolyPolySumEqZeroPred (γ s) h = 0

variable (U E) in
def IsTendstoNeZeroPred2 : Prop := ∀ (x : α → E) (h : CombinatoricsGraphNs1064 E), Tendsto x U (𝓝 0) → artinGaloisDef_1108 U x h ≠ 0 → ComplexAnalyticNs94 U x h

theorem ComplexAnalyticNs94.pull {A : E → F} (h1 : AnalyticAt ℂ A 0) (h0 : A 0 = 0) {x : α → E} {h : CombinatoricsGraphNs1064 F}
    (H : ComplexAnalyticNs94 U x (polynomialRingsDef_2 h1 h0 h)) : ComplexAnalyticNs94 U (A ∘ x) h :=
  let ⟨γ, a, b, c, d⟩ := H
  ⟨A ∘ γ, h1.comp_of_eq a b, (congrArg A b).trans h0, fun f hf => c (polynomialRingsDef_2 h1 h0 f) hf, d⟩

variable {Y : Type} [Fintype Y]

theorem matrixDef_8 (wd : ConvexMeasureNs670) (ih : IsTendstoNeZeroPred2 (Y → ℂ) U) {x : α → Option Y → ℂ} {h P : CombinatoricsGraphNs1064 (Option Y → ℂ)} (hx : Tendsto x U (𝓝 0))
    (hh : artinGaloisDef_1108 U x h ≠ 0) (p1 : artinGaloisDef_1108 U x P = 0) (p2 : ¬ ∀ᶠ u in 𝓝 0, P.1 (fun o => o.elim u fun _ => 0) = 0) :
    ComplexAnalyticNs94 U x h := by
  obtain ⟨μ, hμ⟩ := ENat.ne_top_iff_exists.1 (analyticOrderAt_eq_top.not.2 p2)
  choose q W witt_subspace_eq_lem_336 _ core_arithmetic_exists_lem_182 using fun f : CombinatoricsGraphNs1064 (Option Y → ℂ) => deg_eventually_lem wd P.2 hμ.symm f.2
  obtain ⟨q0, CoreArithmeticNs2152, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := MvpolyPolyStruct26 wd P.2 hμ.symm
  have a1 : ∀ f, (W f).eval₂ (artinGaloisDef_1108 U fun a y => x a (some y)) (Germ.coeRingHom _ fun a => x a none) = 0 ↔ artinGaloisDef_1108 U x f = 0 :=
    fun f => complex_analytic_iff_lem_34.trans ((eventually_congr (((hx.eventually (core_arithmetic_exists_lem_182 f)).and (complex_analytic_iff_lem_58.1 p1)).mono fun a e =>
      Eq.congr_left ((e.1.trans (by rw [show P.1 (x a) = 0 from e.2, mul_zero, zero_add])).symm))).trans complex_analytic_iff_lem_58.symm)
  have a2 := complex_analytic_iff_lem_34.2 (((hx.eventually complexAnalyticDef_128).and (complex_analytic_iff_lem_58.1 p1)).mono fun a e => e.1.2.trans (mul_eq_zero_of_right _ e.2))
  obtain ⟨Q, t, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := mvpoly_poly_exists_of_ideal_prime_lem _ ⟨CoreArithmeticNs2152, abelianHeightsDef_260, a2⟩ ((a1 h).not.2 hh)
  obtain ⟨γ, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := ih _ _ (tendsto_pi_nhds.2 fun y => tendsto_pi_nhds.1 hx (some y)) polynomial_rings_le_lem_1128
  obtain ⟨V, hV⟩ := Ultrafilter.exists_le (𝓝[≠] (0 : ℂ))
  have hV' := hV.trans nhdsWithin_le_nhds
  have artin_galois_eq_lem_1364 : ∀ e ≠ 0, AnalyticAt ℂ (fun s => γ (s ^ e)) 0 ∧ γ (0 ^ e) = 0 ∧
      ∀ᶠ s in V, IsMvpolyPolySumEqZeroPred (γ (s ^ e)) (Q.leadingCoeff * t) ≠ 0 := fun e he =>
    ⟨g1.comp_of_eq (complex_analytic_eventually_lem_44 e) (zero_pow he), by rwa [zero_pow he], (((tendsto_nhdsWithin_iff (s := {0}ᶜ)).2 ⟨(tendsto_eq_lem_376 (complex_analytic_eventually_lem_44 e)
      (zero_pow he)).mono_left hV', (eventually_mem_nhdsWithin.filter_mono hV).mono fun s => pow_ne_zero e⟩).eventually
        ((complex_analytic_eq_lem_510 _ g1 g2).eventually_eq_zero_or_eventually_ne_zero.resolve_left artin_galois_eq_lem_10278))⟩
  have key := fun e he (θ : ℂ → ℂ) hθ => polynomial_rings_le_lem_1056 _ (artinGaloisDef_1108 V fun s => γ (s ^ e)) (fun f hf => complex_analytic_iff_lem_58.2 (((tendsto_eq_lem_376 (complex_analytic_eventually_lem_44 e)
    (zero_pow he)).mono_left hV').eventually (coreArithmeticDef_2204 f hf))) (complex_analytic_iff_lem_58.not.2 (Ultrafilter.eventually_not.1 (artin_galois_eq_lem_1364 e he).2.2))
      (Germ.coeRingHom _ θ) (complex_analytic_iff_lem_34.2 hθ)
  obtain ⟨e, r, b, e0, mvpoly_poly_eq_lem_1986, ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, -⟩ := tensorLiouvilleDef_6 (fun j => polynomialRingsDef_2 g1 g2 (Q.coeff j)) 1 (Finset.range (Q.natDegree + 1))
    (fun _ _ => one_pos) ⟨_, Finset.self_mem_range_succ _, fun c => artin_galois_eq_lem_10278 (c.mono fun s e => mul_eq_zero_of_left e _)⟩
  obtain ⟨IsValProdExistsPred, complexAnalyticDef_66⟩ : ∃ G : (CombinatoricsGraphNs1064 ℂ)[X], G = ∑ j ∈ Finset.range (Q.natDegree + 1), C (b j) * X ^ j := ⟨_, rfl⟩
  have polynomial_rings_eq_lem_4406 : ∀ᶠ s in 𝓝 0, ∀ z, Q.eval₂ (IsMvpolyPolySumEqZeroPred (γ (s ^ e))) z = s ^ r * IsValProdExistsPred.eval₂ (IsMvpolyPolySumEqZeroPred s) z := mvpoly_poly_eq_lem_1986.mono fun s c z => by
    rw [complexAnalyticDef_66, eval₂_finsetSum, eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, ← mul_assoc, ← mul_one r]
    exact congrArg (· * _) (c j hj)
  obtain ⟨θ, hθ⟩ := ((artin_galois_eq_lem_1364 e e0).2.2.mono fun s c => IsAlgClosed.exists_root (Q.map (IsMvpolyPolySumEqZeroPred (γ (s ^ e)))) (by
    rw [degree_map_eq_of_leadingCoeff_ne_zero _ (left_ne_zero_of_mul c)]
    exact (natDegree_pos_iff_degree_pos.1 a3).ne')).choice
  simp only [IsRoot, eval_map] at hθ
  have polynomial_rings_eq_lem_3516 : ∀ᶠ s in 𝓝 0, ∀ j ∈ Finset.range μ, ‖IsMvpolyPolySumEqZeroPred (γ (s ^ e)) (CoreArithmeticNs2152.coeff j)‖ ≤ 1 :=
    (eventually_all_finset _).2 fun j hj => (complex_analytic_eq_lem_510 _ (artin_galois_eq_lem_1364 e e0).1 (artin_galois_eq_lem_1364 e e0).2.1).continuousAt.norm.eventually_le_const (by
      beta_reduce
      rw [(artin_galois_eq_lem_1364 e e0).2.1, ← coeff_map, complexAnalyticDef_38]; simp [coeff_X_pow, (Finset.mem_range.1 hj).ne])
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) 2).ultrafilter_le_nhds (V.map θ) (le_principal_iff.2
    (((complex_analytic_iff_lem_34.1 ((key e e0 θ hθ).1 CoreArithmeticNs2152 a2)).and (polynomial_rings_eq_lem_3516.filter_mono hV')).mono fun s c => by
      have m := abelianHeightsDef_260.map (IsMvpolyPolySumEqZeroPred (γ (s ^ e)))
      have := IsRoot.norm_lt_cauchyBound m.ne_zero ((eval_map _ _).trans c.1)
      rw [cauchyBound, m.leadingCoeff, nnnorm_one, div_one, abelianHeightsDef_260.natDegree_map, ← abelianHeightsDef_260.natDegree_map (IsMvpolyPolySumEqZeroPred 0), complexAnalyticDef_38,
        natDegree_X_pow] at this
      exact mem_closedBall_zero_iff.2 (NNReal.coe_le_coe.2 (this.le.trans ((add_le_add (Finset.sup_le fun j hj =>
        by rw [coeff_map]; exact c.2 j hj) le_rfl).trans_eq one_add_one_eq_two)))))
  have polynomial_rings_exists_lem_690 : IsValProdExistsPred.eval₂ (IsMvpolyPolySumEqZeroPred 0) c = 0 := tendsto_nhds_unique_of_eventuallyEq ((mvpoly_poly_cont_eq_lem_6 IsValProdExistsPred (a := ((0 : ℂ), c)) analyticAt_fst rfl
    analyticAt_snd).continuousAt.tendsto.comp (Tendsto.prodMk_nhds hV' hc)) tendsto_const_nhds (by
      filter_upwards [hθ, polynomial_rings_eq_lem_4406.filter_mono hV', eventually_mem_nhdsWithin.filter_mono hV] with s c1 c2 matrix_linear_eq_lem_12938
      exact (mul_eq_zero.1 ((c2 _).symm.trans c1)).resolve_left (pow_ne_zero _ matrix_linear_eq_lem_12938))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos (p := IsValProdExistsPred.map (IsMvpolyPolySumEqZeroPred 0)) fun c => linear_recurrence_eq_lem_500 (by
    simpa [complexAnalyticDef_66, coeff_X_pow, Nat.lt_succ_iff.1 (Finset.mem_range.1 linear_recurrence_eq_lem_486)] using congrArg (coeff · k) c)).2
      ((eval_map _ _).trans polynomial_rings_exists_lem_690)).ne'
  obtain ⟨e', y, e1, core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_ne_of_mvpoly_poly_lem wd n IsValProdExistsPred c hn
  obtain ⟨c1, c2⟩ := key (e' * e) (mul_ne_zero e1 e0) y (((((tendsto_eq_lem_376 (complex_analytic_eventually_lem_44 _) (zero_pow e1)).eventually polynomial_rings_eq_lem_4406).and
    y2).filter_mono hV').mono fun s c => by rw [pow_mul, c.1, c.2, mul_zero])
  obtain ⟨matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := artin_galois_eq_lem_1364 _ (mul_ne_zero e1 e0)
  replace c1 := fun G hG => (mvpoly_poly_cont_eq_lem_6 G matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 core_arithmetic_le_lem_1694).frequently_zero_iff_eventually_zero.1
    ((complex_analytic_iff_lem_34.1 (c1 G hG)).frequently.filter_mono hV)
  have h_eventually_hyp_96 := (c1 CoreArithmeticNs2152 a2).self_of_nhds
  rw [combinatoricsGraphDef_634, ← eval_map, complexAnalyticDef_38, eval_pow, eval_X] at h_eventually_hyp_96
  have combinatoricsGraphDef_290 : (fun o : Option Y => o.elim (y 0) (γ (0 ^ (e' * e)))) = 0 := funext fun o => by
    cases o; exacts [eq_zero_of_pow_eq_zero h_eventually_hyp_96, congrFun combinatoricsGraphDef_634 _]
  have polynomial_rings_prop_lem_1164 : ∀ f, ∀ᶠ s in 𝓝 0, IsMvpolyPolySumEqZeroPred (fun o : Option Y => o.elim (y s) (γ (s ^ (e' * e)))) f =
      (W f).eval₂ (IsMvpolyPolySumEqZeroPred (γ (s ^ (e' * e)))) (y s) := fun f => by
    filter_upwards [(tendsto_eq_lem_376 (complex_analytic_eq_lem_594 core_arithmetic_le_lem_1694 matrix_linear_eq_lem_12938) combinatoricsGraphDef_290).eventually (complexAnalyticDef_128.and (core_arithmetic_exists_lem_182 f)), c1 CoreArithmeticNs2152 a2] with s d1 d2
    refine d1.2.trans ?_
    rw [(mul_eq_zero.1 (d1.1.2.symm.trans d2)).resolve_left d1.1.1, mul_zero, zero_add]; rfl
  exact ⟨_, complex_analytic_eq_lem_594 core_arithmetic_le_lem_1694 matrix_linear_eq_lem_12938, combinatoricsGraphDef_290, fun f hf => ((polynomial_rings_prop_lem_1164 f).and (c1 _ ((a1 f).2 hf))).mono fun s d => d.1.trans d.2,
    fun d => c2 (complex_analytic_iff_lem_34.2 ((((polynomial_rings_prop_lem_1164 h).and d).mono fun s d => d.1.symm.trans d.2).filter_mono hV'))⟩

theorem poly_eq_lem_2 {f : (Option Y → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ v : Option Y → ℂ, v none ≠ 0 → ∀ᶠ u in 𝓝 (0 : ℂ), f (u • v) = 0) : ∀ᶠ w in 𝓝 0, f w = 0 := by
  obtain ⟨r, abelianHeightsDef_526, hr⟩ := hf.exists_ball_analyticOnNhd
  have z : (fun _ : Option Y => ((r / 2 : ℝ) : ℂ)) ∈ Metric.ball 0 r := by
    rw [mem_ball_zero_iff, pi_norm_const, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  refine mem_of_superset (Metric.ball_mem_nhds _ abelianHeightsDef_526) (hr.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected z ?_)
  filter_upwards [Metric.isOpen_ball.mem_nhds z, (continuous_apply none).continuousAt.eventually_ne
    (show _ ≠ (0 : ℂ) by simpa using abelianHeightsDef_526.ne')] with v v1 v2
  have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℂ) (f := fun u : ℂ => f (u • v))
    (fun u hu => (hr _ (mem_ball_zero_iff.2 (((norm_smul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _)
      (mem_closedBall_zero_iff.1 hu))).trans_lt (mem_ball_zero_iff.1 v1)))).comp_of_eq
        (analyticAt_id.smul analyticAt_const) rfl) (convex_closedBall (0 : ℂ) 1).isPreconnected (by simp) (h v v2)
    (show (1 : ℂ) ∈ _ by simp)
  simpa using this

theorem core_arithmetic_le_lem (wd : ConvexMeasureNs670) (κ : Type) [Fintype κ] : IsTendstoNeZeroPred2 (κ → ℂ) U := by
  refine Fintype.induction_empty_option (P := fun κ _ => IsTendstoNeZeroPred2 (κ → ℂ) U) (fun A B _ e ih x h hx hh => ?_)
    (fun x h hx hh => ?_) (fun Y _ ih x h hx hh => ?_) κ
  · let _ := Fintype.ofEquiv B e.symm
    obtain ⟨x, rfl⟩ : ∃ x' : α → A → ℂ, (fun w b => w (e.symm b)) ∘ x' = x := ⟨fun a i => x a (e i), by ext; simp⟩
    exact ComplexAnalyticNs94.pull (A := fun (w : A → ℂ) b => w (e.symm b))
      (analyticAt_pi_iff.2 fun b => analyticAt_pi_iff.1 analyticAt_id (e.symm b)) rfl (ih _ _
      (tendsto_pi_nhds.2 fun i => by simpa using tendsto_pi_nhds.1 hx (e i)) hh)
  · obtain rfl : x = fun _ => 0 := Subsingleton.elim _ _
    exact ⟨fun _ => 0, analyticAt_const, rfl, fun f hf => by simpa using complex_analytic_iff_lem_58.1 hf, by simpa using complex_analytic_iff_lem_58.not.1 hh⟩
  by_cases H : ∀ f, artinGaloisDef_1108 U x f = 0 → ∀ v : Option Y → ℂ, v none ≠ 0 → ∀ᶠ u in 𝓝 (0 : ℂ), f.1 (u • v) = 0
  · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := not_forall.1 fun c => hh (complex_analytic_iff_lem_58.2 (hx.eventually (poly_eq_lem_2 h.2 c)))
    exact ⟨(· • v), analyticAt_id.smul analyticAt_const, zero_smul _ _, fun f hf => H f hf v (of_not_imp core_arithmetic_eq_lem_15176),
      not_of_not_imp core_arithmetic_eq_lem_15176⟩
  simp only [not_forall] at H
  obtain ⟨P, p1, v, v0, p2⟩ := H
  have c := fun o => analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := (0 : Option Y → ℂ))) o
  have t := tendsto_pi_nhds.1 hx
  obtain ⟨x, rfl, hx'⟩ : ∃ x' : α → Option Y → ℂ, (fun w (o : Option Y) => o.elim (w none * v none) fun y =>
      w (some y) + w none * v (some y)) ∘ x' = x ∧ Tendsto x' U (𝓝 0) :=
    ⟨fun a o => o.elim (x a none / v none) fun y => x a (some y) - x a none / v none * v (some y), by
      ext a o; cases o <;> simp [v0], tendsto_pi_nhds.2 fun o => by
        cases o
        exacts [by simpa using (t none).div_const _, by simpa using (t _).sub (((t none).div_const _).mul_const _)]⟩
  have a1 := complex_analytic_eq_lem_594 ((c none).mul (analyticAt_const (v := v none))) (analyticAt_pi_iff.2 fun y =>
    (c (some y)).add ((c none).mul (analyticAt_const (v := v (some y)))))
  refine .pull a1 ?a (matrixDef_8 wd ih (P := polynomialRingsDef_2 a1 ?a P) hx' hh p1 fun d => p2 (d.mono fun u e => Eq.trans
    (congrArg P.1 (funext fun o => ?_)) e))
  · ext o; cases o <;> simp
  · cases o <;> simp

theorem complex_analytic_eventually_lem_2 (wd : ConvexMeasureNs670) (κ ι : Type) [Fintype κ] (f : ι → (κ → ℂ) → ℂ) (h : (κ → ℂ) → ℂ)
    (h1 : ∀ i, AnalyticAt ℂ (f i) 0) (h2 : AnalyticAt ℂ h 0) (h3 : ∃ᶠ x in nhds 0, h x ≠ 0 ∧ ∀ i, f i x = 0) :
    ∃ γ : ℂ → κ → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧
      (∀ i, ∀ᶠ s in nhds 0, f i (γ s) = 0) ∧ ¬ ∀ᶠ s in nhds 0, h (γ s) = 0 := by
  have := frequently_iff_neBot.1 h3
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (𝓝 0 ⊓ 𝓟 {x | h x ≠ 0 ∧ ∀ i, f i x = 0})
  have h4 : ∀ᶠ x in U, h x ≠ 0 ∧ ∀ i, f i x = 0 := le_principal_iff.1 (hU.trans inf_le_right)
  obtain ⟨γ, a, b, c, d⟩ := core_arithmetic_le_lem (U := U) wd κ id ⟨h, h2⟩ (hU.trans inf_le_left)
    (complex_analytic_iff_lem_58.not.2 (Ultrafilter.eventually_not.1 (h4.mono fun _ => And.left)))
  exact ⟨γ, a, b, fun i => c ⟨f i, h1 i⟩ (complex_analytic_iff_lem_58.2 (h4.mono fun _ e => e.2 i)), d⟩

end CoreArithmeticNs1418.C
