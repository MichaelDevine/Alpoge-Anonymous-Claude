import Proofs.MatrixLinear.MatrixLinearNs642CoeffAbsEq

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs642.MatrixLinearNs844
open Metric Set Complex Filter Topology CoreArithmeticNs192
open MatrixLinearNs2372 (ArtinGaloisNs1088 Lie absDef_314 artinGaloisDef_132 IsAbsExistsPred6 ConvexMeasureNs1540 slice co matrixLinearDef_1386 matrix_linear_eq_lem_10600 IsPolynomialRingsExistsPred102 coefficientNorm PolynomialRingsNs2206 MatrixLinearNs368 ArtinGaloisNs2432)
open scoped Real

lemma lam {K F : Type} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup F] [NormedSpace ℂ F] {e : ℝ → K}
    (he : Continuous e) : ∃ Λ : C(K, F) →L[ℂ] F, ∀ u, Λ u = ∫ θ in (0 : ℝ)..2 * π, u (e θ) :=
  ⟨LinearMap.mkContinuous ⟨⟨fun u => ∫ θ in (0 : ℝ)..2 * π, u (e θ), fun u v => intervalIntegral.integral_add
      ((u.2.comp he).intervalIntegrable _ _) ((v.2.comp he).intervalIntegrable _ _)⟩,
      fun s u => intervalIntegral.integral_smul s fun θ => u (e θ)⟩ |2 * π - 0| fun u =>
    (intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ => u.norm_coe_le_norm _).trans (mul_comm _ _).le,
    fun _ => rfl⟩

lemma matrix_eq_lem_724 {m : ℕ} {a w : Fin m → ℂ} {r : ℝ} (hw : w ∈ ball a r) {i : Fin m} {t : ℂ} (ht : t ∈ ball (a i) r) :
    Function.update w i t ∈ ball a r := by
  have hr := pos_of_mem_ball hw
  refine (dist_pi_lt_iff hr).2 fun j => ?_
  rcases eq_or_ne j i with rfl | h
  · rw [Function.update_self]; exact ht
  · rw [Function.update_of_ne h]; exact (dist_pi_lt_iff hr).1 hw j

theorem analytic_prop_of_diff_on_diff_lem_6 (m : ℕ) : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (S : Set (F →L[ℂ] ℂ)) (f : (Fin m → ℂ) → F) (a : Fin m → ℂ) (r : ℝ), 0 < r →
    (∀ u v, (∀ l ∈ S, l u = l v) → u = v) → ContinuousOn f (ball a r) →
    (∀ l ∈ S, ∀ x ∈ ball a r, ∀ i, DifferentiableOn ℂ (fun t => l (f (Function.update x i t))) (ball (a i) r)) →
      AnalyticAt ℂ f a := by
  induction m with
  | zero =>
    intro F _ _ _ S f a r _ _ _ _
    rw [show f = fun _ => f a from funext fun x => congrArg f (Subsingleton.elim _ _)]
    exact analyticAt_const
  | succ m ih =>
    intro F _ _ _ S f a r hr sep hc hd
    obtain ⟨ρ, h0, h1⟩ := exists_between hr
    let K := sphere (a 0) ρ
    let ζ : C(K, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
    have mem : ∀ z ∈ ball (a 0) r, ∀ w ∈ ball (Fin.tail a) r, (Fin.cons z w : Fin (m + 1) → ℂ) ∈ ball a r :=
      fun z hz w hw => (dist_pi_lt_iff hr).2 fun i => Fin.cases hz ((dist_pi_lt_iff hr).1 hw) i
    have matrix_linear_eq_lem_2250 : ContinuousOn (Function.uncurry fun (w : Fin m → ℂ) (θ : K) => f (Fin.cons θ.1 w))
        (ball (Fin.tail a) r ×ˢ univ) :=
      hc.comp (Continuous.finCons (A := fun _ => ℂ) (continuous_subtype_val.comp continuous_snd)
        continuous_fst).continuousOn fun p hp => mem _ (sphere_subset_ball h1 p.2.2) _ hp.1
    let G : (Fin m → ℂ) → C(K, F) := fun w => .mkD (fun θ : K => f (Fin.cons θ.1 w)) 0
    have h_le_hyp_10430 : ∀ w ∈ ball (Fin.tail a) r, ∀ θ, G w θ = f (Fin.cons θ.1 w) := fun w hw θ =>
      ContinuousMap.mkD_apply_of_continuous (matrix_linear_eq_lem_2250.comp_continuous (Continuous.prodMk_right w) fun _ => ⟨hw, trivial⟩)
    have aG : AnalyticAt ℂ G (Fin.tail a) :=
      ih _ {l' | ∃ l ∈ S, ∃ θ, l' = l.comp (ContinuousMap.evalCLM ℂ θ)} G _ r hr
        (fun u v h => ContinuousMap.ext fun θ => sep _ _ fun l hl => h _ ⟨l, hl, θ, rfl⟩)
        (ContinuousMap.continuousOn_mkD_of_uncurry _ _ matrix_linear_eq_lem_2250) (by
          rintro _ ⟨l, hl, θ, rfl⟩ w hw i
          refine (hd l hl _ (mem _ (sphere_subset_ball h1 θ.2) _ hw) i.succ).congr fun t ht => ?_
          change l (G (Function.update w i t) θ) = _
          rw [h_le_hyp_10430 _ (matrix_eq_lem_724 hw ht), Fin.cons_update])
    have un : ∀ z ∈ ball (a 0) ρ, IsUnit (ζ - z • (1 : C(K, ℂ))) := fun z hz =>
      (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun θ e => by
        have : θ.1 = z := (sub_eq_zero.1 e).trans (mul_one z)
        exact (mem_ball.1 hz).ne (this ▸ θ.2)
    have a0 : AnalyticAt ℂ (fun x : Fin (m + 1) → ℂ => x 0) a :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) => ℂ) 0).analyticAt a
    have a1 : AnalyticAt ℂ (fun x : Fin (m + 1) → ℂ => Fin.tail x) a := AnalyticAt.pi fun i =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) => ℂ) i.succ).analyticAt a
    have abelian_heights_le_lem_112 : AnalyticAt ℂ (fun x : Fin (m + 1) → ℂ => Ring.inverse (ζ - x 0 • (1 : C(K, ℂ)))) a :=
      (analyticAt_inverse (un _ (mem_ball_self h0)).unit).comp_of_eq
        (analyticAt_const.sub (a0.smul analyticAt_const)) rfl
    haveI : IsBoundedSMul C(K, ℂ) C(K, F) := .of_norm_smul_le fun u v =>
      (ContinuousMap.norm_le _ (by positivity)).2 fun θ => (norm_smul_le (u θ) (v θ)).trans
        (mul_le_mul (u.norm_coe_le_norm θ) (v.norm_coe_le_norm θ) (norm_nonneg _) (norm_nonneg _))
    haveI : IsScalarTower ℂ C(K, ℂ) C(K, F) := ⟨fun s u v => ContinuousMap.ext fun θ => smul_assoc s (u θ) (v θ)⟩
    let e : ℝ → K := fun θ => ⟨circleMap (a 0) ρ θ, circleMap_mem_sphere _ h0.le θ⟩
    have he : Continuous e := (continuous_circleMap _ _).subtype_mk _
    obtain ⟨Λ, hΛ⟩ := lam (F := F) he
    have key : AnalyticAt ℂ (fun x : Fin (m + 1) → ℂ => (2 * π * I : ℂ)⁻¹ •
        Λ ((I • (ζ - a 0 • (1 : C(K, ℂ))) * Ring.inverse (ζ - x 0 • (1 : C(K, ℂ)))) • G (Fin.tail x))) a :=
      ((Λ.analyticAt _).comp ((analyticAt_const.mul abelian_heights_le_lem_112).smul (aG.comp a1))).const_smul
    refine key.congr (mem_of_superset (ball_mem_nhds a h0) fun x hx => sep _ _ fun l hl => ?_)
    have x0 : x 0 ∈ ball (a 0) ρ := (dist_pi_lt_iff h0).1 hx 0
    have matrixLinearDef_1328 := ball_subset_ball h1.le hx
    have c := ((hd l hl x matrixLinearDef_1328 0).mono (closedBall_subset_ball h1)).circleIntegral_sub_inv_smul x0
    rw [Function.update_eq_self] at c
    beta_reduce
    rw [map_smul, inv_smul_eq_iff₀ two_pi_I_ne_zero, ← c, hΛ, ← l.intervalIntegral_comp_comm
      (((map_continuous _).comp' he).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have i : Ring.inverse (ζ - x 0 • (1 : C(K, ℂ))) (e θ) = (circleMap (a 0) ρ θ - x 0 * 1)⁻¹ :=
      eq_inv_of_mul_eq_one_right (congrArg (· (e θ)) (Ring.mul_inverse_cancel _ (un _ x0)))
    change l ((I * (circleMap (a 0) ρ θ - a 0 * 1) * Ring.inverse (ζ - x 0 • (1 : C(K, ℂ))) (e θ)) •
      G (Fin.tail x) (e θ)) = deriv (circleMap (a 0) ρ) θ • (circleMap (a 0) ρ θ - x 0)⁻¹ •
        l (f (Function.update x 0 (circleMap (a 0) ρ θ)))
    rw [i, h_le_hyp_10430 (Fin.tail x) ((dist_pi_lt_iff hr).2 fun i => (dist_pi_lt_iff hr).1 matrixLinearDef_1328 i.succ), map_smul, deriv_circleMap, mul_one,
      mul_one, circleMap_sub_center, smul_smul, mul_comm I, ← Fin.update_cons_zero (x 0), Fin.cons_self_tail]

section
variable {m : ℕ} {a : Fin m → ℂ} {r : ℝ}

theorem matrix_linear_prop_of_diff_on_diff_lem {f : (Fin m → ℂ) → ℂ} (hr : 0 < r) (hc : ContinuousOn f (ball a r))
    (hd : ∀ x ∈ ball a r, ∀ i, DifferentiableOn ℂ (fun t => f (Function.update x i t)) (ball (a i) r)) :
    AnalyticAt ℂ f a :=
  analytic_prop_of_diff_on_diff_lem_6 m ℂ {ContinuousLinearMap.id ℂ ℂ} f a r hr (fun _ _ h => h _ rfl) hc (by rintro _ rfl; exact hd)

lemma poly_eq_lem_2 {f : (Fin m → ℂ) → ℂ} (h : DifferentiableOn ℂ f (ball a r)) {x : Fin m → ℂ} (hx : x ∈ ball a r) (i : Fin m) :
    DifferentiableOn ℂ (fun t => f (Function.update x i t)) (ball (a i) r) :=
  h.comp (fun t _ => (hasDerivAt_update x i t).differentiableAt.differentiableWithinAt) fun _ ht => matrix_eq_lem_724 hx ht

theorem matrix_linear_eq_lem_6810 {f : (Fin m → ℂ) → ℂ} {D : Set (Fin m → ℂ)} (h : DifferentiableOn ℂ f D) (hD : D ∈ 𝓝 a) :
    AnalyticAt ℂ f a := by
  obtain ⟨r, hr, s⟩ := Metric.mem_nhds_iff.1 hD
  exact matrix_linear_prop_of_diff_on_diff_lem hr (h.mono s).continuousOn fun x hx i => poly_eq_lem_2 (h.mono s) hx i

theorem sum_eq_of_diff_on_diff_lem_4 {ι : Type} {f : ι → (Fin m → ℂ) → ℂ} {D : Set (Fin m → ℂ)} (h : ∀ i, DifferentiableOn ℂ (f i) D)
    (hD : D ∈ 𝓝 a) {u : ι → ℝ} (hu : Summable u) (b : ∀ i, ∀ x ∈ D, ‖f i x‖ ≤ u i) :
    AnalyticAt ℂ (fun x => ∑' i, f i x) a := by
  obtain ⟨r, hr, s⟩ := Metric.mem_nhds_iff.1 hD
  exact matrix_linear_prop_of_diff_on_diff_lem hr (continuousOn_tsum (fun i => ((h i).mono s).continuousOn) hu fun i x hx => b i x (s hx)) fun x hx j =>
    differentiableOn_tsum_of_summable_norm hu (fun i => poly_eq_lem_2 ((h i).mono s) hx j) isOpen_ball
      fun i t ht => b i _ (s (matrix_eq_lem_724 hx ht))
end

section
variable {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype κ] [DecidableEq κ] {x : E}

omit [DecidableEq κ] in
lemma artinGaloisDef_934 {Φ : E → κ → κ → ℂ} (h : AnalyticAt ℂ Φ x) (p q : κ) : AnalyticAt ℂ (fun w => Φ w p q) x :=
  (analyticAt_pi_iff (f := fun q w => Φ w p q)).1 ((analyticAt_pi_iff (f := fun p w => Φ w p)).1 h p) q

lemma det_eq_of_matrix_lem_250 {F : E → Matrix κ κ ℂ} (h : ∀ i j, AnalyticAt ℂ (fun w => F w i j) x) :
    AnalyticAt ℂ (fun w => (F w).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

lemma matrix_linear_eq_of_matrix_det_lem_94 {F : E → Matrix κ κ ℂ} (h : ∀ i j, AnalyticAt ℂ (fun w => F w i j) x) (d : (F x).det ≠ 0) (i j : κ) :
    AnalyticAt ℂ (fun w => (F w)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  refine ((det_eq_of_matrix_lem_250 h).inv d).mul (det_eq_of_matrix_lem_250 fun p q => ?_)
  rcases eq_or_ne p j with rfl | e
  · simp only [Matrix.updateRow_self]; exact analyticAt_const
  · simp only [Matrix.updateRow_ne e]; exact h p q
end

variable {g : ℕ}

theorem artin_galois_eq_lem_7100 (core_arithmetic_le_lem_4034 : PolynomialRingsNs2206) (h_dvd_hyp_108 : MatrixLinearNs368) (val_fld_5530 : ArtinGaloisNs2432) {𝔥 : Lie g} {τ₀ : ArtinGaloisNs1088 g} (h : ConvexMeasureNs1540 𝔥 τ₀) :
    ∃ (m : ℕ) (D : Set (Fin m → ℂ)) (Φ : (Fin m → ℂ) → Fin g → Fin g → ℂ) (Ψ : (Fin g → Fin g → ℂ) → Fin m → ℂ),
      IsOpen D ∧ (∀ w ∈ D, AnalyticAt ℂ Φ w ∧ Matrix.of (Φ w) ∈ IsAbsExistsPred6 𝔥) ∧
        ∀ τ, Matrix.of τ ∈ IsAbsExistsPred6 𝔥 → AnalyticAt ℂ Ψ τ ∧ Ψ τ ∈ D ∧ Φ (Ψ τ) = τ := by
  obtain ⟨hN, hw, -⟩ := (val_fld_5530 g τ₀).2.1 𝔥 h
  obtain ⟨c1, c2, -, -, ⟨O, hO, hd⟩, -⟩ := core_arithmetic_le_lem_4034 g τ₀ h.1
  let b := Module.finBasis ℂ (slice 𝔥 τ₀)
  let E := (slice 𝔥 τ₀).subtype ∘ₗ b.equivFun.symm.toLinearMap
  let E' := LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ E)
  have MatrixLinearNs2500 : ∀ w, E w ∈ slice 𝔥 τ₀ := fun w => (b.equivFun.symm w).2
  have artinGaloisDef_162 : ∀ w, (E w).IsSymm := fun w => Submodule.span_induction (p := fun s _ => s.IsSymm) (fun _ h => h.1)
    Matrix.isSymm_zero (fun _ _ _ _ p q => p.add q) (fun s _ _ p => p.smul s) (MatrixLinearNs2500 w)
  obtain ⟨F, hF⟩ := E.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp b.equivFun.symm.injective))
  let F' := LinearMap.toContinuousLinearMap (F ∘ₗ (Matrix.ofLinearEquiv ℂ).toLinearMap)
  refine ⟨_, E ⁻¹' matrix_linear_eq_lem_10600 τ₀, fun w i j => matrixLinearDef_1386 τ₀ (E w) i j, fun τ => F' fun i j => co τ₀ (Matrix.of τ) i j, ?_,
    fun w hw' => ⟨AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_, ?_⟩, fun τ hτ => ?_⟩
  · rw [show E ⁻¹' matrix_linear_eq_lem_10600 τ₀ = E ⁻¹' O from Set.ext fun w => by rw [hd]; exact and_iff_left (artinGaloisDef_162 w)]
    exact hO.preimage E'.continuous
  · exact analyticAt_const.add (matrix_linear_eq_of_matrix_det_lem_94 (F := fun w => (τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + E w) (fun p q => analyticAt_const.add
      (artinGaloisDef_934 (E'.analyticAt w) p q)) (c2 _ hw').2.2 i j)
  · rw [hw]
    exact (h_dvd_hyp_108 g 𝔥 τ₀ hN _ (c2 _ hw').1).2 (by rw [(c2 _ hw').2.1]; exact MatrixLinearNs2500 w)
  · have s := (h_dvd_hyp_108 g 𝔥 τ₀ hN _ hτ.1).1 (hw ▸ hτ)
    have e : E (b.equivFun ⟨_, s⟩) = co τ₀ (Matrix.of τ) := by simp [E]
    have e' : E (F (co τ₀ (Matrix.of τ))) = co τ₀ (Matrix.of τ) := by
      rw [← e]; exact congrArg E (LinearMap.congr_fun hF _)
    refine ⟨(F'.analyticAt _).comp (AnalyticAt.pi fun i => AnalyticAt.pi fun j => AnalyticAt.sub
      (matrix_linear_eq_of_matrix_det_lem_94 (F := fun τ => Matrix.of τ - IsPolynomialRingsExistsPred102 τ₀) (fun p q =>
        (artinGaloisDef_934 (analyticAt_id (z := τ)) p q).sub (analyticAt_const (v := IsPolynomialRingsExistsPred102 τ₀ p q))) (fun d => ?_) i j)
      analyticAt_const), ?_, ?_⟩
    · have := (c2 _ (c1 _ hτ.1).1).2.2
      rw [co, add_sub_cancel, Matrix.det_nonsing_inv, d, Ring.inverse_zero] at this
      exact this rfl
    · change E (F (co τ₀ (Matrix.of τ))) ∈ matrix_linear_eq_lem_10600 τ₀
      rw [e']; exact (c1 _ hτ.1).1
    · change matrixLinearDef_1386 τ₀ (E (F (co τ₀ (Matrix.of τ)))) = Matrix.of τ
      rw [e']; exact (c1 _ hτ.1).2

theorem diff_det_deriv_eq_lem (l1 : coefficientNorm) (core_arithmetic_le_lem_4034 : PolynomialRingsNs2206) (h_dvd_hyp_108 : MatrixLinearNs368) (val_fld_5530 : ArtinGaloisNs2432) : DiffOnDiffAnalyticStruct := by
  intro g 𝔥 τ₀ h
  obtain ⟨m, D, Φ, Ψ, o, p, q⟩ := artin_galois_eq_lem_7100 core_arithmetic_le_lem_4034 h_dvd_hyp_108 val_fld_5530 h
  have up : ∀ f, ComplexAnalyticNs154 (IsAbsExistsPred6 𝔥) f → DifferentiableOn ℂ (fun w => f (Matrix.of (Φ w))) D := fun f hf =>
    DifferentiableOn.comp (g := fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) (f := Φ) hf
      (fun w hw => (p w hw).1.differentiableAt.differentiableWithinAt) fun w hw => (p w hw).2
  have deriv_norm_integral_le_lem_2 : ∀ f : ArtinGaloisNs1088 g → ℂ, (∀ w ∈ D, AnalyticAt ℂ (fun w => f (Matrix.of (Φ w))) w) →
      AnalyticOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ IsAbsExistsPred6 𝔥} := fun f hf =>
    AnalyticOn.congr (fun τ hτ => ((hf _ (q τ hτ).2.1).comp (q τ hτ).1).analyticWithinAt) fun τ hτ =>
      congrArg (fun x => f (Matrix.of x)) (q τ hτ).2.2.symm
  refine ⟨fun f hf => deriv_norm_integral_le_lem_2 f fun w hw => matrix_linear_eq_lem_6810 (up f hf) (o.mem_nhds hw), fun ι f hf hu =>
    (deriv_norm_integral_le_lem_2 (fun τ => ∑' i, f i τ) fun w hw => ?_).differentiableOn⟩
  obtain ⟨u, mvpoly_poly_ideal_mem_lem_34, b⟩ := hu (coeff_abs_eq_zero_lem (Matrix.of (Φ w)) + 1)
  have c1 : ContinuousOn (fun w => artinGaloisDef_132 (Matrix.of (Φ w))) D :=
    (l1 g).2.2.1.comp (fun w hw => (p w hw).1.continuousAt.continuousWithinAt) fun w hw => (p w hw).2.1
  have c2 : ContinuousAt (fun w => coeff_abs_eq_zero_lem (Matrix.of (Φ w))) w :=
    (continuous_const.add (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_trace).continuousAt.comp
      (c1.continuousAt (o.mem_nhds hw))
  exact sum_eq_of_diff_on_diff_lem_4 (fun i => (up _ (hf i)).mono inter_subset_left)
    (inter_mem (o.mem_nhds hw) (c2.eventually_le_const (lt_add_one _))) mvpoly_poly_ideal_mem_lem_34 fun i x hx => b i _ (p x hx.1).2 hx.2

end MatrixLinearNs642.MatrixLinearNs844
