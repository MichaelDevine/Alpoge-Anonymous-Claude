import Proofs.MatrixLinear.CSubmoduleEq260

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.C
open Matrix Complex MatrixLinearNs2372 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem mvpoly_poly_eq_lem_680 {κ E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → κ → ℂ} {w : E}
    (h : ∀ i, AnalyticAt ℂ (fun w => f w i) w) (P : MvPolynomial κ ℂ) : AnalyticAt ℂ (fun w => eval (f w) P) w := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticAt_const
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a => simp only [map_mul, eval_X]; exact a.mul (h i)
theorem cont_abs_ne_zero_lem_6 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (M : ℕ) (k : tensorLiouvilleDef_74 g r M) : ContinuousOn (fun T => co M T k) (absDef_574 g r) :=
  fun T h => (((mvpoly_poly_eq_lem_1986 g r).1 T h).2.2.1 _).continuousAt.continuousWithinAt
theorem tensor_liouville_prop_of_cont_abs_lem (linear_recurrence_eq_lem_320 : F.PolynomialRingsNs1298) {A κ : Type} [Fintype κ] [TopologicalSpace A] {θ : A → κ → ℂ} {W : Set A}
    (hc : ∀ i, ContinuousOn (fun T => θ T i) W) (ne : ∀ T ∈ W, θ T ≠ 0)
    (d : ∀ T ∈ W, T ∈ closure {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ F.AlgebraicNumbers}) : F.IsMvpolyPolySubmoduleEqZeroPred θ F.AlgebraicNumbers W :=
  (linear_recurrence_eq_lem_320 _ _ W θ).2 F.AlgebraicNumbers W {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ F.AlgebraicNumbers} (fun _ h => h.1) (fun x h => ⟨ne x h.1, h.2⟩) (by
    rintro _ ⟨k, P, -, -, rfl⟩ h T hT
    exact closure_minimal (t := {0}) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) isClosed_singleton
      ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 hc) T hT).mono
        fun _ h => h.1).mem_closure_image (d T hT)))
theorem tensor_liouville_ne_zero_lem_2 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A} (h : a ∈ F.core_arithmetic_eq_lem_236 X θ K b) {c₀ : κ}
    (ha : θ a c₀ ≠ 0) : θ b c₀ ≠ 0 ∧ ∀ P, Over K P → eval (F.linear_recurrence_le_lem θ c₀ b) P = 0 → eval (F.linear_recurrence_le_lem θ c₀ a) P = 0 := by
  have hb : θ b c₀ ≠ 0 := fun e => ha (by
    simpa using h.2 _ ⟨1, MvPolynomial.X c₀, isHomogeneous_X _ _, mvpoly_poly_mem_lem_214 K c₀, rfl⟩ (by simpa using e))
  refine ⟨hb, fun P o e => ?_⟩
  obtain ⟨n, Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := IsMvpolyPolySuppLePred16 o c₀
  exact (mul_eq_zero.1 ((matrix_linear_ne_zero_lem_334 _ ha).symm.trans (h.2 _ ⟨n, Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, rfl⟩
    ((matrix_linear_ne_zero_lem_334 _ hb).trans (mul_eq_zero_of_right _ e))))).resolve_left (pow_ne_zero _ ha)
theorem tensor_liouville_eq_zero_of_mvpoly_poly_lem {A κ ι : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A} (h : a ∈ F.core_arithmetic_eq_lem_236 X θ K b) {c₀ : κ}
    (ha : θ a c₀ ≠ 0) (j : ι → κ) {P : MvPolynomial ι ℂ} (o : Over K P) (e : eval (fun i => θ b (j i) / θ b c₀) P = 0) :
    eval (fun i => θ a (j i) / θ a c₀) P = 0 :=
  (eval_rename j (F.linear_recurrence_le_lem θ c₀ a) P).symm.trans
    ((tensor_liouville_ne_zero_lem_2 h ha).2 _ (polynomial_rings_prop_of_mvpoly_poly_lem_910 o j) ((eval_rename j (F.linear_recurrence_le_lem θ c₀ b) P).trans e))
theorem tensor_liouville_iff_of_mvpoly_poly_lem_8 {κ : Type} (P : MvPolynomial κ ℂ) (c₀ : κ) : ∃ (n : ℕ) (Q : MvPolynomial κ ℂ), Q.IsHomogeneous n ∧
    ∀ x : κ → ℂ, eval x Q = 0 ↔ (x c₀ ≠ 0 → eval (fun c => x c / x c₀) P = 0) := by
  obtain ⟨n, Q, witt_subspace_eq_lem_336, -, matrix_linear_ne_zero_lem_334⟩ := IsMvpolyPolySuppLePred16 (K := ⊤) (P := P) (fun _ => trivial) c₀
  refine ⟨_, _, (isHomogeneous_X _ c₀).mul witt_subspace_eq_lem_336, fun x => ?_⟩
  by_cases h : x c₀ = 0
  · simp [h]
  · simp [h, matrix_linear_ne_zero_lem_334 x h]

variable (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}
include l mvpoly_poly_eq_lem_1986 in
theorem mvpolyPolyIdealDef_66 (coreArithmeticDef_2492 : DetStruct g r M 𝒯) {𝔥 : Lie (g + r)} {T : ArtinGaloisNs1088 (g + r)} (n : ArtinGaloisNs1668 𝔥 T) {c₀ : tensorLiouvilleDef_74 g r M}
    (h0 : co M T c₀ ≠ 0) {m : ℕ} (e : finrankDef_12 𝔥 T = m) : ∃ (Ψ : (Fin m → ℂ) → tensorLiouvilleDef_74 g r M → ℂ) (ρ : ℝ), 0 < ρ ∧
      Ψ 0 = F.linear_recurrence_le_lem (co M) c₀ T ∧ DifferentiableOn ℂ Ψ (Metric.ball 0 ρ) ∧ Function.Injective (fderiv ℂ Ψ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin m → ℂ) ρ, Ψ w ∈ F.linear_recurrence_le_lem (co M) c₀ '' {x ∈ submoduleAbsDef 𝔥 T | co M x c₀ ≠ 0} := by
  subst e
  obtain ⟨D, Φ, Ξ, h⟩ := l.val_fld_3120 g r 𝔥 T n
  obtain ⟨op, -, z, e0, im⟩ := h.op
  have mem : ∀ w ∈ D, Φ w ∈ submoduleAbsDef 𝔥 T := fun w a => im.le ⟨w, a, rfl⟩
  have matrix_linear_eq_lem_6810 : ∀ w ∈ D, ∀ i, AnalyticAt ℂ (fun w => co M (Φ w) i) w := fun w a =>
    matrix_linear_eq_lem_4970 mvpoly_poly_eq_lem_1986 (fun i j => h.matrix_linear_eq_lem_6810 i j w a) (mem w a).1 M
  have ev : ∀ᶠ w in 𝓝 0, w ∈ D ∧ co M (Φ w) c₀ ≠ 0 :=
    Eventually.and (op.mem_nhds z) ((matrix_linear_eq_lem_6810 0 z c₀).continuousAt.eventually_ne (by rwa [e0]))
  obtain ⟨ρ, IsCoreArithmeticExistsPred468, hρ⟩ := Metric.eventually_nhds_iff_ball.1 ev
  have polynomial_rings_prop_lem_664 : ∀ w ∈ Metric.ball 0 ρ, DifferentiableAt ℂ (fun w => F.linear_recurrence_le_lem (co M) c₀ (Φ w)) w := fun w a =>
    differentiableAt_pi.2 fun i => ((matrix_linear_eq_lem_6810 w (hρ w a).1 i).div (matrix_linear_eq_lem_6810 w (hρ w a).1 c₀) (hρ w a).2).differentiableAt
  refine ⟨_, ρ, IsCoreArithmeticExistsPred468, by rw [e0], fun w a => (polynomial_rings_prop_lem_664 w a).differentiableWithinAt,
    (injective_iff_map_eq_zero _).2 fun y hy => (injective_iff_map_eq_zero _).1 (h.tan 0 z).1 y ?_,
    fun w a => ⟨_, ⟨mem w (hρ w a).1, (hρ w a).2⟩, rfl⟩⟩
  have L : HasDerivAt (fun t : ℂ => t • y) y 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const y
  replace ev := (show Tendsto (fun t : ℂ => t • y) (𝓝 0) (𝓝 0) by simpa using L.continuousAt.tendsto).eventually ev
  have d1 := (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
    (h.matrix_linear_eq_lem_6810 i j 0 z).differentiableAt : DifferentiableAt ℂ (fun w i j => Φ w i j) 0).hasFDerivAt.comp_hasDerivAt_of_eq
      0 L (zero_smul _ _).symm
  have d2 := (polynomial_rings_prop_lem_664 0 (Metric.mem_ball_self IsCoreArithmeticExistsPred468)).hasFDerivAt.comp_hasDerivAt_of_eq 0 L (zero_smul _ _).symm
  rw [hy] at d2
  generalize fderiv ℂ (fun w i j => Φ w i j) 0 y = Δ at d1
  have d3 : ∀ i, HasDerivAt (fun t : ℂ => co M (Φ (t • y)) i) (deriv (fun t : ℂ => co M (T + t • Matrix.of Δ) i) 0) 0 :=
    fun i => by
      have a : DifferentiableAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x) i) (Matrix.of.symm T) :=
        (((mvpoly_poly_eq_lem_1986 g r).1 T n.1).2.2.1 _).differentiableAt
      have L' : HasDerivAt (fun t : ℂ => Matrix.of.symm T + t • Δ) Δ 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (Matrix.of.symm T)
      exact (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 (by simp only [Function.comp, zero_smul, e0]; rfl)).congr_deriv
        (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 L' (by simp)).deriv.symm
  refine coreArithmeticDef_2492.core_arithmetic_eq_lem_19028 T n.1 (Matrix.of Δ) (deriv (fun t : ℂ => co M (T + t • Matrix.of Δ) c₀) 0 / co M T c₀) ?_ fun i => ?_
  · ext i j
    exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 j) i).unique
      ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j).congr_of_eventuallyEq (ev.mono fun t a => (mem _ a.1).1.1.apply i j))
  · rw [(d3 i).unique (((hasDerivAt_pi.1 d2 i).mul (d3 c₀)).congr_of_eventuallyEq
      (ev.mono fun t a => (div_mul_cancel₀ _ a.2).symm))]
    simp only [Function.comp, zero_smul, e0, F.linear_recurrence_le_lem, Pi.zero_apply]
    ring

include G l k mvpoly_poly_eq_lem_1986 in
theorem mvpoly_poly_mem_lem_44 (coreArithmeticDef_2492 : ConvexMeasureNs1604) (mvpolyPolyIdealDef_142 : IsDiffOnDiffNormExistsPred) (artin_galois_eq_lem_5126 : IsAbsMemPred40) : CoreArithmeticNs2082 := by
  intro g r M c 𝒯 hg 𝔥 T a
  classical
  have b := coreArithmeticDef_2492 g r M c 𝒯 hg
  have r1 : ∀ x ∈ submoduleAbsDef 𝔥 T, artinGaloisDef_56 F.AlgebraicNumbers (co M x) ≤ finrankDef_12 𝔥 T := fun x hx => by
    have hm := G.f.val_fld_3482 g M 𝒯 hg.polynomial_rings_prop_lem_952
    have hs := G.core_arithmetic_eq_lem_17954 g M 𝒯 hg.polynomial_rings_prop_lem_952 hg.galois_mem_lem_4
    have n0 := hm.ne (tau_2 x) hx.1.2
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 n0
    have e1 := (((((G.f.val_fld_3504 _ _ _ _ _ hm).2 (hs.sub _ hs.top).2 F.AlgebraicNumbers inferInstance (tau_2 x) hx.1.2).2 c₀ hc).2 _).2
      (((k.hRK _ _ F.AlgebraicNumbers _ _ n0 n0).1 c₀ hc _).1 le_rfl)).trans (((G.f.val_fld_2810 _ _ _ (G.f.val_fld_4112 _ _ _ _ _ hm).1).2.2.2.1 _ _
        ((G.f.val_fld_6206 _ _ _ _ _ _ _ _ _ hm hs).2.1 F.AlgebraicNumbers inferInstance (tau_2 x) hx.1.2).1).trans
          ((G.f.val_fld_5342 g M 𝒯 hg.polynomial_rings_prop_lem_952).2.2 (tau_2 x) hx.1.2).2.1.le)
    have e2 := (k.hRK _ _ F.AlgebraicNumbers _ _ n0 (supp_abs_ne_lem b hx.1)).2.1
    have matrix_linear_eq_lem_9940 := mvpolyPolyIdealDef_142 g r M c 𝒯 hg x hx.1
    have matrix_linear_eq_lem_662 := finrank_submodule_le_lem_6 ((a.artin_galois_iff_lem_678.1 hx).matrix_linear_le_lem_1848 l) x
    have matrix_linear_eq_lem_8308 := a.submodule_mem_lem_382 l (a.artin_galois_iff_lem_678.1 hx)
    omega
  obtain ⟨D, Φ, Ξ, h⟩ := l.val_fld_3120 g r 𝔥 T (a.matrix_linear_prop_lem_2132 l)
  obtain ⟨op, IsNormLePred22, z, -, im⟩ := h.op
  have matrix_linear_eq_lem_6810 : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    mvpoly_poly_eq_lem_680 (matrix_linear_eq_lem_4970 mvpoly_poly_eq_lem_1986 (fun i j => h.matrix_linear_eq_lem_6810 i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  have : Countable (MvPolynomial (tensorLiouvilleDef_74 g r M) F.AlgebraicNumbers) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨w₀, hw₀, gen⟩ := k.val_fld_6564 _ D (Set.range fun Q w => eval (co M (Φ w)) (map F.AlgebraicNumbers.subtype Q)) op
    (IsNormLePred22.isConnected ⟨0, z⟩) (Set.countable_range _) (by rintro _ ⟨Q, rfl⟩; exact matrix_linear_eq_lem_6810 _)
  have m₀ : Φ w₀ ∈ submoduleAbsDef 𝔥 T := im.le ⟨_, hw₀, rfl⟩
  have sub : submoduleAbsDef 𝔥 T ⊆ F.core_arithmetic_eq_lem_236 (absDef_574 g r) (co M) F.AlgebraicNumbers (Φ w₀) := fun x hx => ⟨hx.1, by
    rintro _ ⟨n, P, -, o, rfl⟩ e
    obtain ⟨Q, rfl⟩ := schemes_curves_iff_lem.1 o
    obtain ⟨w, hw, rfl⟩ := im.ge hx
    exact gen _ ⟨Q, rfl⟩ e w hw⟩
  have x0 := supp_abs_ne_lem b m₀.1
  refine ⟨r1, ⟨_, m₀, (r1 _ m₀).antisymm ?_, sub⟩, tensor_liouville_prop_of_cont_abs_lem G.f.val_fld_1230 (fun i => (cont_abs_ne_zero_lem_6 mvpoly_poly_eq_lem_1986 M i).mono fun _ h => h.1)
    (fun x h => supp_abs_ne_lem b h.1) fun x h => a.closed_eq_lem_28 (a.artin_galois_iff_lem_678.1 h) ▸ artin_galois_eq_lem_5126 g r M c 𝒯 hg 𝔥 x (a.artin_galois_iff_lem_678.1 h),
    fun x ⟨⟨U, hU, xU⟩, wittSubspaceDef_382⟩ hx => ?_⟩
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (supp_abs_ne_lem b a.1)
    obtain ⟨Ψ, ρ, IsCoreArithmeticExistsPred468, -, d, inj, mem⟩ := mvpolyPolyIdealDef_66 l mvpoly_poly_eq_lem_1986 b (a.matrix_linear_prop_lem_2132 l) hc rfl
    obtain ⟨j, hj⟩ := G.f.val_fld_4236 _ _ Ψ ρ IsCoreArithmeticExistsPred468 d inj
    refine ((k.hRK _ _ F.AlgebraicNumbers _ _ x0 x0).1 c₀ (tensor_liouville_ne_zero_lem_2 (sub (matrix_linear_mem_lem_1500 _ a.1)) hc).1 _).2
      ⟨j, ideal_iff_of_mvpoly_poly_lem_4.2 fun P o e => hj P fun w hw => ?_⟩
    obtain ⟨y, hy, e'⟩ := mem w hw
    rw [← e']
    exact tensor_liouville_eq_zero_of_mvpoly_poly_lem (sub hy.1) hy.2 j o e
  choose cc hcc using wittSubspaceDef_382
  obtain ⟨c₀, hc⟩ : ∃ c₀, x c₀ ≠ 0 := ⟨_, hcc none⟩
  let A := F.linear_recurrence_le_lem (co M) c₀ '' {y ∈ submoduleAbsDef 𝔥 T | co M y c₀ ≠ 0}
  have mv : ∀ P, P ∈ vanishingIdeal ℂ A ↔ ∀ y ∈ submoduleAbsDef 𝔥 T, co M y c₀ ≠ 0 → eval (F.linear_recurrence_le_lem (co M) c₀ y) P = 0 := fun P =>
    ⟨fun h y a b => h _ ⟨y, ⟨a, b⟩, rfl⟩, fun h _ ⟨y, a, e⟩ => e ▸ h y a.1 a.2⟩
  have matrixLinearDef_1552 : ∀ P ∈ vanishingIdeal ℂ A, eval (fun i => x i / x c₀) P = 0 := fun P h =>
    let ⟨n, Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := tensor_liouville_iff_of_mvpoly_poly_lem_8 P c₀
    (core_arithmetic_exists_lem_182 x).1 (hx n Q witt_subspace_eq_lem_336 fun y a => (core_arithmetic_exists_lem_182 _).2 ((mv P).1 h y a)) hc
  have pr : (vanishingIdeal ℂ A).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun h => by simpa using matrixLinearDef_1552 1 h, fun {P P'} h => by
    obtain ⟨n, Q, -, q⟩ := tensor_liouville_iff_of_mvpoly_poly_lem_8 P c₀
    obtain ⟨n', Q', -, q'⟩ := tensor_liouville_iff_of_mvpoly_poly_lem_8 P' c₀
    refine ((G.f.val_fld_3004 _ D _ op IsNormLePred22 (matrix_linear_eq_lem_6810 Q).differentiableOn).2 _ (matrix_linear_eq_lem_6810 Q').differentiableOn fun w hw => ?_).imp
      (fun e => (mv _).2 fun y a => ?_) fun e => (mv _).2 fun y a => ?_
    · rw [mul_eq_zero, q, q', ← imp_or]
      exact fun n => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((mv _).1 h _ (im.le ⟨w, hw, rfl⟩) n))
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q _).1 (e w hw)
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q' _).1 (e w hw)⟩
  have hh : ∀ y : tensorLiouvilleDef_74 g r M → ℂ, eval y ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) ≠ 0 ↔
      (∀ i ∈ U, y (none, i) ≠ 0) ∧ ∀ o, y (o, cc o) ≠ 0 := fun y => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]
  obtain ⟨y, hy, e⟩ := G.f.val_fld_3952 _ _ ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) (finrankDef_12 𝔥 T) A pr rfl
    (mvpoly_poly_ne_zero_lem_56 pr fun j => by
      by_contra! n
      have c0 : co M (Φ w₀) c₀ ≠ 0 := fun e => pr.1 ((Ideal.eq_top_iff_one _).2 ((mv 1).2 fun y a b =>
        ((tensor_liouville_ne_zero_lem_2 (sub a) b).1 e).elim))
      have := ((k.hRK _ _ F.AlgebraicNumbers _ _ x0 x0).1 c₀ c0 _).2 ⟨j, ideal_iff_of_mvpoly_poly_lem_4.2 fun P o e => by_contra fun p => n P p
        ((mv _).2 fun y a b => (eval_rename j (F.linear_recurrence_le_lem (co M) c₀ y) P).trans (tensor_liouville_eq_zero_of_mvpoly_poly_lem (sub a) b j o e))⟩
      have := r1 _ m₀
      omega)
    (fun y hy h0 => by
      obtain ⟨K, K1, K2, PolynomialRingsNs1298⟩ := local_compact_nhds ((MvPolynomial.continuous_eval _).continuousAt.eventually_ne h0)
      obtain ⟨K', s1, s2, witt_subspace_eq_lem_2272⟩ := b.proper K PolynomialRingsNs1298 fun y h =>
        ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 ((hh y).1 (K2 h)).1⟩, fun o => ⟨_, ((hh y).1 (K2 h)).2 o⟩⟩
      have : ∀ y, ∃ p, y ∈ K ∩ A → p ∈ K' ∧ p ∈ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T) ∧ ∀ i, co M p i = y i * co M p c₀ := fun y => by
        by_cases h : y ∈ K ∩ A
        swap
        · exact ⟨T, fun a => (h a).elim⟩
        obtain ⟨h, p, hp, rfl⟩ := h
        obtain ⟨γ, hγ, p', hp', rfl⟩ := witt_subspace_eq_lem_2272 p hp.1.1 (co M p c₀)⁻¹ (by
          convert h using 1; funext i; exact (div_eq_inv_mul _ _).symm)
        obtain ⟨s, s0, sum_eq_lem_1098⟩ := ((b.mem γ).1 hγ).2 p' (s1 hp')
        refine ⟨p', fun _ => ⟨hp', ⟨γ⁻¹, inv_mem hγ, _, hp.1, (matrix_linear_eq_lem_4446 G l (tensor_liouville_eq_lem_816 l hγ) (s1 hp')).symm⟩, fun i => ?_⟩⟩
        rw [F.linear_recurrence_le_lem, mvpoly_poly_iff_lem_160 ⟨s, s0, sum_eq_lem_1098⟩, div_mul_cancel₀ _ (right_ne_zero_of_mul (congrFun sum_eq_lem_1098 c₀ ▸ hp.2))]
      choose p hp using this
      have := mem_closure_iff_nhdsWithin_neBot.1 hy
      have u := Ultrafilter.of_le (𝓝[A] y)
      have ev := Eventually.mono (f := Ultrafilter.of (𝓝[A] y)) (p := (· ∈ K ∩ A))
        (u (inter_mem (nhdsWithin_le_nhds K1) self_mem_nhdsWithin)) hp
      obtain ⟨q, hq, t⟩ := s2.ultrafilter_le_nhds ((Ultrafilter.of (𝓝[A] y)).map p)
        (le_principal_iff.2 (ev.mono fun _ h => h.1))
      have prod_eq_of_matrix_sum_lem := fun i => (cont_abs_ne_zero_lem_6 mvpoly_poly_eq_lem_1986 M i q (s1 hq)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨t, ev.mono fun _ h => s1 h.1⟩)
      have e : ∀ i, co M q i = y i * co M q c₀ := fun i => tendsto_nhds_unique (prod_eq_of_matrix_sum_lem i)
        (((((continuous_apply i).tendsto y).mono_left (u.trans nhdsWithin_le_nhds)).mul (prod_eq_of_matrix_sum_lem c₀)).congr'
          (ev.mono fun _ h => (h.2.2 i).symm))
      have q0 : co M q c₀ ≠ 0 := fun n => supp_abs_ne_lem b (s1 hq) (funext fun i => by rw [e, n, mul_zero]; rfl)
      obtain ⟨γ, hγ, q', hq', rfl⟩ := (l.val_fld_1900 g r).2.2 _ 𝔥 T (fun γ => tensor_liouville_eq_lem_816 l) a q (s1 hq)
        (mem_closure_of_tendsto t (ev.mono fun _ h => h.2.1))
      obtain ⟨s, s0, sum_eq_lem_1098⟩ := ((b.mem γ).1 hγ).2 q' hq'.1
      exact ⟨q', ⟨hq', right_ne_zero_of_mul (congrFun sum_eq_lem_1098 c₀ ▸ q0)⟩, funext fun i => by
        rw [F.linear_recurrence_le_lem, ← mvpoly_poly_iff_lem_160 ⟨s, s0, sum_eq_lem_1098⟩, e i, mul_div_cancel_right₀ _ q0]⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩ -
      have := mvpolyPolyIdealDef_66 l mvpoly_poly_eq_lem_1986 b ((a.artin_galois_iff_lem_678.1 hy.1).matrix_linear_prop_lem_2132 l) hy.2 (a.submodule_mem_lem_382 l (a.artin_galois_iff_lem_678.1 hy.1))
      rwa [a.closed_eq_lem_28 (a.artin_galois_iff_lem_678.1 hy.1)] at this)
    _ matrixLinearDef_1552 ((hh _).2 ⟨fun i h => div_ne_zero (Finset.prod_ne_zero_iff.1 xU i h) hc, fun o => div_ne_zero (hcc o) hc⟩)
  refine ⟨y, hy.1, x c₀ / co M y c₀, div_ne_zero hc hy.2, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show co M y i / co M y c₀ = _ from congrFun e i, div_mul_cancel₀ _ hc]

include G l in
theorem tensor_liouville_exists_lem_92 : ∃ (𝔭 : Lie (g + r)) (T : ArtinGaloisNs1088 (g + r)), ConvexMeasureNs1540 𝔭 T ∧ submoduleAbsDef 𝔭 T = absDef_574 g r ∧ ∀ A, IsTensorLiouvilleExistsPred10 A → A ∈ 𝔭 := by
  obtain ⟨𝔭, hp, h⟩ := (l.val_fld_3830 g r).2.1
  obtain ⟨τ, hτ⟩ := (G.f.val_fld_574 g).2.2.2
  have m := ((l.val_fld_1226 g r).2.1 τ hτ 0 0 isSymm_zero).1
  exact ⟨𝔭, _, (h _ m).1, (h _ m).2.1, fun A => (hp A).2⟩

include G l in
theorem polynomial_rings_eq_lem_3536 (coreArithmeticDef_2492 : ConvexMeasureNs1604) (cl : CoreArithmeticNs2082) : ArtinGaloisStruct8 := by
  intro g r M c 𝒯 hg
  classical
  have b := coreArithmeticDef_2492 g r M c 𝒯 hg
  obtain ⟨𝔭, T, a, e, -⟩ := tensor_liouville_exists_lem_92 G l (g := g) (r := r)
  obtain ⟨-, -, d, im⟩ := cl g r M c 𝒯 hg 𝔭 T a
  rw [e] at d im
  refine ⟨⟨Finset.univ.filter fun V => ∀ x : tensorLiouvilleDef_74 g r M → ℂ, ∏ i ∈ V, x i ≠ 0 → MatrixLinearNs2764 𝒯 x, fun x h => supp_abs_ne_lem b h,
    fun x h => ⟨Finset.univ.filter fun i => co M x i ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun y hy => ?_⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩,
    fun x _ ⟨V, h1, h2⟩ => im x ((Finset.mem_filter.1 h1).2 x h2)⟩, d⟩
  have : ∀ i, co M x i ≠ 0 → y i ≠ 0 := fun i h =>
    Finset.prod_ne_zero_iff.1 hy i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  obtain ⟨⟨U, hU, h1⟩, h2⟩ := b.off x h
  exact ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun i h => this _ (Finset.prod_ne_zero_iff.1 h1 i h)⟩,
    fun o => (h2 o).imp fun _ => this _⟩

end OptimalSubvarieties.C
