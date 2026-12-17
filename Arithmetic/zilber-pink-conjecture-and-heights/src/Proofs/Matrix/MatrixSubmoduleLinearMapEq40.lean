import Proofs.Matrix.MatrixSubmoduleSubgroupEq7

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_3159
open Matrix MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv finrankDef_2 aux_sym_6058 aux_sym_3395 aux_decl_38 aux_sym_79 auxDef_501 auxDef_8790 AuxStruct76 aux_sym_5701 aux_sym_3254 AuxNs235 auxDef_9)
open Filter Topology Complex aux_sym_6671.L
variable {D : AuxStruct54} {C : D.AuxNs171} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {M p j : ℕ} {c y : aux_sym_3583 D.n ℝ} {V : ValuationSubring ℂ} {ξ : aux_sym_3583 D.n ℂ}

theorem aux_eq_lem_2655 (h : y ∈ D.X) : D.pm y * D.aux_sym_905 y = -I • D.pm y ∧ D.pm y * D.pm y = D.pm y := by
  have a : D.pm y * D.aux_sym_905 y = -I • D.pm y := by
    rw [AuxStruct54.pm, smul_mul_assoc, sub_mul, smul_mul_assoc, ← pow_succ, ← sq, show D.aux_sym_905 y ^ (2 + 1) = -D.aux_sym_905 y from complex_eq_lem_155 (connectedComponentIn_subset _ _ h)]
    match_scalars <;> ring_nf
    simp; norm_num
  refine ⟨a, ?_⟩
  nth_rw 2 [AuxStruct54.pm]
  rw [mul_smul_comm, mul_sub, mul_smul_comm, sq, ← mul_assoc, a, smul_mul_assoc, a]
  match_scalars; ring_nf; simp
theorem aux_lem_7877 {f : T.R} (d : T.aux_sym_235 j f) : D.aux_sym_8435 fun y => T.ev (o.sec y) f :=
  let ⟨_, a, b⟩ := T.aux_sym_10587 f
  let ⟨M, M0, h⟩ := (o.op _).1 a
  ((o.aux_sym_4243 M j _ M0).2 ⟨1, 1, fun _ => f, fun _ => ⟨d, fun a γ k e => b a (h a γ k e)⟩, by simp⟩).1.1
theorem aux_lem_16811 (u0 : aux_sym_7338) (G : AuxStruct77 m V p) {a I} (k : a ∈ m.χ) {γ : ℂ → T.X} (u : T.ev (γ 0) (aux_sym_260 m a I) ≠ 0)
    (h : ∀ j f, T.aux_sym_235 j f → DifferentiableAt ℂ (fun s => T.ev (γ s) f) 0) (z : ∀ b, deriv (fun s => T.ev (γ s) (m.z (I b))) 0 = 0) (f : T.R) :
    deriv (fun s => T.ev (γ s) f) 0 = 0 := by
  have d : ∀ f, DifferentiableAt ℂ (fun s => T.ev (γ s) f) 0 := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.aux_sym_8744 f
    simp only [map_sum]
    exact .fun_sum fun j _ => h j _ (a j)
  letI : Module T.R ℂ := Module.compHom ℂ (T.ev (γ 0) : T.R →+* ℂ)
  obtain ⟨N, z⟩ := (u0 T m V p G a k I ℂ).1 (AddMonoidHom.mk' (fun f => deriv (fun s => T.ev (γ s) f) 0) fun f g => by
      simp only [map_add, deriv_fun_add (d f) (d g)]) (fun f g => by
      show deriv _ _ = T.ev (γ 0) f * deriv _ _ + T.ev (γ 0) g * deriv _ _
      simp only [map_mul, deriv_fun_mul (d f) (d g)]; ring)
    (fun a => show deriv _ _ = 0 by simp only [AlgHom.commutes, deriv_const]) z f
  exact (mul_eq_zero.1 z).resolve_left fun t => u (pow_eq_zero_iff'.1 ((map_pow (T.ev (γ 0)) _ N).symm.trans t)).1
theorem aux_sym_7313 (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (is : Is o 1 C M m) {w} (a : D.AuxNs4853 w) {γ : ℂ → T.X} (e : ∀ᶠ t in 𝓝 0, o.pr (γ t) = w t)
    (h : ∀ i, HasDerivAt (fun s => T.ev (γ s) (m.z i)) 0 0) (i) : deriv (fun t => D.co D.y₀ (w t) i) 0 = 0 := by
  obtain ⟨n, ε, v, -⟩ := is.aux_sym_7313
  have B := (C.base M M0 aux_sym_7414).1
  obtain ⟨i₀, i0⟩ := aux_sym_1398 m (γ 0)
  have d := fun k => (complex_deriv_of_dist_lem_3 (B.aux_sym_5811 k).1 a.2.1 (aux_lem_11520 a)).hasDerivAt
  simp only [show ∀ y, aux_sym_79 (D' := D) 1 y = y from fun y => (congrArg (· *ᵥ y) aux_eq_lem_4667).trans (one_mulVec y), Fin.prod_univ_succ] at v
  have z : C.θ M (w 0) (ε i₀ 0) ≠ 0 := let ⟨_, v⟩ := v (γ 0); e.self_of_nhds ▸ left_ne_zero_of_mul (right_ne_zero_of_mul (v i₀ ▸ i0))
  refine B.aux_sym_8220 w a (deriv (fun t => C.θ M (w t) (ε i₀ 0)) 0 / C.θ M (w 0) (ε i₀ 0)) (fun k => ?_) i
  have q : (fun s => T.ev (γ s) (m.z i₀) * C.θ M (w s) k) =ᶠ[𝓝 0]
      fun s => T.ev (γ s) (m.z (ε.symm (Fin.cons k (Fin.tail (ε i₀))))) * C.θ M (w s) (ε i₀ 0) := e.mono fun s e => by
    obtain ⟨u, v⟩ := v (γ s)
    simp only [v, e, ε.apply_symm_apply, Fin.cons_zero, Fin.cons_succ, Fin.tail]; ring
  have q0 := q.self_of_nhds
  have := ((h i₀).fun_mul (d k)).unique (((h _).fun_mul (d _)).congr_of_eventuallyEq q)
  rw [div_mul_eq_mul_div, eq_div_iff z]
  refine mul_left_cancel₀ i0 ?_
  linear_combination C.θ M (w 0) (ε i₀ 0) * this - deriv (fun t => C.θ M (w t) (ε i₀ 0)) 0 * q0
variable (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238)
include ch aux_sym_1524
theorem aux_lem_13209 (h : y ∈ D.X) (k : c ∈ D.X) : N.AuxNs120 D (D.e2 (D.co y c)) := (aux_sym_1524 D).1 _ (((aux_sym_1524 D).2.2 _ h).2.1 _ (((ch D).1 _ h).2 c k).1)
theorem aux_sym_7565 (aux_sym_6407 : N.auxDef_13518) {y₁ y₂} (h₁ : y₁ ∈ D.X) (h₂ : y₂ ∈ D.X) (h : c ∈ D.X) : ∃ Ψ : aux_sym_3583 D.n ℂ → aux_sym_3583 D.n ℂ, ∀ᶠ ξ in 𝓝 (D.co y₁ c),
    DifferentiableAt ℂ Ψ ξ ∧ ∀ x ∈ D.X, D.co y₁ x = ξ → D.co y₂ x = Ψ ξ := by
  have k := ((ch D).1 _ h₁).2
  have u := fun x => aux_lem_13209 ch aux_sym_1524 (c := x) h₁
  obtain ⟨Φ, aux_sym_5420, -, ev⟩ := aux_sym_6407 D _ h₂ _ h
  have i := mul_nonsing_inv _ (u _ h).1
  have i' := aux_sym_10576.aux_decl_130 (u _ h).2 i
  generalize (D.e2 (D.co y₁ c))⁻¹ = B at i i'
  have d : Differentiable ℂ fun ξ i j => (D.e2 ξ * B) i j := differentiable_pi.2 fun i => differentiable_pi.2 fun j => by
    simp only [AuxStruct54.e2, ad, sq, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  refine ⟨Φ ∘ fun ξ i j => (D.e2 ξ * B) i j, ((d.continuous.tendsto _).eventually (Eq.mpr (congrArg (Filter.Eventually _ <| 𝓝 ·) i)
    (aux_sym_5420.eventually_analyticAt.and (ev _ self_mem_nhdsWithin)))).mono fun ξ e => ⟨e.1.differentiableAt.comp ξ (d ξ), ?_⟩⟩
  rintro x b rfl
  have g : N.AuxNs120 D (D.e2 (D.co y₁ x) * B) := ⟨det_mul _ B ▸ (u _ b).1.mul (isUnit_det_of_left_inverse i), aux_sym_10576.mul (u _ b).2 i'⟩
  obtain ⟨y, -, e1, e2⟩ := e.2 g
  exact (congrArg _ ((((aux_sym_1524 D).2.2 _ h).2.2.2 _ y g e1).1 x (((((aux_sym_1524 D).2.2 _ h₁).2.2.2 _ _ (u _ h) (k _ h).2.1).2.1 _ _ g).2 (by
    rw [mul_assoc, mul_eq_one_comm.1 i, mul_one]; exact (k _ b).2.1)))).trans e2
theorem aux_sym_215 (aux_sym_6407 : N.auxDef_13518) (h : c ∈ D.X) : ∃ Λ : aux_sym_3583 D.n ℂ →L[ℂ] aux_sym_3583 D.n ℂ, ∀ ξ, D.pm c *ᵥ ξ = ξ → ξ ≠ 0 → Λ ξ ≠ 0 ∧ ∃ (r : ℂ) (w : _), r ≠ 0 ∧ D.AuxNs4853 w ∧
    w 0 = c ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, D.co c (w t) = (t * r) • ξ) ∧ HasDerivAt (fun t => D.co D.y₀ (w t)) (r • Λ ξ) 0 := by
  have m0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have c0 : D.co c c = 0 := by simp [AuxStruct54.co, AuxStruct54.pm, AuxStruct54.aux_sym_905, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, aux_sym_6513]
  obtain ⟨Ψ, a⟩ := aux_sym_7565 ch aux_sym_1524 aux_sym_6407 h m0 h
  obtain ⟨h_step_17131, a'⟩ := aux_sym_7565 ch aux_sym_1524 aux_sym_6407 m0 h h
  have k := ((ch D).1 _ h).2
  have n := (k c h).2.2.2 _ self_mem_nhdsWithin
  rw [c0] at a n
  refine ⟨fderiv ℂ Ψ 0, fun ξ e z => ?_⟩
  have l : Tendsto (fun t : ℂ => t • ξ) (𝓝 0) (𝓝 0) := (continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℂ ξ)
  obtain ⟨r, aux_sym_6612, b⟩ := Metric.eventually_nhds_iff_ball.1 ((l.eventually a).and ((tendsto_nhdsWithin_iff.2 ⟨l, .of_forall fun t =>
    show D.pm c *ᵥ t • ξ = t • ξ by rw [mulVec_smul, e]⟩).eventually n))
  replace b := fun t (u : t ∈ Metric.ball (0 : ℂ) 1) => b (t * r) (by simpa [abs_of_pos aux_sym_6612, aux_sym_6612] using u)
  choose! w aux_sym_3055 aux_sym_2416 using fun t u => (b t u).2
  have o := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have B := Metric.ball_mem_nhds (0 : ℂ) one_pos
  have r1 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 aux_sym_6612.ne'
  have aux_sym_6643 : w 0 = c := (((aux_sym_1524 D).2.2 _ h).2.2.2 _ c (aux_lem_13209 ch aux_sym_1524 h h) (k c h).2.1).1 _ (by
    rw [c0.trans ((aux_sym_2416 0 o).trans (by simp)).symm]; exact (k _ (aux_sym_3055 0 o)).2.1)
  have s : ∀ t : ℂ, HasDerivAt (fun t : ℂ => (t * r) • ξ) ((r : ℂ) • ξ) t := fun t => (hasDerivAt_mul_const (r : ℂ)).smul_const ξ
  have q : ∀ t ∈ Metric.ball (0 : ℂ) 1, D.co D.y₀ (w t) = Ψ ((t * r) • ξ) := fun t u => (b t u).1.2 _ (aux_sym_3055 t u) (aux_sym_2416 t u)
  have d : HasDerivAt (fun t => D.co D.y₀ (w t)) ((r : ℂ) • fderiv ℂ Ψ 0 ξ) 0 := by
    simpa using ((b 0 o).1.1.hasFDerivAt.comp_hasDerivAt 0 (s 0)).congr_of_eventuallyEq (mem_of_superset B q)
  refine ⟨fun t => smul_ne_zero r1 z ?_, r, w, r1, ⟨differentiableOn_pi.1 fun t u =>
    (((b t u).1.1.comp t (s t).differentiableAt).differentiableWithinAt).congr q (q t u), aux_sym_3055, 1 / 2, by norm_num, fun t =>
    smul_ne_zero (mul_ne_zero (by norm_num) r1) z ((aux_sym_2416 (1 / 2) (by norm_num)).symm.trans (by rw [t, aux_sym_6643, c0]))⟩, aux_sym_6643, aux_sym_2416, d⟩
  rw [← aux_sym_6643] at a'
  refine ((s 0).unique ((a'.self_of_nhds.1.hasFDerivAt.comp_hasDerivAt 0 d).congr_of_eventuallyEq ?_)).trans (by simp [t])
  filter_upwards [d.continuousAt.tendsto.eventually a', B] with t u v
  exact (aux_sym_2416 t v).symm.trans (aux_sym_6643 ▸ u.2 _ (aux_sym_3055 t v) rfl)

theorem aux_lem_16892 (aux_sym_6407 : N.auxDef_13518) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_3437 : aux_sym_7922.auxDef_5076) (u0 : aux_sym_7338) : submoduleComplexIUnionDef := by
  intro D C M T o m M0 aux_sym_7414 is c 𝔱 aux_sym_8675 a k J u
  have h := aux_sym_8675.1.1
  obtain ⟨p, V, G, -⟩ := exists_of_complex_lem_35 (aux_sym_3437 T m o.can.1) (aux_sym_3437 T m o.can.1)
  obtain ⟨Λ, hΛ⟩ := aux_sym_215 ch aux_sym_1524 aux_sym_6407 h
  choose φ h_step_7997 h_step_48764 using fun i => aux_lem_7877 (o := o) (m.aux_sym_7014 i)
  have B := Metric.ball_mem_nhds (0 : ℂ) one_pos
  obtain ⟨d, hd⟩ : ∃ d : aux_sym_3583 D.n ℂ →ₗ[ℂ] Fin (T.n + 1) → ℂ, ∀ w (r : ℂ) ξ, D.AuxNs4853 w → w 0 = c → HasDerivAt (fun t => D.co D.y₀ (w t)) (r • Λ ξ) 0 →
      ∀ b, HasDerivAt (fun t => T.ev (o.sec (w t)) (m.z (J b))) (r * d ξ b) 0 :=
    ⟨LinearMap.pi fun b => (fderivWithin ℂ (φ (J b)) (D.co D.y₀ '' D.X) (D.co D.y₀ c)).toLinearMap ∘ₗ Λ.toLinearMap, by
      rintro w r ξ a rfl e b
      simpa using (((h_step_7997 (J b) _ ⟨_, h, rfl⟩).hasFDerivWithinAt.comp_hasDerivWithinAt 0 (e.hasDerivWithinAt (s := Metric.ball 0 1)) fun t u =>
        Set.mem_image_of_mem _ (a.2.1 t u)).hasDerivAt B).congr_of_eventuallyEq (mem_of_superset B fun t u => h_step_48764 _ _ (a.2.1 t u))⟩
  have pp : ∀ η, D.pm c *ᵥ D.pm c *ᵥ η = D.pm c *ᵥ η := fun η => by rw [mulVec_mulVec, (aux_eq_lem_2655 h).2]
  generalize hW : Submodule.span ℂ (⋃ U, ⋃ _ : finrankDef_2 c 𝔱 U, aux_sym_7815 c o m J U) = W
  have aux_sym_4170 : ∀ U, finrankDef_2 c 𝔱 U → ∀ ξ ∈ aux_sym_7815 c o m J U, ξ ∈ W := fun U k ξ e => hW ▸ Submodule.subset_span (Set.mem_iUnion₂.2 ⟨U, k, e⟩)
  have aux_sym_10278 : ∀ x, d (D.pm c *ᵥ aux_sym_135 (ad D.L ℝ c *ᵥ x)) ∈ W := fun x => aux_sym_8675.2.2.trans (iSup₂_le (a := (W.restrictScalars ℝ).comap
      ((d ∘ₗ (D.pm c).mulVecLin).restrictScalars ℝ ∘ₗ ofRealAm.toLinearMap.compLeft _)) fun U k x b => show d (D.pm c *ᵥ aux_sym_135 x) ∈ W by
    by_cases z : D.pm c *ᵥ aux_sym_135 x = 0
    · rw [z, map_zero]; exact zero_mem _
    obtain ⟨-, r, w, aux_sym_6612, a, aux_sym_6643, e, e'⟩ := hΛ _ (pp _) z
    have s : ∀ x ∈ aux_sym_4713 U, aux_sym_135 x ∈ aux_sym_13 U := fun x m => aux_lem_3956.2 fun φ => aux_lem_33201.1 m (φ.comp (ofRealAm.toLinearMap.restrictScalars ℚ))
    have n := aux_sym_10238 k.1.1.2.2
    refine (W.smul_mem_iff aux_sym_6612).1 (aux_sym_4170 U k _ (.inr ⟨w, a, aux_sym_6643, fun t v => ((aux_sym_10256 D U c k.1.1).2.2.2.2.2.1 _ (a.2.1 t v)).2
      (e t v ▸ Submodule.smul_mem _ _ ⟨?_, _, rfl⟩), funext fun b => (hd w r _ a aux_sym_6643 e' b).deriv.symm⟩))
    simp only [AuxStruct54.pm, AuxStruct54.aux_sym_905, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, complex_eq_lem_106, ← eq_of_matrix_lem_759]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (s _ (n _ b))) (s _ (n _ (n _ b))))) ⟨x, rfl⟩
  have aux_sym_4826 : ∀ y ∈ D.X, D.aux_sym_5787 ⊤ y := fun y h => ⟨h, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩
  let E := (LinearMap.toSpanSingleton ℂ _ fun b => T.ev (o.sec c) (m.z (J b))).coprod (d ∘ₗ (D.slice ⊤ c).subtype)
  have : Function.Surjective E := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Module.finrank_prod, (aux_sym_10256 D ⊤ c (aux_sym_4826 c h)).2.2.2.2.2.2.1, ((aux_sym_5791 D ⊤ _ (aux_sym_4826 _ (mem_connectedComponentIn D.mem))).1 c ⟨h, aux_lem_29828⟩).2, AuxStruct54.aux_sym_5355,
      show aux_sym_4713 ⊤ = ⊤ from eq_top_iff.2 fun _ _ => aux_lem_29828, top_inf_eq, Module.finrank_self, Module.finrank_fin_fun, add_comm, o.can.2]; rfl)).1
    ((injective_iff_map_eq_zero E).2 (by
      rintro ⟨s, _, q, η, rfl⟩ e
      replace e : ∀ b, s * T.ev (o.sec c) (m.z (J b)) + d (D.pm c *ᵥ η) b = 0 := congrFun e
      have z : D.pm c *ᵥ η = 0 := by_contra fun z => by
        obtain ⟨n, r, w, aux_sym_6612, a, rfl, -, e'⟩ := hΛ _ (pp _) z
        have x := (hasDerivAt_mul_const (x := 0) (r * s)).cexp
        have dg : ∀ j f, T.aux_sym_235 j f → DifferentiableAt ℂ (fun t => T.ev (Units.mk0 _ (exp_ne_zero (t * (r * s))) • o.sec (w t)) f) 0 := fun j f g => by
          simp only [show ∀ s y, T.ev (s • y) f = _ from g]
          exact (x.differentiableAt.fun_pow j).fun_mul (complex_deriv_of_dist_lem_3 (aux_lem_7877 g) a.2.1 (aux_lem_11520 a))
        have := aux_lem_16811 u0 G k (I := J) (by simpa using u) dg fun b => by
          simp only [aux_sym_4673]
          exact (x.fun_mul (hd w r _ a rfl e' b)).deriv.trans (by simp; linear_combination r * e b)
        exact smul_ne_zero aux_sym_6612 n (funext fun i => (hasDerivAt_pi.1 e' i).deriv.symm.trans (aux_sym_7313 M0 aux_sym_7414 is a
          (mem_of_superset B fun t v => (eq_of_complex_lem_887 _ _).trans (o.sc _ (a.2.1 t v)).1) (fun i => this _ ▸ (dg 1 _ (m.aux_sym_7014 i)).hasDerivAt) i))
      refine Prod.ext ((mul_eq_zero.1 (by simpa [z] using e 0)).resolve_right fun t => u (by simp [aux_sym_260, t])) (Subtype.ext z)))
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨⟨s, _, q, η, rfl⟩, rfl⟩ := this v
  refine add_mem (W.smul_mem s (aux_sym_4170 ⊥ ⟨⟨⟨h, fun _ _ _ b => ?_, fun _ b => ?_⟩, fun _ _ _ => bot_le⟩, fun _ _ _ b => ?_, by simp, fun _ b _ => b⟩ _
    (.inl rfl))) (show d (D.pm c *ᵥ η) ∈ W from ?_)
  · rw [b, mulVec_zero]; exact zero_mem _
  · rw [b, show aux_sym_8218 (0 : aux_sym_3583 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]; exact zero_mem _
  · rw [b, mulVec_zero]; exact zero_mem _
  simp only [eq_of_matrix_lem_759, ← complex_eq_lem_106, mulVec_mulVec, show D.pm c * ad D.L ℂ (aux_sym_135 c) = _ from (aux_eq_lem_2655 h).1, smul_mulVec, map_smul,
    W.smul_mem_iff (neg_ne_zero.2 I_ne_zero)] at aux_sym_10278
  rw [show η = aux_sym_135 (re ∘ η) + I • aux_sym_135 (im ∘ η) from funext fun i => (re_add_im (η i)).symm.trans (congrArg _ (mul_comm _ _)), mulVec_add,
    mulVec_smul, map_add, map_smul]
  exact add_mem (aux_sym_10278 _) (W.smul_mem _ (aux_sym_10278 _))

end aux_sym_6671.aux_sym_3000.aux_sym_3159
