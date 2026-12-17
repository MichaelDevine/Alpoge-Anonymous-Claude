import Proofs.MvPolynomial.MvpolyMatrixDet245
import Proofs.Matrix.MatrixComplexEventuallyNeZero
import Proofs.Matrix.MatrixComplexAnalytic15
import Proofs.IntermediateField.IntermediateFieldMatrixDetEq7
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxNs2151
open Filter Topology
open scoped ContDiff
section
variable {E W A Γ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W] [NormedAddCommGroup A] [NormedSpace ℂ A]

theorem aux_lem_32772 {Ψ : E → W} {v : E} (a : AnalyticAt ℂ Ψ v) (i : Function.Injective (fderiv ℂ Ψ v)) :
    ∃ l : W → E, AnalyticAt ℂ l (Ψ v) ∧ ∀ᶠ x in 𝓝 v, l (Ψ x) = x := by
  haveI := FiniteDimensional.complete ℂ E
  obtain ⟨L, hL⟩ := (fderiv ℂ Ψ v).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  let L' := LinearMap.toContinuousLinearMap L
  have c : ContDiffAt ℂ ω (L' ∘ Ψ) v := ((L'.analyticAt _).comp a).contDiffAt
  have d : HasFDerivAt (L' ∘ Ψ) ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) v :=
    (L'.hasFDerivAt.comp v a.differentiableAt.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun x => LinearMap.congr_fun hL x)
  have n : (ω : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨c.localInverse d n ∘ L', AnalyticAt.comp (c.to_localInverse d n).analyticAt (L'.analyticAt _),
    (c.hasStrictFDerivAt' d n).eventually_left_inverse⟩

structure aux_sym_8690 (U : Set E) (Ψ : E → W) (ac : Γ → E → E) : Prop where
  op : IsOpen U
  aux_sym_5420 : ∀ v ∈ U, AnalyticAt ℂ Ψ v ∧ Function.Injective (fderiv ℂ Ψ v)
  mv : ∀ γ, ∀ v ∈ U, ac γ v ∈ U ∧ AnalyticAt ℂ (ac γ) v ∧ Ψ (ac γ v) = Ψ v
  tr : ∀ v ∈ U, ∀ v' ∈ U, Ψ v = Ψ v' → ∃! γ, ac γ v = v'
  om : ∀ v ∈ U, ∀ N ∈ 𝓝 v, Ψ '' N ∈ 𝓝[Ψ '' U] (Ψ v)
def AuxStruct77 (U : Set E) (Ψ : E → W) (h : A → W) (x : A) (s : A → E) : Prop :=
  AnalyticAt ℂ s x ∧ s x ∈ U ∧ ∀ᶠ z in 𝓝 x, Ψ (s z) = h z
variable {U : Set E} {Ψ : E → W} {ac : Γ → E → E} {h : A → W} {x : A} {s s' : A → E} {S : Set A}

theorem aux_sym_8690.aux_sym_1952 (c : aux_sym_8690 U Ψ ac) (a : AuxStruct77 U Ψ h x s) (b : AuxStruct77 U Ψ h x s') (e : s x = s' x) : s =ᶠ[𝓝 x] s' := by
  obtain ⟨l, -, k⟩ := aux_lem_32772 (c.aux_sym_5420 _ a.2.1).1 (c.aux_sym_5420 _ a.2.1).2
  filter_upwards [a.1.continuousAt.eventually k, b.1.continuousAt.eventually (e ▸ k), a.2.2, b.2.2] with z aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236
  rw [← aux_sym_5336, ← aux_sym_5555, aux_sym_3657, aux_sym_9236]
theorem aux_sym_8690.ev (c : aux_sym_8690 U Ψ ac) (a : AuxStruct77 U Ψ h x s) : ∀ᶠ z in 𝓝 x, AuxStruct77 U Ψ h z s := by
  haveI := FiniteDimensional.complete ℂ E
  exact a.1.eventually_analyticAt.and ((a.1.continuousAt.eventually (c.op.eventually_mem a.2.1)).and a.2.2.eventually_nhds)
theorem aux_sym_8690.aux_sym_1573 (c : aux_sym_8690 U Ψ ac) (a : AuxStruct77 U Ψ h x s) (γ : Γ) : AuxStruct77 U Ψ h x (ac γ ∘ s) :=
  ⟨(c.mv γ _ a.2.1).2.1.comp a.1, (c.mv γ _ a.2.1).1, (c.ev a).mono fun _ k => (c.mv γ _ k.2.1).2.2.trans k.2.2.self_of_nhds⟩
theorem aux_sym_8690.ex (c : aux_sym_8690 U Ψ ac) (a : AnalyticAt ℂ h x) (m : ∀ᶠ z in 𝓝 x, h z ∈ Ψ '' U) {v : E} (u : v ∈ U) (e : Ψ v = h x) :
    ∃ s, AuxStruct77 U Ψ h x s ∧ s x = v := by
  obtain ⟨l, p, k⟩ := aux_lem_32772 (c.aux_sym_5420 _ u).1 (c.aux_sym_5420 _ u).2
  have q : (l ∘ h) x = v := (congrArg l e.symm).trans k.self_of_nhds
  have t : Tendsto h (𝓝 x) (𝓝[Ψ '' U] (Ψ v)) := tendsto_nhdsWithin_iff.2 ⟨e ▸ a.continuousAt, m⟩
  refine ⟨l ∘ h, ⟨p.comp_of_eq a e.symm, q ▸ u, (t.eventually_mem (c.om v u _ k)).mono ?_⟩, q⟩
  rintro z ⟨w, aux_sym_3055, aux_sym_2416⟩
  exact (congrArg Ψ ((congrArg l aux_sym_2416.symm).trans aux_sym_3055)).trans aux_sym_2416

theorem aux_sym_8690.lift [NormedSpace ℝ A] (c : aux_sym_8690 U Ψ ac) (o : IsOpen S) (aux_sym_822 : Convex ℝ S) (a : AnalyticOnNhd ℂ h S) (m : Set.MapsTo h S (Ψ '' U))
    (hx : x ∈ S) {v : E} (u : v ∈ U) (e : Ψ v = h x) : ∃ s, s x = v ∧ ∀ z ∈ S, AuxStruct77 U Ψ h z s := by
  haveI := aux_sym_822.contractibleSpace ⟨x, hx⟩
  haveI := o.locallyPathConnectedSpace
  haveI : Nonempty Γ := ⟨(c.tr v u v u rfl).choose⟩
  have ex := fun z (hz : z ∈ S) => @aux_sym_8690.ex E W A Γ _ _ _ _ _ _ _ _ U Ψ ac h z c (a z hz) ((o.eventually_mem hz).mono m)
  obtain ⟨s₀, aux_sym_6713, e0⟩ := ex x hx u e
  obtain ⟨s, s1, s2⟩ := aux_sym_6671.aux_sym_2962.Ab.mono (S := S) (AuxStruct77 := AuxStruct77 U Ψ h) (B := Γ) (fun z hz g g' p q => by
      rw [o.nhdsWithin_eq hz] at q
      exact ⟨p.1.congr q, q.self_of_nhds ▸ p.2.1, (p.2.2.and q).mono fun _ k => k.2 ▸ k.1⟩)
    (fun z hz => by
      obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := m hz
      obtain ⟨t, t1, -⟩ := ex z hz aux_sym_3055 aux_sym_2416
      refine ⟨fun γ => ac γ ∘ t, ((eventually_nhdsWithin_of_eventually_nhds (c.ev t1)).and eventually_mem_nhdsWithin).mono
        fun y k => ⟨c.aux_sym_1573 k.1, fun g p => ?_⟩⟩
      rw [o.nhdsWithin_eq k.2]
      obtain ⟨γ, r1, r2⟩ := c.tr _ k.1.2.1 _ p.2.1 (k.1.2.2.self_of_nhds.trans p.2.2.self_of_nhds.symm)
      exact ⟨γ, c.aux_sym_1952 (c.aux_sym_1573 k.1 γ) p r1, fun δ q => r2 δ q.self_of_nhds⟩) hx aux_sym_6713
  exact ⟨s, (s1.self_of_nhdsWithin hx).symm.trans e0, s2⟩
theorem aux_sym_8690.aux_lem_510 (c : aux_sym_8690 U Ψ ac) (aux_sym_822 : IsPreconnected S) (a : ∀ z ∈ S, AuxStruct77 U Ψ h z s) (b : ∀ z ∈ S, AuxStruct77 U Ψ h z s') (hx : x ∈ S)
    (e : s x = s' x) : Set.EqOn s s' S :=
  AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z m => (a z m).1) (fun z m => (b z m).1) aux_sym_822 hx (c.aux_sym_1952 (a x hx) (b x hx) e)
end

open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix Complex
open aux_sym_6671.aux_sym_2962.Ab (aux_lem_29810 aux_sym_9192)
open aux_sym_6671.aux_sym_122 (aux_sym_10662 aux_sym_324 aux_sym_7798)
variable {D : AuxStruct54} (K : aux_sym_298.AuxStruct68 D) {M : ℕ} {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {y : aux_sym_3583 D.n ℝ}
  {s b r : ℕ} {ζ : V s} {O : Set (aux_sym_3583 D.n ℝ)} {ψ : aux_sym_3583 D.n ℝ → V r}

theorem aux_sym_8220 (B : D.Base M θ 𝒯) (hy : y ∈ D.X) (a : ∀ i, AnalyticAt ℂ (fun v => θ (K.pt v) i) (K.cd y)) {v : Fin K.N → ℂ} {s : ℂ}
    (h : ∀ i, s * θ y i + fderiv ℂ (fun v => θ (K.pt v) i) (K.cd y) v = 0) : v = 0 := by_contra fun n => by
  obtain ⟨a1, a2, -⟩ := K.bij.2 y hy
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 ((Continuous.tendsto' (f := fun t : ℂ => K.cd y + t • v)
    (by fun_prop) 0 _ (by simp)).eventually (K.op.1.eventually_mem a1))
  have e0 : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 ε0.ne'
  have m : ∀ t ∈ Metric.ball (0 : ℂ) 1, K.cd y + t • (ε : ℂ) • v ∈ K.Ω := fun t u => smul_smul t (ε : ℂ) v ▸ hε _ (by
    simpa [abs_of_pos ε0, ε0] using u)
  have c : ∀ i, ∀ t ∈ Metric.ball (0 : ℂ) 1, D.co D.y₀ (K.pt (K.cd y + t • (ε : ℂ) • v)) i =
      (K.B *ᵥ K.cd y) i + t * (K.B *ᵥ (ε : ℂ) • v) i := fun i t u => by
    rw [← (K.bij.2 _ (K.bij.1 _ (m t u)).1).2.2, (K.bij.1 _ (m t u)).2, mulVec_add, mulVec_smul]
    rfl
  have z : K.cd y = K.cd y + (0 : ℂ) • (ε : ℂ) • v := by simp
  have := B.aux_sym_8220 (fun t => K.pt (K.cd y + t • (ε : ℂ) • v)) ⟨fun i => DifferentiableOn.congr (by fun_prop) (c i),
    fun t u => (K.bij.1 _ (m t u)).1, 2⁻¹, by norm_num, fun e => by
      have := ((K.bij.1 _ (m 2⁻¹ (by norm_num))).2.symm.trans (congrArg K.cd e)).trans (K.bij.1 _ (m 0 (by norm_num))).2
      simp [ε0.ne', n] at this⟩ (-(ε * s)) fun i => by
    refine ((a i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (((hasDerivAt_id (0 : ℂ)).smul_const ((ε : ℂ) • v)).const_add _) z).deriv.trans ?_
    simp only [← z, a2, one_smul, map_smul, smul_eq_mul]
    linear_combination ε * h i
  refine smul_ne_zero e0 n (K.op.2.2.2.1 (funext fun i => ?_))
  rw [mulVec_zero]
  exact ((((hasDerivAt_id (0 : ℂ)).mul_const _).const_add _).congr_of_eventuallyEq (Eventually.mono
    (Metric.ball_mem_nhds 0 one_pos) (c i))).deriv.trans (one_mul _) |>.symm.trans (this i)

theorem aux_sym_187 {u w : κ → ℂ} (hu : u ≠ 0) (hw : w ≠ 0) (h : ∀ i j, u i * w j = u j * w i) : aux_sym_9078.aux_sym_5591 u w := by
  obtain ⟨j, n⟩ := Function.ne_iff.1 hu
  have n : u j ≠ 0 := n
  have e : w = (w j / u j) • u := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n]; linear_combination h j i
  exact ⟨_, fun z => hw (by rw [e, z, zero_smul]), e⟩
theorem aux_decl_416 {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 M) : auxDef_4889 D.L D.y₀ γ := (((L.aux_lem_8125 D M).1 γ).1 h).1
theorem aux_sym_1952 (c2 : F.aux_sym_2246) (h3 : 3 ∣ M) {γ δ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 M) (h' : δ ∈ D.aux_sym_5807 M) (hy : y ∈ D.X) (e : aux_sym_47 γ y = aux_sym_47 δ y) :
    γ = δ := inv_mul_eq_one.1 (aux_sym_2962.AuxNs5054.aux_decl_202 c2 (aux_sym_2962.AuxNs3862.aux_sym_10111 h3 (mul_mem (inv_mem h) h')) hy (by
      rw [aux_sym_10662, ← e, ← aux_sym_10662, inv_mul_cancel, aux_sym_324]))

theorem aux_sym_10587 (cl : IsClosed D.X) (B : D.Base M θ 𝒯) (aux_sym_1771 : ∀ i, ContinuousOn (θ · i) D.X) (h : aux_sym_8442 D M θ ζ b O ψ) (hy : y ∈ O)
    {N : Set (aux_sym_3583 D.n ℝ)} (hN : N ∈ 𝓝[D.X] y) : ψ '' (N ∩ O) ∈ 𝓝[ψ '' O] (ψ y) := by
  have ex : ∀ p ∈ ψ '' O, ∃ x ∈ O, ψ x = p ∧ ‖x‖ ≤ aux_sym_9569 b ‖p‖ := by
    rintro _ ⟨x, m, rfl⟩
    obtain ⟨γ, g1, g2⟩ := h.aux_sym_3679 x m
    exact ⟨_, (h.inv γ g1 x m).1, (h.inv γ g1 x m).2, g2⟩
  choose! σ s1 s2 aux_sym_7098 using ex
  obtain ⟨ι, aux_sym_5344⟩ := h.aux_sym_5344
  refine Filter.mem_iff_ultrafilter.2 fun 𝒰 u => ?_
  have u1 : ∀ᶠ p in 𝒰, p ∈ ψ '' O := u self_mem_nhdsWithin
  have aux_sym_8753 : Tendsto (fun p => p) 𝒰 (𝓝 (ψ y)) := u.trans nhdsWithin_le_nhds
  have aux_sym_10939 : ∀ᶠ p in 𝒰, σ p ∈ D.X := u1.mono fun p m => (h.op.2 _ (s1 p m)).1
  have u4 : ∀ᶠ p : V r in 𝒰, aux_sym_9569 b ‖p‖ < aux_sym_9569 b ‖ψ y‖ + 1 := aux_sym_8753.eventually
    ((show Continuous fun p : V r => aux_sym_9569 b ‖p‖ by unfold aux_sym_9569; fun_prop).continuousAt.eventually (gt_mem_nhds (lt_add_one _)))
  obtain ⟨x, ⟨-, hx⟩, t⟩ := ((isCompact_closedBall (0 : aux_sym_3583 D.n ℝ) (aux_sym_9569 b ‖ψ y‖ + 1)).inter_right cl).ultrafilter_le_nhds (𝒰.map σ)
    (le_principal_iff.2 (show ∀ᶠ p in 𝒰, σ p ∈ _ from ((u1.and aux_sym_10939).and u4).mono fun p m =>
      ⟨mem_closedBall_zero_iff.2 ((aux_sym_7098 p m.1.1).trans m.2.le), m.1.2⟩))
  have t0 : Tendsto σ 𝒰 (𝓝 x) := t
  have t1 : ∀ i j, Tendsto (fun p => θ (σ p) i * p (ι j)) 𝒰 (𝓝 (θ x i * ψ y (ι j))) := fun i j =>
    ((aux_sym_1771 i x hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t0, aux_sym_10939⟩)).mul (((continuous_apply _).tendsto _).comp aux_sym_8753)
  obtain ⟨c, -, hc⟩ := aux_sym_5344 y hy
  have aux_sym_4298 := (h.op.2 y hy).1
  obtain ⟨γ, g1, g2⟩ := (B.sep x hx y aux_sym_4298).1 (aux_sym_187 (B.model.ne x hx) (B.model.ne y aux_sym_4298) fun i j => by
    have := tendsto_nhds_unique_of_eventuallyEq (t1 i j) (t1 j i) (u1.mono fun p m => by
      obtain ⟨c', -, e⟩ := aux_sym_5344 _ (s1 p m)
      simp only [e, s2 p m]; ring)
    rw [hc, hc]; linear_combination c * this)
  have t2 : Tendsto (fun p => aux_sym_47 γ (σ p)) 𝒰 (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2 ⟨g2 ▸
    ((continuous_const.matrix_mulVec continuous_id).tendsto x).comp t0, aux_sym_10939.mono fun p m => aux_sym_7798 (aux_decl_416 g1) m⟩
  exact ((t2.eventually_mem hN).and u1).mono fun p m =>
    ⟨_, ⟨m.1, (h.inv γ g1 _ (s1 p m.2)).1⟩, (h.inv γ g1 _ (s1 p m.2)).2.trans (s2 p m.2)⟩

theorem aux_sym_3836 (c2 : F.aux_sym_2246) (it : aux_sym_2962.auxDef_4442) (cl : IsClosed D.X) (h3 : 3 ∣ M) (B : D.Base M θ 𝒯) (h : aux_sym_8442 D M θ ζ b O ψ) :
    aux_sym_8690 {v ∈ K.Ω | K.pt v ∈ O} (ψ ∘ K.pt) fun (γ : D.aux_sym_5807 M) v => K.cd (aux_sym_47 γ.1 (K.pt v)) := by
  have hl := fun i => (it D _).1.1 (B.aux_sym_5811 i).1
  have ev : ∀ v ∈ K.Ω, K.pt v ∈ O → ∀ᶠ w in 𝓝 v, K.pt w ∈ O := fun v m m' =>
    (K.bij.1 v m).2 ▸ (aux_lem_29810 K (K.bij.1 v m).1).1 (h.op.2 _ m').2.1
  have pc : ∀ (γ : D.aux_sym_5807 M), ∀ v ∈ K.Ω, K.pt (K.cd (aux_sym_47 γ.1 (K.pt v))) = aux_sym_47 γ.1 (K.pt v) := fun γ v m =>
    (K.bij.2 _ (aux_sym_7798 (aux_decl_416 γ.2) (K.bij.1 v m).1)).2.1
  obtain ⟨ι, aux_sym_5344⟩ := h.aux_sym_5344
  refine ⟨isOpen_iff_mem_nhds.2 fun v m => (K.op.1.eventually_mem m.1).and (ev v m.1 m.2), fun v m => ?_,
    fun γ v m => ⟨⟨(K.bij.2 _ (aux_sym_7798 (aux_decl_416 γ.2) (K.bij.1 v m.1).1)).1, (pc γ v m.1).symm ▸ (h.inv _ γ.2 _ m.2).1⟩, K.aux_sym_5811 _ (aux_decl_416 γ.2) v m.1,
      (congrArg ψ (pc γ v m.1)).trans (h.inv _ γ.2 _ m.2).2⟩, fun v m v' m' e => ?_, fun v m N hN => ?_⟩
  · obtain ⟨x, e⟩ := K.bij.1 v m.1
    have a : AnalyticAt ℂ (ψ ∘ K.pt) v := analyticAt_pi_iff.2 fun i => e ▸ (aux_sym_9192 K x).1 ((h.op.2 _ m.2).2.2 i)
    have a' := fun i => (aux_sym_9192 K x).1 (hl i _ x)
    refine ⟨a, (injective_iff_map_eq_zero _).2 fun w z => ?_⟩
    obtain ⟨j, n⟩ := Function.ne_iff.1 (B.model.ne _ x)
    have n : θ (K.pt v) j ≠ 0 := n
    obtain ⟨c, -, hc⟩ := aux_sym_5344 _ m.2
    refine aux_sym_8220 K B x a' (s := -(fderiv ℂ (fun v => θ (K.pt v) j) v w / θ (K.pt v) j)) fun i => ?_
    rw [e] at a' ⊢
    have p := hasFDerivAt_pi'.1 a.differentiableAt.hasFDerivAt
    have q := congrArg (· w) (((a' i).differentiableAt.hasFDerivAt.mul (p (ι j))).unique
      (((a' j).differentiableAt.hasFDerivAt.mul (p (ι i))).congr_of_eventuallyEq ((ev v m.1 m.2).mono fun u k => by
        obtain ⟨c', -, e⟩ := aux_sym_5344 _ k
        simp only [Pi.mul_apply, Function.comp, e]; ring)))
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, z, map_zero,
      smul_eq_mul, mul_zero, zero_add, Function.comp] at q
    field_simp
    rw [hc i, hc j]
    linear_combination c * q
  · obtain ⟨c, -, hc⟩ := aux_sym_5344 _ m.2
    obtain ⟨c', -, hc'⟩ := aux_sym_5344 _ m'.2
    have x := (K.bij.1 v m.1).1
    have x' := K.bij.1 v' m'.1
    obtain ⟨γ, g1, g2⟩ := (B.sep _ x _ x'.1).1 (aux_sym_187 (B.model.ne _ x) (B.model.ne _ x'.1) fun i j => by
      rw [hc, hc, hc', hc', show ψ (K.pt v) = ψ (K.pt v') from e]; ring)
    exact ⟨⟨γ, g1⟩, (congrArg K.cd g2.symm).trans x'.2, fun δ k => Subtype.ext (aux_sym_1952 c2 h3 δ.2 g1 x
      (((pc δ v m.1).symm.trans (congrArg K.pt k)).trans g2))⟩
  · obtain ⟨x, e⟩ := K.bij.1 v m.1
    refine nhdsWithin_mono _ (t := ψ '' O) ?_ (mem_of_superset (aux_sym_10587 cl B (fun i y k => ((it D _).2.1 y k (hl i y k)).1) h m.2
      (K.aux_sym_5420.2 _ x (e.symm ▸ hN))) ?_)
    · rintro _ ⟨u, k, rfl⟩; exact ⟨_, k.2, rfl⟩
    · rintro _ ⟨u, k, rfl⟩; exact ⟨_, k.1, congrArg ψ (K.bij.2 u (h.op.2 u k.2).1).2.1⟩

theorem aux_lem_4326 (η : ℝ) (a : ℕ) : IsOpen (aux_sym_2849 η a) := by
  rw [aux_sym_2849, Set.setOf_forall]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop)
theorem convex_lem_4 (η : ℝ) (a : ℕ) : Convex ℝ (aux_sym_2849 η a) := fun _ hx _ hy _ _ ha hb e j =>
  convex_halfSpace_im_gt (-η) (hx j) (hy j) ha hb e
theorem aux_mem_lem_2083 {η : ℝ} {a : ℕ} {z : V a} (h : z ∈ aux_sym_2849 η a) (j : Fin a) : z + Pi.single j 1 ∈ aux_sym_2849 η a := fun l => by
  have := h l
  by_cases e : l = j <;> simpa [e, Pi.single_apply] using this
theorem aux_eq_lem_4171 {a : ℕ} (z : V a) (j : Fin a) : aux_sym_2758 (z + Pi.single j 1) = aux_sym_2758 z := funext fun l => by
  by_cases e : l = j <;> simp [aux_sym_2758, e, mul_add, exp_add]
theorem complex_analytic_lem_50 {a : ℕ} (z : V a) : AnalyticAt ℂ aux_sym_2758 z := analyticAt_pi_iff.2 fun j =>
  (analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a => ℂ) j).analyticAt z)).cexp
theorem aux_mem_lem_2597 {a : ℕ} {z : V a} (h : z ∈ aux_sym_2849 1 a) : aux_sym_2758 z ∈ aux_sym_6279 1000 a := fun j => ⟨exp_ne_zero _, by
  have h1 := h j
  have h2 := Real.pi_lt_d2
  have h3 := Real.pi_pos
  have h4 : Real.exp (1 / 2) < 1.7 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by
    rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num))
  rw [aux_sym_2758, norm_exp]
  calc _ ≤ Real.exp ((13 : ℕ) * (1 / 2)) := Real.exp_le_exp.2 (by simp; nlinarith)
    _ ≤ 1.7 ^ 13 := by rw [Real.exp_nat_mul]; gcongr
    _ < 1000 := by norm_num⟩

theorem lift (aux_sym_1771 : aux_sym_298.auxDef_11976) (c2 : F.aux_sym_2246) (it : aux_sym_2962.auxDef_4442) (aux_sym_5862 : F.continuousDef_14) : auxDef_13956 := by
  intro D M κ _ θ 𝒯 _ h3 B s ζ b r O ψ a g h ga aux_sym_7426 y₁ h₁ e₁
  obtain ⟨K, -⟩ := aux_sym_1771 D
  have c := aux_sym_3836 K c2 it (aux_sym_5862 D).1 h3 B h
  have z0 : (0 : V a) ∈ aux_sym_2849 1 a := fun j => by simp
  have up : ∀ y ∈ O, K.cd y ∈ {v ∈ K.Ω | K.pt v ∈ O} ∧ K.pt (K.cd y) = y := fun y m =>
    let ⟨p, q, _⟩ := K.bij.2 y (h.op.2 y m).1
    ⟨⟨p, q.symm ▸ m⟩, q⟩
  obtain ⟨σ, s0, s1⟩ := c.lift (h := g ∘ aux_sym_2758) (aux_lem_4326 1 a) (convex_lem_4 1 a) (fun z m => (ga _ (aux_mem_lem_2597 m)).comp (complex_analytic_lem_50 z))
    (fun z m => let ⟨y, p, q⟩ := aux_sym_7426 (aux_mem_lem_2597 m); ⟨_, (up y p).1, (congrArg ψ (up y p).2).trans q⟩) z0 (up _ h₁).1
    (((congrArg ψ (up _ h₁).2).trans e₁).trans (congrArg g (funext fun j => by simp [aux_sym_2758])))
  have sh : ∀ j, ∀ z ∈ aux_sym_2849 1 a, AuxStruct77 _ _ (g ∘ aux_sym_2758) z fun z => σ (z + Pi.single j 1) := fun j z m =>
    let ⟨p, q, t⟩ := s1 _ (aux_mem_lem_2083 m j)
    ⟨p.comp (f := fun z => z + Pi.single j 1) (analyticAt_id.add analyticAt_const), q,
      (((continuous_add_const _).tendsto z).eventually t).mono fun w k => k.trans (congrArg g (aux_eq_lem_4171 w j))⟩
  choose T hT using fun j => (c.tr _ (s1 0 z0).2.1 _ (sh j 0 z0).2.1
    ((s1 0 z0).2.2.self_of_nhds.trans (sh j 0 z0).2.2.self_of_nhds.symm)).exists
  have X := fun z m => K.bij.1 _ (s1 z m).2.1.1
  have aux_sym_9551 : ∀ j, ∀ z ∈ aux_sym_2849 1 a, K.pt (σ (z + Pi.single j 1)) = aux_sym_47 (T j).1 (K.pt (σ z)) := fun j z m =>
    (congrArg K.pt (c.aux_lem_510 (convex_lem_4 1 a).isPreconnected (sh j) (fun z m => c.aux_sym_1573 (s1 z m) (T j)) z0 (hT j).symm m)).trans
      (K.bij.2 _ (aux_sym_7798 (aux_decl_416 (T j).2) (X z m).1)).2.1
  refine ⟨fun z => K.pt (σ z), fun j => (T j).1, ⟨h3, fun z m => (X z m).1, fun z m =>
    ((aux_sym_298.MvpolyMatrixNs34.aux_sym_378 K.B.mulVecLin _).comp (s1 z m).1).congr ((c.ev (s1 z m)).mono fun w k => (aux_sym_298.aux_sym_3719.aux_lem_31147 K k.2.1.1).symm),
    fun j => ⟨(T j).2, fun l => aux_sym_1952 c2 h3 (mul_mem (T j).2 (T l).2) (mul_mem (T l).2 (T j).2) (X 0 z0).1 ?_, aux_sym_9551 j⟩⟩,
    (congrArg K.pt s0).trans (up _ h₁).2, fun z m => ⟨(s1 z m).2.1.2, (s1 z m).2.2.self_of_nhds⟩⟩
  rw [aux_sym_10662, aux_sym_10662, ← aux_sym_9551 l 0 z0, ← aux_sym_9551 j 0 z0, ← aux_sym_9551 j _ (aux_mem_lem_2083 z0 l), ← aux_sym_9551 l _ (aux_mem_lem_2083 z0 j), add_right_comm]

end aux_sym_4729.AuxNs475.AuxNs2151
