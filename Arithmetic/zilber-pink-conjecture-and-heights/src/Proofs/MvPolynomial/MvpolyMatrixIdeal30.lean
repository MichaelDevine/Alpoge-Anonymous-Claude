import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq30

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.C
open Matrix Complex aux_sym_9078 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem complex_analytic_of_mvpoly_lem_9 {κ E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → κ → ℂ} {w : E}
    (h : ∀ i, AnalyticAt ℂ (fun w => f w i) w) (P : MvPolynomial κ ℂ) : AnalyticAt ℂ (fun w => eval (f w) P) w := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticAt_const
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a => simp only [map_mul, eval_X]; exact a.mul (h i)
theorem continuous_lem_204 (aux_sym_8407 : aux_sym_10729) (M : ℕ) (k : aux_sym_3063 g r M) : ContinuousOn (fun T => co M T k) (aux_sym_10858 g r) :=
  fun T h => (((aux_sym_8407 g r).1 T h).2.2.1 _).continuousAt.continuousWithinAt
theorem of_complex_continuous_lem_11 (aux_sym_3657 : F.aux_sym_5953) {A κ : Type} [Fintype κ] [TopologicalSpace A] {θ : A → κ → ℂ} {W : Set A}
    (hc : ∀ i, ContinuousOn (fun T => θ T i) W) (ne : ∀ T ∈ W, θ T ≠ 0)
    (d : ∀ T ∈ W, T ∈ closure {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ F.aux_sym_4014}) : F.mvpolyComplexCoeffDef_7 θ F.aux_sym_4014 W :=
  (aux_sym_3657 _ _ W θ).2 F.aux_sym_4014 W {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ F.aux_sym_4014} (fun _ h => h.1) (fun x h => ⟨ne x h.1, h.2⟩) (by
    rintro _ ⟨k, P, -, -, rfl⟩ h T hT
    exact closure_minimal (t := {0}) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) isClosed_singleton
      ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 hc) T hT).mono
        fun _ h => h.1).mem_closure_image (d T hT)))
theorem eval_ne_zero_of_subfield_complex_lem {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A} (h : a ∈ F.aux_decl_367 X θ K b) {c₀ : κ}
    (ha : θ a c₀ ≠ 0) : θ b c₀ ≠ 0 ∧ ∀ P, Over K P → eval (F.aux_sym_138 θ c₀ b) P = 0 → eval (F.aux_sym_138 θ c₀ a) P = 0 := by
  have hb : θ b c₀ ≠ 0 := fun e => ha (by
    simpa using h.2 _ ⟨1, MvPolynomial.X c₀, isHomogeneous_X _ _, mvpoly_complex_of_subfield_lem_2 K c₀, rfl⟩ (by simpa using e))
  refine ⟨hb, fun P o e => ?_⟩
  obtain ⟨n, Q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_sym_5556 o c₀
  exact (mul_eq_zero.1 ((aux_sym_4257 _ ha).symm.trans (h.2 _ ⟨n, Q, aux_sym_1323, aux_sym_1492, rfl⟩
    ((aux_sym_4257 _ hb).trans (mul_eq_zero_of_right _ e))))).resolve_left (pow_ne_zero _ ha)
theorem eval_eq_zero_of_mvpoly_subfield_lem {A κ ι : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A} (h : a ∈ F.aux_decl_367 X θ K b) {c₀ : κ}
    (ha : θ a c₀ ≠ 0) (j : ι → κ) {P : MvPolynomial ι ℂ} (o : Over K P) (e : eval (fun i => θ b (j i) / θ b c₀) P = 0) :
    eval (fun i => θ a (j i) / θ a c₀) P = 0 :=
  (eval_rename j (F.aux_sym_138 θ c₀ a) P).symm.trans
    ((eval_ne_zero_of_subfield_complex_lem h ha).2 _ (of_mvpoly_subfield_lem_7 o j) ((eval_rename j (F.aux_sym_138 θ c₀ b) P).trans e))
theorem mvpoly_complex_iff_lem_7 {κ : Type} (P : MvPolynomial κ ℂ) (c₀ : κ) : ∃ (n : ℕ) (Q : MvPolynomial κ ℂ), Q.IsHomogeneous n ∧
    ∀ x : κ → ℂ, eval x Q = 0 ↔ (x c₀ ≠ 0 → eval (fun c => x c / x c₀) P = 0) := by
  obtain ⟨n, Q, aux_sym_1323, -, aux_sym_4257⟩ := aux_sym_5556 (K := ⊤) (P := P) (fun _ => trivial) c₀
  refine ⟨_, _, (isHomogeneous_X _ c₀).mul aux_sym_1323, fun x => ?_⟩
  by_cases h : x c₀ = 0
  · simp [h]
  · simp [h, aux_sym_4257 x h]

variable (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (aux_sym_8407 : aux_sym_10729) {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}
include l aux_sym_8407 in
theorem aux_sym_3151 (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) {𝔥 : Lie (g + r)} {T : aux_sym_3628 (g + r)} (n : aux_sym_5787 𝔥 T) {c₀ : aux_sym_3063 g r M}
    (h0 : co M T c₀ ≠ 0) {m : ℕ} (e : aux_sym_5355 𝔥 T = m) : ∃ (Ψ : (Fin m → ℂ) → aux_sym_3063 g r M → ℂ) (ρ : ℝ), 0 < ρ ∧
      Ψ 0 = F.aux_sym_138 (co M) c₀ T ∧ DifferentiableOn ℂ Ψ (Metric.ball 0 ρ) ∧ Function.Injective (fderiv ℂ Ψ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin m → ℂ) ρ, Ψ w ∈ F.aux_sym_138 (co M) c₀ '' {x ∈ aux_sym_179 𝔥 T | co M x c₀ ≠ 0} := by
  subst e
  obtain ⟨D, Φ, Ξ, h⟩ := l.fld_1393 g r 𝔥 T n
  obtain ⟨op, -, z, e0, im⟩ := h.op
  have mem : ∀ w ∈ D, Φ w ∈ aux_sym_179 𝔥 T := fun w a => im.le ⟨w, a, rfl⟩
  have aux_sym_5420 : ∀ w ∈ D, ∀ i, AnalyticAt ℂ (fun w => co M (Φ w) i) w := fun w a =>
    aux_lem_11905 aux_sym_8407 (fun i j => h.aux_sym_5420 i j w a) (mem w a).1 M
  have ev : ∀ᶠ w in 𝓝 0, w ∈ D ∧ co M (Φ w) c₀ ≠ 0 :=
    Eventually.and (op.mem_nhds z) ((aux_sym_5420 0 z c₀).continuousAt.eventually_ne (by rwa [e0]))
  obtain ⟨ρ, aux_sym_9724, hρ⟩ := Metric.eventually_nhds_iff_ball.1 ev
  have aux_sym_3724 : ∀ w ∈ Metric.ball 0 ρ, DifferentiableAt ℂ (fun w => F.aux_sym_138 (co M) c₀ (Φ w)) w := fun w a =>
    differentiableAt_pi.2 fun i => ((aux_sym_5420 w (hρ w a).1 i).div (aux_sym_5420 w (hρ w a).1 c₀) (hρ w a).2).differentiableAt
  refine ⟨_, ρ, aux_sym_9724, by rw [e0], fun w a => (aux_sym_3724 w a).differentiableWithinAt,
    (injective_iff_map_eq_zero _).2 fun y hy => (injective_iff_map_eq_zero _).1 (h.tan 0 z).1 y ?_,
    fun w a => ⟨_, ⟨mem w (hρ w a).1, (hρ w a).2⟩, rfl⟩⟩
  have L : HasDerivAt (fun t : ℂ => t • y) y 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const y
  replace ev := (show Tendsto (fun t : ℂ => t • y) (𝓝 0) (𝓝 0) by simpa using L.continuousAt.tendsto).eventually ev
  have d1 := (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
    (h.aux_sym_5420 i j 0 z).differentiableAt : DifferentiableAt ℂ (fun w i j => Φ w i j) 0).hasFDerivAt.comp_hasDerivAt_of_eq
      0 L (zero_smul _ _).symm
  have d2 := (aux_sym_3724 0 (Metric.mem_ball_self aux_sym_9724)).hasFDerivAt.comp_hasDerivAt_of_eq 0 L (zero_smul _ _).symm
  rw [hy] at d2
  generalize fderiv ℂ (fun w i j => Φ w i j) 0 y = Δ at d1
  have d3 : ∀ i, HasDerivAt (fun t : ℂ => co M (Φ (t • y)) i) (deriv (fun t : ℂ => co M (T + t • Matrix.of Δ) i) 0) 0 :=
    fun i => by
      have a : DifferentiableAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x) i) (Matrix.of.symm T) :=
        (((aux_sym_8407 g r).1 T n.1).2.2.1 _).differentiableAt
      have L' : HasDerivAt (fun t : ℂ => Matrix.of.symm T + t • Δ) Δ 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (Matrix.of.symm T)
      exact (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 (by simp only [Function.comp, zero_smul, e0]; rfl)).congr_deriv
        (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 L' (by simp)).deriv.symm
  refine aux_sym_9404.aux_sym_8220 T n.1 (Matrix.of Δ) (deriv (fun t : ℂ => co M (T + t • Matrix.of Δ) c₀) 0 / co M T c₀) ?_ fun i => ?_
  · ext i j
    exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 j) i).unique
      ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j).congr_of_eventuallyEq (ev.mono fun t a => (mem _ a.1).1.1.apply i j))
  · rw [(d3 i).unique (((hasDerivAt_pi.1 d2 i).mul (d3 c₀)).congr_of_eventuallyEq
      (ev.mono fun t a => (div_mul_cancel₀ _ a.2).symm))]
    simp only [Function.comp, zero_smul, e0, F.aux_sym_138, Pi.zero_apply]
    ring

include G l k aux_sym_8407 in
theorem aux_lem_4905 (aux_sym_9404 : aux_sym_7922) (aux_sym_7125 : aux_sym_2685) (aux_sym_5615 : auxDef_11148) : aux_sym_5538 := by
  intro g r M c 𝒯 hg 𝔥 T a
  classical
  have b := aux_sym_9404 g r M c 𝒯 hg
  have r1 : ∀ x ∈ aux_sym_179 𝔥 T, aux_sym_332 F.aux_sym_4014 (co M x) ≤ aux_sym_5355 𝔥 T := fun x hx => by
    have hm := G.f.fld_1549 g M 𝒯 hg.aux_sym_5190
    have hs := G.aux_sym_7758 g M 𝒯 hg.aux_sym_5190 hg.aux_sym_7594
    have n0 := hm.ne (aux_sym_358 x) hx.1.2
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 n0
    have e1 := (((((G.f.fld_1557 _ _ _ _ _ hm).2 (hs.sub _ hs.top).2 F.aux_sym_4014 inferInstance (aux_sym_358 x) hx.1.2).2 c₀ hc).2 _).2
      (((k.hRK _ _ F.aux_sym_4014 _ _ n0 n0).1 c₀ hc _).1 le_rfl)).trans (((G.f.fld_1254 _ _ _ (G.f.fld_1818 _ _ _ _ _ hm).1).2.2.2.1 _ _
        ((G.f.fld_2746 _ _ _ _ _ _ _ _ _ hm hs).2.1 F.aux_sym_4014 inferInstance (aux_sym_358 x) hx.1.2).1).trans
          ((G.f.fld_2350 g M 𝒯 hg.aux_sym_5190).2.2 (aux_sym_358 x) hx.1.2).2.1.le)
    have e2 := (k.hRK _ _ F.aux_sym_4014 _ _ n0 (aux_lem_29386 b hx.1)).2.1
    have aux_sym_7858 := aux_sym_7125 g r M c 𝒯 hg x hx.1
    have aux_sym_755 := aux_le_lem_2017 ((a.aux_lem_26489.1 hx).aux_le_lem_7911 l) x
    have aux_sym_6595 := a.aux_eq_lem_13396 l (a.aux_lem_26489.1 hx)
    omega
  obtain ⟨D, Φ, Ξ, h⟩ := l.fld_1393 g r 𝔥 T (a.aux_sym_9307 l)
  obtain ⟨op, aux_sym_3836, z, -, im⟩ := h.op
  have aux_sym_5420 : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    complex_analytic_of_mvpoly_lem_9 (aux_lem_11905 aux_sym_8407 (fun i j => h.aux_sym_5420 i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  have : Countable (MvPolynomial (aux_sym_3063 g r M) F.aux_sym_4014) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨w₀, hw₀, gen⟩ := k.fld_2914 _ D (Set.range fun Q w => eval (co M (Φ w)) (map F.aux_sym_4014.subtype Q)) op
    (aux_sym_3836.isConnected ⟨0, z⟩) (Set.countable_range _) (by rintro _ ⟨Q, rfl⟩; exact aux_sym_5420 _)
  have m₀ : Φ w₀ ∈ aux_sym_179 𝔥 T := im.le ⟨_, hw₀, rfl⟩
  have sub : aux_sym_179 𝔥 T ⊆ F.aux_decl_367 (aux_sym_10858 g r) (co M) F.aux_sym_4014 (Φ w₀) := fun x hx => ⟨hx.1, by
    rintro _ ⟨n, P, -, o, rfl⟩ e
    obtain ⟨Q, rfl⟩ := aux_iff_lem_10.1 o
    obtain ⟨w, hw, rfl⟩ := im.ge hx
    exact gen _ ⟨Q, rfl⟩ e w hw⟩
  have x0 := aux_lem_29386 b m₀.1
  refine ⟨r1, ⟨_, m₀, (r1 _ m₀).antisymm ?_, sub⟩, of_complex_continuous_lem_11 G.f.fld_560 (fun i => (continuous_lem_204 aux_sym_8407 M i).mono fun _ h => h.1)
    (fun x h => aux_lem_29386 b h.1) fun x h => a.aux_eq_lem_15017 (a.aux_lem_26489.1 h) ▸ aux_sym_5615 g r M c 𝒯 hg 𝔥 x (a.aux_lem_26489.1 h),
    fun x ⟨⟨U, hU, xU⟩, aux_sym_3591⟩ hx => ?_⟩
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (aux_lem_29386 b a.1)
    obtain ⟨Ψ, ρ, aux_sym_9724, -, d, inj, mem⟩ := aux_sym_3151 l aux_sym_8407 b (a.aux_sym_9307 l) hc rfl
    obtain ⟨j, hj⟩ := G.f.fld_1867 _ _ Ψ ρ aux_sym_9724 d inj
    refine ((k.hRK _ _ F.aux_sym_4014 _ _ x0 x0).1 c₀ (eval_ne_zero_of_subfield_complex_lem (sub (aux_mem_lem_1481 _ a.1)) hc).1 _).2
      ⟨j, aux_iff_lem_877.2 fun P o e => hj P fun w hw => ?_⟩
    obtain ⟨y, hy, e'⟩ := mem w hw
    rw [← e']
    exact eval_eq_zero_of_mvpoly_subfield_lem (sub hy.1) hy.2 j o e
  choose cc hcc using aux_sym_3591
  obtain ⟨c₀, hc⟩ : ∃ c₀, x c₀ ≠ 0 := ⟨_, hcc none⟩
  let A := F.aux_sym_138 (co M) c₀ '' {y ∈ aux_sym_179 𝔥 T | co M y c₀ ≠ 0}
  have mv : ∀ P, P ∈ vanishingIdeal ℂ A ↔ ∀ y ∈ aux_sym_179 𝔥 T, co M y c₀ ≠ 0 → eval (F.aux_sym_138 (co M) c₀ y) P = 0 := fun P =>
    ⟨fun h y a b => h _ ⟨y, ⟨a, b⟩, rfl⟩, fun h _ ⟨y, a, e⟩ => e ▸ h y a.1 a.2⟩
  have aux_sym_10578 : ∀ P ∈ vanishingIdeal ℂ A, eval (fun i => x i / x c₀) P = 0 := fun P h =>
    let ⟨n, Q, aux_sym_1323, aux_sym_1492⟩ := mvpoly_complex_iff_lem_7 P c₀
    (aux_sym_1492 x).1 (hx n Q aux_sym_1323 fun y a => (aux_sym_1492 _).2 ((mv P).1 h y a)) hc
  have pr : (vanishingIdeal ℂ A).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun h => by simpa using aux_sym_10578 1 h, fun {P P'} h => by
    obtain ⟨n, Q, -, q⟩ := mvpoly_complex_iff_lem_7 P c₀
    obtain ⟨n', Q', -, q'⟩ := mvpoly_complex_iff_lem_7 P' c₀
    refine ((G.f.fld_1347 _ D _ op aux_sym_3836 (aux_sym_5420 Q).differentiableOn).2 _ (aux_sym_5420 Q').differentiableOn fun w hw => ?_).imp
      (fun e => (mv _).2 fun y a => ?_) fun e => (mv _).2 fun y a => ?_
    · rw [mul_eq_zero, q, q', ← imp_or]
      exact fun n => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((mv _).1 h _ (im.le ⟨w, hw, rfl⟩) n))
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q _).1 (e w hw)
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q' _).1 (e w hw)⟩
  have hh : ∀ y : aux_sym_3063 g r M → ℂ, eval y ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) ≠ 0 ↔
      (∀ i ∈ U, y (none, i) ≠ 0) ∧ ∀ o, y (o, cc o) ≠ 0 := fun y => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]
  obtain ⟨y, hy, e⟩ := G.f.fld_1734 _ _ ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) (aux_sym_5355 𝔥 T) A pr rfl
    (mvpoly_complex_ne_zero_of_ideal_lem pr fun j => by
      by_contra! n
      have c0 : co M (Φ w₀) c₀ ≠ 0 := fun e => pr.1 ((Ideal.eq_top_iff_one _).2 ((mv 1).2 fun y a b =>
        ((eval_ne_zero_of_subfield_complex_lem (sub a) b).1 e).elim))
      have := ((k.hRK _ _ F.aux_sym_4014 _ _ x0 x0).1 c₀ c0 _).2 ⟨j, aux_iff_lem_877.2 fun P o e => by_contra fun p => n P p
        ((mv _).2 fun y a b => (eval_rename j (F.aux_sym_138 (co M) c₀ y) P).trans (eval_eq_zero_of_mvpoly_subfield_lem (sub a) b j o e))⟩
      have := r1 _ m₀
      omega)
    (fun y hy h0 => by
      obtain ⟨K, K1, K2, aux_sym_5953⟩ := local_compact_nhds ((MvPolynomial.continuous_eval _).continuousAt.eventually_ne h0)
      obtain ⟨K', s1, s2, aux_sym_7098⟩ := b.proper K aux_sym_5953 fun y h =>
        ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 ((hh y).1 (K2 h)).1⟩, fun o => ⟨_, ((hh y).1 (K2 h)).2 o⟩⟩
      have : ∀ y, ∃ p, y ∈ K ∩ A → p ∈ K' ∧ p ∈ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T) ∧ ∀ i, co M p i = y i * co M p c₀ := fun y => by
        by_cases h : y ∈ K ∩ A
        swap
        · exact ⟨T, fun a => (h a).elim⟩
        obtain ⟨h, p, hp, rfl⟩ := h
        obtain ⟨γ, hγ, p', hp', rfl⟩ := aux_sym_7098 p hp.1.1 (co M p c₀)⁻¹ (by
          convert h using 1; funext i; exact (div_eq_inv_mul _ _).symm)
        obtain ⟨s, s0, aux_sym_4847⟩ := ((b.mem γ).1 hγ).2 p' (s1 hp')
        refine ⟨p', fun _ => ⟨hp', ⟨γ⁻¹, inv_mem hγ, _, hp.1, (aux_sym_3653 G l (aux_sym_9218 l hγ) (s1 hp')).symm⟩, fun i => ?_⟩⟩
        rw [F.aux_sym_138, aux_lem_30461 ⟨s, s0, aux_sym_4847⟩, div_mul_cancel₀ _ (right_ne_zero_of_mul (congrFun aux_sym_4847 c₀ ▸ hp.2))]
      choose p hp using this
      have := mem_closure_iff_nhdsWithin_neBot.1 hy
      have u := Ultrafilter.of_le (𝓝[A] y)
      have ev := Eventually.mono (f := Ultrafilter.of (𝓝[A] y)) (p := (· ∈ K ∩ A))
        (u (inter_mem (nhdsWithin_le_nhds K1) self_mem_nhdsWithin)) hp
      obtain ⟨q, hq, t⟩ := s2.ultrafilter_le_nhds ((Ultrafilter.of (𝓝[A] y)).map p)
        (le_principal_iff.2 (ev.mono fun _ h => h.1))
      have aux_sym_6077 := fun i => (continuous_lem_204 aux_sym_8407 M i q (s1 hq)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨t, ev.mono fun _ h => s1 h.1⟩)
      have e : ∀ i, co M q i = y i * co M q c₀ := fun i => tendsto_nhds_unique (aux_sym_6077 i)
        (((((continuous_apply i).tendsto y).mono_left (u.trans nhdsWithin_le_nhds)).mul (aux_sym_6077 c₀)).congr'
          (ev.mono fun _ h => (h.2.2 i).symm))
      have q0 : co M q c₀ ≠ 0 := fun n => aux_lem_29386 b (s1 hq) (funext fun i => by rw [e, n, mul_zero]; rfl)
      obtain ⟨γ, hγ, q', hq', rfl⟩ := (l.aux_sym_3307 g r).2.2 _ 𝔥 T (fun γ => aux_sym_9218 l) a q (s1 hq)
        (mem_closure_of_tendsto t (ev.mono fun _ h => h.2.1))
      obtain ⟨s, s0, aux_sym_4847⟩ := ((b.mem γ).1 hγ).2 q' hq'.1
      exact ⟨q', ⟨hq', right_ne_zero_of_mul (congrFun aux_sym_4847 c₀ ▸ q0)⟩, funext fun i => by
        rw [F.aux_sym_138, ← aux_lem_30461 ⟨s, s0, aux_sym_4847⟩, e i, mul_div_cancel_right₀ _ q0]⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩ -
      have := aux_sym_3151 l aux_sym_8407 b ((a.aux_lem_26489.1 hy.1).aux_sym_9307 l) hy.2 (a.aux_eq_lem_13396 l (a.aux_lem_26489.1 hy.1))
      rwa [a.aux_eq_lem_15017 (a.aux_lem_26489.1 hy.1)] at this)
    _ aux_sym_10578 ((hh _).2 ⟨fun i h => div_ne_zero (Finset.prod_ne_zero_iff.1 xU i h) hc, fun o => div_ne_zero (hcc o) hc⟩)
  refine ⟨y, hy.1, x c₀ / co M y c₀, div_ne_zero hc hy.2, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show co M y i / co M y c₀ = _ from congrFun e i, div_mul_cancel₀ _ hc]

include G l in
theorem aux_eq_lem_14569 : ∃ (𝔭 : Lie (g + r)) (T : aux_sym_3628 (g + r)), aux_sym_7570 𝔭 T ∧ aux_sym_179 𝔭 T = aux_sym_10858 g r ∧ ∀ A, auxDef_2505 A → A ∈ 𝔭 := by
  obtain ⟨𝔭, hp, h⟩ := (l.fld_1691 g r).2.1
  obtain ⟨τ, hτ⟩ := (G.f.fld_267 g).2.2.2
  have m := ((l.fld_558 g r).2.1 τ hτ 0 0 isSymm_zero).1
  exact ⟨𝔭, _, (h _ m).1, (h _ m).2.1, fun A => (hp A).2⟩

include G l in
theorem aux_lem_15969 (aux_sym_9404 : aux_sym_7922) (cl : aux_sym_5538) : auxDef_229 := by
  intro g r M c 𝒯 hg
  classical
  have b := aux_sym_9404 g r M c 𝒯 hg
  obtain ⟨𝔭, T, a, e, -⟩ := aux_eq_lem_14569 G l (g := g) (r := r)
  obtain ⟨-, -, d, im⟩ := cl g r M c 𝒯 hg 𝔭 T a
  rw [e] at d im
  refine ⟨⟨Finset.univ.filter fun V => ∀ x : aux_sym_3063 g r M → ℂ, ∏ i ∈ V, x i ≠ 0 → aux_sym_10349 𝒯 x, fun x h => aux_lem_29386 b h,
    fun x h => ⟨Finset.univ.filter fun i => co M x i ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun y hy => ?_⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩,
    fun x _ ⟨V, h1, h2⟩ => im x ((Finset.mem_filter.1 h1).2 x h2)⟩, d⟩
  have : ∀ i, co M x i ≠ 0 → y i ≠ 0 := fun i h =>
    Finset.prod_ne_zero_iff.1 hy i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  obtain ⟨⟨U, hU, h1⟩, h2⟩ := b.off x h
  exact ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun i h => this _ (Finset.prod_ne_zero_iff.1 h1 i h)⟩,
    fun o => (h2 o).imp fun _ => this _⟩

end aux_sym_2832.C
