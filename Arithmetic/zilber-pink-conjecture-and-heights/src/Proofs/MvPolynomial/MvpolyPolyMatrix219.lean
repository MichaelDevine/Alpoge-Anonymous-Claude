import Proofs.MvPolynomial.MvpolyMatrixRingHomLt
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2249
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_10798 finsetCardDef_52 aux_sym_4569 aux_sym_5701 AuxNs32 mvpolyComplexDef_27 mvpolyOptionDef aux_sym_4323 subgroupFinsetCardDef AuxNs364 aux_sym_7026 aux_sym_907 aux_sym_81 aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 eq_of_complex_lem_1012 aux_mem_lem_694)
variable {g r M m n : ℕ}
open aux_sym_9078.aux_sym_6091.aux_sym_5800 MvPolynomial

section
variable {G : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (aux_sym_953 G d e)} {Γ : Subgroup (aux_sym_5458 G)}
theorem aux_lem_22108 (hC : aux_sym_5475.auxDef_14008) (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (hc : MvpolySubgroupComplexStruct6 h S Γ) (hS : IsConnected S) : IsDomain (aux_sym_10665 S) := by
  obtain ⟨p₀, hp₀⟩ := hS.nonempty
  haveI : Nontrivial (aux_sym_10665 S) := (aux_sym_6737 ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (aux_sym_10665 S) := ⟨fun {a b} hab => by
    obtain ⟨F, hF, aux_sym_8653⟩ := a.2
    obtain ⟨G', hG, h_step_37178⟩ := b.2
    refine or_iff_not_imp_left.2 fun ha => aux_sym_1821 fun q => (h_step_37178 q).trans ?_
    obtain ⟨p, hp⟩ : ∃ p : S, F p ≠ 0 := by
      by_contra hn
      push Not at hn
      exact ha (aux_sym_1821 fun p => (aux_sym_8653 p).trans (hn p))
    obtain ⟨r, hr, 𝓑, -, aux_sym_8407, aux_sym_6691⟩ := hc.loc p.1.1 (hc.mem _ p.2).1
    obtain ⟨γ, hγ, s, hs', e⟩ := aux_sym_6691 _ p.2 (mem_ball_self hr)
    have c0 : ContinuousAt s p.1.1 := ((aux_sym_8407 s hs').1 _ (mem_ball_self hr)).continuousAt
    have c1 : ContinuousAt (fun w => aux_sym_5466 γ (s w)) p.1.1 :=
      (ContinuousAt.comp (g := auxDef_2809 γ) (f := fun w => (s w).1)
        ((h_step_14905 G _).2 γ ((hc.mem _ ((aux_sym_8407 s hs').2 _ (mem_ball_self hr))).2 γ hγ)).1.continuousAt c0.fst).prodMk c0.snd
    have c2 : Tendsto (fun w => (w, aux_sym_5466 γ (s w))) (𝓝 p.1.1) (𝓝 p.1) := by
      have := continuousAt_id.prodMk c1
      rwa [ContinuousAt, ← e] at this
    refine hC G d _ h S Γ hc hS.isPreconnected G' (fun p hp => (hG p hp).restrictScalars) ⟨_, _, c1, ?_⟩ q q.2
    filter_upwards [ball_mem_nhds _ hr, c2.eventually ((hF _ p.2).continuousAt.eventually_ne hp)] with w h1 h2
    have hm := hc.aux_sym_940 γ hγ _ ((aux_sym_8407 s hs').2 w h1)
    have := congrArg (aux_sym_6737 ⟨_, hm⟩) hab
    rw [map_mul, map_zero] at this
    exact ⟨hm, (h_step_37178 ⟨_, hm⟩).symm.trans ((mul_eq_zero.1 this).resolve_left fun h0 => h2 ((aux_sym_8653 ⟨_, hm⟩).symm.trans h0))⟩⟩
  exact NoZeroDivisors.to_isDomain _

theorem aux_eq_zero_lem_228 (hC : aux_sym_5475.auxDef_14008) (hc : MvpolySubgroupComplexStruct6 h S Γ) (hS : IsConnected S) {ι : Type} [Countable ι] (F : ι → aux_sym_10665 S)
    (hF : ∀ p : S, ∃ i, aux_sym_6737 p (F i) = 0) : ∃ i, F i = 0 := by
  obtain ⟨p, hp⟩ := hS.nonempty
  obtain ⟨r, hr, 𝓑, -, aux_sym_8407, aux_sym_6691⟩ := hc.loc p.1 (hc.mem _ hp).1
  obtain ⟨-, -, s, hs, -⟩ := aux_sym_6691 _ hp (mem_ball_self hr)
  obtain ⟨s1, s2⟩ := aux_sym_8407 s hs
  choose F' a1 a2 using fun i => (F i).2
  have sub : closedBall p.1 (r / 2) ⊆ ball p.1 r := closedBall_subset_ball (half_lt_self hr)
  have aux_sym_9054 := dense_iUnion_interior_of_closed (f := fun o : Option ι => o.elim (ball p.1 (r / 2))ᶜ fun i =>
      closedBall p.1 (r / 2) ∩ (fun w => F' i (w, s w)) ⁻¹' {0}) (by
    rintro (_ | i)
    · exact isOpen_ball.isClosed_compl
    · exact ContinuousOn.preimage_isClosed_of_isClosed (fun w hw => (ContinuousAt.comp (g := F' i)
        (f := fun w => (w, s w)) (a1 i _ (s2 w (sub hw))).continuousAt
        (continuousAt_id.prodMk (s1 w (sub hw)).continuousAt)).continuousWithinAt) isClosed_closedBall isClosed_singleton)
    (Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 (by
      by_cases hw : w ∈ ball p.1 (r / 2)
      · obtain ⟨i, hi⟩ := hF ⟨_, s2 w (sub (ball_subset_closedBall hw))⟩
        exact ⟨some i, ball_subset_closedBall hw, (a2 i _).symm.trans hi⟩
      · exact ⟨none, hw⟩))
  obtain ⟨w, h1, h2⟩ := aux_sym_9054.exists_mem_open isOpen_ball (nonempty_ball.2 (half_pos hr) : (ball p.1 (r / 2)).Nonempty)
  obtain ⟨_ | i, h3⟩ := Set.mem_iUnion.1 h1
  · exact (interior_subset h3 h2).elim
  refine ⟨i, aux_sym_1821 fun q => (a2 i q).trans (hC G d _ h S Γ hc hS.isPreconnected (F' i)
    (fun p hp => (a1 i p hp).restrictScalars) ⟨w, s, (s1 w (sub (ball_subset_closedBall h2))).continuousAt, ?_⟩ q q.2)⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 h3] with w' h4 using ⟨s2 w' (sub h4.1), h4.2⟩
end

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] {I : aux_sym_6957 g r M m} {c₀ : aux_sym_6119 g M} {T : Fin (n + 1) → 𝕃}
  {ξ : Fin m → 𝕃} {c Y : ℕ} {aux_sym_3377 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (aux_sym_5458 (aux_sym_4202 g r))}
  {ρ : Bool → Γ →* aux_sym_5458 (g + r)}
theorem mem_of_ring_hom_alg_hom_lem_2 (aux_sym_2373 : mvpolyIdealComplexDef_48) (hP1 : F.aux_sym_918) (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_2765 : auxDef_5463) (aux_sym_8407 : aux_sym_10729) (hA : auxDef_5434) (lw : Lw g M)
    (hT : IsTranscendenceBasis ℚ T) (hξ : ∀ i, ξ i ∈ aux_sym_4464 T) (aux_sym_5928 : aux_sym_4159 I c₀ T ξ c Y aux_sym_3377 𝒮 Γ ρ) (G : aux_sym_9917 g r 𝕃) {l e : ℕ}
    (hl : 0 < l) (hU : ∀ a, aux_sym_8115 l a → T 0 ^ e * G.U l a ∈ aux_sym_4464 T ∧ T 0 ^ e * G.U' l a ∈ aux_sym_4464 T)
    (root : ∀ k, G.j (G.ζ l k) = aux_sym_10798 (2 * l) k) (aux_sym_2720 : ∀ p ∈ 𝒮, ∃ φ : aux_sym_4464 T →+* ℂ, aux_sym_3254 G c₀ e l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) (s : 𝕃 ≃ₐ[AuxNs187 T] 𝕃) (hs : ∀ a, IsAlgebraic ℚ a → s a = a) :
    ∃ p ∈ 𝒮, aux_sym_3254 G c₀ e l T ξ (fun a => G.j (s a)) p := by
  classical
  have hM := aux_lt_lem_882 lw
  haveI : NeZero (32 * l ^ 2 * M ^ 2) := ⟨by positivity⟩
  let x : Fin m ⊕ Bool × {a : AuxStruct24 (g + r) // aux_sym_8115 l a} → 𝕃 := Sum.elim ξ fun k => T 0 ^ e * cond k.1 (G.U' l k.2) (G.U l k.2)
  let f : ℂ → AuxNs473 (aux_sym_4202 g r) (Fin m) → Fin m ⊕ Bool × {a : AuxStruct24 (g + r) // aux_sym_8115 l a} → ℂ := fun w q =>
    Sum.elim q.2 fun k => w ^ e * aux_sym_2578 l c₀ (aux_sym_2646 k.1 q.1) k.2
  have hx : ∀ k, x k ∈ aux_sym_4464 T := by
    rintro (i | ⟨_ | _, a⟩)
    exacts [hξ i, (hU a a.2).1, (hU a a.2).2]
  let cls : Γ → Bool → AuxNs196 (g + r) (ZMod (32 * l ^ 2 * M ^ 2)) := fun γ b => (ρ b γ).1.map Int.cast
  have h_step_22216 : ∀ γ δ : Γ, cls γ = cls δ → ∀ w, ∀ p ∈ 𝒮, f w (aux_sym_5466 γ.1 p.2) = f w (aux_sym_5466 δ.1 p.2) := by
    intro γ δ e' w p hp
    funext k
    rcases k with i | ⟨b, a⟩
    · simp only [f, Sum.elim_inl, aux_sym_5466]
    · have hq := aux_sym_5928.aux_sym_3836.aux_sym_5928.aux_sym_940 δ.1 δ.2 p hp
      have hp' := aux_ne_zero_lem_509 aux_sym_5928 b hq
      obtain ⟨-, -, _, h1⟩ := hA g r M lw c₀ (ρ b (γ * δ⁻¹)) (aux_sym_5928.st b _).1 (aux_lem_18810 aux_sym_5928 b _)
      have h2 := (h1 _ hp'.1 hp'.2.1 l hl).2 (by rw [map_mul, map_inv]; exact of_zmod_lem_158 (congrFun e' b))
      have h3 := aux_sym_561 h_step_14905 aux_sym_5928 (γ * δ⁻¹) δ hp
      rw [inv_mul_cancel_right] at h3
      show w ^ e * aux_sym_2578 l c₀ (aux_sym_2646 b (aux_sym_5466 γ.1 p.2).1) a = w ^ e * aux_sym_2578 l c₀ (aux_sym_2646 b (aux_sym_5466 δ.1 p.2).1) a
      rw [h3, aux_eq_lem_684 h_step_14905 aux_sym_2765 aux_sym_5928 (γ * δ⁻¹) hq b, h2]
  have aux_sym_398 : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (mvpolyComplexDef_27 (mvpolyOptionDef aux_sym_3377))) =
      eval (aux_sym_4323 w) (mvpolyComplexDef_27 (mvpolyOptionDef aux_sym_3377)) := fun w => eval_rename _ _ _
  have h_step_19795 : ∀ w : Option (Fin n) → ℂ, aux_sym_4323 (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (iff_of_complex_option_lem_2.2 fun _ => rfl).symm
  let φ' : aux_sym_4464 T →+* ℂ := (G.j.comp (s : 𝕃 →+* 𝕃)).comp (aux_sym_4464 T).subtype
  have aux_sym_6589 : ∀ a ∈ aux_sym_4464 T, val φ' a = G.j (s a) := fun a ha => aux_sym_3096.aux_lem_9595 φ' ha
  obtain ⟨q, hq, e'⟩ := aux_lem_29297 aux_sym_2373 hP1 x hx G.j (rename (finSuccEquiv n).symm (mvpolyComplexDef_27 (mvpolyOptionDef aux_sym_3377)))
    {a | ∃ q, (aux_sym_4323 a.1, q) ∈ 𝒮 ∧ a.2 = f (a.1 0) q}
    (by
      obtain ⟨p, hp⟩ := aux_sym_5928.aux_sym_3836.conn.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f _ p.2), p.2, by rwa [h_step_19795], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [aux_sym_398]; exact (aux_sym_5928.aux_sym_3836.aux_sym_5928.mem _ hq).1)
    (fun aux_sym_6643 h0 => by
      rw [aux_sym_398] at h0
      obtain ⟨r', hr, 𝓑, aux_sym_3389, h_step_50005, aux_sym_6691⟩ := aux_sym_5928.aux_sym_3836.aux_sym_5928.loc _ h0
      refine ⟨r', hr, Set.image2 (fun c t w => f (w 0) (aux_sym_5466 (Function.invFun cls c).1 (t (aux_sym_4323 w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ aux_sym_3389, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (h_step_50005 t ht).2 (aux_sym_4323 w) (dist_mem_of_complex_lem_5 hr hw)
        have hm' := fun w hw => aux_sym_5928.aux_sym_3836.aux_sym_5928.aux_sym_940 _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (aux_sym_4323 (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (aux_sym_4323 w)) w :=
          ((h_step_50005 t ht).1 _ (dist_mem_of_complex_lem_5 hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => auxDef_2809 (Function.invFun cls c).1 (t (aux_sym_4323 w)).1) w :=
          DifferentiableAt.comp (g := auxDef_2809 (Function.invFun cls c).1) (f := fun w => (t (aux_sym_4323 w)).1) w
            ((h_step_14905 _ _).2 _ ((aux_sym_5928.aux_sym_3836.aux_sym_5928.mem _ (hm w hw)).2 _ (Function.invFun cls c).2)).1.differentiableAt d1.fst
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d1.snd i
        · have d3 : DifferentiableAt ℂ (fun w => aux_sym_2578 l c₀ (aux_sym_2646 b (auxDef_2809 (Function.invFun cls c).1 (t (aux_sym_4323 w)).1)) a) w :=
            DifferentiableAt.comp (g := fun v => aux_sym_2578 l c₀ (aux_sym_2646 b v) a)
              (f := fun w => auxDef_2809 (Function.invFun cls c).1 (t (aux_sym_4323 w)).1) w
              (complex_analytic_lem_45 aux_sym_8407 b (aux_ne_zero_lem_509 aux_sym_5928 b (hm' w hw)).1 (aux_ne_zero_lem_509 aux_sym_5928 b (hm' w hw)).2.1 l a).differentiableAt d2
          have aux_sym_5663 : DifferentiableAt ℂ (fun w : Fin (n + 1) → ℂ => w 0 ^ e) w := by fun_prop
          simp only [f, Sum.elim_inr, aux_sym_5466]
          exact aux_sym_5663.fun_mul d3
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := aux_sym_6691 _ hq (dist_mem_of_complex_lem_5 hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = aux_sym_5466 γ (t (aux_sym_4323 a.1)) from e']
        exact h_step_22216 ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm _ (aux_sym_4323 a.1, t (aux_sym_4323 a.1)) ((h_step_50005 t ht).2 _ (dist_mem_of_complex_lem_5 hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, aux_sym_8753, -, u4⟩, hφ⟩ := aux_sym_2720 _ hq
      have e0 : ∀ i, a.1 i = val φ (T i) := fun i => (iff_of_complex_option_lem_2.1 (rfl : aux_sym_4323 a.1 = aux_sym_4323 a.1) i).trans (iff_of_complex_option_lem_2.1 u1 i).symm
      refine ⟨φ, hφ, Prod.ext (funext e0) (e.trans (funext ?_))⟩
      rw [e0]
      rintro (i | ⟨_ | _, b⟩)
      exacts [aux_sym_8753 i, (u4 b b.2).1.symm, (u4 b b.2).2.symm])
    φ' (fun b hb => by rw [aux_sym_6589 b (aux_mem_lem_1384 hb), hs b hb])
    (by
      have e1 : (eval (aux_sym_4323 fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (aux_sym_1037 T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [aux_sym_4323, aux_sym_1037, aux_sym_6589 _ (aux_sym_3096.aux_sym_1568 T i), aux_sym_3096.eq_of_alg_hom_lem_170]
      rw [aux_sym_398]
      have h_step_35628 : aux_sym_3377 ≠ 0 := fun h_step_35628 => aux_sym_5928.nd (by rw [h_step_35628]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) h_step_35628 ?_
      refine aux_sym_3096.aux_injective_lem_138 hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (X 0 * aux_sym_3377)).symm.trans h0)
  have hz : ∀ k, IsAlgebraic ℚ (G.ζ l k) := fun k => (isAlgebraic_algHom_iff G.j.toRatAlgHom G.j.injective).1 (by
    show IsAlgebraic ℚ (G.j (G.ζ l k))
    rw [root]; exact aux_lem_30028 (by omega) k)
  have e0 := aux_sym_6589 _ (aux_sym_3096.aux_sym_1568 T 0)
  refine ⟨_, hq, congrArg aux_sym_4323 (funext fun i => aux_sym_6589 _ (aux_sym_3096.aux_sym_1568 T i)), fun i => ?_, fun k => ?_, fun a ha => ⟨?_, ?_⟩⟩
  · exact (congrFun e' (.inl i)).symm.trans (aux_sym_6589 _ (hξ i))
  · show G.j (s (G.ζ l k)) = _
    rw [hs _ (hz k), root]
  · exact (aux_sym_6589 _ (hU a ha).1).symm.trans ((congrFun e' (.inr (false, ⟨a, ha⟩))).trans (congrArg (· ^ e * _) e0))
  · exact (aux_sym_6589 _ (hU a ha).2).symm.trans ((congrFun e' (.inr (true, ⟨a, ha⟩))).trans (congrArg (· ^ e * _) e0))
end

theorem aux_lem_27657 (hC : aux_sym_5475.auxDef_14008) (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (hE : aux_sym_3096.auxDef_10730) (aux_sym_2373 : mvpolyIdealComplexDef_48) (hP1 : F.aux_sym_918) (aux_sym_2765 : auxDef_5463) (aux_sym_8407 : aux_sym_10729) (hA : auxDef_5434)
    (hi : complexSumDef_35) : ringHomAlgHomComplexDef_5 := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X₀ Z T ξ ev N c Y aux_sym_3377 𝒮 Γ ρ D aux_sym_5928 p₀ hp₀ hind
  classical
  haveI := aux_lem_22108 hC h_step_14905 aux_sym_5928.aux_sym_3836.aux_sym_5928 aux_sym_5928.aux_sym_3836.conn
  have hT := D.mod.basis
  have hξ := aux_mem_lem_196 D
  obtain ⟨e₀, he₀⟩ := sum_le_lem_334 hi lw D aux_sym_5928
  let W : Fin (n + 1) → aux_sym_10665 𝒮 := fun i => complexAnalyticDef_3 (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let aux_sym_5827 : MvPolynomial (Fin (n + 1)) ℚ →+* aux_sym_10665 𝒮 := eval₂Hom ((aux_sym_2745 𝒮).comp (algebraMap ℚ ℂ)) W
  have h_step_26083 : ∀ p : 𝒮, (aux_sym_6737 p).comp aux_sym_5827 = aux_sym_5629 fun i => p.1.1 (finSuccEquiv n i) := fun p => aux_eq_lem_244 fun i => by
    rw [aux_eq_lem_2813, RingHom.comp_apply, eval₂Hom_X']; rfl
  have int : ∀ b : aux_sym_10665 𝒮, (∀ p : 𝒮, aux_sym_6737 p b ∈ aux_sym_4464 p.1.1) → aux_sym_5827.IsIntegralElem b := fun b hb => by
    have c1 : Countable (MvPolynomial (Fin (n + 1)) ℚ) := Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp))
    have c2 : Countable (Polynomial (MvPolynomial (Fin (n + 1)) ℚ)) := Cardinal.mk_le_aleph0_iff.1
      (Polynomial.cardinalMk_le_max.trans (by simp))
    obtain ⟨P, hP⟩ := aux_eq_zero_lem_228 hC aux_sym_5928.aux_sym_3836.aux_sym_5928 aux_sym_5928.aux_sym_3836.conn (ι := {P : Polynomial (MvPolynomial (Fin (n + 1)) ℚ) // P.Monic})
      (fun P => P.1.eval₂ aux_sym_5827 b) fun p => by
        obtain ⟨P, h1, h2⟩ := aux_iff_lem_106.1 (aux_sym_3096.aux_iff_lem_386.2 fun O h1 h2 => aux_sym_3096.aux_iff_lem_386.1 (hb p) O
          (fun o => by simpa using h1 ((finSuccEquiv n).symm o)) h2 : aux_sym_6737 p b ∈ aux_sym_4464 fun i => p.1.1 (finSuccEquiv n i))
        exact ⟨⟨P, h1⟩, by rw [Polynomial.hom_eval₂, h_step_26083, h2]⟩
    exact ⟨P.1, P.2, hP⟩
  have aux_sym_10936 : ∀ i, aux_sym_5827.IsIntegralElem (W i) := fun i => int _ fun p => aux_sym_3096.aux_sym_1568 p.1.1 _
  have iC : ∀ z, IsAlgebraic ℚ z → aux_sym_5827.IsIntegralElem (aux_sym_2745 𝒮 z) := fun z hz => int _ fun _ => aux_mem_lem_1384 hz
  let aux_sym_6141 : Fin m → aux_sym_10665 𝒮 := fun i => complexAnalyticDef_3 (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, aux_sym_5827.IsIntegralElem (aux_sym_6141 i) := fun i => int _ fun p => (mvpoly_aeval_eq_lem_109 D aux_sym_5928 p.2).2.1 i
  let U : Bool → ℕ → AuxStruct24 (g + r) → aux_sym_10665 𝒮 := fun b L a => complexAnalyticDef_3 (fun p => aux_sym_2578 L c₀ (aux_sym_2646 b p.2.1) a) fun p hp =>
    AnalyticAt.comp (g := fun v => aux_sym_2578 L c₀ (aux_sym_2646 b v) a) (f := fun p : TM g r n m => p.2.1)
      (complex_analytic_lem_45 aux_sym_8407 b (aux_ne_zero_lem_509 aux_sym_5928 b hp).1 (aux_ne_zero_lem_509 aux_sym_5928 b hp).2.1 L a) (analyticAt_fst.comp analyticAt_snd)
  have aux_sym_1384 : ∀ b L a E (p : 𝒮), aux_sym_6737 p (W 0 ^ E * U b L a) = p.1.1 (finSuccEquiv n 0) ^ E * aux_sym_2578 L c₀ (aux_sym_2646 b p.1.2.1) a :=
    fun b L a E p => by rw [map_mul, map_pow]; rfl
  have iU : ∀ b (L k E : ℕ) (a : AuxStruct24 (g + r)), 0 < L → ∑ i, |a (.inr (Fin.natAdd g i))| ≤ 4 * L * k → e₀ k ≤ E →
      aux_sym_5827.IsIntegralElem (W 0 ^ E * U b L a) := fun b L k E a h1 h2 h3 => int _ fun p => by
    rw [aux_sym_1384, finSuccEquiv_zero]; exact he₀ p p.2 b L k E a h1 h2 (.inr h3)
  obtain ⟨h_step_31185, φ₀, e1, e2⟩ := aux_sym_5928.aux_sym_8060 p₀ hp₀
  have h_step_5858 : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := aux_lem_20466 hT φ₀ (by rw [funext (iff_of_complex_option_lem_2.1 e1)]; exact h_step_5858)
  have h_step_23378 : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (aux_sym_3096.aux_sym_1568 T i)).trans (iff_of_complex_option_lem_2.1 e1 i)
  have h_step_18486 : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := aux_lem_26030 hE hT.1 aux_sym_5827 (aux_sym_6737 ⟨p₀, hp₀⟩) j (by
    rw [h_step_26083]; exact aux_eq_lem_244 fun i => by rw [aux_eq_lem_2813, RingHom.comp_apply, aux_eq_lem_2813, h_step_23378])
  have aux_sym_6643 : p₀.1 (finSuccEquiv n 0) ≠ 0 := by rw [finSuccEquiv_zero]; exact aux_ne_zero_lem_977 aux_sym_5928 hp₀
  have aux_sym_9798 : ∀ (L : ℕ) k, ∃ z : 𝕃, 0 < L → z ∈ aux_sym_4464 T ∧ j z = aux_sym_10798 (2 * L) k := fun L k => by
    by_cases hL : 0 < L
    · obtain ⟨z, hz⟩ := h1 _ (iC _ (aux_lem_30028 (by omega : 0 < 2 * L) k))
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => (hL h).elim⟩
  have aux_sym_8402 : ∀ b (L : ℕ) a, ∃ z : 𝕃, 0 < L → j z = aux_sym_2578 L c₀ (aux_sym_2646 b p₀.2.1) a := fun b L a => by
    by_cases hL : 0 < L
    · have nn : 0 ≤ ∑ i, |a (.inr (Fin.natAdd g i))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      obtain ⟨z, -, hz⟩ := h1 _ (iU b L (∑ i, |a (.inr (Fin.natAdd g i))|).toNat _ a hL (by
        rw [Int.toNat_of_nonneg nn]; exact le_mul_of_one_le_left nn (by omega)) le_rfl)
      exact ⟨z / T 0 ^ _, fun _ => by rw [map_div₀, hz, aux_sym_1384, map_pow, h_step_23378, mul_div_cancel_left₀ _ (pow_ne_zero _ aux_sym_6643)]⟩
    · exact ⟨0, fun h => (hL h).elim⟩
  choose aux_sym_2361 aux_sym_7014 using aux_sym_9798
  choose V v1 using aux_sym_8402
  let G : aux_sym_9917 g r 𝕃 := ⟨aux_sym_2361, V false, V true, j, aux_sym_2646 false p₀.2.1, aux_sym_2646 true p₀.2.1⟩
  refine ⟨G, e₀ r, ⟨by rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext h_step_18486]; exact h_step_31185,
    fun L hL => ⟨fun k => (aux_sym_7014 L k hL.pos).2, fun a => ⟨v1 false L a hL.pos, v1 true L a hL.pos⟩⟩⟩, rfl, rfl,
    iff_of_complex_option_lem_2.2 h_step_23378, fun L hL e he => ?_⟩
  have aux_sym_9885 : ∀ b a, j (T 0 ^ e * V b L a) = aux_sym_6737 ⟨p₀, hp₀⟩ (W 0 ^ e * U b L a) := fun b a => by
    rw [aux_sym_1384, map_mul, map_pow, h_step_23378, v1 b L a hL.pos]
  have aux_sym_7007 := fun b a (ha : aux_sym_8115 L a) => iU b L r e a hL.pos (sum_le_lem_424 ha) he
  have aux_sym_9279 : ∀ b a, aux_sym_8115 L a → T 0 ^ e * V b L a ∈ aux_sym_4464 T := fun b a ha => by
    obtain ⟨z, aux_sym_1323, aux_sym_1492⟩ := h1 _ (aux_sym_7007 b a ha)
    rwa [← j.injective (aux_sym_1492.trans (aux_sym_9885 b a).symm)]
  have h3 : ∀ p ∈ 𝒮, ∃ φ : aux_sym_4464 T →+* ℂ, aux_sym_3254 G c₀ e L T ξ (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (aux_sym_6737 ⟨p, hp⟩)
    have k : ∀ b a, aux_sym_8115 L a → val ψ (T 0 ^ e * V b L a) = val ψ (T 0) ^ e * aux_sym_2578 L c₀ (aux_sym_2646 b p.2.1) a := fun b a ha => by
      rw [hψ _ (aux_sym_7007 b a ha) _ (aux_sym_9885 b a), aux_sym_1384, hψ _ (aux_sym_10936 0) _ (h_step_23378 0)]; rfl
    exact ⟨ψ, ⟨iff_of_complex_option_lem_2.2 fun i => hψ _ (aux_sym_10936 i) _ (h_step_23378 i), fun i => (hψ _ (iX i) _ (h_step_18486 i)).symm,
      fun k => hψ _ (iC _ (aux_lem_30028 (by have := hL.pos; omega) k)) _ (aux_sym_7014 L k hL.pos).2,
      fun a ha => ⟨k false a ha, k true a ha⟩⟩, fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨fun p hp => (h3 p hp).imp fun _ h => h.1, fun p hp e' => ?_, mem_of_ring_hom_alg_hom_lem_2 aux_sym_2373 hP1 h_step_14905 aux_sym_2765 aux_sym_8407 hA lw hT hξ aux_sym_5928 G hL.pos
    (fun a ha => ⟨aux_sym_9279 false a ha, aux_sym_9279 true a ha⟩) (fun k => (aux_sym_7014 L k hL.pos).2) h3⟩
  obtain ⟨ψ, ⟨u1, aux_sym_8753, aux_sym_10939, u4⟩, ha⟩ := h3 p hp
  obtain ⟨j', hj'⟩ := aux_lem_20466 hT ψ (by rw [funext (iff_of_complex_option_lem_2.1 u1), e']; exact h_step_5858)
  obtain ⟨s, hs⟩ := aux_eq_lem_4319 hT j j' fun i => by rw [hj' _ (aux_sym_3096.aux_sym_1568 T i), iff_of_complex_option_lem_2.1 u1 i, e', h_step_23378]
  have k : ∀ a ∈ aux_sym_4464 T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
  have aux_sym_5270 := (k _ (aux_sym_3096.aux_sym_1568 T 0)).symm
  exact ⟨s, fun a h => j.injective ((k a (aux_mem_lem_1384 h)).trans (ha a h)),
    iff_of_complex_option_lem_2.2 fun i => (k _ (aux_sym_3096.aux_sym_1568 T i)).trans (iff_of_complex_option_lem_2.1 u1 i), fun i => (aux_sym_8753 i).trans (k _ (hξ i)).symm,
    fun i => (k _ (aux_sym_7014 L i hL.pos).1).trans (aux_sym_10939 i),
    fun a h => ⟨(k _ (aux_sym_9279 false a h)).trans ((u4 a h).1.trans (congrArg (· ^ e * _) aux_sym_5270)),
      (k _ (aux_sym_9279 true a h)).trans ((u4 a h).2.trans (congrArg (· ^ e * _) aux_sym_5270))⟩⟩
end aux_sym_2832.aux_sym_7288.aux_sym_2249
