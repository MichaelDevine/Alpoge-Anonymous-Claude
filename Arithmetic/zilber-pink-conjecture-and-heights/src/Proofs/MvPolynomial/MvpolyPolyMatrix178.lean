import Mathlib
import Proofs.Matrix.MatrixDetSubmodule67
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_27386 : auxDef_12407 := by
  intro n1 aux_sym_9878 aux_sym_4083 aux_sym_10570 aux_sym_4656 aux_sym_9923 aux_sym_8407 aux_sym_6995 aux_sym_8371 h_step_19404 germ atlas fin g
  classical
  obtain ⟨M₀, aux_sym_7333, h_step_21305⟩ := atlas g
  refine ⟨M₀, aux_sym_7333, fun M hM hd r T c₀ ⟨aux_sym_5811, hs⟩ ⟨t1, aux_sym_799, aux_sym_8036⟩ h0 => ?_⟩
  obtain ⟨L, -, -, 𝒞, -, hcov⟩ := h_step_21305 M hM hd r c₀
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (aux_sym_1184 (T t)) = T t := fun t ht => aux_eq_lem_13595 (hs t ht).1
  set α : ℂ → complexDef_360 (g + r) := fun t => aux_sym_1184 (T t) with hα
  have h_step_14397 : ∀ t ∈ ball (0 : ℂ) 1, sym (α t) ∈ aux_sym_10858 g r := fun t ht => by rw [hsym t ht]; exact hs t ht
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (aux_sym_5811 p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨Y, -, hY⟩ := hcov (α 0) (h_step_14397 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  let C : AuxNs4271 Y.U (α 0) := { Y.C with mem := Y.full.all.1 ▸ hY }
  have hF : aux_sym_142 Y.U C := ⟨Y.full.all, Y.full.sign, Y.full.aux_sym_939, Y.full.aux_sym_1184⟩
  obtain ⟨s, t, ρ, a, hP, hind⟩ := aux_sym_9878 _ _ Y.U α C (han 0 hz) fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h aux_sym_799
    exact aux_sym_8036 (by rw [← hsym _ aux_sym_799, ← hsym _ hz]; exact congrArg sym this)
  obtain ⟨R⟩ := aux_sym_4083 _ _ s t Y.U _ C α ρ a hP
  obtain ⟨X⟩ := aux_sym_10570 _ _ s t Y.U _ C α ρ a hP R
  obtain ⟨hcan, aux_sym_6395, aux_sym_3753, h_step_16265, h_step_20501⟩ := aux_sym_9923 _ _ s t Y.U _ C α ρ a X
  have aux_sym_10106 := aux_sym_4656 _ _ s t Y.U _ C α ρ a hP X
  obtain ⟨aux_sym_8753, hu2, hsum, h_step_8297, hmem⟩ := aux_sym_8407 _ _ X.c a X.Δ X.D X.aux_sym_8474 hcan aux_sym_6395 aux_sym_3753 h_step_16265
  have hw0 : a aux_sym_8753 ∈ X.D := X.aux_sym_8474.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a aux_sym_8753), w ∈ X.D := X.aux_sym_8474.fld_1737.mem_nhds hw0
  have hΔ : ∀ᶠ u in 𝓝 aux_sym_8753, u ∈ X.Δ := X.aux_sym_8474.isOpen.mem_nhds hu2
  have hG : C.G = C.aux_sym_5986 := funext fun v => by simp [AuxNs4271.G, hF.all.2]
  have hc : (fun w => 1 * X.aux_sym_7426 w * (C.aux_sym_5986 (X.s w))⁻¹) = X.c := funext fun w => by
    rw [Matrix.one_mul, ← hG]; rfl
  have hg0 : matrixDef_329 ℂ X.aux_sym_7426 {a aux_sym_8753} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.aux_sym_8735 i j _ hw0
  have aux_sym_6589 : ∀ i : t, ev (sym (α aux_sym_8753)) (aux_sym_165 X.c (.inr i) (a aux_sym_8753)) = 0 := fun i => by
    have hz := (aux_sym_10106 _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [h_step_20501 _ hw0 _ hz.2, ← (X.val aux_sym_8753 hu2).1]
    exact aux_sym_6995 _ _ X.aux_sym_7426 X.σ _ _ hg0 (X.complex_fld_6 _ hw0) (hD.mono fun w hw => (aux_sym_10106 w hw).2.1) (X.aux_sym_1312 _ hw0).2.1 hz.1
  obtain ⟨E, hE, aux_sym_398⟩ := aux_sym_8371 _ s t (sym (α aux_sym_8753)) (fun i => aux_sym_165 X.c i (a aux_sym_8753))
    (fun i => deriv (fun t => a t i) aux_sym_8753) aux_sym_6589 hsum (X.aux_sym_8472 aux_sym_8753 hu2)
  have hdn : AuxNs534 X.c (a aux_sym_8753) := by
    rintro ψ hψ ⟨D', hD', P, hP0, hP1⟩ aux_sym_5181
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hD')
    have aux_sym_7163 := (X.aux_sym_8474.aux_sym_5420 aux_sym_8753 hu2).continuousAt.tendsto
    have h1 : ∀ᶠ u in 𝓝 aux_sym_8753, DifferentiableAt ℂ (fun u => ψ (a u)) u ∧ fderiv ℂ (fun u => ψ (a u)) u = 0 := by
      filter_upwards [hΔ, aux_sym_7163.eventually aux_sym_5181, aux_sym_7163.eventually hψ.eventually_analyticAt] with u hu hk h_step_23711
      have hau := (X.aux_sym_8474.aux_sym_5420 u hu).differentiableAt
      refine ⟨h_step_23711.differentiableAt.comp u hau, ?_⟩
      rw [fderiv_fun_comp u h_step_23711.differentiableAt hau]
      ext1
      refine hk (fderiv ℂ a u 1) ?_
      rw [← deriv_eq_lem_19 (fun i j => (hcan i j _ (X.aux_sym_8474.maps hu)).differentiableAt) hau,
        eq_of_nhds_lem_7 (Filter.mem_of_superset (X.aux_sym_8474.isOpen.mem_nhds hu) aux_sym_3753), eq_zero_of_matrix_lem_41]
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h3 : ∀ᶠ u in 𝓝 aux_sym_8753, ψ (a u) - ψ (a aux_sym_8753) = 0 := Filter.mem_of_superset (ball_mem_nhds _ hη) fun u hu =>
      sub_eq_zero.2 (isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball _ _).isPreconnected
        (fun y hy => (h2 y hy).1.differentiableWithinAt) (fun y hy => (h2 y hy).2) hu (mem_ball_self hη))
    have h4 := (n1 _).1 (ball (a aux_sym_8753) ε) (fun w => ψ w - ψ (a aux_sym_8753)) a aux_sym_8753 isOpen_ball (convex_ball _ _).isPreconnected
      (fun w hw => (hb w hw).1.sub analyticAt_const)
      ⟨P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C (ψ (a aux_sym_8753)))),
        Polynomial.comp_X_add_C_ne_zero_iff.2 hP0, fun w hw => by
          simpa [aux_sym_7206, Polynomial.map_comp, Polynomial.eval_comp] using hP1 w (hb w hw).2⟩
      (X.aux_sym_8474.ind aux_sym_8753 hu2) ((aux_sym_7163.eventually (ball_mem_nhds _ hε)).and h3)
    exact Filter.mem_of_superset (ball_mem_nhds _ hε) fun w hw => sub_eq_zero.1 (h4 w hw)
  have aux_sym_9899 := fin g r _ _ Y.U _ C X.Q X.D (a aux_sym_8753) X.s X.aux_sym_7426 1 Y.mu hF
    ⟨⟨X.aux_sym_8474.fld_1737, X.aux_sym_8474.conv, hw0⟩, ⟨X.aux_sym_6307, X.aux_sym_8735⟩, fun w hw => ⟨⟨(X.aux_sym_2835 w hw).1, C.sub (X.aux_sym_1312 w hw).1, fun j => by
      have := (X.aux_sym_2835 w hw).2 j
      rw [← (aux_sym_10106 w hw).1] at this
      exact this⟩, (X.aux_sym_1312 w hw).2.1⟩, by rw [Matrix.one_mul, X.aux_sym_5600 aux_sym_8753 hu2, ← hG]; exact (X.val aux_sym_8753 hu2).2.2⟩
  simp only [hc] at aux_sym_9899
  obtain ⟨S, Γ, 𝔩, 𝔫, -, hn, h_step_6366, h_step_23904⟩ := aux_sym_9899 hdn h_step_8297 hmem
  rw [X.aux_sym_5600 aux_sym_8753 hu2] at h_step_23904
  have hB : ∀ u ∈ X.Δ, sym (α u) ∈ (fun p : aux_sym_953 (g + r) (s ⊕ t) (aux_sym_8611 (g + r) × aux_sym_8611 (g + r)) => sym p.2.1) '' S :=
    fun u hu => ⟨_, h_step_6366 _ (X.aux_sym_8474.maps hu), congrArg sym (X.aux_sym_5600 u hu)⟩
  obtain ⟨h_step_28412, hsub, -⟩ := hn.aux_sym_9307 _ (hB aux_sym_8753 hu2)
  have g1 := (germ g r 𝔩 (sym (α aux_sym_8753))).2 α (ball 0 ρ) (convex_ball _ _).isPreconnected hP.complex_dist_fld_2
    (fun u hu => Y.mu.mem _ (C.sub (hP.mem hu))) aux_sym_8753 (X.sub hu2) (hΔ.mono fun u hu => hsub (hB u hu))
  have g2 := (germ g r 𝔩 (sym (α aux_sym_8753))).2 α (ball 0 1) (convex_ball _ _).isPreconnected han h_step_14397 0 hz
    (Filter.mem_of_superset (ball_mem_nhds _ hP.pos) g1)
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := (h_step_19404 g r 𝔩 _ h_step_28412).2.1 _ (g2 0 hz)
  rw [hsym 0 hz] at aux_sym_5336 aux_sym_5555 aux_sym_3657
  refine ⟨𝔩, aux_sym_5336, fun u hu => by rw [aux_sym_5555, ← hsym u hu]; exact g2 u hu, fun a' b ha hb => ?_⟩
  choose f hf using Y.cf
  have h_step_5858 : mvpolyComplexEventuallyDef_8 0 fun u (i : s) => Sum.elim (α u) (fun p => F.aux_sym_138 (co M) c₀ (T u) (f p)) i.1 := fun P hP' => by
    refine hind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    have : (fun p => Y.U.x (α u) (C.f p)) = fun p => F.aux_sym_138 (co M) c₀ (T u) (f p) := funext fun p => by
      rw [show C.f p = Y.ι (f p) from hf p, (Y.rat _ (C.sub (hP.mem h2))).2, hsym u h3]
    rw [this]
    exact h1
  have h1 := card_le_of_complex_dist_lem s _ h_step_5858 (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _ ha (by
    rintro (p | p) hp
    · exact ⟨p.1, fun u _ => rfl⟩
    · simp at hp)
  have h2 := card_le_of_complex_dist_lem s _ h_step_5858 (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  have h5 := h_step_23904 E aux_sym_398
  rw [Fintype.card_coe] at hE
  omega

theorem finset_iff_of_complex_lem {g r M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} {x : aux_sym_3063 g r M → ℂ} (h : aux_sym_10349 𝒯 x) :
    ∃ 𝒰 : Finset (aux_sym_3063 g r M), aux_sym_6058 𝒯 𝒰 ∧ ∀ k, k ∈ 𝒰 ↔ x k ≠ 0 := by
  classical
  obtain ⟨⟨T, hT, h1⟩, h2⟩ := h
  refine ⟨Finset.univ.filter fun k => x k ≠ 0, ⟨⟨T, hT, fun c hc => ?_⟩, fun o => (h2 o).imp fun c hc => ?_⟩,
    fun k => by simp⟩
  · simpa using Finset.prod_ne_zero_iff.1 h1 c hc
  · simpa using hc

theorem of_complex_finset_lem {g r M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} {𝒰 : Finset (aux_sym_3063 g r M)} (h : aux_sym_6058 𝒯 𝒰)
    {x : aux_sym_3063 g r M → ℂ} (hx : ∏ k ∈ 𝒰, x k ≠ 0) : aux_sym_10349 𝒯 x := by
  obtain ⟨⟨T, hT, h1⟩, h2⟩ := h
  rw [Finset.prod_ne_zero_iff] at hx
  exact ⟨⟨T, hT, Finset.prod_ne_zero_iff.2 fun c hc => hx _ (h1 c hc)⟩, fun o => (h2 o).imp fun c hc => hx _ hc⟩

theorem aux_lem_18240 : auxDef_12664 := by
  intro good h_step_37193 aux_sym_9404 cl aux_sym_4079 aux_sym_2362 aux_sym_2578 root aux_sym_6376 h_step_54559 least g
  obtain ⟨M₀, aux_sym_7333, h_step_21305⟩ := good g
  refine ⟨M₀, aux_sym_7333, fun M hM hd r W hW => ?_⟩
  obtain ⟨c, 𝒯, hG⟩ := h_step_21305 M hM hd
  have hB := aux_sym_9404 g r M c 𝒯 hG
  have hWs : ∀ T ∈ W, T ∈ aux_sym_10858 g r := fun T h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨T1, aux_sym_9572⟩ := hW.2.1
  obtain ⟨𝒰, h_step_34892, h𝒰⟩ := finset_iff_of_complex_lem (hB.off T1 (hWs _ aux_sym_9572))
  obtain ⟨c₀, hc₀⟩ := h_step_34892.2 none
  obtain ⟨U, ⟨hΓ, h_step_54887, hx⟩, hU, -⟩ := (aux_sym_2578 g r M c 𝒯 hG).2 𝒰 h_step_34892 _ hc₀
  obtain ⟨hhom, hprime⟩ := aux_sym_2362 _ _ (aux_sym_10858 g r) (co M) 𝒰 _ hc₀
  obtain ⟨𝔭, -, h_step_13091⟩ := (h_step_37193 g r).2.1
  obtain ⟨P, hP, aux_sym_5944, hiff⟩ := hprime (fun x hx0 hrel => by
    have := (cl g r M c 𝒯 hG 𝔭 T1 (h_step_13091 T1 (hWs _ aux_sym_9572)).1).2.2.2 x (of_complex_finset_lem h_step_34892 hx0)
    rw [(h_step_13091 T1 (hWs _ aux_sym_9572)).2.1] at this
    exact this hrel) W hW ⟨T1, aux_sym_9572, hWs _ aux_sym_9572, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have h_step_48792 : ∀ T ∈ complexFinsetProdDef_5 (aux_sym_10858 g r) (co M) 𝒰, aux_sym_1184 T ∈ U.Ω ∧ U.x (aux_sym_1184 T) = aux_sym_8103 (co M) (none, c₀) 𝒰 T := fun T h => by
    rw [h_step_54887, hx, Set.mem_preimage]
    simp only [aux_eq_lem_13595 h.1.1]
    exact ⟨h, trivial⟩
  obtain ⟨n, i, Q, S, Γ, hle, hcov, hconn, hS, h_step_19489⟩ := aux_sym_6376 _ _ U P hP fun z hz => by
    obtain ⟨T, hT, rfl⟩ := aux_sym_5944 hz
    exact ⟨_, (h_step_48792 T hT).1, (h_step_48792 T hT).2⟩
  have h_step_17338 : ∀ p ∈ S, p.2.1 ∈ U.Ω := fun p hp => (hS p hp).1.2.1
  have hO : ∀ p ∈ S, sym p.2.1 ∈ complexFinsetProdDef_5 (aux_sym_10858 g r) (co M) 𝒰 := fun p hp => by
    have := h_step_17338 p hp
    rwa [h_step_54887] at this
  have hxp : ∀ v, U.x v = aux_sym_8103 (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  obtain ⟨𝔩, 𝔫, hn⟩ := h_step_54559 g r _ _ Q.h S Γ ⟨hcov, hconn, fun γ hγ => (hU.aux_sym_5410 γ (hle hγ)).1,
    fun p hp => hU.mem _ (h_step_17338 p hp), fun β hβ => hU.lift (root _ _ _ _ U Q S β (fun p hp => (hS p hp).1) hβ).1⟩
  obtain ⟨Φ, hΦ, h_step_6692⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at h_step_6692
  have h_step_41714 : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp)).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => sym p.2.1) '' S, Φ, 𝔩, ?_, hΦ, ?_, fun T hT h0 => ?_,
    fun T hT => ⟨(hn.aux_sym_9307 T hT).1, (hn.aux_sym_9307 T hT).2.1, least g r _ Γ 𝔩 𝔫 hn T hT⟩, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h_step_41714 p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, h_step_41714 p hp, (h_step_6692 _ (hO p hp).1).2 ⟨hO p hp, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (h_step_6692 _ (hWs T hT)).1 h0
    obtain ⟨p, hp, hpx⟩ := h_step_19489 _ ((hiff _ h3).2 hT) h4
    obtain ⟨γ, hγ, hh⟩ := hU.sep _ (h_step_17338 p hp) _ (h_step_48792 T h3).1 (hpx.trans (h_step_48792 T h3).2.symm)
    refine ⟨γ, hΓ ▸ hγ, _, ⟨p, hp, rfl⟩, ?_⟩
    rw [← ((aux_sym_4079 _ _).2 γ (U.aux_sym_8917 γ hγ _ (h_step_17338 p hp))).2.1, ← hh, aux_eq_lem_13595 (hWs T hT).1]
  · obtain ⟨k, t, γ, h1, h2⟩ := hn.span A hA
    exact ⟨k, t, γ, fun j => ⟨hΓ ▸ hle (h1 j), (hn.aux_sym_940 _ (h1 j)).2.1⟩, h2⟩

end aux_sym_2832.aux_sym_5475
