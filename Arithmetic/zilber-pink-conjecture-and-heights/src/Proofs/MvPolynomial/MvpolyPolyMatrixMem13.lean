import Proofs.MvPolynomial.MvpolyMatrixLinearMap24
import Proofs.MvPolynomial.MvpolyPolyMatrix79
import Proofs.Scheme.SchemeMvpolyPoly
import Proofs.Matrix.MatrixDetTraceEq3
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_298
open Matrix Complex Filter Topology Metric aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475
open aux_sym_9078 (aux_sym_5591 mvpolyComplexDistDef_12)
variable {D : AuxStruct54} {M : ℕ}

theorem aux_decl_429 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯} (h : aux_sym_9078.F.AuxNs400 X θ 𝒯) {y : A} (hy : y ∈ X) {c₀ : κ}
    (h0 : θ y c₀ ≠ 0) : ∃ T ∈ 𝒯, ∃ 𝒰 : Finset κ, T ⊆ 𝒰 ∧ c₀ ∈ 𝒰 ∧ y ∈ complexFinsetProdDef_5 X θ 𝒰 := by
  classical
  obtain ⟨T, hT, n⟩ := h.aux_sym_4076 y hy
  exact ⟨T, hT, insert c₀ T, Finset.subset_insert _ _, Finset.mem_insert_self _ _, hy, Finset.prod_ne_zero_iff.2 fun k hk =>
    (Finset.mem_insert.1 hk).elim (fun e => e ▸ h0) (Finset.prod_ne_zero_iff.1 n k)⟩

theorem aux_lem_13422 (n1 : aux_sym_10678) (t1 : aux_sym_9078.aux_sym_2976) : auxDef_12013 := by
  intro aux_sym_6753 aux_sym_9878 aux_sym_4083 aux_sym_10570 core mon top aux_sym_10594 ub conn D M κ _ θ 𝒯 hM h3 hB y c₀ aux_sym_8474 h0
  classical
  obtain ⟨c, hc⟩ := aux_sym_6753 D
  obtain ⟨a₀, ρ₀, aux_sym_4952, aux_sym_2464, aux_sym_6690, h₁, h₂⟩ := hc M
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have aux_sym_8152 := fun t ht => c.bij.2 _ (aux_sym_8474.2.1 t ht)
  obtain ⟨A, hA⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have lin : ∀ t ∈ ball (0 : ℂ) 1, ∀ p, c.cd (y t) p = ∑ i, LinearMap.toMatrix' A p i * D.co D.y₀ (y t) i := fun t ht p =>
    (congrFun (LinearMap.congr_fun hA _) p).symm.trans (by
      rw [← (aux_sym_8152 t ht).2.2]; exact congrFun (LinearMap.toMatrix'_mulVec A _).symm p)
  have aux_sym_5811 : aux_sym_9078.aux_sym_8435 fun t => c.cd (y t) := fun p =>
    (DifferentiableOn.fun_sum fun i _ => (aux_sym_8474.1 i).const_mul _).congr fun t ht => lin t ht p
  have han : AnalyticOnNhd ℂ (fun t => c.cd (y t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (aux_sym_5811 p).analyticOnNhd isOpen_ball t ht
  obtain ⟨T, hT, 𝒰, s1, s2, aux_sym_7098⟩ := aux_decl_429 hB.model (aux_sym_8474.2.1 0 hz) (h0 0 hz)
  obtain ⟨U, -, h_step_54887, hx, -, -, zc, im⟩ := ub D c M a₀ ρ₀ aux_sym_4952 aux_sym_2464 h₁ h₂ aux_sym_6690 κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  have m0 : c.cd (y 0) ∈ U.Ω := h_step_54887 ▸ ⟨(aux_sym_8152 0 hz).1, by rwa [Set.mem_preimage, (aux_sym_8152 0 hz).2.1]⟩
  obtain ⟨P, hP⟩ := zc ⟨_, m0⟩
  obtain ⟨f, hf⟩ := im _ m0
  obtain ⟨C, aux_sym_2158⟩ := conn D c M a₀ ρ₀ aux_sym_4952 aux_sym_2464 h₁ h₂ aux_sym_6690 κ θ 𝒯 U P c₀ f hM h3 hB hP
    (fun v aux_sym_6589 => ⟨Finset.prod_ne_zero_iff.1 (h_step_54887.subset aux_sym_6589).2.2 _ s2, fun k => by rw [hx]; rfl⟩) _ m0 hf
  obtain ⟨s, t, ρ, a, hP, hind⟩ := aux_sym_9878 _ _ U (fun t => c.cd (y t)) C (han 0 hz) fun h => by
    obtain ⟨t, ht, n⟩ := aux_sym_8474.2.2
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht
    exact n ((aux_sym_8152 t ht).2.1.symm.trans ((congrArg c.pt this).trans (aux_sym_8152 0 hz).2.1))
  have aux_sym_6682 : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have p0 := lt_min hP.pos one_pos
  replace hP : AuxStruct28 C _ (min ρ 1) a := ⟨p0, hP.complex_dist_fld_2.mono aux_sym_6682, hP.mem.mono_left aux_sym_6682, hP.aux_sym_5950.mono aux_sym_6682, fun Q h =>
    (n1 _).2 _ a (convex_ball _ _).isPreconnected hP.aux_sym_5950 hP.ind 0 (mem_ball_self hP.pos) Q
      (mem_of_superset (ball_mem_nhds 0 p0) h), hP.ne, fun p => (hP.dist_fld_13 p).imp fun _ x => ⟨x.1, fun w h => x.2 w (aux_sym_6682 h)⟩,
    fun p => (hP.aux_sym_9447 p).imp fun _ x => ⟨x.1, fun w h => x.2 w (aux_sym_6682 h)⟩,
    fun i j => (hP.dist_fld_12 i j).imp fun _ x => ⟨x.1, fun w h => x.2 w (aux_sym_6682 h)⟩⟩
  obtain ⟨R⟩ := aux_sym_4083 _ _ s t U _ C _ _ a hP
  obtain ⟨X⟩ := aux_sym_10570 _ _ s t U _ C _ _ a hP R
  obtain ⟨u, hu, S, Γ, 𝔥, E, -, aux_sym_5928, cn, -, sec, -, lie, aux_sym_8472, hE, aux_sym_398⟩ := core _ _ s t U _ C _ _ a hP X
  obtain ⟨V, hV⟩ := mon D c M a₀ ρ₀ aux_sym_4952 aux_sym_2464 h₁ h₂ aux_sym_6690 _ _ _ S Γ aux_sym_5928 cn
  have aux_sym_8407 : ∀ u ∈ X.Δ, u ∈ ball (0 : ℂ) 1 := fun u h => ball_subset_ball (min_le_right _ _) (X.sub h)
  have hS := fun u (h : u ∈ X.Δ) => (congrArg c.pt (X.aux_sym_5600 u h)).trans (aux_sym_8152 u (aux_sym_8407 u h)).2.1
  have aux_sym_5355 := (top D c M a₀ ρ₀ aux_sym_4952 aux_sym_2464 h₁ h₂ aux_sym_6690 _ Γ V 𝔥 E _ (aux_sym_8152 u (aux_sym_8407 u hu)).1 · hV lie aux_sym_8472 aux_sym_398 rfl)
  replace aux_sym_5355 := aux_sym_5355 ⟨_, (sec _ (X.aux_sym_8474.maps hu)).1, congrArg c.pt (X.aux_sym_5600 u hu)⟩
  obtain ⟨aux_sym_5270, aux_sym_5336⟩ := hV.aux_sym_10867 _ ⟨_, (sec _ (X.aux_sym_8474.maps hu)).1, hS u hu⟩
  obtain ⟨aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := aux_sym_10594 D V y u aux_sym_8474 (aux_sym_8407 u hu) aux_sym_5270.1 (mem_of_superset (X.aux_sym_8474.isOpen.mem_nhds hu)
    fun w hw => aux_sym_5336 ⟨_, (sec _ (X.aux_sym_8474.maps hw)).1, hS w hw⟩)
  refine ⟨V, aux_sym_5555, aux_sym_9236, fun a' b ha hb => ?_⟩
  have h1 := card_le_of_complex_dist_lem s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _
    ((t1 _ _ a' _ _ aux_sym_8474.1 aux_sym_5811 ha).2 fun p => ⟨Polynomial.X - Polynomial.C (∑ i, MvPolynomial.C (LinearMap.toMatrix' A p i) *
      MvPolynomial.X i), ⟨0, hz, ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩, fun t ht => by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        lin t ht p]
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_self]⟩) (by
    rintro (p | p) hp
    · exact ⟨p, fun u _ => rfl⟩
    · simp at hp)
  have h2 := card_le_of_complex_dist_lem s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u h => by
        rw [Sum.elim_inr, aux_sym_2158, hx]
        exact congrArg (aux_sym_9078.F.aux_sym_138 θ c₀ · (f p)) (aux_sym_8152 u h).2.1⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  rw [(aux_sym_8152 u (aux_sym_8407 u hu)).2.1, ← aux_sym_3657] at aux_sym_5355
  rw [Fintype.card_coe] at hE
  omega

theorem aux_lem_8056 : auxDef_8082 := by
  intro aux_sym_6753 aux_sym_5355 aux_sym_2362 aux_sym_3404 aux_sym_6376 mon ub D M κ _ θ 𝒯 hM h3 hB W hW
  obtain ⟨c, hc⟩ := aux_sym_6753 D
  obtain ⟨a, ρ, aux_sym_4952, aux_sym_2464, aux_sym_6690, h₁, h₂⟩ := hc M
  obtain ⟨-, -, -, -, aux_sym_5811⟩ := aux_sym_5355 D c
  have hWs : ∀ y ∈ W, y ∈ D.X := fun y h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨aux_sym_2778, hy1⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hB.model.ne aux_sym_2778 (hWs _ hy1))
  obtain ⟨T, hT, 𝒰, s1, s2, aux_sym_7098⟩ := aux_decl_429 hB.model (hWs _ hy1) h0
  obtain ⟨U, -, h_step_54887, hx, sep, -⟩ := ub D c M a ρ aux_sym_4952 aux_sym_2464 h₁ h₂ aux_sym_6690 κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  obtain ⟨hhom, hprime⟩ := aux_sym_2362 _ _ D.X θ 𝒰 _ s2
  obtain ⟨P, hP, aux_sym_5944, hiff⟩ := hprime (fun x hx0 => hB.model.image x
    (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ s2⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
      Finset.prod_ne_zero_iff.1 hx0 _ (s1 hk)⟩) W hW ⟨aux_sym_2778, hy1, aux_sym_7098⟩
  have hxp : ∀ v, U.x v = aux_sym_8103 θ c₀ 𝒰 (c.pt v) := fun v => by rw [hx]
  have h_step_48792 : ∀ y ∈ complexFinsetProdDef_5 D.X θ 𝒰, c.cd y ∈ U.Ω ∧ U.x (c.cd y) = aux_sym_8103 θ c₀ 𝒰 y := fun y h =>
    ⟨h_step_54887 ▸ ⟨(c.bij.2 y h.1).1, by rwa [Set.mem_preimage, (c.bij.2 y h.1).2.1]⟩, by rw [hxp, (c.bij.2 y h.1).2.1]⟩
  obtain ⟨n, i, Q, S, Γ, -, hcov, hconn, hS, h_step_19489⟩ := aux_sym_6376 _ _ U P hP fun z hz => by
    obtain ⟨y, hy, rfl⟩ := aux_sym_5944 hz
    exact ⟨_, (h_step_48792 y hy).1, (h_step_48792 y hy).2⟩
  have hO := fun p hp => h_step_54887.subset (hS p hp).1.2.1
  have ac := fun (γ : D.aux_sym_5807 M) p hp => (congrArg c.pt (aux_eq_lem_5262 γ (hO p hp).1)).trans (aux_sym_6690.aux_sym_283 γ (hO p hp).1)
  obtain ⟨V, hV⟩ := mon D c M a ρ aux_sym_4952 aux_sym_2464 h₁ h₂ aux_sym_6690 _ _ _ S Γ hcov hconn
  obtain ⟨Φ, hΦ, h_step_6692⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at h_step_6692
  have h_step_41714 : ∀ p ∈ S, c.pt p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp).2).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => c.pt p.2.1) '' S, Φ, V, ?_, hΦ, ?_, fun y hy h0 => ?_, fun f f' hf hf' h => ?_, hV.aux_sym_10867,
    fun x hx => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h_step_41714 p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, h_step_41714 p hp, (h_step_6692 _ (hO p hp).2.1).2 ⟨(hO p hp).2, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (h_step_6692 _ (hWs y hy)).1 h0
    obtain ⟨p, hp, hpx⟩ := h_step_19489 _ ((hiff _ h3).2 hy) h4
    obtain ⟨γ, -, hh⟩ := sep _ (hS p hp).1.2.1 _ (h_step_48792 y h3).1 (hpx.trans (h_step_48792 y h3).2.symm)
    exact ⟨γ.1, γ.2, _, ⟨p, hp, rfl⟩, (c.bij.2 y h3.1).2.1.symm.trans ((congrArg c.pt hh).trans (ac γ p hp))⟩
  · simp only [Set.forall_mem_image] at h ⊢
    exact aux_sym_3404 _ _ _ _ S Γ hcov hconn.isPreconnected (fun p => f (c.pt p.2.1)) (fun p => f' (c.pt p.2.1)) fun p hp =>
      ⟨((aux_sym_5811 f).1 hf _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl,
        ((aux_sym_5811 f').1 hf' _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl, h hp⟩
  · obtain ⟨m, t, γ, h1, h2⟩ := hV.span x hx
    have lv : ∀ j, γ j ∈ D.aux_sym_5807 M := fun j => (h1 j).elim fun δ z => z.2 ▸ δ.2
    refine ⟨m, t, γ, fun j => ⟨lv j, ?_⟩, Matrix.ext_of_mulVec_single fun k => L.aux_injective_lem_139 D.mem ?_⟩
    · obtain ⟨δ, hδ, e⟩ := h1 j
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hcov.aux_sym_940 δ hδ p hp, (ac δ p hp).trans (congrArg (aux_sym_47 · _) e)⟩
    · rw [L.aux_eq_lem_5927, h2, sum_mulVec, L.sum_eq_of_finset_lem_161]
      exact Finset.sum_congr rfl fun j _ => by
        rw [smul_mulVec, L.aux_sym_8511, sub_mulVec, one_mulVec, L.aux_sym_6328, L.aux_eq_lem_8366 (aux_sym_9507.aux_lem_7335 (lv j))]
end aux_sym_6671.aux_sym_298
