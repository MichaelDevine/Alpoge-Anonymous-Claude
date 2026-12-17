import Proofs.MvPolynomial.MvpolyMatrixDetMem12
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.AuxNs1875
open Matrix Complex Filter Topology Metric aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475 aux_sym_6671.aux_sym_298 aux_sym_6671.L NormedSpace
def subalgebraComplexEventuallyDef : Prop := auxDef_13075 fun D M _ _ θ => ∀ W, aux_sym_9078.F.auxDef_14139 D.X (aux_sym_9078.F.aux_sym_4243 θ) W →
  ∃ (B : Set (aux_sym_3583 D.n ℝ)) (h : aux_sym_3583 D.n ℝ → ℂ) (U : aux_sym_5898 D.n), B ⊆ W ∧ h ∈ aux_sym_9078.F.aux_sym_4243 θ ∧ (∃ y ∈ W, h y ≠ 0) ∧
    (∀ y ∈ W, h y ≠ 0 → y ∈ aux_sym_1032 (D.aux_sym_5807 M) B) ∧ D.auxDef_5201 B ∧
    (∀ y ∈ B, D.AuxNs458 U y ∧ B ⊆ D.aux_sym_179 U y ∧ ∀ f, D.aux_sym_8435 f → (∀ᶠ x in 𝓝[B] y, f x = 0) → ∀ x ∈ B, f x = 0) ∧
    ∃ Γ ≤ D.aux_sym_5807 M, ∃ 𝓡 : Subalgebra ℂ (aux_sym_3583 D.n ℝ → ℂ), (∀ γ ∈ Γ, ∀ y ∈ B, aux_sym_47 γ y ∈ B) ∧ N.MatrixDetNs5.aux_sym_9621 𝓡 aux_sym_135 ∧
      ∀ F ∈ 𝓡, ∀ x, (∀ γ ∈ Γ, F (aux_sym_47 γ x) = 0) → ∀ y ∈ B, ∀ z ∈ aux_sym_4713 U, ∀ γ ∈ Γ,
        F (aux_sym_47 γ (exp (ad D.L ℝ (ad D.L ℝ y *ᵥ z)) *ᵥ x)) = 0
theorem aux_lem_24318 (u1 : aux_sym_4540) (aux_sym_8753 : aux_sym_9513) (key : aux_sym_4376) (aux_sym_1338 : auxDef_6274) (aux_sym_6753 : auxDef_11976) (aux_sym_5355 : auxDef_229) (aux_sym_2362 : mvpolyIdealComplexDef_47) (aux_sym_6006 : aux_sym_298.auxDef_14008) (aux_sym_3404 : aux_sym_298.mvpolySubgroupComplexDef_6)
    (aux_sym_6376 : aux_sym_298.mvpolyIdealSubgroupDef) (mon : aux_sym_298.auxDef_11167) (ub : aux_sym_9017) : subalgebraComplexEventuallyDef := by
  intro D M κ _ θ 𝒯 hM h3 hB W hW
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
  obtain ⟨R, r1, r2⟩ := aux_sym_1338 D c M a ρ aux_sym_4952 aux_sym_2464 h₁ h₂ aux_sym_6690
  obtain ⟨Φ, hΦ, h_step_6692⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at h_step_6692
  have h_step_41714 : ∀ p ∈ S, c.pt p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp).2).1 (hxp _ ▸ (hS p hp).2.1)
  have aux_sym_5420 := fun f hf p hp => ((aux_sym_5811 f).1 hf _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp (analyticAt_snd (p := p))) rfl
  have aux_sym_1252 : ∀ γ x, aux_sym_3459 (R.ρ γ) *ᵥ x = aux_sym_47 γ.1 x := fun γ x => congrArg (aux_sym_3459 · *ᵥ x) (r1 γ)
  refine ⟨(fun p => c.pt p.2.1) '' S, Φ, V, ?_, hΦ, ?_, fun y hy h0 => ?_, fun f f' hf hf' h => ?_,
    fun y hy => ⟨(hV.aux_sym_10867 y hy).1, (hV.aux_sym_10867 y hy).2, fun f hf z => ?_⟩, Γ.map (D.aux_sym_5807 M).subtype,
    Subgroup.map_subtype_le _, aux_sym_299 R, ?_, aux_sym_363 u1 aux_sym_8753 D.mem (fun γ => r1 γ ▸ aux_eq_lem_13218 (aux_sym_9507.aux_lem_7335 γ.2))
      fun w => ⟨_, (r2 w).trans (aux_sym_8511 _ _).symm⟩, fun F hF x z => ?_⟩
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
      ⟨aux_sym_5420 f hf p hp, aux_sym_5420 f' hf' p hp, h hp⟩
  · obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨r, aux_sym_6612, 𝓑, -, aux_sym_8407, aux_sym_6691⟩ := hcov.loc p.1 (hcov.mem p hp).1
    obtain ⟨γ, hγ, σ, hσ, e⟩ := aux_sym_6691 p hp (mem_ball_self aux_sym_6612)
    have m := (aux_sym_8407 σ hσ).2 _ (mem_ball_self aux_sym_6612)
    have t := ((aux_sym_8407 σ hσ).1 _ (mem_ball_self aux_sym_6612)).continuousAt
    have t1 := (((aux_sym_4079 _ (σ p.1).1).2 γ ((hcov.mem _ m).2 γ hγ)).1.continuousAt.comp (f := fun w => (σ w).1) t.fst).prodMk t.snd
    have ev := mem_of_superset (ball_mem_nhds p.1 aux_sym_6612) fun w hw => hcov.aux_sym_940 γ hγ _ ((aux_sym_8407 σ hσ).2 w hw)
    have tt : Tendsto (fun w => c.pt (aux_sym_5466 γ (σ w)).1) (𝓝 p.1) (𝓝[(fun p => c.pt p.2.1) '' S] c.pt p.2.1) :=
      tendsto_nhdsWithin_iff.2 ⟨(c.aux_sym_5420.1 _ (hO p hp).1).continuousAt.tendsto.comp (by rw [e]; exact t1.fst),
        mem_of_superset ev fun w hw => ⟨_, hw, rfl⟩⟩
    exact Set.forall_mem_image.2 (aux_sym_6006 _ _ _ _ S Γ hcov hconn.isPreconnected (fun p => f (c.pt p.2.1))
      (fun p hp => (aux_sym_5420 f hf p hp).restrictScalars) ⟨p.1, fun w => aux_sym_5466 γ (σ w), t1, Filter.Eventually.and ev
        (tt.eventually z)⟩)
  · rintro _ ⟨δ, hδ, rfl⟩ _ ⟨p, hp, rfl⟩
    exact ⟨_, hcov.aux_sym_940 δ hδ p hp, ac δ p hp⟩
  rintro _ ⟨p, hp, rfl⟩ w hw _ ⟨δ, hδ, rfl⟩
  refine (congrArg F (aux_sym_1252 δ _)).symm.trans (aux_sym_1289 key hcov hconn hF (fun γ m => aux_sym_1252 γ x ▸ z _ ⟨γ, m, rfl⟩)
    (Submodule.mem_comap.1 (aux_sym_10238 (L := D.L) (y := c.pt p.2.1) (W := Submodule.comap (aux_sym_5248 D.L ℝ) _) (fun x hx => ?_) w hw)) δ hδ)
  obtain ⟨m, t, γ, h1, h2⟩ := hV.span x hx
  have e : ad D.L ℚ x = ∑ j, t j • (aux_sym_5088 (γ j) - 1) := Matrix.ext_of_mulVec_single fun k => aux_injective_lem_139 D.mem (by
    rw [aux_eq_lem_5927, h2, sum_mulVec, sum_eq_of_finset_lem_161]
    exact Finset.sum_congr rfl fun j _ => by
      rw [smul_mulVec, aux_sym_8511, sub_mulVec, one_mulVec, aux_sym_6328, show aux_sym_5088 (γ j) = aux_sym_7426 ℚ (γ j) from rfl,
        aux_eq_lem_8366 (aux_sym_9507.aux_lem_7335 (M := M) ((h1 j).elim fun δ z => z.2 ▸ δ.2))])
  rw [aux_eq_lem_10312, aux_eq_lem_11692, e, show aux_sym_4062 (∑ j, t j • (aux_sym_5088 (γ j) - 1)) = ∑ j, (t j : ℝ) • (aux_sym_7426 ℝ (γ j) - 1) from
    Matrix.ext fun i l => by simp [aux_sym_4062, aux_sym_5088, Matrix.sum_apply, one_apply, apply_ite (Rat.cast : ℚ → ℝ)], sum_mulVec]
  refine neg_mem (sum_mem fun j _ => ?_)
  obtain ⟨β, hβ, b⟩ := h1 j
  rw [smul_mulVec, sub_mulVec, one_mulVec]
  refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (two_ne_zero' ℝ)).1
    (Submodule.subset_span ⟨_, hcov.aux_sym_940 β hβ p hp, p, hp, ?_⟩))
  rw [r2, r2, map_smul, map_sub, smul_sub, ← b]
  exact congrArg (fun y => (2 : ℝ) • ad D.L ℝ y - _) (ac β p hp).symm

theorem aux_lem_23876 (ch : N.aux_sym_8136) (aux_sym_5791 : F.aux_sym_10759) (al : auxDef_9491) (aux_sym_3939 : F.compactDef_3) (aux_sym_6313 : subalgebraComplexEventuallyDef) : mvpolyComplexEventuallyDef_14 := fun D M κ _ θ 𝒯 M0 aux_sym_7414 hB => by
  have a1 : ∀ x : aux_sym_3583 D.n ℝ, aux_sym_47 1 x = x := fun x => (congrArg (· *ᵥ x) aux_eq_lem_9070).trans (one_mulVec x)
  refine ⟨fun x hx P z y' hy' => ?_, fun W hW => ?_⟩
  · have n0 : D.aux_sym_5787 ⊤ D.y₀ := ⟨aux_sym_9507.aux_mem_lem_1004, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩
    have hW := (al D M _ θ 𝒯 M0 aux_sym_7414 hB _ _ n0).1
    obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, Γ, le, 𝓡, -, aux_sym_2167, k⟩ := aux_sym_6313 D M _ θ 𝒯 M0 aux_sym_7414 hB _ hW
    obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
    obtain ⟨t, sub, -⟩ := h3 y hy
    have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D M _ θ 𝒯 M0 aux_sym_7414 hB _ _ t.1).1.1
      ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
        (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
        fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
    obtain ⟨γ, hγ, aux_sym_10106⟩ := (aux_sym_3939 D U y t.1).2 M _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m, (a1 x).symm⟩
    have h7 : D.X ⊆ D.aux_sym_179 U y := by
      have := Set.image_mono (f := aux_sym_47 γ⁻¹) (show D.X ⊆ _ from fun x m => aux_sym_10106 ⟨m, aux_lem_29828⟩)
      rwa [(aux_sym_9507.aux_lem_7335 (inv_mem hγ)).2, ← aux_sym_10662, inv_mul_cancel, aux_sym_324] at this
    obtain ⟨F, hF, e⟩ := aux_sym_373 ch aux_sym_2167 P
    obtain ⟨z₁, aux_sym_7635, e1⟩ := exp_eq_lem_28 aux_sym_5791 t.1 (h7 hx)
    obtain ⟨z₂, aux_sym_4725, e2⟩ := exp_eq_lem_28 aux_sym_5791 t.1 (h7 hy')
    have := k F hF _ (k F hF x (fun γ m => (e _ (aux_sym_9507.aux_sym_9938 (aux_sym_9507.aux_lem_7335 (le m)) hx)).1 (z γ (le m))) y hy _ (neg_mem aux_sym_7635))
      y hy _ aux_sym_4725 1 (one_mem _)
    rw [a1, e1, mulVec_neg, aux_eq_lem_14178, mulVec_mulVec y, mul_eq_one_comm.1 (aux_eq_lem_7269 _), one_mulVec, ← e2] at this
    exact (e _ hy').2 this
  obtain ⟨B, h, U, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226, Γ, -, 𝓡, st, aux_sym_2167, k⟩ := aux_sym_6313 D M _ θ 𝒯 M0 aux_sym_7414 hB _ hW
  refine ⟨B, h, U, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, fun y hy => ⟨(aux_sym_4226 y hy).1, (aux_sym_4226 y hy).2.1, (aux_sym_4226 y hy).2.2, fun P z x hx => ?_⟩⟩
  obtain ⟨F, hF, e⟩ := aux_sym_373 ch aux_sym_2167 P
  obtain ⟨w, i, e1⟩ := exp_eq_lem_28 aux_sym_5791 (aux_sym_4226 y hy).1.1 hx
  have := k F hF y (fun γ m => (e _ ((aux_sym_4226 y hy).2.1 (st γ m y hy)).1).1 (z _ (st γ m y hy))) y hy w i 1 (one_mem _)
  rw [a1, ← e1] at this
  exact (e _ hx.1).2 this
end aux_sym_6671.H.AuxNs1875
