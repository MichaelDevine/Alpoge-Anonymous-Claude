import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrix79
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_9538 : auxDef_8037 := by
  intro aux_sym_8021 aux_sym_10609 c1 aux_sym_8034 aux_sym_6006 f1 aux_sym_2616 aux_sym_9157 g m _ U P hP aux_sym_5944
  set Z := MvPolynomial.zeroLocus ℂ P with h_step_28647
  have h_step_17180 : MvPolynomial.vanishingIdeal ℂ Z = P := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
  have aux_sym_8036 : Z.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, MvPolynomial.vanishingIdeal_empty] at h_step_17180
    exact hP.ne_top h_step_17180.symm
  obtain ⟨s, hind, halg⟩ := (aux_sym_8021 _ m Z id).1 aux_sym_8036
  let e := s.equivFin.symm
  let i : Fin s.card → m := fun k => (e k).1
  have h_step_5858 : AuxNs5657 Z fun z => z ∘ i := hind.of_complex_lem_2 e.injective
  have h_step_3772 : ∀ j, AuxNs1017 Z (fun z => z ∘ i) fun z => z j := fun j =>
    AuxNs1017.of_complex_lem_106 e.symm.injective (by simpa [i] using halg j)
  choose R hR h_step_12408 using h_step_3772
  obtain ⟨Q, hQ⟩ := aux_sym_10609 (Fin s.card) (m ⊕ Empty) (Sum.elim R Empty.elim) (by
    rintro (j | j)
    exacts [hR j, j.elim])
  have heq : ∀ z ∈ Z, ∀ j, aux_sym_7206 (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j => by
    obtain ⟨n, hn, c, hc⟩ := hQ (.inl j)
    have h1 := congrArg (fun A => aux_sym_7206 A (z ∘ i) (z j)) hc
    have h2 := h_step_12408 j z hz
    simp only [aux_sym_7206, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul,
      Sum.elim_inl] at h1 h2 ⊢
    rw [h2, zero_mul] at h1
    exact pow_eq_zero_iff hn.ne' |>.1 h1
  have hdom := f1 m _ Z i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ h_step_5858 heq
  rw [h_step_17180] at hdom
  have aux_sym_446 : IsClosed Z := by
    have : Z = ⋂ p ∈ P, {x | MvPolynomial.eval x p = 0} := by
      ext x
      simp [h_step_28647, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  obtain ⟨aux_sym_6643, σ, hσ, aux_sym_398⟩ := aux_sym_2616 g m _ U Q Z i aux_sym_446 aux_sym_5944 heq hdom
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hσ.eventually_analyticAt.and aux_sym_398.eventually_nhds)
  have h_step_45126 : ∀ w ∈ ball aux_sym_6643 r, (w, σ w) ∈ aux_sym_4316 U Q := fun w hw =>
    ⟨σ, (hball w hw).1, rfl, (hball w hw).2.mono fun _ h => h.1⟩
  have h0 := mem_ball_self (x := aux_sym_6643) hr
  obtain ⟨Γ, hΓ, hcov⟩ := aux_sym_8034 g _ _ Q.h _ U.Γ (c1 g m _ _ U Q) (aux_sym_6643, σ aux_sym_6643) (h_step_45126 _ h0)
  have hgr : ∀ᶠ w in 𝓝 aux_sym_6643, (w, σ w) ∈ connectedComponentIn (aux_sym_4316 U Q) (aux_sym_6643, σ aux_sym_6643) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' ball aux_sym_6643 r) := (convex_ball aux_sym_6643 r).isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hball w hw).1.continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (aux_sym_6643, σ aux_sym_6643)) ⟨_, h0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_step_45126 w hw)
    exact Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => this ⟨w, hw, rfl⟩
  have h_step_54887 : ∀ p ∈ connectedComponentIn (aux_sym_4316 U Q) (aux_sym_6643, σ aux_sym_6643), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (h_step_45126 _ h0)
  have hx : ∀ p ∈ connectedComponentIn (aux_sym_4316 U Q) (aux_sym_6643, σ aux_sym_6643), ∀ j,
      AnalyticAt ℂ (fun q : aux_sym_953 g (Fin s.card) Empty => U.x q.2.1 j) p := fun p hp =>
    analyticAt_pi_iff.1 (AnalyticAt.comp (f := fun q : aux_sym_953 g (Fin s.card) Empty => q.2.1) (U.aux_sym_5420 _ (h_step_54887 p hp))
      (analyticAt_fst.comp analyticAt_snd))
  have hS : ∀ p ∈ connectedComponentIn (aux_sym_4316 U Q) (aux_sym_6643, σ aux_sym_6643),
      p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ Z ∧ U.x p.2.1 ∘ i = p.1 := fun p hp => by
    refine ⟨h_step_54887 p hp, fun f hf => ?_, funext fun k => sub_eq_zero.1 ?_⟩
    · exact aux_sym_6006 g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => MvPolynomial.aeval (U.x q.2.1) f)
        (fun q hq => (AnalyticAt.aeval_mvPolynomial (hx q hq) f).restrictScalars)
        ⟨aux_sym_6643, σ, hσ.continuousAt, (hgr.and aux_sym_398).mono fun w hw => ⟨hw.1, hw.2.2.1 f hf⟩⟩ p hp
    · exact aux_sym_6006 g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => U.x q.2.1 (i k) - q.1 k)
        (fun q hq => ((hx q hq _).sub (analyticAt_pi_iff.1 analyticAt_fst k)).restrictScalars)
        ⟨aux_sym_6643, σ, hσ.continuousAt, (hgr.and aux_sym_398).mono fun w hw =>
          ⟨hw.1, sub_eq_zero.2 (congrFun hw.2.2.2 k)⟩⟩ p hp
  exact ⟨_, i, Q.h, _, Γ, hΓ, hcov, hconn, hS,
    aux_sym_9157 g m U _ P i Q.h _ Γ hP h_step_5858 (fun j => ⟨R j, hR j, h_step_12408 j⟩) hΓ hcov hconn.nonempty hS⟩

theorem aux_lem_11437 : auxDef_8082 := by
  intro aux_sym_5190 aux_sym_4350 aux_sym_4079 aux_sym_5948 aux_sym_1112 aux_sym_3991 aux_sym_2362 h_step_53684 aux_sym_3404 mon aux_sym_10867 g
  obtain ⟨M₀, aux_sym_7333, h_step_21305⟩ := aux_sym_5190 g
  refine ⟨M₀, aux_sym_7333, fun M hM hd W hW => ?_⟩
  obtain ⟨𝒯, hL⟩ := h_step_21305 M hM hd
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL
  have hWs : ∀ τ ∈ W, τ ∈ aux_sym_5808 g := fun τ h => by
    obtain ⟨T, -, rfl⟩ := hW.1
    exact h.1
  have h_step_48792 : ∀ τ ∈ W, sym (aux_sym_1184 τ) = τ ∧ aux_sym_1184 τ ∈ aux_sym_7103 g := fun τ h => by
    have := (aux_sym_4350 g).1 τ (hWs τ h)
    exact ⟨this, by show sym _ ∈ aux_sym_5808 g; rw [this]; exact hWs τ h⟩
  obtain ⟨h_step_31902, hτ1⟩ := hW.2.1
  obtain ⟨T, hT, hχ⟩ := hB.aux_sym_4076 h_step_31902 (hWs _ hτ1)
  obtain ⟨c₀, hc₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
  obtain ⟨U, hΓ, h_step_54887, hx⟩ := aux_sym_1112 g M 𝒯 hL c₀ T hT
  obtain ⟨P, hP, aux_sym_5944, hiff⟩ := aux_sym_2362 g M 𝒯 hL c₀ T hT W hW ⟨aux_sym_1184 h_step_31902, ⟨(h_step_48792 _ hτ1).2, by
    rw [(h_step_48792 _ hτ1).1]
    exact ⟨Finset.prod_ne_zero_iff.1 hχ c₀ hc₀, hχ⟩⟩, by rw [(h_step_48792 _ hτ1).1]; exact hτ1⟩
  obtain ⟨n, i, h, S, Γ, hle, hcov, hconn, hS, h_step_19489⟩ := h_step_53684 g _ U P hP (by rw [h_step_54887, hx]; exact aux_sym_5944)
  rw [h_step_54887, hx] at hS
  rw [hx] at h_step_19489
  rw [hΓ] at hle
  have hH : ∀ p ∈ S, p.2.1 ∈ aux_sym_7103 g := fun p hp => (hS p hp).1.1
  obtain ⟨𝔫, hn⟩ := mon g _ _ h S Γ hcov hconn g (AuxStruct325.subgroupDef_24 S Γ hH)
  obtain ⟨F, hF, hF0⟩ := (aux_sym_3991 g M c₀ T (hB.card T hT)).1 (MvPolynomial.rename i h)
  simp only [MvPolynomial.eval_rename] at hF0
  have h_step_41714 : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hS p hp).1).1 (hS p hp).2.1
  refine ⟨(fun p => sym p.2.1) '' S, F, 𝔫, ?_, hF, ?_, fun τ hτ h0 => ?_, ?_, ?_, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h_step_41714 p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, h_step_41714 p hp, (hF0 _ (hH p hp)).2 ⟨(hS p hp).1, by rw [(hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h1, h2⟩ := h_step_48792 τ hτ
    obtain ⟨h3, h4⟩ := (hF0 _ h2).1 (by rwa [h1])
    obtain ⟨p, hp, hpx⟩ := h_step_19489 _ ((hiff _ h3).2 (by rwa [h1])) h4
    have h5 := (hS p hp).1.2.1
    have aux_sym_10106 := h3.2.1
    rw [h1] at aux_sym_10106
    obtain ⟨γ, hγ, hh⟩ := hB.sep _ (hH p hp) τ (hWs τ hτ)
      ⟨aux_sym_9136 M τ c₀ / aux_sym_9136 M (sym p.2.1) c₀, div_ne_zero aux_sym_10106 h5, funext fun k => by
        have := congrFun hpx (some k)
        simp only [complexFinsetOptionDef, Option.elim, aux_sym_177, h1] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ aux_sym_10106]⟩
    exact ⟨γ, hγ, _, ⟨p, hp, rfl⟩, hh⟩
  · rintro M' _ ⟨k, R, -, -, rfl⟩ _ ⟨k', R', -, -, rfl⟩ h0
    have han : ∀ R : MvPolynomial (aux_sym_6119 g M') ℂ, ∀ p ∈ S,
        AnalyticAt ℂ (fun q : aux_sym_953 g (Fin n) Empty => MvPolynomial.eval (aux_sym_9136 M' (sym q.2.1)) R) p := fun R p hp =>
      AnalyticAt.aeval_mvPolynomial (fun c => AnalyticAt.comp (f := fun q : aux_sym_953 g (Fin n) Empty => q.2.1)
        ((aux_sym_5948 g _).1.1 _ (hH p hp)) (analyticAt_fst.comp analyticAt_snd)) R
    refine (aux_sym_3404 g _ _ h S Γ hcov hconn.isPreconnected _ _
      fun p hp => ⟨han R p hp, han R' p hp, h0 _ ⟨p, hp, rfl⟩⟩).imp ?_ ?_ <;>
    · rintro hh _ ⟨p, hp, rfl⟩
      exact hh p hp
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨⟨hH p hp, hn.sp, fun A hA => hn.normal _ ⟨p, hp, rfl⟩ _ (Submodule.subset_span ⟨A, hA, rfl⟩)⟩,
      fun 𝔪 hm => aux_sym_10867 g _ _ h S Γ hcov hconn g _ 𝔫 hn p hp 𝔪 (by rw [aux_eq_lem_14156] at hm; exact hm)⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hH q hq, hn.diff _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩⟩
  · obtain ⟨s, k, hs, hk⟩ := hn.span A hA
    refine ⟨s.card, fun j => k (s.equivFin.symm j), fun j => s.equivFin.symm j, fun j => ?_, fun Y _ => ?_⟩
    · obtain ⟨δ, hδ⟩ := hs _ (s.equivFin.symm j).2
      have hγ : (s.equivFin.symm j).1 ∈ Γ := hδ ▸ δ.2
      refine ⟨hle hγ, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hcov.aux_sym_940 _ hγ p hp, ((aux_sym_4079 g _).2 _ ((hcov.mem p hp).2 _ hγ)).2.1⟩
    · have := hk Y
      rw [show A.map (Rat.cast : ℚ → ℚ) = A from by ext; simp] at this
      rw [this, ← Finset.sum_coe_sort, ← s.equivFin.symm.sum_comp]
      rfl

end aux_sym_9078.aux_sym_5475
