import Proofs.Convex.ConvexMvpolyMatrixDefs
import Proofs.Matrix.MatrixSubmoduleLinearMapEq15
import Proofs.Matrix.MatrixDetLinearMap13
import Proofs.MvPolynomial.MvpolyPolyMatrix79
import Proofs.Matrix.MatrixDetTrace
import Proofs.Convex.ConvexMvpolyPoly8
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_298
open Matrix Complex Filter Topology Metric aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475
open aux_sym_2832.aux_sym_5475.P

theorem aux_lem_15171 : auxDef_2349 := by
  intro aux_sym_6006 G d e _ _ h S Γ hc hconn φ han hz p hp
  obtain ⟨r, hr, 𝓑, -, hB, hs⟩ := hc.loc p.1 (hc.mem p hp).1
  obtain ⟨-, -, σ, hσ, -⟩ := hs p hp (mem_ball_self hr)
  obtain ⟨h1, h2⟩ := hB σ hσ
  have hd : ∀ w ∈ ball p.1 r, DifferentiableAt ℝ (fun y => φ (y, σ y)) w := fun w hw =>
    (AnalyticAt.comp (f := fun y => (y, σ y)) (han _ (h2 w hw))
      (analyticAt_id.prod (h1 w hw).restrictScalars)).differentiableAt
  have h0 : Set.EqOn (fderiv ℝ fun y => φ (y, σ y)) 0 (ball p.1 r) := fun w hw => ContinuousLinearMap.ext fun z => by
    have hl : AnalyticAt ℂ (fun t : ℂ => w + t • z) 0 := by fun_prop
    have e0 : w + (0 : ℂ) • z = w := by simp
    have hw' : w + (0 : ℂ) • z ∈ ball p.1 r := by rwa [e0]
    have h3 := hz (fun t => (w + t • z, σ (w + t • z))) (hl.prod (AnalyticAt.comp_of_eq (h1 w hw) hl e0))
      ((hl.continuousAt.eventually (isOpen_ball.mem_nhds hw')).mono fun t ht => h2 _ ht)
    have h4 : HasFDerivAt (fun t : ℂ => w + t • z) (((ContinuousLinearMap.id ℂ ℂ).smulRight z).restrictScalars ℝ) 0 :=
      (((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const z).const_add w).restrictScalars ℝ
    have h5 := (HasFDerivAt.comp (f := fun t : ℂ => w + t • z) 0 (hd _ hw').hasFDerivAt h4).fderiv
    rw [show (fun t : ℂ => φ (w + t • z, σ (w + t • z))) = (fun y => φ (y, σ y)) ∘ fun t : ℂ => w + t • z from rfl,
      h5] at h3
    simpa using h3
  have key := aux_sym_6006 G d e h S Γ hc hconn (fun q => ((φ q - φ (p.1, σ p.1) : ℝ) : ℂ))
    (fun q hq => (ofRealCLM.analyticAt _).comp ((han q hq).sub analyticAt_const))
    ⟨p.1, σ, (h1 _ (mem_ball_self hr)).continuousAt, Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw =>
      ⟨h2 w hw, by
        rw [isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
          (fun w hw => (hd w hw).differentiableWithinAt) h0 hw (mem_ball_self hr), sub_self, ofReal_zero]⟩⟩
  intro q hq
  rw [sub_eq_zero.1 (ofReal_eq_zero.1 (key p hp)), sub_eq_zero.1 (ofReal_eq_zero.1 (key q hq))]

theorem aux_sym_196 : auxDef_692 := by
  intro G m d e _ _ _ U Q S β hS hβ
  obtain ⟨C, hC⟩ := hβ.aux_sym_939
  have g1 : AuxStruct114 fun u => ‖(β u).1‖ := of_complex_exp_lem_2 fun u hu => (hC u hu).1
  have g2 : AuxStruct114 fun u => ‖MvPolynomial.eval (β u).1 Q.h‖⁻¹ := of_complex_exp_lem_2 fun u hu => (hC u hu).2
  have aux_sym_8244 : ∀ j, AuxStruct114 fun u => ‖Sum.elim (U.x (β u).2.1) (β u).2.2 j‖ := by
    intro j
    obtain ⟨q, hq⟩ := Q.lc j
    refine (((sum_mem_of_finset_lem_66 (Finset.range (Q.P j).natDegree) _ fun i => norm_eval_of_mvpoly_lem_2 g1 ((Q.P j).coeff i)).mul
      ((norm_eval_of_mvpoly_lem_2 g1 q).mul g2 fun _ => by positivity) fun _ => by positivity).add (aux_lem_4732 1)).mono fun u hu => ?_
    have s := hS _ (hβ.mem u hu)
    have := aux_lem_11135 (Q.P j) q (β u).1 _ (hq ▸ s.1) (s.2.2 j)
    rwa [← hq] at this
  refine ⟨⟨fun u hu => analyticAt_fst.comp (analyticAt_snd.comp (hβ.aux_sym_5420 u hu)),
    fun u hu => (hS _ (hβ.mem u hu)).2.1, ?_⟩, fun j => ?_⟩
  · obtain ⟨D, -, hD⟩ := sum_mem_of_finset_lem_66 Finset.univ _ fun j : m => aux_sym_8244 (.inl j)
    refine ⟨D, fun u hu => le_trans ?_ (hD u hu)⟩
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => Finset.single_le_sum
      (f := fun j => ‖U.x (β u).2.1 j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  · obtain ⟨D, -, hD⟩ := aux_sym_8244 (.inr j)
    exact ⟨D, fun u _ hu => hD u (lt_of_lt_of_le one_pos hu)⟩

theorem aux_lem_30624 : auxDef_2713 := by
  intro c1 aux_sym_8034 aux_sym_4656 aux_sym_9923 aux_sym_8407 aux_sym_6691 aux_sym_6995 aux_sym_8371 t1 g m d1 d2 _ _ _ _ _ U v1 C α ρ a hP X
  obtain ⟨han, aux_sym_6395, aux_sym_3753, h_step_16265, h_step_20501⟩ := aux_sym_9923 g m d1 d2 U v1 C α ρ a X
  have aux_sym_10106 := aux_sym_4656 g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨aux_sym_8753, hu2, hsum, h_step_8297, hmem⟩ := aux_sym_8407 (d1 ⊕ d2) (aux_sym_8611 g) X.c a X.Δ X.D X.aux_sym_8474 han aux_sym_6395 aux_sym_3753 h_step_16265
  have hw0 : a aux_sym_8753 ∈ X.D := X.aux_sym_8474.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a aux_sym_8753), w ∈ X.D := X.aux_sym_8474.fld_1737.mem_nhds hw0
  have h_step_42719 := aux_sym_6691 (d1 ⊕ d2) (aux_sym_8611 g) X.c X.D _ X.aux_sym_8474.fld_1737 X.aux_sym_8474.conv han aux_sym_6395 hmem ⟨a aux_sym_8753, hw0, aux_sym_3753 aux_sym_8753 hu2⟩
  let σ : (d1 ⊕ d2 → ℂ) → AuxNs473 g (aux_sym_8611 g × aux_sym_8611 g) := fun w => (X.s w, fun e => X.aux_sym_7426 w e.1 e.2)
  have hσ : ∀ w ∈ X.D, AnalyticAt ℂ σ w := fun w hw =>
    (X.aux_sym_6307 w hw).prod (analyticAt_pi_iff.2 fun e => X.aux_sym_8735 e.1 e.2 w hw)
  have h_step_2799 : ∀ w ∈ X.D, aux_sym_9970 U X.Q w (σ w) := fun w hw =>
    ⟨(X.aux_sym_2835 w hw).1, C.sub (X.aux_sym_1312 w hw).1, fun j => by
      have := (X.aux_sym_2835 w hw).2 j
      rw [← (aux_sym_10106 w hw).1] at this
      exact this⟩
  have h_step_45126 : ∀ w ∈ X.D, (w, σ w) ∈ aux_sym_4316 U X.Q := fun w hw =>
    ⟨σ, hσ w hw, rfl, Filter.mem_of_superset (X.aux_sym_8474.fld_1737.mem_nhds hw) h_step_2799⟩
  obtain ⟨Γ, hΓ, hcov⟩ := aux_sym_8034 g _ _ X.Q.h _ U.Γ (c1 g m _ _ U X.Q) (a aux_sym_8753, σ (a aux_sym_8753)) (h_step_45126 _ hw0)
  have hgr : ∀ w ∈ X.D, (w, σ w) ∈ connectedComponentIn (aux_sym_4316 U X.Q) (a aux_sym_8753, σ (a aux_sym_8753)) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' X.D) := X.aux_sym_8474.conv.isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hσ w hw).continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (a aux_sym_8753, σ (a aux_sym_8753))) ⟨_, hw0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_step_45126 w hw)
    exact fun w hw => this ⟨w, hw, rfl⟩
  have h_step_54887 : ∀ p ∈ connectedComponentIn (aux_sym_4316 U X.Q) (a aux_sym_8753, σ (a aux_sym_8753)), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (h_step_45126 _ hw0)
  have hg0 : matrixDef_329 ℂ X.aux_sym_7426 {a aux_sym_8753} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.aux_sym_8735 i j _ hw0
  have aux_sym_6589 : ∀ i : d2, ev (α aux_sym_8753) (aux_sym_165 X.c (.inr i) (a aux_sym_8753)) = 0 := fun i => by
    have hz := (aux_sym_10106 _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [h_step_20501 _ hw0 _ hz.2, ← (X.val aux_sym_8753 hu2).1]
    exact aux_sym_6995 g _ X.aux_sym_7426 X.σ _ _ hg0 (X.complex_fld_6 _ hw0) (hD.mono fun w hw => (aux_sym_10106 w hw).2.1) (X.aux_sym_1312 _ hw0).2.1 hz.1
  obtain ⟨E, hE, aux_sym_398⟩ := aux_sym_8371 g d1 d2 (α aux_sym_8753) (fun i => aux_sym_165 X.c i (a aux_sym_8753))
    (fun i => deriv (fun t => a t i) aux_sym_8753) aux_sym_6589 hsum (X.aux_sym_8472 aux_sym_8753 hu2)
  refine ⟨aux_sym_8753, hu2, _, Γ, _, E, hΓ, hcov, hconn, h_step_54887, fun w hw => ⟨hgr w hw, hmem w hw⟩, rfl, h_step_8297, ?_, hE, aux_sym_398⟩
  exact t1 g m _ U v1 C X.Q.h _ Γ _ X.s X.aux_sym_7426 (a aux_sym_8753) hcov hconn.isPreconnected hΓ h_step_54887 (X.aux_sym_6307 _ hw0).continuousAt hg0
    (by rw [X.aux_sym_5600 aux_sym_8753 hu2]; exact (X.val aux_sym_8753 hu2).2.2)
    (hD.mono fun w hw => ⟨hgr w hw, (X.aux_sym_1312 w hw).1, h_step_42719 w hw⟩)

theorem aux_lem_31080 : auxDef_7386 := by
  intro fill f2 g m _ U n P i h S Γ hP hind halg hΓ hcov ⟨p0, hp0⟩ hS z hz h0
  obtain ⟨hnorm, h_step_32633⟩ := f2 m n P i hP hind halg
  have hloc : ∀ aux_sym_6643, MvPolynomial.eval aux_sym_6643 h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((Fin n → ℂ) → m → ℂ), 𝓑.Finite ∧
      (∀ φ ∈ 𝓑, AnalyticOnNhd ℂ φ (ball aux_sym_6643 r) ∧
        ∀ w ∈ ball aux_sym_6643 r, φ w ∈ (fun p : aux_sym_953 g (Fin n) Empty => U.x p.2.1) '' S ∧ φ w ∘ i = w) ∧
      ∀ y ∈ (fun p : aux_sym_953 g (Fin n) Empty => U.x p.2.1) '' S, y ∘ i ∈ ball aux_sym_6643 r → ∃ φ ∈ 𝓑, φ (y ∘ i) = y := by
    intro aux_sym_6643 hw0
    obtain ⟨r, hr, 𝓑, hfin, hB, hc⟩ := hcov.loc aux_sym_6643 hw0
    refine ⟨r, hr, (fun σ w => U.x (σ w).1) '' 𝓑, hfin.image _, ?_, ?_⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨h1, h2⟩ := hB σ hσ
      exact ⟨fun w hw => AnalyticAt.comp (f := fun y => (σ y).1) (U.aux_sym_5420 _ (hS _ (h2 w hw)).1)
        (analyticAt_fst.comp (h1 w hw)), fun w hw => ⟨⟨_, h2 w hw, rfl⟩, (hS _ (h2 w hw)).2.2⟩⟩
    · rintro _ ⟨p, hp, rfl⟩ hy
      simp only [(hS p hp).2.2] at hy ⊢
      obtain ⟨γ, hγ, σ, hσ, h1⟩ := hc p hp hy
      refine ⟨_, ⟨σ, hσ, rfl⟩, ?_⟩
      rw [h1]
      exact (U.aux_sym_940 γ (hΓ hγ) _ (hS _ ((hB σ hσ).2 _ hy)).1).2.symm
  set A := (fun p : aux_sym_953 g (Fin n) Empty => U.x p.2.1) '' S with hA
  have h_step_7981 : ∀ y ∈ A, y ∈ MvPolynomial.zeroLocus ℂ P := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hS p hp).2.1
  have hci : Continuous fun y : m → ℂ => y ∘ i := continuous_pi fun k => continuous_apply (i k)
  refine fill m P (MvPolynomial.rename i h) n A hP (le_antisymm (fun f hf => ?_) fun f hf y hy => h_step_7981 y hy f hf)
    h_step_32633 (fun x hx hh => ?_) (fun x hx hh => ?_) z hz (by rwa [MvPolynomial.eval_rename])
  · by_contra hf'
    obtain ⟨R, hR, h_step_12408⟩ := hnorm f hf'
    obtain ⟨r, hr, 𝓑, -, hB, hc⟩ := hloc p0.1 (hcov.mem p0 hp0).1
    obtain ⟨φ, hφ, -⟩ := hc _ ⟨p0, hp0, rfl⟩ (by simp only [(hS p0 hp0).2.2]; exact mem_ball_self hr)
    have := (AnalyticOnNhd.eval_mvPolynomial R).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ p0.1) (Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => by
        obtain ⟨h1, h2⟩ := (hB φ hφ).2 w hw
        have := h_step_12408 _ (h_step_7981 _ h1) (hf _ h1)
        rwa [h2] at this)
    exact hR (MvPolynomial.funext fun w => by simpa using this (Set.mem_univ w))
  · rw [MvPolynomial.eval_rename] at hh
    obtain ⟨r, hr, 𝓑, hfin, hB, hc⟩ := hloc _ hh
    by_contra hxA
    have h1 : ∀ᶠ y in 𝓝 x, ∀ φ ∈ 𝓑, φ (y ∘ i) - y ≠ 0 := (eventually_all_finite hfin).2 fun φ hφ =>
      ((ContinuousAt.comp (f := fun y : m → ℂ => y ∘ i) ((hB φ hφ).1 _ (mem_ball_self hr)).continuousAt
        hci.continuousAt).sub continuousAt_id).eventually_ne fun h2 =>
          hxA (by
            have h3 : φ (x ∘ i) = x := sub_eq_zero.1 h2
            exact h3 ▸ ((hB φ hφ).2 _ (mem_ball_self hr)).1)
    obtain ⟨y, hy, h2, h3⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually
      (h1.and (hci.continuousAt.eventually (ball_mem_nhds _ hr)))).exists
    obtain ⟨φ, hφ, h4⟩ := hc y hy h3
    exact h2 φ hφ (sub_eq_zero.2 h4)
  · rw [MvPolynomial.eval_rename] at hh
    obtain ⟨r, hr, 𝓑, -, hB, hc⟩ := hloc _ hh
    obtain ⟨φ, hφ, h1⟩ := hc x hx (mem_ball_self hr)
    have hb : ∀ w ∈ ball (0 : Fin n → ℂ) r, x ∘ i + w ∈ ball (x ∘ i) r := fun w hw => by simpa using hw
    have hd : ∀ w ∈ ball (0 : Fin n → ℂ) r, DifferentiableAt ℂ (fun w => φ (x ∘ i + w)) w := fun w hw =>
      ((hB φ hφ).1 _ (hb w hw)).differentiableAt.comp w (by fun_prop)
    refine ⟨fun w => φ (x ∘ i + w), r, hr, by simpa using h1, fun w hw => (hd w hw).differentiableWithinAt, ?_,
      fun w hw => ((hB φ hφ).2 _ (hb w hw)).1⟩
    have h2 : ∀ a k, fderiv ℂ (fun w => φ (x ∘ i + w)) 0 a (i k) = a k := fun a k => by
      have h3 := hasFDerivAt_pi'.1 (hd 0 (mem_ball_self hr)).hasFDerivAt (i k)
      have h4 : HasFDerivAt (fun w : Fin n → ℂ => φ (x ∘ i + w) (i k))
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k) 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k).hasFDerivAt.const_add (x (i k))).congr_of_eventuallyEq
          (Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => congrFun ((hB φ hφ).2 _ (hb w hw)).2 k)
      exact congrArg (fun L => L a) (h3.unique h4)
    intro a a' aux_sym_9233
    funext k
    rw [← h2 a k, aux_sym_9233, h2]

theorem aux_lem_19376 : auxDef_9882 := by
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
  exact ⟨_, i, Q, _, Γ, hΓ, hcov, hconn, fun p hp => ⟨by
      obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
      exact h2 ▸ h3.self_of_nhds, (hS p hp).2⟩,
    aux_sym_9157 g m U _ P i Q.h _ Γ hP h_step_5858 (fun j => ⟨R j, hR j, h_step_12408 j⟩) hΓ hcov hconn.nonempty hS⟩


theorem aux_lem_25446 : auxDef_10916 := by
  intro _ g d _ aux_sym_7426 σ w z hg hσ hf hd h0
  have hT : ∀ i j, AnalyticAt ℂ (fun v : complexDef_360 g => g.aux_sym_2464.map (MvPolynomial.eval v) i j) (σ w) := fun i j =>
    AnalyticAt.aeval_mvPolynomial (fun q => analyticAt_pi_iff.1 analyticAt_id q) _
  have hT' : ∀ i j, AnalyticAt ℂ (fun y => g.aux_sym_2464.map (MvPolynomial.eval (σ y)) i j) w := fun i j =>
    AnalyticAt.comp (f := σ) (hT i j) hσ
  have hc : ∀ (A : AuxNs196 g ℂ) i j, AnalyticAt ℂ (fun _ : d → ℂ => A i j) w := fun _ _ _ => analyticAt_const
  have c0 : ∀ A : AuxNs196 g ℂ, aux_sym_1133 ℂ (fun _ : d → ℂ => A) w z = 0 := fun A => by ext i j; simp [aux_sym_1133]
  have h1 := (eq_of_nhds_lem_7 (𝕜 := ℂ) hf z).trans (c0 0)
  have h2 : aux_sym_1133 ℂ (fun y => g.aux_sym_2464.map (MvPolynomial.eval (σ y))) w z = 0 := by
    rw [deriv_eq_lem_19 (f := fun v : complexDef_360 g => g.aux_sym_2464.map (MvPolynomial.eval v)) (fun i j => (hT i j).differentiableAt)
      hσ.differentiableAt, h0]
    ext i j
    simp [aux_sym_1133]
  rw [eq_of_matrix_analytic_lem (analytic_of_matrix_lem (analytic_of_matrix_lem (hc _) hT') fun i j => hg i j w rfl) (hc _), eq_of_matrix_analytic_lem (analytic_of_matrix_lem (hc _) hT')
    fun i j => hg i j w rfl, eq_of_matrix_analytic_lem (hc _) hT', c0, c0, h2] at h1
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at h1
  set a := g.aux_sym_2464.map (MvPolynomial.eval (σ w))
  set b := g.aux_sym_4952.map (MvPolynomial.eval (σ w))
  have hab : a * b = 1 := by rw [← Matrix.map_mul, g.inv.1, Matrix.map_one _ (map_zero _) (map_one _)]
  have h3 : (1 - g.E) * (a * aux_sym_7426 w) * g.E = 0 := by rw [← Matrix.mul_assoc]; exact hf.self_of_nhds
  have h4 : a * aux_sym_7426 w * ((aux_sym_7426 w)⁻¹ * b) = 1 := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hd.isUnit, hab]
  have hE := g.inv.2
  generalize a * aux_sym_7426 w = m at h3 h4
  generalize hm' : (aux_sym_7426 w)⁻¹ * b = m' at h4
  have h5 : m * g.E = g.E * m * g.E := by rwa [sub_mul, sub_mul, one_mul, sub_eq_zero] at h3
  have aux_sym_10106 : (g.E * m' * g.E + (1 - g.E)) * (g.E * m * g.E + (1 - g.E)) = 1 := by
    have e1 : g.E * m' * g.E * (g.E * m * g.E) = g.E := by
      rw [Matrix.mul_assoc (g.E * m'), ← Matrix.mul_assoc g.E, ← Matrix.mul_assoc g.E, hE, ← h5, Matrix.mul_assoc,
        ← Matrix.mul_assoc m', mul_eq_one_comm.1 h4, Matrix.one_mul, hE]
    rw [add_mul, mul_add, e1]
    simp only [mul_add, mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_assoc, hE, ← Matrix.mul_assoc g.E g.E]
    abel
  have h7 : m * (g.E * m' * g.E) = g.E := by
    have := congrArg (· * g.E) (mul_eq_one_comm.1 aux_sym_10106)
    simp only [add_mul, mul_add, mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_assoc, hE, ← Matrix.mul_assoc g.E g.E,
      sub_self, add_zero] at this
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h5]
    simpa only [Matrix.mul_assoc] using this
  have h_step_21241 : m' * g.E = g.E * (m' * g.E) := by
    conv_lhs => rw [← h7, ← Matrix.mul_assoc, mul_eq_one_comm.1 h4, Matrix.one_mul, Matrix.mul_assoc]
  show (1 - g.E) * a * (aux_sym_1133 ℂ aux_sym_7426 w z * (aux_sym_7426 w)⁻¹) * b * g.E = 0
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ b, hm', Matrix.mul_assoc, h_step_21241, ← Matrix.mul_assoc, h1, Matrix.zero_mul]

end aux_sym_6671.aux_sym_298
