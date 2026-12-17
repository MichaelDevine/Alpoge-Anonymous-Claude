import Proofs.MvPolynomial.MvpolyMatrixTrace2
import Proofs.MvPolynomial.MvpolyPolyRingHomMem5

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_5475.P
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475

theorem aux_sym_138 : auxDef_3149 := fun aux_sym_7365 d _ h f h0 hf hg =>
  aux_lem_4469 h f (aux_sym_7365 d h h0) hf fun a ha => hg a ha.1 ha.2.1 ha.2.2

theorem aux_lem_11821 : auxDef_633 := by
  intro aux_sym_4079 aux_sym_7749 G d e _ _ h S Γ hS f hf aux_sym_8036
  have hI : I ∈ AuxNs14 := by simp [AuxNs14]
  have ho : IsOpen AuxNs14 := isOpen_lt continuous_const continuous_im
  obtain ⟨r, hr, 𝓑, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := hS.loc (f I) (aux_sym_8036 I hI)
  have := fun σ (hσ : σ ∈ 𝓑) => aux_sym_7749 G d e h S Γ hS f hf aux_sym_8036 I hI _ ((aux_sym_6691 σ hσ).2 _ (mem_ball_self hr))
  choose! B aux_sym_10729 aux_sym_7296 aux_sym_1455 using this
  refine ⟨B '' 𝓑, aux_sym_8407.image _, ?_, fun u hu q hq => ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨aux_sym_10729 σ hσ, aux_sym_1455 σ hσ⟩
  obtain ⟨β, c1, c2, aux_sym_10146⟩ := aux_sym_7749 G d e h S Γ hS f hf aux_sym_8036 u hu q hq
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := aux_sym_5404 _ (aux_sym_10146 I hI) (mem_ball_self hr)
  refine ⟨γ, hγ, B σ, ⟨σ, hσ, rfl⟩, ?_⟩
  have aux_sym_5420 : AnalyticOnNhd ℂ (fun t => aux_sym_5466 γ (B σ t)) AuxNs14 := fun t ht =>
    (AnalyticAt.comp (g := auxDef_2809 γ) (f := fun t => (B σ t).1)
      ((aux_sym_4079 G _).2 γ ((hS.mem _ (aux_sym_1455 σ hσ t ht)).2 γ hγ)).1
      (analyticAt_fst.comp (aux_sym_10729 σ hσ t ht))).prod (analyticAt_snd.comp (aux_sym_10729 σ hσ t ht))
  have e2 : β I = aux_sym_5466 γ (B σ I) := by rw [aux_sym_7296 σ hσ]; exact e1
  obtain ⟨W, hW, hi⟩ := hS.inj _ (aux_sym_10146 I hI)
  have t1 : ∀ᶠ t in 𝓝 I, (f t, β t) ∈ W := ((hf I hI).prod (c1 I hI)).continuousAt.eventually hW
  have t2 : ∀ᶠ t in 𝓝 I, (f t, aux_sym_5466 γ (B σ t)) ∈ W :=
    ((hf I hI).prod (aux_sym_5420 I hI)).continuousAt.eventually (by rw [e2] at hW; exact hW)
  rw [← c2]
  refine c1.eqOn_of_preconnected_of_eventuallyEq aux_sym_5420 (convex_halfSpace_im_gt 0).isPreconnected hI ?_ hu
  filter_upwards [t1, t2, ho.mem_nhds hI] with t a1 a2 a3
  exact congrArg Prod.snd (hi ⟨aux_sym_10146 t a3, a1⟩ ⟨hS.aux_sym_940 γ hγ _ (aux_sym_1455 σ hσ t a3), a2⟩ rfl)

section
variable {G : ℕ} {d e R : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (aux_sym_953 G d e)}
  {Γ : Subgroup (aux_sym_5458 G)}

def aux_sym_5600 (S : Set (aux_sym_953 G d e)) (F : aux_sym_953 G d e → R) (w : d → ℂ) : Set R := {v | ∃ q, (w, q) ∈ S ∧ F (w, q) = v}

theorem complex_dist_eq_of_mvpoly_lem_2 (hS : MvpolySubgroupComplexStruct6 h S Γ) {F : aux_sym_953 G d e → R} (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, aux_sym_5466 γ p.2) = F p)
    {w : d → ℂ} (hw : MvPolynomial.eval w h ≠ 0) : ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → AuxNs473 G e), 𝓑.Finite ∧
      (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (ball w r) ∧ ∀ x ∈ ball w r, (x, σ x) ∈ S) ∧
      ∀ x ∈ ball w r, aux_sym_5600 S F x = (fun φ => φ x) '' ((fun σ y => F (y, σ y)) '' 𝓑) := by
  obtain ⟨r, hr, 𝓑, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := hS.loc w hw
  refine ⟨r, hr, 𝓑, aux_sym_8407, aux_sym_6691, fun x hx => Set.ext fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, σ, hσ, e1⟩ := aux_sym_5404 _ hq hx
    have e2 : q = aux_sym_5466 γ (σ x) := e1
    refine ⟨_, ⟨σ, hσ, rfl⟩, ?_⟩
    rw [e2]
    exact (hF γ hγ _ ((aux_sym_6691 σ hσ).2 x hx)).symm
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨σ x, (aux_sym_6691 σ hσ).2 x hx, rfl⟩

theorem complex_lt_lem_15 (fl : mvpolySubgroupComplexDef_21) (hS : MvpolySubgroupComplexStruct6 h S Γ) {F : aux_sym_953 G d e → R}
    (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, aux_sym_5466 γ p.2) = F p) {a : ℂ → d → ℂ} (ha : AuxNs5212 h a) :
    ∃ 𝓑 : Set (ℂ → aux_sym_953 G d e), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Lift h S β) ∧
      ∀ u : ℂ, 0 < u.im → ∀ v ∈ aux_sym_5600 S F (a u), ∃ β ∈ 𝓑, F (β u) = v := by
  obtain ⟨𝓑, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := fl G d e h S Γ hS a ha.1 ha.2.1
  refine ⟨(fun β u => (a u, β u)) '' 𝓑, aux_sym_8407.image _, ?_, ?_⟩
  · rintro _ ⟨β, hβ, rfl⟩
    exact ⟨fun u hu => (ha.1 u hu).prod ((aux_sym_6691 β hβ).1 u hu), (aux_sym_6691 β hβ).2, ha.2.2⟩
  · rintro u hu _ ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, β, hβ, rfl⟩ := aux_sym_5404 u hu q hq
    exact ⟨_, ⟨β, hβ, rfl⟩, (hF γ hγ _ ((aux_sym_6691 β hβ).2 u hu)).symm⟩
end

theorem aux_lem_24012 : auxDef_9436 := by
  intro _ aux_sym_7365 fl _ G d e _ _ h S Γ hS F hA hF hE
  obtain ⟨P, P0, hP⟩ := mvpoly_poly_ne_zero_of_dist_lem h (aux_sym_5600 S F) (aux_sym_7365 d h hS.ne) (fun w hw => by
    obtain ⟨r, hr, 𝓑, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := complex_dist_eq_of_mvpoly_lem_2 hS hF hw
    refine ⟨r, hr, _, aux_sym_8407.image _, ?_, aux_sym_5404⟩
    rintro _ ⟨σ, hσ, rfl⟩ x hx
    exact AnalyticAt.comp (g := F) (f := fun y => (y, σ y)) (hA _ ((aux_sym_6691 σ hσ).2 x hx))
      (analyticAt_id.prod ((aux_sym_6691 σ hσ).1 x hx))) fun a ha => by
    obtain ⟨𝓑, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := complex_lt_lem_15 fl hS hF ha
    choose! C hC using fun β (hβ : β ∈ 𝓑) => hE β (aux_sym_6691 β hβ)
    obtain ⟨M, hM⟩ := (aux_sym_8407.image C).bddAbove
    refine ⟨|M|, fun u u1 aux_sym_8753 v aux_sym_6589 => ?_⟩
    obtain ⟨β, hβ, rfl⟩ := aux_sym_5404 u (by linarith) v aux_sym_6589
    have := (hM ⟨β, hβ, rfl⟩).trans (le_abs_self M)
    exact (hC β hβ u u1 aux_sym_8753).trans (mul_le_mul this (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right this (by linarith))) (Real.exp_pos _).le (abs_nonneg M))
  exact ⟨P, P0, fun p hp => hP p.1 (hS.mem p hp).1 _ ⟨p.2, hp, rfl⟩⟩

theorem aux_sym_7886 : auxDef_2598 := by
  intro aux_sym_3181 aux_sym_6006 aux_sym_5555 fl G d e _ _ h S Γ hS hc φ hA hF hL hE p₀ hp₀
  have hw := (hS.mem p₀ hp₀).1
  obtain ⟨c, h_step_8070⟩ := mvpoly_eval_ne_zero_of_complex_lem_13 aux_sym_2369 aux_sym_5555 h (aux_sym_5600 S φ) (fun w hw => by
    obtain ⟨r, hr, 𝓑, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := complex_dist_eq_of_mvpoly_lem_2 hS hF hw
    refine ⟨r, hr, _, aux_sym_8407.image _, ?_, ?_, aux_sym_5404⟩
    · obtain ⟨q, hq⟩ := aux_sym_3181 G d e h S Γ hS ⟨p₀, hp₀⟩ w hw
      have : φ (w, q) ∈ aux_sym_5600 S φ w := ⟨q, hq, rfl⟩
      rw [aux_sym_5404 w (mem_ball_self hr)] at this
      exact Set.Nonempty.of_image ⟨_, this⟩
    · rintro _ ⟨σ, hσ, rfl⟩ x z t ht
      have l1 : AnalyticAt ℂ (fun s : ℂ => x + s • z) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have aux_sym_1247 : AnalyticAt ℂ (fun s : ℂ => (x + s • z, σ (x + s • z))) t :=
        l1.prod (AnalyticAt.comp (g := σ) (f := fun s : ℂ => x + s • z) ((aux_sym_6691 σ hσ).1 _ ht) l1)
      exact ⟨AnalyticAt.comp (g := φ) (f := fun s : ℂ => (x + s • z, σ (x + s • z)))
        (hA _ ((aux_sym_6691 σ hσ).2 _ ht)) (aux_sym_1247.restrictScalars (𝕜 := ℝ)), hL _ t aux_sym_1247
        ((l1.continuousAt.eventually (isOpen_ball.mem_nhds ht)).mono fun s hs => (aux_sym_6691 σ hσ).2 _ hs)⟩)
    (fun a ha ε hε => by
      obtain ⟨𝓑, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := complex_lt_lem_15 fl hS hF ha
      choose! Y hY using fun β (hβ : β ∈ 𝓑) => hE β (aux_sym_6691 β hβ) ε hε
      obtain ⟨M, hM⟩ := (aux_sym_8407.image Y).bddAbove
      refine ⟨max M 1, fun u u1 aux_sym_8753 v aux_sym_6589 => ?_⟩
      obtain ⟨β, hβ, rfl⟩ := aux_sym_5404 u (lt_of_lt_of_le one_pos ((le_max_right _ _).trans aux_sym_8753)) v aux_sym_6589
      exact hY β hβ u u1 ((hM ⟨β, hβ, rfl⟩).trans ((le_max_left _ _).trans aux_sym_8753))) _ hw
  obtain ⟨r, hr, 𝓑, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := complex_dist_eq_of_mvpoly_lem_2 hS hF hw
  have ex : ∃ σ ∈ 𝓑, ∃ x ∈ ball p₀.1 r, ∀ᶠ y in 𝓝 x, φ (y, σ y) = c := by
    by_contra hn
    have hUo : IsOpen {w | MvPolynomial.eval w h ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
    obtain ⟨y, a1, a2, a3⟩ := ((aux_sym_7162 isOpen_ball aux_sym_8407.toFinset (fun σ y => φ (y, σ y) ≠ c) (fun σ hσ x hx => by
      have hσ' := aux_sym_8407.mem_toFinset.1 hσ
      refine ⟨fun k => ContinuousAt.eventually_ne (ContinuousAt.comp (g := φ) (f := fun y => (y, σ y))
        (hA _ ((aux_sym_6691 σ hσ').2 x hx)).continuousAt
        (continuousAt_id.prodMk ((aux_sym_6691 σ hσ').1 x hx).continuousAt)) k, fun k => hn ⟨σ, hσ', x, hx, ?_⟩⟩
      simpa using k) _ (mem_ball_self hr)).and_eventually
        (Filter.Eventually.and (ball_mem_nhds _ hr) (hUo.mem_nhds hw))).exists
    have := h_step_8070 y a3
    rw [aux_sym_5404 y a2] at this
    obtain ⟨_, ⟨σ, hσ, rfl⟩, k⟩ := this
    exact a1 σ (aux_sym_8407.mem_toFinset.2 hσ) k
  obtain ⟨σ, hσ, x, hx, ev⟩ := ex
  have all := aux_sym_6006 G d e h S Γ hS hc (fun p => ((φ p - c : ℝ) : ℂ))
    (fun p hp => AnalyticAt.comp (g := ofRealCLM) (f := fun p => φ p - c) (ofRealCLM.analyticAt _)
      ((hA p hp).sub analyticAt_const))
    ⟨x, σ, ((aux_sym_6691 σ hσ).1 x hx).continuousAt, by
      filter_upwards [ev, isOpen_ball.mem_nhds hx] with y a1 a2
      exact ⟨(aux_sym_6691 σ hσ).2 y a2, by rw [a1, sub_self, ofReal_zero]⟩⟩
  intro q hq
  have e1 := ofReal_eq_zero.1 (all p₀ hp₀)
  have e2 := ofReal_eq_zero.1 (all q hq)
  linarith

end aux_sym_2832.aux_sym_5475.P
