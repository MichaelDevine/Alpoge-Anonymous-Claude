import Proofs.MvPolynomial.MvpolyMatrixSubgroupMem
import Proofs.MvPolynomial.MvpolyMatrixComplex54
import Proofs.MvPolynomial.MvpolyMatrixSubgroupDefs2
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14)
open MvPolynomial (eval)

section
variable (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) {G G' : ℕ} {d e : Type} [Fintype d] [Fintype e] {Γ : Subgroup (aux_sym_5458 G)}
section
variable {h : MvPolynomial d ℂ} {S : Set (aux_sym_953 G d e)} (hc : MvpolySubgroupComplexStruct6 h S Γ)
include h_step_14905 hc
theorem complex_analytic_of_norm_lem_6 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {γ : aux_sym_5458 G} (hγ : γ ∈ Γ) {σ : E → AuxNs473 G e} {x : E}
    {w : d → ℂ} (hσ : AnalyticAt ℂ σ x) (hx : (w, σ x) ∈ S) : AnalyticAt ℂ (fun y => aux_sym_5466 γ (σ y)) x :=
  (((h_step_14905 G (σ x).1).2 γ ((hc.mem _ hx).2 γ hγ)).1.comp_of_eq (f := fun y => (σ y).1) (analyticAt_fst.comp hσ) rfl).prod
    (analyticAt_snd.comp hσ)
theorem eq_of_complex_lem_116 (γ : aux_sym_5458 G) {δ : aux_sym_5458 G} (hδ : δ ∈ Γ) {w : d → ℂ} {q : AuxNs473 G e} (hq : (w, q) ∈ S) :
    aux_sym_5466 (γ * δ) q = aux_sym_5466 γ (aux_sym_5466 δ q) := by
  rw [aux_sym_5466, aux_sym_5466, aux_sym_5466, (((h_step_14905 G q.1).2 δ ((hc.mem _ hq).2 δ hδ)).2.2.2 γ).2]
omit hc [Fintype e] in
theorem aux_eq_lem_6887 (q : AuxNs473 G e) : aux_sym_5466 1 q = q := by rw [aux_sym_5466, (h_step_14905 G q.1).1]
theorem eq_of_complex_lem_419 {δ : aux_sym_5458 G} (hδ : δ ∈ Γ) {w : d → ℂ} {q : AuxNs473 G e} (hq : (w, q) ∈ S) : aux_sym_5466 δ⁻¹ (aux_sym_5466 δ q) = q := by
  rw [← eq_of_complex_lem_116 h_step_14905 hc _ hδ hq, inv_mul_cancel, aux_eq_lem_6887 h_step_14905]
theorem complex_dist_eq_of_eval_lem {b : d → ℂ} (hb : eval b h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball b r → ∃ σ : (d → ℂ) → AuxNs473 G e, AnalyticOnNhd ℂ σ (ball b r) ∧
      (∀ x ∈ ball b r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hc.loc b hb
  refine ⟨r, hr, fun p hp hpb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := h2 p hp hpb
  exact ⟨fun x => aux_sym_5466 γ (σ x), fun x hx => complex_analytic_of_norm_lem_6 h_step_14905 hc hγ ((h1 σ hσ).1 x hx) ((h1 σ hσ).2 x hx),
    fun x hx => hc.aux_sym_940 γ hγ _ ((h1 σ hσ).2 x hx), e1.symm⟩

theorem of_mvpoly_complex_lem_59 (aux_sym_10084 : aux_sym_5475.mvpolySubgroupComplexDef_12) (h_step_25615 : mvpolyComplexEvalDef_7) (h_step_23970 : mvpolyComplexDistDef_7) (h_step_14660 : mvpolyComplexEventuallyDef_9) {D : MvPolynomial d ℂ} {b o : d → ℂ}
    (hS : IsPreconnected S) (hD : ∀ o, eval o D ≠ 0 → AuxNs6603 h b o) (ho : eval o D ≠ 0) (q q' : AuxNs473 G e)
    (hq : (b, q) ∈ S) (hq' : (b, q') ∈ S) : JoinedIn (aux_sym_7136 S b o Set.univ) (0, q) (0, q') := by
  have aux_sym_3836 : aux_sym_6091.aux_sym_8690 h S := ⟨fun p hp => (hc.mem p hp).1, aux_sym_10084 G d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := aux_sym_3836.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → AuxNs473 G e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := complex_dist_eq_of_eval_lem h_step_14905 hc (aux_sym_3836.1 p hp)
    obtain ⟨σ, h1, h2, h3⟩ := H p hp (mem_ball_self hr)
    have ht : Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [ball_mem_nhds _ hr] using h2⟩
      have := (continuousAt_id.prodMk (h1 _ (mem_ball_self hr)).continuousAt).tendsto
      simpa [h3] using this
    refine ⟨r, hr, σ, h1.continuousOn, h2, h3, ht, ?_⟩
    obtain ⟨W, hW, hinj⟩ := hc.inj p hp
    have hW' : S ∩ W ∈ 𝓝[S] p := inter_mem_nhdsWithin S hW
    have h5 : Tendsto Prod.fst (𝓝[S] p) (𝓝 p.1) := continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hW', (ht.comp h5) hW'] with p' a1 a2
    exact congrArg Prod.snd (hinj a2 a1 rfl)
  let aux_sym_10736 : aux_sym_953 G d e → AuxNs473 G e → Prop := fun p aux_sym_1323 =>
    ∀ᶠ p' in 𝓝[S] p, JoinedIn (aux_sym_7136 S b (p'.1 - b) Set.univ) (1, p'.2) (0, aux_sym_1323)
  have A1 : ∀ p ∈ S, ∃ aux_sym_1323, aux_sym_10736 p aux_sym_1323 := by
    intro p hp
    obtain ⟨r, hr, σ, h1, h2, -, -, h5⟩ := sec p hp
    obtain ⟨aux_sym_1323, aux_sym_10106⟩ := h_step_14660 d _ h S b p.1 r σ aux_sym_3836 hb hr h1 h2
    refine ⟨aux_sym_1323, ?_⟩
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually aux_sym_10106] with p' a1 a2
    rwa [a1] at a2
  have aux_sym_8971 : ∀ p ∈ S, ∀ aux_sym_1323 aux_sym_1492, aux_sym_10736 p aux_sym_1323 → aux_sym_10736 p aux_sym_1492 → JoinedIn (aux_sym_7136 S b o Set.univ) (0, aux_sym_1323) (0, aux_sym_1492) := by
    intro p hp aux_sym_1323 aux_sym_1492 a1 a2
    obtain ⟨r, hr, σ, -, -, -, h4, -⟩ := sec p hp
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 ((h_step_23970 d D b b 1 hD0).2 p.1) _ (h4.eventually (a1.and a2))
    exact h_step_25615 d _ h D S b aux_sym_1323 aux_sym_1492 aux_sym_3836 hb hD _ _ hx' ho (hx.1.symm.trans hx.2)
  have aux_sym_705 : ∀ q, (b, q) ∈ S → aux_sym_10736 (b, q) q := by
    intro q hq
    obtain ⟨r, hr, σ, h1, h2, h3, -, h5⟩ := sec _ hq
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hr)]
      with p' a1 a2
    have hs : ∀ t : aux_decl_165, b + ((t : ℝ) : ℂ) • (p'.1 - b) ∈ ball b r := fun t =>
      (convex_ball b r).add_smul_sub_mem (mem_ball_self hr) a2 t.2
    refine JoinedIn.symm ⟨⟨⟨fun t => (((t : ℝ) : ℂ), σ (b + ((t : ℝ) : ℂ) • (p'.1 - b))), ?_⟩, ?_, ?_⟩,
      fun t => ⟨trivial, h2 _ (hs t)⟩⟩
    · exact Continuous.prodMk (by fun_prop) (h1.comp_continuous (by fun_prop) hs)
    · simpa using h3
    · simpa using a1
  refine hS.induction₂ (fun p p' => ∀ aux_sym_1323 aux_sym_1492, aux_sym_10736 p aux_sym_1323 → aux_sym_10736 p' aux_sym_1492 → JoinedIn (aux_sym_7136 S b o Set.univ) (0, aux_sym_1323) (0, aux_sym_1492))
    (fun x hx => ?_) (fun x y z _ hy _ h1 h2 aux_sym_1323 aux_sym_1492 a1 a2 => ?_) (fun x y _ _ h1 aux_sym_1323 aux_sym_1492 a1 a2 => (h1 _ _ a2 a1).symm)
    hq hq' q q' (aux_sym_705 q hq) (aux_sym_705 q' hq')
  · obtain ⟨q0, h0⟩ := A1 x hx
    filter_upwards [eventually_eventually_nhdsWithin.2 h0, self_mem_nhdsWithin] with y a0 hy aux_sym_1323 aux_sym_1492 a1 a2
    exact (aux_sym_8971 x hx _ _ a1 h0).trans (aux_sym_8971 y hy _ _ a0 a2)
  · obtain ⟨q0, h0⟩ := A1 y hy
    exact (h1 _ _ a1 h0).trans (h2 _ _ h0 a2)

theorem aux_sym_5040 (aux_sym_2090 : distNormDef) {f : complexDef_360 G → complexDef_360 G'} {π : Γ →* aux_sym_5458 G'} {R : ℝ} (hf : SubgroupComplexNormStruct2 S Γ f π R) {b : d → ℂ}
    (hb : eval b h ≠ 0) (hR : ‖b‖ + 1 ≤ R) : ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
      ∃ q', (b, q') ∈ S ∧ ∀ γ ∈ Γ, ∀ (G'' : ℕ) (F : complexDef_360 G' → complexDef_360 G''), AnalyticOnNhd ℂ F (aux_sym_7103 G') →
        Set.MapsTo F (aux_sym_7103 G') (aux_sym_7103 G'') → Eqv 3 (sym (F (f (aux_sym_5466 γ q').1))) (sym (F (f (aux_sym_5466 γ q).1))) := by
  obtain ⟨r, hr, H⟩ := complex_dist_eq_of_eval_lem h_step_14905 hc hb
  have m1 := min_le_left r 1
  have aux_sym_1112 := min_le_right r 1
  refine ⟨min r 1 / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨σ, han, aux_sym_7472, e0⟩ := H _ hq (ball_subset_ball (by linarith) hw)
  have h_step_17229 : ∀ t ∈ ball (0 : ℂ) 2, ‖t • (w - b)‖ < min r 1 := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < min r 1 / 2 := by rwa [mem_ball, dist_eq_norm] at hw
    rw [norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := fun t ht => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact (h_step_17229 t ht).trans_le m1
  have h1 : AnalyticOnNhd ℂ (fun t : ℂ => σ (b + t • (w - b))) (ball 0 2) :=
    han.comp (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl
  refine ⟨σ b, aux_sym_7472 b (mem_ball_self hr), fun γ hγ G'' F hF hF' => ?_⟩
  have h2 : AnalyticOnNhd ℂ (fun t : ℂ => aux_sym_5466 γ (σ (b + t • (w - b)))) (ball 0 2) := fun t ht =>
    complex_analytic_of_norm_lem_6 h_step_14905 hc hγ (h1 t ht) (aux_sym_7472 _ (hl t ht))
  have h3 : ∀ t ∈ ball (0 : ℂ) 2, f (aux_sym_5466 γ (σ (b + t • (w - b)))).1 ∈ aux_sym_7103 G' := fun t ht =>
    hf.mem (b + t • (w - b), aux_sym_5466 γ (σ (b + t • (w - b)))) (hc.aux_sym_940 γ hγ _ (aux_sym_7472 _ (hl t ht)))
      ((norm_add_le _ _).trans (by linarith [h_step_17229 t ht]))
  have h_step_6258 : aux_sym_10005.aux_decl_7 ⟨0, 2, fun t => F (f (aux_sym_5466 γ (σ (b + t • (w - b)))).1)⟩ :=
    ⟨two_pos, hF.comp (hf.aux_sym_5420.comp (complex_lem_293 h2) (Set.mapsTo_univ _ _)) h3, fun t ht => hF' (h3 t ht)⟩
  have := aux_sym_2090 G'' _ h_step_6258 1 (by simp)
  simp only [sub_zero, norm_one, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  have e1 : σ w = q := e0
  rw [← e1]
  norm_num at this
  exact this

theorem complex_exists_lem_14 (uniq : mvpolySubgroupComplexDef_8) (lift : auxDef_13956) (b o : d → ℂ) (hP : (aux_sym_1389 h b o).Finite) (hn : (aux_sym_1389 h b o).Nonempty) :
    ∃ σ : ℂ × AuxNs473 G e → ℂ → AuxNs473 G e, let P := aux_sym_1389 h b o
    let r : ℂ × AuxNs473 G e → ℂ × AuxNs473 G e → Prop := fun p q => AuxNs1120 P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ aux_sym_7136 S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) ∧
        ∀ γ ∈ Γ, r (p.1, aux_sym_5466 γ p.2) (q.1, aux_sym_5466 γ q.2)) ∧ AnalyticOnNhd ℂ (σ p) (ball p.1 (infDist p.1 P)) ∧
      ∀ γ ∈ Γ, Set.EqOn (σ (p.1, aux_sym_5466 γ p.2)) (fun t => aux_sym_5466 γ (σ p t)) (ball p.1 (infDist p.1 P))) ∧
    ∀ A p q, JoinedIn (aux_sym_7136 S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ aux_sym_7136 S b o A ∧ y ∈ aux_sym_7136 S b o A) p q := by
  have hnot : ∀ p ∈ aux_sym_7136 S b o Set.univ, p.1 ∉ aux_sym_1389 h b o := fun p hp h0 => (hc.mem _ hp.2).1 h0
  have hR : ∀ p ∈ aux_sym_7136 S b o Set.univ, 0 < infDist p.1 (aux_sym_1389 h b o) := fun p hp => lt_of_complex_lem_31 hP hn (hnot p hp)
  have hf : Continuous fun t : ℂ => b + t • o := by fun_prop
  have ex : ∀ p ∈ aux_sym_7136 S b o Set.univ, ∃ β : ℂ → AuxNs473 G e, AnalyticOnNhd ℂ β (ball p.1 (infDist p.1 (aux_sym_1389 h b o))) ∧
      β p.1 = p.2 ∧ ∀ u ∈ ball p.1 (infDist p.1 (aux_sym_1389 h b o)), (b + u • o, β u) ∈ S := fun p hp =>
    lift G d e h S Γ hc p.1 _ (fun t => b + t • o) (hR p hp)
      (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (fun u hu h0 => ball_infDist_subset_compl hu h0) p.2 hp.2
  choose! σ h1 h2 h3 using ex
  refine ⟨σ, ?_⟩
  intro P r
  have aux_sym_816 : ∀ p ∈ aux_sym_7136 S b o Set.univ, ∀ q, r p q → q ∈ aux_sym_7136 S b o Set.univ := fun p hp q hr =>
    ⟨trivial, hr.2 ▸ h3 p hp _ (hr.1.aux_lem_556 hP hn)⟩
  have agree : ∀ p ∈ aux_sym_7136 S b o Set.univ, ∀ q, r p q →
      Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) := fun p hp q hr =>
    have hq := aux_sym_816 p hp q hr
    uniq G d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      hf.continuousOn ((h1 p hp).continuousOn.mono Set.inter_subset_left)
      ((h1 q hq).continuousOn.mono Set.inter_subset_right) (fun u hu => ⟨h3 p hp u hu.1, h3 q hq u hu.2⟩) q.1
      ⟨hr.1.aux_lem_556 hP hn, mem_ball_self (hR q hq)⟩ (hr.2.trans (h2 q hq).symm)
  have aux_sym_4960 : ∀ p ∈ aux_sym_7136 S b o Set.univ, ∀ q, r p q → r q p := fun p hp q hr =>
    ⟨hr.1.symm _ _, (agree p hp q hr ⟨mem_ball_self (hR p hp), (hr.1.symm _ _).aux_lem_556 hP hn⟩).symm.trans (h2 p hp)⟩
  have st : ∀ p ∈ aux_sym_7136 S b o Set.univ, ∀ γ ∈ Γ, (p.1, aux_sym_5466 γ p.2) ∈ aux_sym_7136 S b o Set.univ := fun p hp γ hγ =>
    ⟨trivial, hc.aux_sym_940 γ hγ _ hp.2⟩
  have inv : ∀ p ∈ aux_sym_7136 S b o Set.univ, ∀ γ ∈ Γ,
      Set.EqOn (σ (p.1, aux_sym_5466 γ p.2)) (fun t => aux_sym_5466 γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ hγ =>
    uniq G d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ (convex_ball _ _).isPreconnected hf.continuousOn
      (h1 _ (st p hp γ hγ)).continuousOn
      (fun t ht => (complex_analytic_of_norm_lem_6 h_step_14905 hc hγ (h1 p hp t ht) (h3 p hp t ht)).continuousAt.continuousWithinAt)
      (fun u hu => ⟨h3 _ (st p hp γ hγ) u hu, hc.aux_sym_940 γ hγ _ (h3 p hp u hu)⟩) p.1 (mem_ball_self (hR p hp))
      ((h2 _ (st p hp γ hγ)).trans (congrArg (aux_sym_5466 γ) (h2 p hp).symm))
  refine ⟨fun p hp => ⟨⟨of_complex_norm_lem_30 hP hn (hnot p hp) ?_, h2 p hp⟩, h3 p hp, fun q hr => ⟨aux_sym_4960 p hp q hr, agree p hp q hr,
    fun γ hγ => ⟨hr.1, (inv p hp γ hγ (hr.1.aux_lem_556 hP hn)).trans (congrArg (aux_sym_5466 γ) hr.2)⟩⟩, h1 p hp, inv p hp⟩, ?_⟩
  · rw [sub_self, norm_zero]; exact div_nonneg infDist_nonneg (by norm_num)
  rintro A p q ⟨c, aux_sym_7610⟩
  have hu : ∀ t, c t ∈ aux_sym_7136 S b o Set.univ := fun t => ⟨trivial, (aux_sym_7610 t).2⟩
  have := PreconnectedSpace.induction₂' (fun s t : aux_decl_165 =>
    Relation.ReflTransGen (fun x y => r x y ∧ x ∈ aux_sym_7136 S b o A ∧ y ∈ aux_sym_7136 S b o A) (c s) (c t)) (fun s => ?_)
    ⟨fun _ _ _ a1 a2 => a1.trans a2⟩ 0 1
  · rwa [c.source, c.target] at this
  have c1 : Continuous fun t => (c t).1 := by fun_prop
  have a1 : ∀ᶠ t in 𝓝 s, ‖(c s).1 - (c t).1‖ < infDist (c s).1 P / 11 :=
    (continuous_const.sub c1).norm.continuousAt.eventually_lt continuousAt_const
      (by rw [Pi.sub_apply, sub_self, norm_zero]; exact div_pos (hR _ (hu s)) (by norm_num))
  obtain ⟨W, hW, hinj⟩ := hc.inj _ (hu s).2
  have c2 : Continuous fun t => (b + (c t).1 • o, (c t).2) := by fun_prop
  have aux_sym_10146 : ContinuousAt (fun t => (b + (c t).1 • o, σ (c s) (c t).1)) s :=
    (hf.comp c1).continuousAt.prodMk
      (ContinuousAt.comp (f := fun t => (c t).1) (h1 _ (hu s) _ (mem_ball_self (hR _ (hu s)))).continuousAt
        c1.continuousAt)
  have a2 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, (c t).2) ∈ W := c2.continuousAt.eventually_mem hW
  have a3 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, σ (c s) (c t).1) ∈ W :=
    aux_sym_10146.eventually_mem (by rw [h2 _ (hu s)]; exact hW)
  filter_upwards [a1, a2, a3] with t aux_sym_8407 aux_sym_6691 aux_sym_5404
  have aux_sym_9255 := of_complex_norm_lem_30 hP hn (hnot _ (hu s)) aux_sym_8407.le
  have hr : r (c s) (c t) :=
    ⟨aux_sym_9255, congrArg Prod.snd (hinj ⟨h3 _ (hu s) _ (aux_sym_9255.aux_lem_556 hP hn), aux_sym_5404⟩ ⟨(hu t).2, aux_sym_6691⟩ rfl)⟩
  exact ⟨.single ⟨hr, aux_sym_7610 s, aux_sym_7610 t⟩, .single ⟨aux_sym_4960 _ (hu s) _ hr, aux_sym_7610 t, aux_sym_7610 s⟩⟩

@[reducible] def complexDef_652 (b o : d → ℂ) : MulAction Γ (aux_sym_7136 S b o Set.univ) where
  smul γ x := ⟨(x.1.1, aux_sym_5466 γ.1 x.1.2), trivial, hc.aux_sym_940 γ.1 γ.2 _ x.2.2⟩
  one_smul x := Subtype.ext (show (x.1.1, aux_sym_5466 1 x.1.2) = x.1 by rw [aux_eq_lem_6887 h_step_14905])
  mul_smul γ δ x := Subtype.ext (show (x.1.1, aux_sym_5466 (γ.1 * δ.1) x.1.2) = (x.1.1, aux_sym_5466 γ.1 (aux_sym_5466 δ.1 x.1.2)) by
    rw [eq_of_complex_lem_116 h_step_14905 hc _ δ.2 x.2.2])
end

include h_step_14905 in
theorem aux_sym_2103 (aux_sym_7749 : aux_sym_5475.mvpolySubgroupComplexDef_14) (uniq : mvpolySubgroupComplexDef_8) {h : MvPolynomial (Option d) ℂ} {S : Set (aux_sym_953 G (Option d) e)}
    (hc : MvpolySubgroupComplexStruct6 h S Γ) {X r : ℝ} {y : d → ℂ} (hO : subgroupFinsetCardDef X S Γ) (aux_sym_8036 : ∀ u ∈ AuxNs14, eval (aux_sym_7026 r y u) h ≠ 0) :
    (∀ u ∈ AuxNs14, ∀ q, (aux_sym_7026 r y u, q) ∈ S → ∃ β, AuxNs364 S r y β ∧ β u = q) ∧
    ∀ β, AuxNs364 S r y β → (∀ β', AuxNs364 S r y β' → ∀ γ ∈ Γ, β' I = aux_sym_5466 γ (β I) → ∀ u ∈ AuxNs14, β' u = aux_sym_5466 γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ AuxNs14, β (u + m) = aux_sym_5466 T (β u) := by
  classical
  have hact : ∀ β, AuxNs364 S r y β → ∀ γ ∈ Γ, AuxNs364 S r y fun u => aux_sym_5466 γ (β u) := fun β hβ γ hγ =>
    ⟨fun u hu => complex_analytic_of_norm_lem_6 h_step_14905 hc hγ (hβ.1 u hu) (hβ.2 u hu), fun u hu => hc.aux_sym_940 γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', AuxNs364 S r y β → AuxNs364 S r y β' → ∀ u ∈ AuxNs14, β u = β' u → Set.EqOn β β' AuxNs14 :=
    fun β β' h1 h2 => uniq G _ e h S Γ hc ℂ AuxNs14 (aux_sym_7026 r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (complex_lem_244 r y AuxNs14).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I aux_mem_lem_199 e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := aux_sym_7749 G _ e h S Γ hc _ (complex_lem_244 r y AuxNs14) aux_sym_8036 u hu q hq
    exact ⟨β, ⟨h1, h3⟩, h2⟩
  obtain ⟨T, hT, -, aux_sym_3246⟩ := hO (aux_sym_7026 r y I)
  have h1 : ∀ j : ℕ, ∃ γ ∈ Γ, aux_sym_5466 γ (β (I + j)) ∈ T := fun j =>
    aux_sym_3246 _ (by rw [← eq_of_complex_lem_21 r y I j]; exact hβ.2 _ (mem_of_complex_lem_128 _ aux_mem_lem_199 j))
  choose γ hγ hm using h1
  have key : ∀ j m : ℕ, aux_sym_5466 (γ j) (β (I + j)) = aux_sym_5466 (γ (j + m)) (β (I + (j + m : ℕ))) →
      ∀ u ∈ AuxNs14, β (u + m) = aux_sym_5466 ((γ (j + m))⁻¹ * γ j) (β u) := by
    intro j m e0
    refine heq (fun u => β (u + m)) _ ⟨hβ.1.comp (analyticOnNhd_id.add analyticOnNhd_const) fun u hu => mem_of_complex_lem_128 u hu m,
      fun u hu => by rw [← eq_of_complex_lem_21 r y u m]; exact hβ.2 _ (mem_of_complex_lem_128 u hu m)⟩
      (hact β hβ _ (Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _))) (I + j) (mem_of_complex_lem_128 _ aux_mem_lem_199 j) ?_
    rw [eq_of_complex_lem_116 h_step_14905 hc _ (hγ _) (hβ.2 _ (mem_of_complex_lem_128 _ aux_mem_lem_199 j)), e0, eq_of_complex_lem_419 h_step_14905 hc (hγ _) (hβ.2 _ (mem_of_complex_lem_128 _ aux_mem_lem_199 _)),
      Nat.cast_add, add_assoc]
  have fin : ∀ j k : ℕ, j < k → k < T.card + 1 → aux_sym_5466 (γ j) (β (I + j)) = aux_sym_5466 (γ k) (β (I + k)) →
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ AuxNs14, β (u + m) = aux_sym_5466 T (β u) := by
    intro j k hjk hk e0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    exact ⟨m, _, Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _), by omega,
      le_trans (Nat.cast_le.2 (by omega)) hT, key j m e0⟩
  obtain ⟨j, hj, k, hk, hjk, e0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (by simp) (f := fun j : ℕ => aux_sym_5466 (γ j) (β (I + j))) fun j _ => hm j
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact fin j k h1 (Finset.mem_range.1 hk) e0
  · exact fin k j h1 (Finset.mem_range.1 hj) e0.symm

end

theorem mvpoly_subgroup_eq_zero_lem (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_10084 : aux_sym_5475.mvpolySubgroupComplexDef_12) (uniq : mvpolySubgroupComplexDef_8) (aux_sym_7063 : auxDef_13956) (move : auxDef_899) (two : aux_sym_7009) (aux_sym_10448 : aux_sym_5618) (ch : aux_sym_8136) :
    ∃ C : ℕ, ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
    (S : Set (aux_sym_953 G d e)) (Γ : Subgroup (aux_sym_5458 G)) (b o : d → ℂ) (ρ Y R : ℝ) (f : complexDef_360 G → complexDef_360 G') (π : Γ →* aux_sym_5458 G'),
    MvpolySubgroupComplexStruct6 h S Γ → SubgroupComplexNormStruct2 S Γ f π R → ‖b‖ + Real.exp (C * Y ^ 3) * ‖o‖ ≤ R → (aux_sym_1389 h b o).Finite → (aux_sym_1389 h b o).Nonempty →
    complexNormDef_29 (aux_sym_1389 h b o) ρ → 1 ≤ Y → ((aux_sym_1389 h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → subgroupFinsetCardDef Y S Γ → (∃ q, (b, q) ∈ S) →
    (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (aux_sym_7136 S b o Set.univ) (0, q) (0, q')) →
    ∃ (σ : ℂ → AuxNs473 G e) (a : aux_sym_10005 G') (k : ℕ), a.aux_decl_7 ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
      (∀ t, a.β t = f (σ t).1) ∧ (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ R) ∧
      Submonoid.closure {γ : Γ | AuxNs1675 AuxStruct17 k a (a.map (auxDef_2809 (π γ)))} = ⊤ ∧
      ∀ q, (b, q) ∈ S → ∃ γ : Γ, ∃ a', AuxNs1675 AuxStruct17 k a a' ∧ a'.β a'.c = auxDef_2809 (π γ) (f q.1) := by
  classical
  obtain ⟨C, two⟩ := two
  refine ⟨6 * C + 11, fun G G' d e _ _ h S Γ b o ρ Y R f π hc hf hR hP hn hsep hY h_step_55190 hρ h_step_9405 ⟨q₀, hq₀⟩ hj => ?_⟩
  have aux_sym_3836 : aux_sym_6091.aux_sym_8690 h S := ⟨fun p hp => (hc.mem p hp).1, aux_sym_10084 G d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := complex_exists_lem_14 h_step_14905 hc uniq aux_sym_7063 b o hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ aux_sym_7136 S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [aux_sym_7136]
  let act := complexDef_652 h_step_14905 hc b o
  let el : aux_sym_7136 S b o Set.univ → aux_sym_10005 G' := fun p => ⟨p.1.1, infDist p.1.1 (aux_sym_1389 h b o), fun t => f (σ p.1 t).1⟩
  let r : aux_sym_7136 S b o Set.univ → aux_sym_7136 S b o Set.univ → Prop := fun p q =>
    AuxNs1120 (aux_sym_1389 h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : aux_sym_7136 S b o Set.univ) s, AuxNs1675 (AuxNs1120 (aux_sym_1389 h b o)) k x.1.1 s →
      ∃ y : aux_sym_7136 S b o Set.univ, y.1.1 = s ∧ AuxNs1675 r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, aux_sym_6607.1 hs, aux_sym_6607.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := aux_iff_lem_1861.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.aux_lem_556 hP hn)⟩, rfl, aux_iff_lem_1861.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, aux_sym_9572, -, aux_sym_9278⟩ := h_step_9405 b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (aux_sym_7136 S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : aux_sym_7136 S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) aux_sym_9572, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : aux_sym_7136 S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := aux_sym_10448 Γ (aux_sym_7136 S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ aux_sym_8070 (aux_sym_1389 h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY h_step_55190 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' aux_sym_3836 hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := aux_sym_9278 q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 + Y ≤ (6 * C + 11) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    have aux_sym_6438 : Y ≤ Y ^ 3 := le_self_pow₀ hY three_ne_zero
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨aux_sym_10825, G2⟩ := key
  push_cast at hR ⊢
  let N : ℂ → ℝ := fun t => ‖t‖ + infDist t (aux_sym_1389 h b o)
  have hM : 2 ^ K * Real.exp Y ≤ Real.exp ((6 * C + 11) * Y ^ 3) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show (K : ℝ) + Y ≤ _ by linarith))
    rw [Real.exp_add, ← Real.exp_one_pow]
    gcongr
    linarith [Real.add_one_le_exp 1]
  have aux_sym_3759 : N 0 ≤ Real.exp Y := by
    obtain ⟨p, hp⟩ := hn
    have a1 := infDist_le_dist_of_mem (x := 0) hp
    rw [dist_comm, dist_zero_right] at a1
    have a2 : 1 / ρ ≤ Real.exp Y := by
      rw [div_le_iff₀ hsep.1]
      have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    simp only [N, norm_zero]
    linarith [(hsep.2.2.1 p hp).2]
  have nb : ∀ s, N s ≤ 2 ^ K * Real.exp Y → ∀ t ∈ ball s (infDist s (aux_sym_1389 h b o)), ‖b + t • o‖ ≤ R := by
    intro s hs t ht
    rw [mem_ball, dist_eq_norm] at ht
    refine (norm_add_le _ _).trans (le_trans ?_ hR)
    rw [norm_smul]
    gcongr
    have := norm_sub_norm_le t s
    simp only [N] at hs
    linarith
  have ok : ∀ x : aux_sym_7136 S b o Set.univ, N x.1.1 ≤ 2 ^ K * Real.exp Y → (el x).aux_decl_7 := fun x hx =>
    ⟨lt_of_complex_lem_31 hP hn (H1 _ x.2).1.1.1, hf.aux_sym_5420.comp (complex_lem_293 (H1 _ x.2).2.2.2.1) (Set.mapsTo_univ _ _),
      fun t ht => hf.mem _ ((H1 _ x.2).2.1 t ht) (nb _ hx t ht)⟩
  have up : ∀ k ≤ K, (2 : ℝ) ^ k * Real.exp Y ≤ 2 ^ K * Real.exp Y := fun k hk => by gcongr; exact one_le_two
  have chain : ∀ k ≤ K, ∀ y, AuxNs1675 r k f₀ y → N y.1.1 ≤ 2 ^ k * Real.exp Y ∧ AuxNs1675 AuxStruct17 k (el f₀) (el y) := by
    intro k
    induction k with
    | zero => intro _ y hy; rw [← aux_sym_6607.1 hy]; exact ⟨by simpa using aux_sym_3759, aux_sym_6607.2 rfl⟩
    | succ k ih =>
      intro hk y hy
      obtain ⟨x, a1, a2⟩ := aux_iff_lem_1861.1 hy
      obtain ⟨a3, aux_sym_6438⟩ := ih (by omega) x a1
      have aux_sym_6135 := (lipschitz_infDist_pt (aux_sym_1389 h b o)).dist_le_mul x.1.1 y.1.1
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at aux_sym_6135
      have aux_sym_1912 : N y.1.1 ≤ 2 ^ (k + 1) * Real.exp Y := by
        have aux_sym_8407 := a2.1.2.2
        have aux_sym_6691 := min_le_left (infDist x.1.1 (aux_sym_1389 h b o)) (infDist y.1.1 (aux_sym_1389 h b o))
        have aux_sym_5404 := norm_sub_norm_le y.1.1 x.1.1
        rw [norm_sub_rev] at aux_sym_5404
        have aux_sym_9087 : 0 ≤ infDist x.1.1 (aux_sym_1389 h b o) := infDist_nonneg
        simp only [N] at a3 ⊢
        rw [pow_succ]
        linarith [(abs_le.1 aux_sym_6135).1, norm_nonneg x.1.1]
      exact ⟨aux_sym_1912, aux_iff_lem_1861.2 ⟨_, aux_sym_6438, ok x (a3.trans (up k (by omega))), ok y (aux_sym_1912.trans (up _ hk)), a2.1.2.2, aux_sym_6135,
        fun t ht => congrArg (fun q : AuxNs473 G e => f q.1) (((H1 _ x.2).2.2.1 _ a2).2.1 ht)⟩⟩
  have last : ∀ (γ : Γ) x, AuxNs1675 r K f₀ (γ • x) → AuxNs1675 AuxStruct17 (K + 1) (el f₀) ((el x).map (auxDef_2809 (π γ))) := by
    intro γ x a
    obtain ⟨a1, a2⟩ := chain K le_rfl _ a
    refine aux_iff_lem_1861.2 ⟨_, a2, (ch G' 0 _ (ok _ a1)).2.1 _ rfl rfl fun t ht => ?_⟩
    have a3 := hf.aux_sym_2144 γ _ ((H1 _ x.2).2.1 t ht)
    have aux_sym_6438 : σ (x.1.1, aux_sym_5466 γ.1 x.1.2) t = aux_sym_5466 γ.1 (σ x.1 t) := (H1 _ x.2).2.2.2.2 γ.1 γ.2 ht
    show f (σ (x.1.1, aux_sym_5466 γ.1 x.1.2) t).1 = auxDef_2809 (π γ) (f (σ x.1 t).1)
    rw [aux_sym_6438]
    exact a3
  have aux_sym_10678 : N f₀.1.1 ≤ 2 ^ K * Real.exp Y := aux_sym_3759.trans (by simpa using up 0 (Nat.zero_le _))
  refine ⟨σ f₀.1, el f₀, K + 1, ok _ aux_sym_10678, rfl, ?_, ?_, fun _ => rfl,
    fun t ht => ⟨(H1 _ f₀.2).2.1 t ht, nb _ aux_sym_10678 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; linarith
  · exact eq_top_iff.2 (aux_sym_10825.symm.le.trans (Submonoid.closure_mono fun γ hγ => last γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ, _, last γ _ a, congrArg (fun x : AuxNs473 G e => auxDef_2809 (π γ) (f x.1)) (H1 _ ((fib _).2 hq)).1.2⟩

end aux_sym_2832.aux_sym_7288
