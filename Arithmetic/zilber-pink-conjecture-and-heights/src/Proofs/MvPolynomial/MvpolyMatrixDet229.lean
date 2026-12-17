import Proofs.MvPolynomial.MvpolyMatrixDetEq66

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.S
open Matrix Complex Filter Topology MvPolynomial
open aux_sym_10665 (aux_sym_364)
open aux_sym_10665.P (E aux_sym_10006 aux_lem_6142 aux_sym_7565 aux_eq_lem_10405 aux_sym_9938 aux_sym_4150)
variable {D : AuxStruct54} (K : AuxStruct76 D) {x y : aux_sym_3583 D.n ℝ} {f : aux_sym_6710 D} {k m r : ℕ} {S : Set (aux_sym_3583 D.n ℝ)} {s : ℂ}

theorem lam (it : auxDef_4442) (aux_sym_4350 : mvpolyTraceRingHomDef) (aux_sym_2 : aux_sym_6966) (aux_sym_4960 : auxDef_11178) (pf : aux_sym_7729) (aux_sym_3724 : auxDef_11151) (sp : auxDef_11956) (un : auxDef_10752) : auxDef_1899 := by
  intro D K k r θ bs σ θ' h
  obtain ⟨e, he, -⟩ := aux_sym_2 D
  have u : ∀ x d d', aux_sym_6738 K k θ θ' σ x d → aux_sym_6738 K k θ θ' σ x d' → K.lam d ^ k = K.lam d' ^ k := fun x d d' a b =>
    (un D K k r θ bs e d' d θ' he b.2.2 (a.1.trans b.1.symm) (a.2.1.trans b.2.1.symm) a.2.2).1
  have J := fun c => (aux_sym_4350 D K c).2.2.2.1
  refine fun x d x' d' a b => isPreconnected_connectedComponentIn.induction₂ (fun x x' => ∀ d d', aux_sym_6738 K k θ θ' σ x d →
    aux_sym_6738 K k θ θ' σ x' d' → K.lam d ^ k = K.lam d' ^ k) (fun x hx => ?_) (fun _ y _ _ v _ p q d d' a b =>
      let ⟨c, w⟩ := h y v; (p d c a w).trans (q c d' w b)) (fun _ _ _ _ p d d' a b => (p d' d b a).symm)
    (a.2.1 ▸ d.ok.2.1) (b.2.1 ▸ d'.ok.2.1) d d' a b
  obtain ⟨c, rfl, rfl, aux_sym_7167⟩ := h x hx
  obtain ⟨⟨𝒢, -, g1, g2⟩, -⟩ := aux_sym_4960 D K k r θ bs
  obtain ⟨⟨m, G⟩, aux_sym_8244, n⟩ := g2 _ c.ok.1
  choose G' aux_sym_725 using fun a b => (aux_sym_3724 D K _ _ _ c.ok.1 ((pf D K k r θ bs _ c.ok.1 m).2 G (g1 _ aux_sym_8244) a b)).1 c rfl
  have t := fun a b => (it D _).2.1 _ hx (J c _ _ _ (aux_sym_725 a b)).2.1
  have n' : (of (G' · · c.y')).det ≠ 0 := fun z => (map_ne_zero c.σ).2 n (by
    rw [c.σ.map_det, show c.σ.mapMatrix (G c.y) = c.s ^ (k * m) • of (G' · · c.y') from
      Matrix.ext fun a b => (J c _ _ _ (aux_sym_725 a b)).2.2.1, det_smul, z, mul_zero])
  have aux_sym_1771 : ContinuousWithinAt (fun x => (of (G' · · x)).det) D.X c.y' := (Continuous.matrix_det continuous_id).continuousAt
    |>.comp_continuousWithinAt (continuousWithinAt_pi.2 fun a => continuousWithinAt_pi.2 fun b => (t a b).1)
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 (((Ab.tendsto_nhds_lem_177 K.toAuxStruct68 hx).eventually ((aux_sym_1771.tendsto.eventually_ne n').and
    (eventually_all.2 fun a => eventually_all.2 fun b => (t a b).2.1))).and (K.op.1.eventually_mem (K.bij.2 _ hx).1))
  have op : AuxNs231 D (K.pt '' Metric.ball (K.cd c.y') ε) := by
    rintro _ ⟨v, a, rfl⟩
    have b := K.bij.1 v (hε v a).2
    exact ⟨b.1, (Ab.aux_lem_29810 K.toAuxStruct68 b.1).2 (b.2.symm ▸ (Metric.isOpen_ball.eventually_mem a).mono fun w q => ⟨w, q, rfl⟩)⟩
  have m0 : c.y' ∈ K.pt '' Metric.ball (K.cd c.y') ε := ⟨_, Metric.mem_ball_self ε0, (K.bij.2 _ hx).2.1⟩
  refine Eventually.mono (op _ m0).2 fun x' v d d' a b => ?_
  obtain ⟨d'', aux_sym_8407, -, aux_sym_6691, aux_sym_5404, -, aux_sym_9087⟩ := (sp D K k r θ bs c θ' m G (fun x => of (G' · · x)) _ (g1 _ aux_sym_8244) aux_sym_7167 aux_sym_725 op
    ((convex_ball _ _).isPreconnected.image _ (K.aux_sym_5420.1.continuousOn.mono fun v a => (hε v a).2)) m0 (fun x v =>
      ⟨fun i => let ⟨d, w⟩ := h x (op x v).1; w.2.1 ▸ (J d _ _ _ (w.2.2 i)).2.1,
        let ⟨w, p, q⟩ := v; q ▸ (hε w p).1.2⟩) x' v).2 d'.y d'.ok.1 (let ⟨w, p, q⟩ := v; q ▸ (hε w p).1.1)
    ⟨d'.s ^ k, pow_ne_zero _ d'.ok.2.2.2.1, funext fun i => b.1 ▸ b.2.1 ▸ (J d' _ _ _ (b.2.2 i)).2.2.1⟩
  exact (u _ _ _ a ⟨rfl, rfl, aux_sym_7167⟩).trans (aux_sym_9087.symm.trans (u _ _ _ ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ b))

end aux_sym_6671.aux_sym_2962.S
