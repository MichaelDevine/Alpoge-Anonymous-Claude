import Proofs.Measure.MeasurableMeasureIntegral13
import Proofs.Measure.MeasureIntegralMvpolyEq2

open MvPolynomial MeasureTheory Filter Topology Matrix

namespace aux_sym_7646.aux_sym_8701
open aux_sym_4603

theorem aux_lem_27424 : AuxStruct109 → auxDef_5036 fun _ J _ _ _ D => aux_sym_995.aux_decl_213 J D.ϑ D.ν := fun o σ J J' _ _ D ok p U G G' P aux_sym_3836 y hy s hs => by
  obtain ⟨pj, -, aux_sym_5862⟩ := ok (G' y) (o.aux_sym_9015 _ _ _ _ _ _ J' U G' aux_sym_3836.top y hy)
  have pa := aux_sym_3836.patch y hy
  obtain ⟨aux_sym_5862, mp, pf⟩ := aux_sym_5862 (G y) (P y) pa
  obtain ⟨e, γ, -, cn⟩ := aux_sym_3836.base.canonical
  rw [(o.AuxNs2307 σ J J' D ok p U G G' P aux_sym_3836 y hy).2]
  refine int o.aux_sym_4746 (D.K (G' y)).aux_sym_10069 (g := fun x => (∑ i, D.γ (G' y) (P y) i x).det.re) (Real.sqrt_nonneg _) (by positivity) (fun _ => sq_nonneg _) ?_ fun x => ?_
  · have := (o.AuxNs4502 _ _ (fun x => ∑ i, D.γ (G' y) (P y) i x) fun x => ⟨_, (D.Z (G' y)).aux_sym_5811 x, mem_chart_source _ x,
      aux_decl_22 o.toAuxStruct47.toAuxStruct107.toAuxStruct21.toAuxStruct228.toAuxStruct12.toAuxStruct51 fun i =>
        let ⟨q, hq⟩ := ((pf i).1 x).2 _ ((D.Z (G' y)).aux_sym_5811 x) (mem_chart_source _ x); ⟨_, ((pf i).2 _ q x hq).2⟩⟩).comp (Continuous.prodMk_right 0)
    simpa [Function.comp_def] using this
  have hc := (D.Z (G' y)).aux_sym_5811 x
  obtain ⟨r1, r2⟩ := aux_sym_6106 o.D1 _ x
  obtain ⟨q, aux_sym_9366⟩ := (pj.aux_sym_5811 _).1 hc x (mem_chart_source _ x)
  generalize chartAt (E (σ.r * σ.n)) x = c at hc r1 r2 aux_sym_9366
  have on : ∀ᶠ z in 𝓝 (c x), aux_sym_7508 (gen (G' y)) (RingHom.id ℂ) (q z) := aux_sym_9366.2.mono fun z hz => (o.AuxNs3458 _ _ (G' y) _).1.2 hz.2.1
  have aux_sym_5420 := aux_sym_9366.2.self_of_nhds.1.1
  obtain ⟨β, hβ⟩ := (pa.aux_sym_8060 ℂ _ _ on.self_of_nhds).1
  obtain ⟨a1, a2⟩ := (o.aux_sym_10725 σ J J' (G y) (G' y) (P y) _ _ pa pj).2.2 q (c x) β aux_sym_5420 hβ
  have ev : ∀ i, ∀ᶠ z in 𝓝 (c x), aux_sym_7508 (gen (G y)) (RingHom.id ℂ) ((P y).aux_sym_283 (RingHom.id ℂ) β (q z) i) ∧ (P y).aux_sym_283 (RingHom.id ℂ) β (q z) i (σ.l β i) = 1 := fun i => by
    obtain ⟨A, b, -⟩ := aux_sym_1508 aux_sym_5420.differentiableAt ((P y).h β)
    filter_upwards [on, b.continuousAt.eventually_ne hβ] with z a b
    refine ⟨((pa.aux_sym_8060 ℂ _ _ a).2 β b).1 i, ?_⟩
    rw [AuxNs4935.aux_sym_283, ((pa.hom β).2.2 i).1]
    exact div_self b
  choose T T1 aux_sym_1183 using fun i => submodule_aux (cn y hy) (ev i).self_of_nhds.1
  have eg : ∀ i, D.γ (G' y) (P y) i x = aux_sym_98 (fun z => (P y).aux_sym_283 (RingHom.id ℂ) β (q z) i) (c x) := fun i => by
    have := ((pf i).2 _ _ _ (((o.aux_sym_8426 σ J J' (G y) (G' y) (P y) _ _ pa pj 1 (by simp)).2 _ mp).2 c q x β i hc aux_sym_9366 hβ)).1.self_of_nhds
    simpa only [r2, one_mulVec] using this
  rw [← r1 (D.Ω (G' y) (P y)), aux_sym_5862.2 c q x β hc aux_sym_9366 hβ, a2, Finset.sum_congr rfl fun i _ => eg i]
  refine o.AuxNs3485 _ _ _ (fun i => (P y).aux_sym_283 (RingHom.id ℂ) β (q (c x)) i) T (fun i => aux_decl_36 (fun z => (P y).aux_sym_283 (RingHom.id ℂ) β (q z) i) (c x)) (σ.l β) (σ.S β) _ s
    (fun i => ⟨T1 i, (aux_sym_1183 i _).2 ?_, (ev i).self_of_nhds.2, fun a => (aux_decl_380 (a1 i).differentiableAt (ev i) a).imp_left (aux_sym_1183 i _).2⟩)
    fun w hw => hs _ aux_sym_9366.2.self_of_nhds.2.1 β hβ w fun i => ⟨fun a => (aux_sym_1183 i _).1 ((hw i).1 a), (hw i).2⟩
  have l := o.AuxNs3458 _ _ (G y) ((P y).aux_sym_283 (RingHom.id ℂ) β (q (c x)) i)
  have m := l.1.1 (ev i).self_of_nhds.1
  exact (l.2.1 m _).2 (l.2.2.2.2 _ (aux_sym_3836.base.form y hy) m).1

end aux_sym_7646.aux_sym_8701
