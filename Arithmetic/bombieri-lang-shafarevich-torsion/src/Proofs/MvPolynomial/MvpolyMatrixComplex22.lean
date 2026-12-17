import Proofs.MvPolynomial.MvpolyMatrixDet28
import Proofs.MvPolynomial.MvpolyMatrixDetEq22
set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology Set
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701

open MvpolyMatrixNs53 in
theorem aux_lem_24683 : AuxStruct107 → continuousDef_10 := by
  intro o n N k d a b J _ U G Z ε aux_sym_425 pj s hs
  have fl := o.aux_sym_2679
  have ge := o.aux_sym_5471
  have gc := o.aux_sym_5185
  have aux_sym_6360 := o.AuxNs5979
  have nb := o.AuxNs502
  classical
  have key := aux_sym_10990 fl ge gc aux_sym_6360 aux_sym_425 pj hs
  have aux_sym_6170 := aux_sym_425.isOpen.mem_nhds hs
  obtain ⟨δ, δ0, ev⟩ := nb (Fin N → Fin N → ℂ) (E k) (fun t => range (ε t)) (AuxNs297 (G s)) s
    (isCompact_range (pj s hs).lines.1.continuous) (fun A h_step_37086 h => by
      filter_upwards [aux_sym_6170, aux_sym_9726 aux_sym_425 hs A h_step_37086 fun x m => h ((pj s hs).lines.2.ge ⟨x, m, rfl⟩)] with t h_step_23122 ht z m
      obtain ⟨x, m', rfl⟩ := (pj t h_step_23122).lines.2.le m
      exact ht x m') (by rintro _ ⟨x, rfl⟩; exact (key x).1)
  choose D O c₀ c φ P h1 h2 h3 h4 h5 aux_sym_10106 h7 using fun x => (key x).2 δ δ0
  have aux_sym_10648 : ∀ x₀ x t, x ∈ (c₀ x₀).source → (c₀ x₀ x, t) ∈ D x₀ →
      ∀ᶠ q : E k × (Z s).M in 𝓝 (t, x), q.2 ∈ (c₀ x₀).source ∧ (c₀ x₀ q.2, q.1) ∈ D x₀ := fun x₀ x t m m' =>
    (continuousAt_snd.eventually ((c₀ x₀).open_source.eventually_mem m)).and
      (((((c₀ x₀).continuousAt m).comp_of_eq (continuousAt_snd (p := (t, x))) rfl).prodMk continuousAt_fst).eventually
        ((h1 x₀).eventually_mem m'))
  obtain ⟨W, hW, h_step_45498, aux_sym_8799⟩ := mem_nhds_iff.1 (ev.and (((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually
    (P := fun t x => ∃ x₀, x ∈ (c₀ x₀).source ∧ (c₀ x₀ x, t) ∈ D x₀)
      fun x _ => (aux_sym_10648 x x s (h2 x) (h3 x)).mono fun _ m => ⟨x, m⟩).and aux_sym_6170))
  choose e he using fun t : W => MvpolyMatrixNs53.aux_decl_377 _ (MvpolyMatrixNs53.pull (pj t (hW t.2).2.2).lines.1.injective (hW t.2).1.1)
    (MvpolyMatrixNs53.pull (ρ := fun z x => dist (α := Fin N → Fin N → ℂ) x z < δ ∧ AuxNs297 (G s) x z) (pj s hs).lines.1.injective (hW t.2).1.2)
  have aux_sym_1771 : ∀ t, Continuous (e t) := fun t => continuous_iff_continuousAt.2 fun x => by
    obtain ⟨x₀, m, m'⟩ := (hW t.2).2.1 x trivial
    obtain ⟨ht, q, -⟩ := h7 x₀ _ _ m'
    have c1 : ContinuousAt (fun x => φ x₀ (c₀ x₀ x, t.1)) x := ((aux_sym_10106 x₀).continuousOn.continuousAt ((h1 x₀).mem_nhds m')).comp
      (f := fun x => (c₀ x₀ x, t.1)) (((c₀ x₀).continuousAt m).prodMk continuousAt_const)
    refine (((c x₀ t ht).continuousAt_symm q.2.1).comp (f := fun x => φ x₀ (c₀ x₀ x, t.1)) c1).congr
      (((Continuous.prodMk_right t.1).continuousAt.eventually (aux_sym_10648 x₀ x t m m')).mono fun x' r => ?_)
    obtain ⟨_, -, q, -⟩ := h7 x₀ _ _ r.2
    exact (he t _ _ q).symm.trans (congrArg (e t) ((c₀ x₀).left_inv r.1))
  have aux_sym_8801 : (aux_sym_1771 ⟨s, aux_sym_8799⟩).homeoOfEquivCompactToT2 = Homeomorph.refl _ := by
    refine Homeomorph.ext fun x => he ⟨s, aux_sym_8799⟩ x x ⟨(dist_self (α := Fin N → Fin N → ℂ) (ε s x)).trans_lt δ0, ?_⟩
    obtain ⟨z, m, r⟩ := (pj s hs).lines.2.le ⟨x, rfl⟩
    show AuxNs297 (G s) (ε s x) (ε s x)
    rw [← r]
    refine (aux_iff_lem_575 (pj s hs).form m.1 m.1).2 fun w _ => ?_
    have := aux_lem_33221 m.1
    rw [complexDef_530]
    field_simp
    ring
  refine ⟨W, aux_sym_8799, h_step_45498, fun t m => (hW m).2.2, fun t => (aux_sym_1771 t).homeoOfEquivCompactToT2, aux_sym_8801, fun x t aux_sym_8043 => ?_⟩
  obtain ⟨x₀, m, m'⟩ := (hW aux_sym_8043).2.1 x trivial
  refine ⟨D x₀ ∩ univ ×ˢ W, c₀ x₀, fun t => if h : t.1 ∈ O x₀ then c x₀ t h else chartAt (E n) (e t x), φ x₀, P x₀,
    ⟨(h1 x₀).inter (isOpen_univ.prod h_step_45498), fun q r => (h7 x₀ _ _ r.1).elim fun _ v => ⟨v.1.1, r.2.2⟩, h4 x₀, fun t => ?_,
      (aux_sym_10106 x₀).mono inter_subset_left, fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.1,
      fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.2, fun t y r => ?_⟩, m, m', trivial, aux_sym_8043⟩
  · split_ifs with h
    exacts [h5 x₀ t h, (Z t).aux_sym_5811 _]
  · obtain ⟨ht, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := h7 x₀ _ _ r.1
    have q : (aux_sym_1771 t).homeoOfEquivCompactToT2 ((c₀ x₀).symm y) = _ := he t _ _ aux_sym_1492
    simp only [dif_pos ht, q]
    exact ⟨(c x₀ t ht).right_inv aux_sym_1323.2.1, aux_sym_4257⟩

end aux_sym_7646.aux_sym_8701
