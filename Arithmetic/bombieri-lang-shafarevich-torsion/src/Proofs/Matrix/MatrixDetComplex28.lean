import Proofs.MvPolynomial.MvpolyMatrixDet28
import Proofs.Matrix.MatrixDetComplex21
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped ContDiff Classical
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701

open AuxNs6461 in
theorem aux_lem_32862 : AuxStruct107 → auxDef_1736 := by
  intro o n N k d a b J _ U G Z ε aux_sym_425 pj s O Φ h_step_54488 aux_sym_2887 h_step_10270 mv
  have fl := o.aux_sym_2679
  have pt := o.aux_sym_8729
  have co := o.aux_sym_6276
  have aux_sym_2124 := o.aux_sym_9640
  have cl := o.AuxNs2828
  have hs := h_step_10270 aux_sym_2887
  have vr := aux_sym_2124.2 n N k d a b J U G Z ε aux_sym_425 pj
  have aux_sym_572 := fun D c₀ c φ P (m : DetComplexAnalyticStruct G O Z ε s Φ D c₀ c φ P) (t : O) v y (hy : (y, t.1) ∈ D) => aux_sym_10990 m t v hy ((vr t (h_step_10270 t.2) v).2 (c t) P _ (m.aux_sym_5811 t) (m.eq t y hy).2.1
    (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.1) (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.2.1))
  have ex : ∀ t v, ∃ μ' : (Z t).M → E n →L[ℝ] E n, ∀ h : t ∈ O, (∀ c W p Y x, AuxStruct54 (G t) (aux_sym_2737 d G t v) (ε t) (aux_sym_3836 ε Φ ⟨t, h⟩ v) c W p Y x → aux_sym_57 μ' c W x) ∧
      ∀ μ, auxDef_6963 (n := n) d (G t) (aux_sym_2737 d G t v) (ε t) μ → auxDef_2403 (μ' - μ) := fun t v => by
    by_cases h : t ∈ O
    · obtain ⟨μ₀, h₀⟩ := (vr t (h_step_10270 h) v).1
      obtain ⟨μ', u, w⟩ := aux_sym_229 fl pt co (aux_sym_3836 ε Φ ⟨t, h⟩ v) h₀
      refine ⟨μ', fun _ => ⟨u, w fun x => ?_⟩⟩
      obtain ⟨x, rfl⟩ := (Φ ⟨t, h⟩).surjective x
      obtain ⟨D, c₀, c, φ, P, m, x0, aux_sym_6866⟩ := mv x t h
      obtain ⟨W, e, -⟩ := aux_sym_572 D c₀ c φ P m ⟨t, h⟩ v _ aux_sym_6866
      rw [c₀.left_inv x0] at e
      exact ⟨_, W, _, _, e⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose μ' hμ using ex
  refine ⟨μ', ⟨h_step_54488, fun x t h => ?_, fun t => cl n N d J _ _ _ _ _ _ _ 1 (pj s hs) (pj t (h_step_10270 t.2)) fun x => ?_, fun _ h => h.elim⟩, fun t h v => (hμ t v h).2⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, aux_sym_6866⟩ := mv x t h
    refine ⟨D, c₀, c, φ, ⟨m.isOpen, m.sub, m.fld_224, m.aux_sym_5811, m.smooth, m.holo, m.det, fun t y a => ⟨(m.eq t y a).2.1.1, (m.eq t y a).1⟩,
      ⟨fun q => Matrix.of fun j l => complexDef_530 (P (φ q, q.2)) (fderiv ℂ P (φ q, q.2) (Pi.single j 1, 0)) (fderiv ℂ P (φ q, q.2) (Pi.single l 1, 0)), ?_, fun t y a => ?_⟩,
      fun t y v a => ?_, fun _ h => h.elim⟩, x0, aux_sym_6866⟩
    · exact continuousOn_pi.2 fun j => continuousOn_pi.2 fun l => aux_sym_1859 m.smooth (fun q a => ⟨(m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.1,
        (m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.2.1.self_of_nhds.1⟩) complexDef_530 (fun _ _ _ => rfl) _ _
    · have := ((pj t (h_step_10270 t.2)).metric _ _ _ (m.aux_sym_5811 t) (m.eq t y a).2.1).eq_of_nhds
      rw [(m.eq t y a).1] at this
      rw [this]
      simp only [aux_sym_98, aux_decl_36, aux_sym_187 (m.eq t y a).2.2.2.1]
    · obtain ⟨W, e, f⟩ := aux_sym_572 D c₀ c φ P m t v y a
      have := ((hμ t v t.2).1 _ _ _ _ _ e).2.2.self_of_nhds.2
      rw [(m.eq t y a).1] at this
      exact ⟨_, this.symm, f⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, aux_sym_6866⟩ := mv x t t.2
    have q := m.eq t _ aux_sym_6866
    rw [c₀.left_inv x0] at q
    refine ⟨c₀, c t, _, _, m.fld_224, m.aux_sym_5811 t, q.2.2.1, q.2.1, ?_, (aux_sym_1783 m.isOpen aux_sym_6866).mono fun y a => aux_sym_4101 m.isOpen m.smooth a fun y a => (m.eq t y a).1⟩
    rw [Matrix.one_mulVec, q.1]
    exact q.2.2.2.2.2
end aux_sym_7646.aux_sym_8701
