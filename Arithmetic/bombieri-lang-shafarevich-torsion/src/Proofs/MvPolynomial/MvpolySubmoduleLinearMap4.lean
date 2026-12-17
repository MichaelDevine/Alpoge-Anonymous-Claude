import Proofs.Measure.MeasureIntegrableIntegral
set_option autoImplicit false

namespace aux_sym_4033.aux_sym_8701
open MvPolynomial Filter Topology

theorem aux_lem_6175 : AuxNs263 → AuxNs267 := by
  intro l n S _ _ M
  have l := l n S M
  refine ⟨fun k u => ?_, fun g => ?_⟩
  · have gen : ∀ g h v, (∀ i, M.c i v = 0) → M.m g (M.m' h v) ∈ Submodule.span ℂ {x | ∃ g h v, (∀ i, M.c i v = 0) ∧ x = M.m g (M.m' h v)} :=
      fun g h v aux_sym_6589 => Submodule.subset_span ⟨g, h, v, aux_sym_6589, rfl⟩
    have mem := M.top.cyc (Submodule.span ℂ {x | ∃ g h v, (∀ i, M.c i v = 0) ∧ x = M.m g (M.m' h v)})
      (fun w hw => by simpa only [map_one, l.one', Module.End.one_apply] using gen 1 1 w hw) (fun i u hu => by
        refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ hu)
        rintro _ ⟨g, h, v, aux_sym_6589, rfl⟩
        refine Submodule.mem_comap.2 ?_
        cases i with
        | inl i =>
          have e : M.c' (.inl i) * (M.m g * M.m' h) = M.m (X i * g) * M.m' h - M.m g * M.m' (pderiv i h) - M.m g * M.m' h * M.c (.inr i) := by
            rw [map_mul, M.fld_1794, ← (l.aux_sym_8320 i h).1, add_mul, (l.cm i g).2.1.eq]
            noncomm_ring
          have f := LinearMap.congr_fun e v
          simp only [Module.End.mul_apply, LinearMap.sub_apply, aux_sym_6589, map_zero, sub_zero] at f
          rw [f]
          exact sub_mem (gen _ _ v aux_sym_6589) (gen _ _ v aux_sym_6589)
        | inr i =>
          have e : M.c' (.inr i) * (M.m g * M.m' h) = M.m g * M.m' (X i * h) - M.m (pderiv i g) * M.m' h - M.m g * M.m' h * M.c (.inl i) := by
            rw [l.mul', ← mul_assoc (M.m g), (l.mm g (X i)).2.1.eq, l.X', ← (l.cm i g).1, mul_assoc (M.m g) (M.m' h), ← (l.aux_sym_8320 i h).2.1.eq]
            noncomm_ring
          have f := LinearMap.congr_fun e v
          simp only [Module.End.mul_apply, LinearMap.sub_apply, aux_sym_6589, map_zero, sub_zero] at f
          rw [f]
          exact sub_mem (gen _ _ v aux_sym_6589) (gen _ _ v aux_sym_6589)) k u
    obtain ⟨s, a, x, e⟩ := Submodule.mem_span_set'.1 mem
    choose g h v aux_sym_6589 hx using fun j => (x j).2
    refine ⟨s, fun j => a j • g j, h, v, aux_sym_6589, e.symm.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
    rw [hx, map_smul, LinearMap.smul_apply]
  · induction g using MvPolynomial.induction_on with
    | C a =>
      intro u
      have e : ∀ w, M.m (C a) w = a • w := fun w => by rw [← algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]
      simp only [e]
      exact (M.top.lim u).const_smul a
    | add p q a b =>
      intro u
      simp only [map_add, LinearMap.add_apply]
      exact (a u).add (b u)
    | mul_X p i a =>
      intro u
      simp only [map_mul, M.fld_1794, Module.End.mul_apply, LinearMap.add_apply, map_add]
      refine Tendsto.add (((a _).comp (tendsto_add_atTop_nat 1)).congr fun k => ?_) ((tendsto_add_atTop_iff_nat 1).1 ((a _).congr fun k => ?_))
      · exact congrArg (M.m p) (LinearMap.congr_fun (M.alg.shift' (.inl i) k) u).symm
      · exact congrArg (M.m p) (LinearMap.congr_fun (M.alg.shift (.inr i) k) u).symm
end aux_sym_4033.aux_sym_8701
