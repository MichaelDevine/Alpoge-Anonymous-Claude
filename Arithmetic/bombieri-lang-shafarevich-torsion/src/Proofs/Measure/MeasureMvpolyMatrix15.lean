import Proofs.Measure.MeasurableMeasureIntegral13
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
theorem aux_lem_20256 : AuxStruct109 → auxDef_5036 fun _ J _ _ _ D => aux_sym_995.const J D.ν ∧ aux_sym_995.aux_sym_82 J D.ϑ := by
  intro o σ J J' _ _ D hD
  refine ⟨fun p U G G' P hc y hy => ?_, fun p U G G' P hc y hy z => ?_⟩
  · have h := fun t ht => (hD (G' t) (o.aux_sym_9015 _ _ _ _ 0 0 J' U G' hc.top t ht)).2.2 (G t) (P t) (hc.patch t ht)
    obtain ⟨O, aux_sym_10865, h_step_10270, Φ, μ', mt, -, tr⟩ := o.aux_sym_7910 σ J J' D hD p U G G' P hc y hy
    obtain ⟨k, O', θ', x, h_step_47519, hi, rk⟩ := o.AuxNs2366 σ J J' D hD p U G G' P hc y hy
    filter_upwards [tr, mt.isOpen.mem_nhds aux_sym_10865, hi.isOpen.mem_nhds h_step_47519] with t a b c
    have aux_sym_3724 := (o.aux_sym_9435 _ _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt ⟨t, b⟩).1
    rw [AuxStruct29.ν, AuxStruct29.ν, (rk t c).1, (rk y h_step_47519).1, o.aux_sym_4117 _ _ D.𝒢 _ (D.K (G' t)) _ (D.K (G' y)) (Φ ⟨t, b⟩) aux_sym_3724 (mt.cls _) σ.r
      (D.γ (G' y) (P y)) (D.γ (G' t) (P t)) fun i => ⟨o.AuxNs3681 _ _ _ _ _ _ _ _ _ ((h y hy).2.2 i) ((h t (h_step_10270 b)).2.2 i) aux_sym_3724 (a b i),
        fun x => (((h y hy).2.2 i).1 x).1, fun x => (((h t (h_step_10270 b)).2.2 i).1 x).1⟩]
  · obtain ⟨pj, -, h⟩ := hD (G' y) (o.aux_sym_9015 _ _ _ _ 0 0 J' U G' hc.top y hy)
    obtain ⟨aux_sym_1771, e⟩ := o.AuxNs2307 σ J J' D hD p U G G' P hc y hy
    have v₀ := (D.K (G' y)).aux_sym_10069.1
    have v₁ := (D.K (G' y)).aux_sym_10069.2.1
    have aux_sym_6979 := fun x => ((o.aux_sym_4746 _).2.1 _ ((D.Z (G' y)).pos x)).1
    rw [z, norm_zero, zero_pow two_ne_zero] at e
    have e1 := (integral_eq_zero_iff_of_nonneg (fun x => div_nonneg (sq_nonneg _) (aux_sym_6979 x).le)
      (aux_sym_1771.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 e.symm
    have e2 := (aux_sym_1771.ae_eq_iff_eq _ continuous_zero).1 e1
    have aux_sym_7858 : D.Ω (G' y) (P y) = 0 := funext fun x =>
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((div_eq_zero_iff.1 (congrFun e2 x)).resolve_right (aux_sym_6979 x).ne'))
    have t := (h (G y) (P y) (hc.patch y hy)).1
    rw [aux_sym_7858] at t
    exact (o.aux_sym_10725 σ J J' (G y) (G' y) (P y) _ _ (hc.patch y hy) pj).2.1 t

end aux_sym_7646.aux_sym_8701
