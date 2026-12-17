import Proofs.Measure.MeasurableMeasureIntegral13
import Proofs.MvPolynomial.MvpolyMatrixTraceEq3
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology aux_sym_4033
open Matrix hiding vec
namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_27072 : AuxStruct47 → ringHomComplexAnalyticDef → traceEventuallyNhdsDef_2 := by
  intro o pa σ J J' _ _ D ok p U G G' P aux_sym_3836 s O hs Φ sub hΦ mv
  refine AuxNs4912.aux_sym_110 (Z := fun t => D.Z (G' t)) hs hΦ mv (fun t => D.e (G' t) (P t)) (fun a b h => ?_) fun x hx => ?_
  · have a0 : a ≠ 0 := by
      rintro rfl
      simp [aux_sym_6129] at h
    have aux_sym_3389 : b ≠ 0 := by
      rintro rfl
      simp [aux_sym_6129] at h
    exact (((o.AuxNs3458 σ.N J (G s) a).2.2.2.1 a0).2.2 b aux_sym_3389).2.2 h
  · obtain ⟨⟨β, hβ⟩, on⟩ := (aux_sym_3836.patch s (sub hs)).aux_sym_8060 ℂ (RingHom.id ℂ) x ((o.AuxNs3458 _ _ (G' s) x).1.2 hx)
    have hβ' : eval x ((P s).h β) ≠ 0 := hβ
    obtain ⟨a1, -, a2⟩ := pa σ J J' p U G G' P aux_sym_3836 s (sub hs) x β
    refine ⟨fun i q => (P q.2).aux_sym_283 (RingHom.id ℂ) β q.1 i, fun i => ⟨((a2 hβ').1 i).continuousAt, ?_⟩, ?_⟩
    · exact ((o.AuxNs3458 σ.N J (G s) _).2.2.2.1 ((o.AuxNs3458 _ _ (G s) _).1.1 ((on β hβ).1 i)).1).2.1
    · filter_upwards [a1.continuousAt.eventually_ne hβ'] with q hq m c z i e
      have h := ((ok (G' q.2) (o.aux_sym_9015 _ _ _ _ _ _ _ U G' aux_sym_3836.top q.2 (sub m))).2.2 (G q.2) (P q.2)
        (aux_sym_3836.patch q.2 (sub m))).2.1 q.1 c β z i hq e
      rwa [one_mulVec] at h

end aux_sym_7646.aux_sym_8701
