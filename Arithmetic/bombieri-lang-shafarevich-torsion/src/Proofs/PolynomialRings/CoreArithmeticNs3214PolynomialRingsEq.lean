import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceExists
import Proofs.PolynomialRings.PolynomialRingsNs1668ConvexMeasureExists
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology SmoothHypersurfaces
open Matrix hiding vec
namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem polynomial_rings_eq_lem_6062 : MatrixLinearStruct34 → IsConvexMeasureNeZeroPred4 → IsConvexMeasureEventuallyPred12 := by
  intro o pa σ J J' _ _ D ok p U G G' P IsNormLePred22 s O hs Φ sub hΦ mv
  refine PolynomialRingsNs1668.sum_eq_lem_20 (Z := fun t => D.Z (G' t)) hs hΦ mv (fun t => D.e (G' t) (P t)) (fun a b h => ?_) fun x hx => ?_
  · have a0 : a ≠ 0 := by
      rintro rfl
      simp [tensorLiouvilleDef_126] at h
    have matrix_linear_eq_lem_4104 : b ≠ 0 := by
      rintro rfl
      simp [tensorLiouvilleDef_126] at h
    exact (((o.MatrixLinearNs1394 σ.N J (G s) a).2.2.2.1 a0).2.2 b matrix_linear_eq_lem_4104).2.2 h
  · obtain ⟨⟨β, hβ⟩, on⟩ := (IsNormLePred22.patch s (sub hs)).matrix_linear_nonempty_lem_12 ℂ (RingHom.id ℂ) x ((o.MatrixLinearNs1394 _ _ (G' s) x).1.2 hx)
    have hβ' : eval x ((P s).h β) ≠ 0 := hβ
    obtain ⟨a1, -, a2⟩ := pa σ J J' p U G G' P IsNormLePred22 s (sub hs) x β
    refine ⟨fun i q => (P q.2).IsConvexMeasureExistsPred2 (RingHom.id ℂ) β q.1 i, fun i => ⟨((a2 hβ').1 i).continuousAt, ?_⟩, ?_⟩
    · exact ((o.MatrixLinearNs1394 σ.N J (G s) _).2.2.2.1 ((o.MatrixLinearNs1394 _ _ (G s) _).1.1 ((on β hβ).1 i)).1).2.1
    · filter_upwards [a1.continuousAt.eventually_ne hβ'] with q hq m c z i e
      have h := ((ok (G' q.2) (o.PolynomialRingsNs1896 _ _ _ _ _ _ _ U G' IsNormLePred22.top q.2 (sub m))).2.2 (G q.2) (P q.2)
        (IsNormLePred22.patch q.2 (sub m))).2.1 q.1 c β z i hq e
      rwa [one_mulVec] at h

end ProjectiveVarieties.CoreArithmeticNs3214
