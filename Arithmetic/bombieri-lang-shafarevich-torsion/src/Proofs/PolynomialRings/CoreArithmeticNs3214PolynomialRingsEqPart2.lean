import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceExists
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
theorem polynomial_rings_eq_lem_4928 : MatrixLinearStruct34 → IsConvexMeasureEventuallyPred2 → IsEuclidMatrixNormExistsPred := by
  intro o mv σ J J' _ _ D hD p U G G' P hc s hs
  have h := fun t ht => hD (G' t) (o.PolynomialRingsNs1896 _ _ _ _ 0 0 J' U G' hc.top t ht)
  have pj : ∀ t ∈ U, MatrixLinearNs80 σ.d' (G' t) (D.Z (G' t)) (D.ε (G' t)) := fun t ht => (h t ht).1
  obtain ⟨O, schemesCurvesDef_228, h_mem_hyp_836, Φ, μ', mt, coreArithmeticDef_2782, -⟩ := mv σ J J' D hD p U G G' P hc s hs
  obtain ⟨rk, hig⟩ := o.CoreArithmeticNs370 _ _ D.𝒢 (D.Z (G' s)) (D.K (G' s)) (E p) O (fun t => D.Z (G' t)) (fun t => D.K (G' t)) Φ μ' _ mt
  generalize (D.K (G' s)).artinGaloisDef_56 = r at rk
  classical
  choose β' ι ι' hβ' using fun t (ht : t ∈ O) => (h t (h_mem_hyp_836 ht)).2.1 r (rk t ht).1
  obtain ⟨β, e0⟩ : ∃ β : ∀ t, Fin r → Completion (D.K (G' t)).S, ∀ t ht, β' t ht = β t :=
    ⟨fun t => if ht : t ∈ O then β' t ht else 0, fun t ht => (dif_pos ht).symm⟩
  simp only [e0] at hβ'
  obtain ⟨θ', e, hi⟩ := hig r β fun t ht => (hβ' t ht).1
  refine ⟨r, O, θ', fun t => co (β t) ((D.K (G' t)).top (D.Ω (G' t) (P t))), schemesCurvesDef_228, ⟨hi.isOpen, hi.comm, hi.nil, hi.matrixLinearDef_1292,
    fun t ht => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨C, A, Y, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := hi.frame t ht
    exact ⟨C, A, Y, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, fun x m => polynomial_rings_exists_lem_148 x ⟨_, rfl, m⟩⟩
  obtain ⟨fr, h1, h2⟩ := hβ' t ht
  choose μ hμ using fun v => (o.MatrixLinearNs2568.2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj t (h_mem_hyp_836 ht) v).1
  have key : ∀ v, θ' t v = matrixLinearDef_1188 (β t) ((D.K (G' t)).sumDef_80 (μ v)) := fun v => (e t ht v).trans
    ((o.ConvexMeasureNs388 _ _ D.𝒢 _ (D.K (G' t)) r (β t) fr _ (μ v) ((rk t ht).2 v)
      ((o.MatrixLinearNs2568.1 _ _ _ J' _ _ _ _ (pj t (h_mem_hyp_836 ht))).2.2 _ (hμ v)).1).2.1 (coreArithmeticDef_2782 t ht v _ (hμ v)))
  refine ⟨(rk t ht).1, fun v => ?_, ι' t ht, fun j v => (h2 (P t) j _ (fun i => μ (v i)) fun i => hμ (v i)).trans ?_⟩
  · rw [mvpolyPolyDef_720, h1 _ _ (hμ v), ← key, norm_smul, LinearIsometry.norm_map, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rcases r with _ | r
    · rw [Subsingleton.elim (θ' t v) 0, map_zero, norm_zero, mul_zero, mul_zero]
    · rw [mul_inv_cancel_left₀ (by positivity)]
  · rw [funext fun i => key (v i), ArtinGaloisNs80.IsSubmoduleIffPred, List.map_ofFn]
    rfl

end ProjectiveVarieties.CoreArithmeticNs3214
