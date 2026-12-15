import Proofs.TensorLiouville.CoreArithmeticNs3214Det6
import Proofs.CoreArithmetic.CoreArithmeticNs3748PolynomialRingsNs280
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped ContDiff Classical
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214

open CoreArithmeticNs3748 in
theorem core_arithmetic_eq_lem_25342 : TensorLiouvilleStruct18 → IsTensorLiouvilleExistsPred6 := by
  intro o n N k d a b J _ U G Z ε lin_indep_exists_lem pj s O Φ h_step_hyp_61580 schemesCurvesDef_228 h_mem_hyp_836 mv
  have fl := o.MatrixLinearNs766
  have pt := o.PolynomialRingsNs1846
  have co := o.SchemesCurvesNs568
  have polynomial_rings_eq_lem_1228 := o.MatrixLinearNs2568
  have cl := o.CoreArithmeticNs1658
  have hs := h_mem_hyp_836 schemesCurvesDef_228
  have vr := polynomial_rings_eq_lem_1228.2 n N k d a b J U G Z ε lin_indep_exists_lem pj
  have artin_galois_eq_lem_276 := fun D c₀ c φ P (m : TensorLiouvilleStruct32 G O Z ε s Φ D c₀ c φ P) (t : O) v y (hy : (y, t.1) ∈ D) => matrix_linear_eq_lem_14106 m t v hy ((vr t (h_mem_hyp_836 t.2) v).2 (c t) P _ (m.artin_galois_prop_lem_1672 t) (m.eq t y hy).2.1
    (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.1) (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.2.1))
  have ex : ∀ t v, ∃ μ' : (Z t).M → E n →L[ℝ] E n, ∀ h : t ∈ O, (∀ c W p Y x, PolynomialRingsNs280 (G t) (derivCoeffSumDef d G t v) (ε t) (IsNormLePred22 ε Φ ⟨t, h⟩ v) c W p Y x → ConvexMeasureNs16 μ' c W x) ∧
      ∀ μ, IsTensorLiouvilleExistsPred34 (n := n) d (G t) (derivCoeffSumDef d G t v) (ε t) μ → IsConvexMeasureExistsPred22 (μ' - μ) := fun t v => by
    by_cases h : t ∈ O
    · obtain ⟨μ₀, h₀⟩ := (vr t (h_mem_hyp_836 h) v).1
      obtain ⟨μ', u, w⟩ := core_arithmetic_exists_of_log_surj_lem fl pt co (IsNormLePred22 ε Φ ⟨t, h⟩ v) h₀
      refine ⟨μ', fun _ => ⟨u, w fun x => ?_⟩⟩
      obtain ⟨x, rfl⟩ := (Φ ⟨t, h⟩).surjective x
      obtain ⟨D, c₀, c, φ, P, m, x0, wittDef_66⟩ := mv x t h
      obtain ⟨W, e, -⟩ := artin_galois_eq_lem_276 D c₀ c φ P m ⟨t, h⟩ v _ wittDef_66
      rw [c₀.left_inv x0] at e
      exact ⟨_, W, _, _, e⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose μ' hμ using ex
  refine ⟨μ', ⟨h_step_hyp_61580, fun x t h => ?_, fun t => cl n N d J _ _ _ _ _ _ _ 1 (pj s hs) (pj t (h_mem_hyp_836 t.2)) fun x => ?_, fun _ h => h.elim⟩, fun t h v => (hμ t v h).2⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, wittDef_66⟩ := mv x t h
    refine ⟨D, c₀, c, φ, ⟨m.isOpen, m.sub, m.val_fld_474, m.artin_galois_prop_lem_1672, m.smooth, m.holo, m.det, fun t y a => ⟨(m.eq t y a).2.1.1, (m.eq t y a).1⟩,
      ⟨fun q => Matrix.of fun j l => tensorLiouvilleDef_162 (P (φ q, q.2)) (fderiv ℂ P (φ q, q.2) (Pi.single j 1, 0)) (fderiv ℂ P (φ q, q.2) (Pi.single l 1, 0)), ?_, fun t y a => ?_⟩,
      fun t y v a => ?_, fun _ h => h.elim⟩, x0, wittDef_66⟩
    · exact continuousOn_pi.2 fun j => continuousOn_pi.2 fun l => cont_deriv_eq_lem_4 m.smooth (fun q a => ⟨(m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.1,
        (m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.2.1.self_of_nhds.1⟩) tensorLiouvilleDef_162 (fun _ _ _ => rfl) _ _
    · have := ((pj t (h_mem_hyp_836 t.2)).metric _ _ _ (m.artin_galois_prop_lem_1672 t) (m.eq t y a).2.1).eq_of_nhds
      rw [(m.eq t y a).1] at this
      rw [this]
      simp only [norm_ne_zero_of_deriv_inj_lem, derivDef, matrix_linear_eq_of_matrix_lem_4 (m.eq t y a).2.2.2.1]
    · obtain ⟨W, e, f⟩ := artin_galois_eq_lem_276 D c₀ c φ P m t v y a
      have := ((hμ t v t.2).1 _ _ _ _ _ e).2.2.self_of_nhds.2
      rw [(m.eq t y a).1] at this
      exact ⟨_, this.symm, f⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, wittDef_66⟩ := mv x t t.2
    have q := m.eq t _ wittDef_66
    rw [c₀.left_inv x0] at q
    refine ⟨c₀, c t, _, _, m.val_fld_474, m.artin_galois_prop_lem_1672 t, q.2.2.1, q.2.1, ?_, (poly_eq_of_mvpoly_lem_20 m.isOpen wittDef_66).mono fun y a => has_deriv_deriv_eq_lem_10 m.isOpen m.smooth a fun y a => (m.eq t y a).1⟩
    rw [Matrix.one_mulVec, q.1]
    exact q.2.2.2.2.2
end ProjectiveVarieties.CoreArithmeticNs3214
