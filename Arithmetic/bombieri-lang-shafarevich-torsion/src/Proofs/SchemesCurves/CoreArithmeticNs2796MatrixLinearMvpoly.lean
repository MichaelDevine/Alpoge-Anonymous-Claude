import Proofs.CoreArithmetic.CoreArithmeticUnitPart3
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSchemesCurvesNs918
import Proofs.PolynomialRings.SchemesCurvesNs536PolynomialRings1264
import Proofs.ArtinGalois.KArtinGaloisEqPart3
import Proofs.PolynomialRings.KConvexMeasureEq
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesExists
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesEq
import Proofs.SchemesCurves.ArtinGaloisNs1956AddSchemesCurvesEq
import Proofs.SchemesCurves.SchemesCurvesNs450SchemesCurvesEq
import Proofs.CoreArithmetic.PolynomialRingsNs410Sum10
import Proofs.SchemesCurves.TAbsIff32
import Proofs.CoreArithmetic.CoreArithmeticNs3620MatrixMatrixExists
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticNe
import Proofs.SchemesCurves.CoreArithmeticNs2796CoreArithmeticNs2664
import Proofs.SchemesCurves.SchemesCurvesNs450SchemesCurvesMem

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K F M M' : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {B : SchemesCurvesNs602 F} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ CoreArithmeticNs2664 A e}
  {j' : V (Fin g') →+ CoreArithmeticNs2664 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {π' : PolynomialRingsStruct384 (Fin g') →+ SchemesCurvesNs36.CoreArithmeticNs1034 B}

theorem CoreArithmeticNs1276.matrix_linear_prop_of_mvpoly_poly_lem_16 (h : CoreArithmeticNs1276 A X π) (h' : CoreArithmeticNs1276 B Y π') {φ : SchemesCurvesNs36.CoreArithmeticNs1034 A →+ SchemesCurvesNs36.CoreArithmeticNs1034 B} (k : SchemesCurvesNs918 φ) :
    ∃ ψ : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g'), IsMatrixMatrixExistsPred6 X.Ω Y.Ω ψ ∧ ∀ a, φ (π a) = π' (ψ a) := by
  obtain ⟨j, ⟨rfl, sg, -, U, t, u, N, hu, -, hj⟩, hπ⟩ := h.matrix_linear_eq_lem_6810
  obtain ⟨j', ⟨rfl, h_eq_hyp_4306, ⟨k', -⟩, U', t', u', N', hu', MatrixLinearNs996, hj'⟩, hπ'⟩ := h'.matrix_linear_eq_lem_6810
  obtain ⟨-, m, m0, hm⟩ := h.ker
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := SchemesCurvesNs450.matrix_eq_lem_2392 k ⟨U, t, fun σ => schemes_curves_eq_lem_278 _ _ _ _ _ σ _ hu⟩
    ⟨U', t', fun σ => schemes_curves_eq_lem_278 _ _ _ _ _ σ _ hu'⟩
  replace matrix_eq_zero_lem_168 := matrix_eq_zero_lem_168 e _ _ rfl rfl u u' hu hu'
  obtain ⟨P, hP⟩ := h_eq_hyp_4306.polynomial_rings_prop_lem_1754
  let T := N'⁻¹ * J.map e * N
  have key : ∀ a, j' (P.symm (T *ᵥ convex_measure_exists_lem_240 X.Ω (linear_recurrence_eq_of_computable_lem a))) = ArtinGaloisNs1088.map B e rfl (φ (π a)) := fun a => by
    rw [hj', ← hP, P.apply_symm_apply, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (Ne.isUnit MatrixLinearNs996), Matrix.one_mul, ← mulVec_mulVec, ← matrix_eq_zero_lem_168, ← hj, ← hπ]
    exact ArtinGaloisNs1956.schemes_curves_eq_lem_18 k rfl rfl _
  choose f hf using fun a => show ∃ b, linear_recurrence_eq_of_computable_lem b = P.symm (T *ᵥ convex_measure_exists_lem_240 X.Ω (linear_recurrence_eq_of_computable_lem a)) by
    obtain ⟨n, n0, hn⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    refine schemes_curves_exists_lem_32 (mul_ne_zero m0 n0) (k' ?_)
    rw [AddMonoidHom.mem_ker, map_nsmul, key, ← map_nsmul, ← map_nsmul, ← map_nsmul, mul_smul,
      hm _ hn, map_zero, map_zero]
  refine ⟨(AddMonoidHom.mk' f fun a b => CoreArithmeticNs2794.inj_eq_lem_52 ?_).toRatLinearMap, ⟨T, fun a => ?_⟩,
    fun a => inj_prop_lem_106 B e rfl ?_⟩
  · obtain ⟨P₀, hP₀⟩ := sg.polynomial_rings_prop_lem_1754
    simp only [core_arithmetic_lt_lem_658, hf, ← hP₀, map_add, mulVec_add]
  · change convex_measure_exists_lem_240 _ (linear_recurrence_eq_of_computable_lem (f a)) = _
    rw [hf, ← hP, P.apply_symm_apply]
  · change _ = ArtinGaloisNs1088.map B e rfl (π' (f a))
    rw [hπ', hf, key]

theorem schemes_curves_eq_zero_lem_10 {φ : SchemesCurvesNs36.CoreArithmeticNs1034 A →+ SchemesCurvesNs36.CoreArithmeticNs1034 B} (k : SchemesCurvesNs918 φ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = 0) : φ = 0 := by
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨a⟩ := schemes_curves_eq_lem_2772 K A
  obtain ⟨b⟩ := schemes_curves_eq_lem_2772 F B
  obtain ⟨u, hu⟩ := a.exp (e.comp (algebraMap K AlgebraicNumbers))
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := b.exp (e.comp (algebraMap F AlgebraicNumbers))
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := SchemesCurvesNs450.matrix_eq_lem_2392 k a b
  replace matrix_eq_zero_lem_168 := matrix_eq_zero_lem_168 e _ _ rfl rfl u v hu core_arithmetic_eq_lem_15176
  have d := (schemes_curves_eq_lem_1756 _ _ _ _ _ _ core_arithmetic_eq_lem_15176).1
  have l := SchemesCurvesNs450.schemes_curves_eq_zero_of_submodule_lem (schemes_curves_eq_lem_1756 _ _ _ _ _ _ hu).2 (u' := v)
    (inf_principal_eq_bot.1 (discreteTopology_subtype_iff.1 d 0 v.ker.zero_mem))
    (L := (J.map e).mulVecLin) fun x q => by
      obtain ⟨m, m₀, q⟩ := q.exists_nsmul_eq_zero
      obtain ⟨P, hP⟩ := artin_galois_eq_lem_10586 (schemes_curves_eq_lem_2082 PolynomialRingsNs410.sumDef_10) rfl m₀.ne' q
      rw [mulVecLin_apply, ← matrix_eq_zero_lem_168, ← hP, ArtinGaloisNs1956.schemes_curves_eq_lem_18, z P, map_zero]
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀, inj_prop_lem_106 A e rfl ?_⟩
      rw [map_nsmul, hP, q, map_zero]
  refine AddMonoidHom.ext fun P => inj_prop_lem_106 B e rfl ?_
  obtain ⟨x, hx⟩ := hu.surj (ArtinGaloisNs1088.map A e rfl P)
  rw [← ArtinGaloisNs1956.schemes_curves_eq_lem_18 k rfl rfl, ← hx, matrix_eq_zero_lem_168, ← mulVecLin_apply, l]
  simp

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
