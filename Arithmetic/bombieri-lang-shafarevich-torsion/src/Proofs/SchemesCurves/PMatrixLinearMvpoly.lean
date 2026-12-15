import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurves74
import Proofs.MatrixLinear.SchemesCurvesNs80CombinatoricsGraphEq
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix Additive

theorem SchemesCurvesNs80.matrix_linear_prop_of_mvpoly_poly_lem_16 {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ CoreArithmeticNs2664 A e} (h : SchemesCurvesNs116 A Ω j)
    {φ : SchemesCurvesNs36.CoreArithmeticNs1034 A →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} (hφ : SchemesCurvesNs36.SchemesCurvesNs918 φ) : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a a' P, convex_measure_exists_lem_240 Ω a' = N *ᵥ convex_measure_exists_lem_240 Ω a →
      j a = SchemesCurvesNs36.ArtinGaloisNs1088.map A e rfl P → j a' = SchemesCurvesNs36.ArtinGaloisNs1088.map A e rfl (φ P) := by
  obtain ⟨rfl, -, -, U, t, u, N, x, n0, hj⟩ := h
  obtain ⟨T, hT⟩ := CoreArithmeticNs2522.schemes_curves_prop_lem_74 hφ x x
  refine ⟨N⁻¹ * T * N, fun a a' P ha hP => ?_⟩
  have e1 : N *ᵥ convex_measure_exists_lem_240 Ω a' = T *ᵥ (N *ᵥ convex_measure_exists_lem_240 Ω a) := by
    rw [ha, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (Ne.isUnit n0), Matrix.one_mul]
  rw [hj, e1, ← hT, ← hj, hP]
  exact SchemesCurvesNs36.ArtinGaloisNs1956.schemes_curves_eq_lem_18 hφ rfl rfl P

theorem SchemesCurvesNs80.schemes_curves_eq_lem_2100 {K : AlgClosureLoc10} (A : SchemesCurvesNs602 K) {R R' : Type} [Field R] [Field R'] {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i')
    (P : SchemesCurvesNs36.ArtinGaloisNs1088 A i) (f : A.X ⟶ A.X) : (SchemesCurvesNs36.ArtinGaloisNs1088.map A ψ h P).hom ≫ f = (SchemesCurvesNs36.ArtinGaloisNs1088.map A ψ h (ofMul (P.hom ≫ f))).hom :=
  Category.assoc (SchemesCurvesNs36.schemesCurvesDef_860 ψ h) P.hom f

theorem SchemesCurvesNs80.mvpoly_poly_exists_of_ideal_prime_lem {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} (f : A.X ⟶ A.X) (φ : SchemesCurvesNs36.CoreArithmeticNs1034 A →+ SchemesCurvesNs36.CoreArithmeticNs1034 A) (h : ∀ P, (φ P).artinGaloisDef_16 = P.artinGaloisDef_16 ≫ f.left) : SchemesCurvesNs36.SchemesCurvesNs918 φ :=
  ⟨pullback.fst _ _ ≫ f.left, ((Category.assoc _ _ _).trans (congrArg _ (Over.w f))).trans pullback.condition,
    fun P s q _ => (h P).trans ((congrArg (· ≫ f.left) q.symm).trans (Category.assoc _ _ _))⟩

theorem schemes_curves_eq_lem_254 : CanonicalHeights.IsMatrixExistsPred226 := by
  intro K _ A m c s f hf
  have add : ∀ P P' : CoreArithmeticNs1034 A, push f (P + P') = push f P + push f P' := fun P P' => MonObj.mul_comp (M := A.toOver) (N := A.toOver) P.hom P'.hom f
  refine ⟨add, fun γ P => SchemesCurvesNs80.schemes_curves_eq_lem_2100 (IsIntegralExistsPred A) (γ.1 : AlgebraicNumbers →+* AlgebraicNumbers) (RingHom.ext fun z => γ.2 z z.2) P f,
    fun P => (SchemesCurvesNs80.schemes_curves_eq_lem_2100 (IsIntegralExistsPred A) (i := RingHom.id K) (algebraMap K AlgebraicNumbers) (RingHom.comp_id _) P f).symm, ?_⟩
  obtain ⟨N, hN⟩ := SchemesCurvesNs80.matrix_linear_prop_of_mvpoly_poly_lem_16 s.emb.tr (SchemesCurvesNs80.mvpoly_poly_exists_of_ideal_prime_lem (A := IsIntegralExistsPred A) f (AddMonoidHom.mk' (push f) add) fun _ => rfl)
  have on : ∀ z, ∃ a, convex_measure_exists_lem_240 s.X.Ω a = z := fun z => by
    obtain ⟨a, b, h⟩ := SchemesCurvesNs80.combinatorics_graph_eq_lem_462 s.X.Ω s.emb.tr.sg.2 z
    exact ⟨(a, b), h⟩
  refine ⟨N, fun z P h => ?_⟩
  obtain ⟨a, rfl⟩ := on z
  obtain ⟨a', h'⟩ := on (N *ᵥ convex_measure_exists_lem_240 s.X.Ω a)
  rw [← h']
  exact (s.emb.matrixLinearDef_1292.2 a' _).2 (hN a a' P h' ((s.emb.matrixLinearDef_1292.2 a P).1 h))
end CanonicalHeights.P
