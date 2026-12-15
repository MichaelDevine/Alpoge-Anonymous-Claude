import Proofs.AbelianHeights.RelativeFormConvexMeasureNs1172
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticIffPart3
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesEqPart2

namespace CoreArithmeticNs2522.RelativeForm

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 NumberField Height Module PolynomialRingsNs1366 AbelianHeightsNs4 Arithmetic2.AbelianHeights.RelativeForm CategoryTheory AlgebraicGeometry
open scoped Polynomial AlgebraicGeometry

namespace SchemesCurvesNs426

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {m g k : ℕ} {c : WittSubspaceNs1084 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))} {Z : AbelianHeightsBoundsNs2 c u k}

theorem schemes_curves_eq_lem_3604 {X : PolynomialRingsNs1366 g k (SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K))} (hX : Z.MatrixLinearNs1238 X) {σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K)}
    {s : CoreArithmeticNs92 K} (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : CoreArithmeticNs1034 A, n • P = 0 → s • P = P)
    (y : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  have tor : n • Z.cover (linear_recurrence_eq_of_computable_lem b) = 0 := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← core_arithmetic_lt_lem_812, ← (hX.periods _)]
    exact PolynomialRingsNs1366.matrix_iff_lem_8.2 ⟨_, (QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hy), rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, ArtinGaloisNs1088.map A e rfl P = Z.cover (linear_recurrence_eq_of_computable_lem b) :=
    SchemesCurvesNs36.artin_galois_eq_lem_10586 (A := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) (SchemesCurvesNs36.schemes_curves_eq_lem_2082 PolynomialRingsNs410.sumDef_10) rfl n₀ tor
  have fixed : s • P = P := h P (SchemesCurvesNs36.inj_prop_lem_106 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) e rfl
    ((map_nsmul (ArtinGaloisNs1088.map A e rfl) n P).trans ((congrArg (n • ·) hP).trans (tor.trans (map_zero (ArtinGaloisNs1088.map A e rfl)).symm))))
  refine (hX.action σ b b).2 ?_
  change (Z.cover (linear_recurrence_eq_of_computable_lem b)).artinGaloisDef_16 = specMap (σ.1 : ℂ →+* ℂ) ≫ (Z.cover (linear_recurrence_eq_of_computable_lem b)).artinGaloisDef_16
  rw [← hP]
  conv_lhs => rw [← fixed]
  change specMap e ≫ specMap (s.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ P.artinGaloisDef_16 = specMap (σ.1 : ℂ →+* ℂ) ≫ specMap e ≫ P.artinGaloisDef_16
  symm
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (specMap · ≫ P.artinGaloisDef_16) (RingHom.ext hs)

end SchemesCurvesNs426

theorem schemes_curves_eq_lem_1684 : SchemesCurvesNs426 := by
  intro K _ A e m c U t u hu k Z X hX
  refine ⟨fun n n₀ => (SchemesCurvesNs36.PolynomialRingsNs606.core_arithmetic_mem_lem_1274 (SchemesCurvesNs36.PolynomialRingsNs606.core_arithmetic_finite_lem_4 PolynomialRingsNs410.sumDef_10 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E γ σ good frob hs n y hn hy => ?_⟩
  · obtain ⟨s, hs⟩ := SchemesCurvesNs286.T.artin_galois_eq_lem_5200 e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact SchemesCurvesNs426.schemes_curves_eq_lem_3604 hX hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · have n₀ : n ≠ 0 := by
      rintro rfl
      exact hn (dvd_zero _)
    exact SchemesCurvesNs426.schemes_curves_eq_lem_3604 hX hs n₀ (fun P hP => good γ ⟨E, frob⟩ n P (fun d => hn ((val_iff_lem_74 E n).1 d)) hP) y hy

end CoreArithmeticNs2522.RelativeForm
