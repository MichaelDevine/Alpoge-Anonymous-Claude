import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
import Proofs.SchemesCurves.AbelianHeightsFinrankEq318
import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart11
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticIffPart3
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesEqPart2

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open NumberField IsDedekindDomain

namespace ConvexMeasurePermNs

theorem artin_galois_prop_lem_2416 (K : IntermediateField ℚ ArtinGaloisStruct462) (A : AbelianVariety K)
    (hd : A.dim = 0) : A.IsMatrixExistsPred160 := by
  obtain ⟨c⟩ := SchemesCurvesNs36.schemes_curves_eq_lem_2772 K ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have : Algebra.IsAlgebraic ℚ ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
  let σ : K →+* ℂ := (IsAlgClosed.lift : ArtinGaloisStruct462 →ₐ[ℚ] ℂ).toRingHom.comp (algebraMap K ArtinGaloisStruct462)
  obtain ⟨u, hu⟩ := c.exp σ
  have h0 : ∀ v : Fin A.dim → ℂ, v = 0 := fun v ↦ funext fun i ↦ absurd i.2 (by omega)
  have core_arithmetic_eq_of_has_deriv_lem : (Complex.I • (1 : Matrix (Fin A.dim) (Fin A.dim) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  refine ⟨σ, Complex.I • 1, ⟨Matrix.isSymm_one.smul _, core_arithmetic_eq_of_has_deriv_lem ▸ Matrix.PosDef.one⟩, c.U, c.t, u, 1,
    ⟨hu.1, hu.2, hu.3, hu.4⟩, by simp, fun v ↦ ⟨fun _ ↦ ⟨0, (h0 _).trans (h0 _).symm⟩, fun _ ↦ ?_⟩⟩
  rw [h0 v, Matrix.mulVec_zero]
  exact u.map_zero

theorem surj_prop_lem_58 {F : Type} [Field F] (A : AbelianVariety F)
    (hd : A.dim = 0) : Function.Surjective (algebraMap F A.SchemesCurvesStruct8) := by
  have h := schemes_curves_eq_lem_3504 F A
  rw [hd, Nat.cast_zero, nonpos_iff_eq_zero, trdeg_eq_zero_iff] at h
  exact fun x ↦ schemes_curves_eq_lem_956 F A x (h.isAlgebraic x).isIntegral

theorem prime_spectrum_prop_lem (K : IntermediateField ℚ ArtinGaloisStruct462) [NumberField K] (A : AbelianVariety K) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w := by
  obtain ⟨-, S, good⟩ := CoreArithmeticNs2522.core_arithmetic_eq_lem_4054 K ⟨A.toOver, A.grp, A.proper, A.integral⟩
  exact ⟨S, fun w hw γ hγ ⟨p, _, e, above, inertia⟩ m P hm hP ↦
    good w hw ⟨γ.toRingEquiv, fun z hz ↦ hγ ⟨z, hz⟩⟩ ⟨⟨p, e, above⟩, fun z hz ↦ by simpa using inertia z hz⟩ m P
      (by simpa [SchemesCurvesGaloisNs4.CoreArithmeticNs1746] using hm) hP⟩

end ConvexMeasurePermNs

theorem artin_galois_eq_lem_6802 : PolynomialRingsStruct400 := by
  intro K _ A
  exact ⟨fun hd ↦ ⟨ConvexMeasurePermNs.artin_galois_prop_lem_2416 K A hd,
    ConvexMeasurePermNs.surj_prop_lem_58 A hd⟩, ConvexMeasurePermNs.prime_spectrum_prop_lem K A⟩

end Arithmetic2.AbelianHeights.Dual
