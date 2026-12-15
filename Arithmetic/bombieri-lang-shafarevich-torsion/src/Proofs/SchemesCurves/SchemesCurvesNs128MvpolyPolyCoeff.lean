import Proofs.SchemesCurves.CoreArithmeticNs2796SchemesCurvesEqPart2
import Proofs.SchemesCurves.CoreArithmeticNs2796SchemesCurvesEq
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182
import Proofs.SchemesCurves.SchemesCurvesNs128MvpolyPolyWeighted
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.SchemesCurvesNs128
open CategoryTheory AlgebraicGeometry
open ArtinGaloisNs790 (SchemesCurvesNs602 AlgClosureLoc10 AlgebraicNumbers)
open CoreArithmeticNs1650.CoreArithmeticNs2796 (CoreArithmeticNs2664 val_lt_lem_128)

theorem mvpoly_poly_coeff_mem_lem {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : SchemesCurvesNs602 K) {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i')
    (P : SchemesCurvesNs36.ArtinGaloisNs1088 A i) {U : A.X.left.Opens} (m : ⊤ ≤ P.artinGaloisDef_16 ⁻¹ᵁ U) :
    ⊤ ≤ (SchemesCurvesNs36.ArtinGaloisNs1088.map A ψ h P).artinGaloisDef_16 ⁻¹ᵁ U ∧ ∀ s, SchemesCurvesNs36.ev (SchemesCurvesNs36.ArtinGaloisNs1088.map A ψ h P).artinGaloisDef_16 U s = ψ (SchemesCurvesNs36.ev P.artinGaloisDef_16 U s) := by
  rw [SchemesCurvesNs36.artin_galois_eq_lem_4408]
  exact SchemesCurvesNs36.SchemesCurvesNs536.computable_eq_lem_1182 m ψ

theorem finrank_exists_of_card_abs_lem {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} (P : CoreArithmeticNs2664 A e) (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z), val_lt_lem_128 A (fun z _ => k z) P = P) :
    ∃ P' : SchemesCurvesNs36.CoreArithmeticNs1034 A, SchemesCurvesNs36.ArtinGaloisNs1088.map A e rfl P' = P := by
  obtain ⟨y, hy⟩ := CoreArithmeticNs1650.CoreArithmeticNs2796.schemes_curves_eq_of_scheme_lem_746 e P.artinGaloisDef_16 fun σ k => (SchemesCurvesNs36.artin_galois_eq_lem_4408 A _ _ P).symm.trans (congrArg SchemesCurvesNs36.ArtinGaloisNs1088.artinGaloisDef_16 (h σ k))
  have := CoreArithmeticNs1650.CoreArithmeticNs2796.schemes_curves_eq_lem_1242 e
  have w : y ≫ A.X.hom = SchemesCurvesNs36.specMap (algebraMap K AlgebraicNumbers) := val_mem_lem (algebraMap K AlgebraicNumbers) e A.X.hom y ((congrArg (· ≫ A.X.hom) hy).trans (Over.w P.hom))
  let P' : SchemesCurvesNs36.CoreArithmeticNs1034 A := Additive.ofMul (Over.homMk (U := SchemesCurvesNs36.spec (algebraMap K AlgebraicNumbers)) (V := A.X) y w)
  exact ⟨P', SchemesCurvesNs36.ArtinGaloisNs1088.ext ((SchemesCurvesNs36.artin_galois_eq_lem_4408 A e rfl P').trans hy)⟩

theorem matrix_linear_prop_of_mvpoly_poly_lem_276 {R : Type} [Field R] {Y : Scheme.{0}} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ P ⁻¹ᵁ U) : SchemesCurvesNs36.ev P U 1 = 1 :=
  (dif_pos h).trans (mvpoly_poly_eq_lem P U h)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_288 {R : Type} [Field R] {Y : Scheme.{0}} (P : Spec (.of R) ⟶ Y) {U U' : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) (n : SchemesCurvesNs36.ev P U s ≠ 0)
    (e : U ⊓ U' = Y.basicOpen s) : ⊤ ≤ P ⁻¹ᵁ U' :=
  (mvpoly_poly_weighted_homog_iff_lem P U').2 ((e.ge.trans inf_le_right) ((mvpoly_poly_weighted_homog_iff_lem P _).1 (matrix_linear_eq_of_mvpoly_poly_lem P U h s fun z => n ((dif_pos h).trans z))))

end CanonicalHeights.P.SchemesCurvesNs128
