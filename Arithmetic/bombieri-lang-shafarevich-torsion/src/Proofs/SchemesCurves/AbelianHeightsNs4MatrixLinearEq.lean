import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticIffPart3
import Proofs.PolynomialRings.TMvpolyPolyEq

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 SchemesCurvesGaloisNs4 Matrix CategoryTheory AlgebraicGeometry NumberField PolynomialRingsNs1366

namespace SchemesCurvesNs850

theorem matrix_linear_eq_lem_104 {K R R' : Type} [Field K] [Field R] [Field R'] (A : SchemesCurvesNs602 K) {i : K →+* R}
    {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') : Function.Injective (ArtinGaloisNs1088.map A ψ h) := by
  intro P Q e
  have : Flat (specMap ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (specMap ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (specMap ψ)
  exact ArtinGaloisNs1088.ext ((cancel_epi (specMap ψ)).mp (congrArg ArtinGaloisNs1088.artinGaloisDef_16 e))

theorem schemes_curves_eq_lem_1962 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) :
    specMap g ≫ specMap f = specMap (g.comp f) := by
  simp [specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

end SchemesCurvesNs850

theorem schemes_curves_eq_lem_2016 : SchemesCurvesNs850 := by
  intro K _ A e m c U t u hu k Z X S w hL hS hw γ ⟨E, f⟩ n P hn hP
  obtain ⟨ψ, hψ⟩ := SchemesCurvesNs286.T.polynomial_rings_eq_lem_7044 e γ.1
  let σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K) := ⟨ψ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hψ, γ.2 z hz]⟩
  have pS : E.p ∉ S := fun mem => hw E.p mem E.prime.out (by
    have := (val_iff_lem_74 E E.p).2 dvd_rfl
    simpa [CoreArithmeticNs1746] using this)
  have fix := hS e E.p E.e σ γ.1 pS (fun z => hψ z) f
  have n₀ : n ≠ 0 := by
    rintro rfl
    exact hn ((val_iff_lem_74 E 0).2 (dvd_zero _))
  obtain ⟨a, ha⟩ : ∃ a, Z.cover a = ArtinGaloisNs1088.map A e rfl P := by
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hu.surj (ArtinGaloisNs1088.map A e rfl P)
    obtain ⟨w', rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 Z.det_ne_zero.isUnit) v
    obtain ⟨R, hR⟩ := Z.absDef_314.polynomial_rings_prop_lem_1754
    obtain ⟨x, rfl⟩ := R.surjective w'
    exact ⟨x, by rw [Z.schemes_curves_eq_lem_2768, ← hR]; exact core_arithmetic_eq_lem_15176⟩
  obtain ⟨b, hb, hba⟩ := PolynomialRingsNs1366.matrix_iff_lem_8.1 ((hL.periods (n • a)).2 (by
    rw [map_nsmul, ha, ← map_nsmul, hP, map_zero]))
  set y : PolynomialRingsStruct384 (Fin (dim A)) := (n : ℚ)⁻¹ • b with hy
  have ry : linear_recurrence_eq_of_computable_lem y = a := by
    have nR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    ext i
    · have := congrFun (congrArg Prod.fst hba) i
      simp [linear_recurrence_eq_of_computable_lem, y] at this ⊢
      rw [this]
      field_simp
    · have := congrFun (congrArg Prod.snd hba) i
      simp [linear_recurrence_eq_of_computable_lem, y] at this ⊢
      rw [this]
      field_simp
  have ny : n • (y : PolynomialRingsStruct384 (Fin (dim A)) ⧸ X.lattice) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, hy, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 n₀), one_smul]
    exact (QuotientAddGroup.eq_zero_iff b).2 hb
  have mv := (hL.action σ y y).1 (fix n _ (fun d => hn ((val_iff_lem_74 E n).2 d)) ny)
  rw [ry] at mv
  refine SchemesCurvesNs850.matrix_linear_eq_lem_104 A e rfl ?_
  apply ArtinGaloisNs1088.ext
  have e₁ : (ArtinGaloisNs1088.map A e rfl P).artinGaloisDef_16 = specMap e ≫ P.artinGaloisDef_16 := rfl
  have e₂ : (ArtinGaloisNs1088.map A e rfl (γ • P)).artinGaloisDef_16 = specMap e ≫ specMap (γ.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ P.artinGaloisDef_16 := rfl
  rw [e₂, ← ha, mv, ha, e₁, ← Category.assoc, ← Category.assoc, SchemesCurvesNs850.schemes_curves_eq_lem_1962, SchemesCurvesNs850.schemes_curves_eq_lem_1962]
  congr 2
  exact (RingHom.ext fun z => hψ z).symm

end CoreArithmeticNs2522.AbelianHeightsNs4
