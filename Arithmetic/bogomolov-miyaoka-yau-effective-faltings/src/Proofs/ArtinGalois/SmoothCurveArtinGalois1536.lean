import Proofs.CoreArithmetic.SmoothCurvePolynomialRingsStruct232

noncomputable section

namespace Arithmetic2.SmoothCurve



namespace ArtinGaloisNs1364
open MilnorWood KaehlerDifferential IntermediateField
open scoped LaurentSeries

theorem artin_galois_prop_lem_1536 {F : Type} [Field F] (C : SmoothCurve F) (hc : SchemesCurvesStruct50)
    (j : C.field →ₐ[F] F⸨X⸩) (t : C.field) (ht : (j t).order = 1) : Transcendental F t := by
  intro halg
  obtain ⟨c, hc'⟩ := hc F C t halg
  have hC : algebraMap F F⸨X⸩ c = HahnSeries.C c := by simp [HahnSeries.algebraMap_apply']
  rw [← hc', AlgHom.commutes, hC, HahnSeries.order_C] at ht
  exact zero_ne_one ht

theorem IsMvpolyPolyExistsPred114 {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (g : PolynomialRingsStruct232)
    (t : C.field) (ht : Transcendental F t) : IsDerivCoeffExistsPred2 F t := by
  have hw := (g.words' F C).1.1
  have : FiniteDimensional F⟮t⟯ C.field := (g.val_fld_3932 F C.field hw).1 t ht
  have : CharZero F⟮t⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮t⟯).injective
  exact ⟨ht, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩

theorem ideal_exists_of_prime_lem (g : PolynomialRingsStruct232) (polynomial_rings_eq_of_matrix_lem_166 : IsSchemesCurvesLtPred18) (mp : SchemesCurvesStruct102) (tensorPower : IsArtinGaloisLePred26)
    (mvpolyPolyIdealDef_138 : CoeffStruct20) : BijStruct := by
  intro F _ _ C m
  have hw := (g.words' F C).1
  refine ⟨fun x => ?_, fun t ht => ?_⟩
  · obtain ⟨j, hj⟩ := (g.val_fld_3682 F C).1 x
    obtain ⟨t, ht⟩ := hj.1
    exact ⟨t, ((mvpolyPolyIdealDef_138 F C x j hj).1 t).2 ht, artin_galois_prop_lem_1536 C g.val_fld_628 j t ht⟩
  have hsep := IsMvpolyPolyExistsPred114 C g t ht
  have hp := tensorPower F C.field hw.1 t m hsep
  refine ⟨hp.1, fun σ s s' t' hm he => ?_⟩
  obtain ⟨d, hd⟩ := ((g.val_fld_3932 F C.field hw.1).2.2 t hsep).2 (D F C.field t')
  have deriv_coeff_nat_deg_le_lem_6 : power_2 F m (D F C.field t') = d ^ m • power_2 F m (D F C.field t) := by
    have h2 := hp.2 fun _ => d
    rw [Fin.prod_const] at h2
    rw [← h2, ← hd]
    rfl
  rw [deriv_coeff_nat_deg_le_lem_6, smul_smul] at he
  have hs : s = s' * d ^ m := hp.1.1 he
  rw [mp F C σ m s t, mp F C σ m s' t', hs, polynomial_rings_eq_of_matrix_lem_166 F C.field hw σ m t t' s' d hm ht hd.symm]

end ArtinGaloisNs1364

theorem ArtinGaloisNs1364 : IsCoreArithmeticEqPred1712 := ArtinGaloisNs1364.ideal_exists_of_prime_lem

end Arithmetic2.SmoothCurve
