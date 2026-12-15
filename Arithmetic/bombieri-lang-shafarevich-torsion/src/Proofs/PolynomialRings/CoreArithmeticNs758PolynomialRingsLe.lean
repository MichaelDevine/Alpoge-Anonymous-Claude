module
public import Proofs.MatrixLinear.CoreArithmeticNs758MatrixLinearStruct308

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open MvPolynomial Arithmetic2.MatrixLinearNs88

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {h' h : R}

private abbrev IsPolynomialRingsLePred202 (hle : matrixLinearDef_4 K h' ≤ matrixLinearDef_4 K h) : Algebra (matrixLinearDef_4 K h') (matrixLinearDef_4 K h) :=
  (Subalgebra.inclusion hle).toRingHom.toAlgebra

private theorem schemes_curves_eq_of_irred_lem (hle : matrixLinearDef_4 K h' ≤ matrixLinearDef_4 K h)
    [IsLocalization.Away h (matrixLinearDef_4 K h)] :
    letI := IsPolynomialRingsLePred202 hle
    IsLocalization.Away (algebraMap R (matrixLinearDef_4 K h') h) (matrixLinearDef_4 K h) := by
  let := IsPolynomialRingsLePred202 hle
  have hR (r : R) : algebraMap (matrixLinearDef_4 K h') (matrixLinearDef_4 K h) (algebraMap R _ r) = algebraMap R _ r := rfl
  refine ⟨?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
  · rintro ⟨_, n, rfl⟩
    simpa [hR] using (IsLocalization.Away.algebraMap_isUnit (S := matrixLinearDef_4 K h) h).pow n
  · obtain ⟨⟨r, _, n, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers h) z
    exact ⟨⟨algebraMap R _ r, _, n, rfl⟩, by simpa [hR] using hz⟩
  · simp [Subalgebra.inclusion_injective hle hab]

private theorem polynomial_rings_eq_of_deriv_lem_4 {A B ι ν : Type} [CommRing A] [CommRing B] [Algebra A K] [Algebra B K]
    {g : ℕ} {y : ι → K} (P : SchemesCurvesNs168 A ν g y) (P' : SchemesCurvesNs168 B ν g y)
    (hd : ∀ j f, P'.deriv j f = P.deriv j f) (hc : P'.val_fld_3646 = P.val_fld_3646)
    (core_arithmetic_eq_lem_15176 : P'.volume = P.volume) (E : Fin g → ν) (j : Fin g) (v : K) :
    P'.field E j v = P.field E j v := by
  simp [SchemesCurvesNs168.field, SchemesCurvesNs168.mvpolyPolyMvpolyDef_354, hd, hc, core_arithmetic_eq_lem_15176]

theorem polynomial_rings_eq_lem_2926 : IsMatrixLinearEqPred50 := by
  intro hA hC hP hR hF hN hW hV R K _ _ _ g F i E h hh hdvd
  obtain ⟨hloc, hsub⟩ := hA R K F.injective h hh
  have hle := hsub _ (dvd_of_mul_right_dvd hdvd)
  let := IsPolynomialRingsLePred202 hle
  have : IsScalarTower (matrixLinearDef_4 K (F.den i)) (matrixLinearDef_4 K h) K := .of_algebraMap_eq fun _ => rfl
  have := schemes_curves_eq_of_irred_lem hle
  set M := Submonoid.powers (algebraMap R (matrixLinearDef_4 K (F.den i)) h)
  obtain ⟨P, hd, hc, core_arithmetic_eq_lem_15176, hm, hf⟩ :=
    hP (matrixLinearDef_4 K (F.den i)) (matrixLinearDef_4 K h) K _ _ M g F.coord (F.prop_fld_930 i)
  obtain ⟨l, hl, hs⟩ :=
    hF (matrixLinearDef_4 K (F.den i)) (matrixLinearDef_4 K h) K _ _ M F.coord _ (F.form i) (F.sum_exists_fld i)
  have hl' (f : F.PolynomialRingsNs232) (t : K) (ht ht') :
      l f ⟨t, ht'⟩ = algebraMap (matrixLinearDef_4 K (F.den i)) (matrixLinearDef_4 K h) (F.form i f ⟨t, ht⟩) := by
    obtain ⟨_, e⟩ := hl f t ht
    exact e
  have hunit : IsUnit (algebraMap R (matrixLinearDef_4 K h) h) := IsLocalization.Away.algebraMap_isUnit h
  have := F.val_fld_5350 i
  have : Algebra.FormallySmooth (matrixLinearDef_4 K (F.den i)) (matrixLinearDef_4 K h) := .of_isLocalization M
  refine ⟨{
    base := E
    prop_fld_930 := P
    deriv_eq := fun j f => (hd j f).trans (F.deriv_eq_fld_4 i j f)
    prop_fld_2108 := hc.trans (F.prop_fld_1650 i)
    matrix_det_val_iff_lem_2 := core_arithmetic_eq_lem_15176.trans (F.prop_fld_1182 i)
    polynomial_rings_eq_lem_3164 := fun E => by rw [hm, F.prop_fld_1278]; rfl
    val_fld_2844 := by
      rw [hm, F.prop_fld_1278]
      exact (isUnit_of_dvd_unit (map_dvd _ (dvd_of_mul_left_dvd hdvd)) hunit :)
    injective := Subtype.val_injective
    smooth := fun c => (hC (matrixLinearDef_4 K (F.den i)) (matrixLinearDef_4 K h) K _ M F.coord).1 c (F.smooth i c)
    faithful := fun c => hf c (F.faithful i c)
    IsMatrixLinearIffPred80 := (hR (matrixLinearDef_4 K (F.den i)) (matrixLinearDef_4 K h) K _ M F.coord).2 (F.IsMatrixLinearIffPred80 i)
    polynomial_rings_le_lem_78 := fun T _ _ q m hm => by
      let : Algebra (matrixLinearDef_4 K (F.den i)) T :=
        ((algebraMap (matrixLinearDef_4 K h) T).comp (algebraMap (matrixLinearDef_4 K (F.den i)) (matrixLinearDef_4 K h))).toAlgebra
      rw [mvpolyPolyIdealDef_150, (hR (matrixLinearDef_4 K (F.den i)) (matrixLinearDef_4 K h) K _ M F.coord).1, mvpolyPolyIdealDef_150,
        Ideal.map_map]
      convert hV _ T _ _ q m (F.polynomial_rings_le_lem_78 i T q m hm) using 2
      exact RingHom.ext (map_map _ _)
    rank_le := hN (matrixLinearDef_4 K (F.den i)) (matrixLinearDef_4 K h) K _ M F.coord _ _ Subtype.val_injective
      Subtype.val_injective (F.finrank_eq i)
    form := l
    prop_fld_1378 := fun f γ => by rw [hl' f _ (matrix_linear_mem_lem_1108 _ _ _), F.prop_fld_1378]; rfl
    sum_exists_fld := hs
    independent := fun A _ x hb => by
      obtain ⟨β, hβ⟩ := F.independent i A (x.comp (algebraMap _ _)) hb
      refine ⟨β, ?_⟩
      convert hβ using 3 with b f
      simp only [RingHom.comp_apply, polynomial_rings_eq_of_deriv_lem_4 _ _ hd hc core_arithmetic_eq_lem_15176]
      rw [← hl']
    exists_point := fun A _ x => by
      obtain ⟨e, he⟩ := F.exists_point i A (x.comp (algebraMap _ _))
      exact (hC (matrixLinearDef_4 K (F.den i)) (matrixLinearDef_4 K h) K _ M F.coord).2.2 A F.origin x e he
    val_fld_2734 := .comp ℤ (matrixLinearDef_4 K (F.den i)) (matrixLinearDef_4 K h)
    val_fld_5350 := .of_isLocalization (Submonoid.powers h)
    schemesCurvesDef_726 := fun f => (hW (matrixLinearDef_4 K (F.den i)) (matrixLinearDef_4 K h) _ M _ _ (F.schemesCurvesDef_726 i f)).some }, rfl⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
