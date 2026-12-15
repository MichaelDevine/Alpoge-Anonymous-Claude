import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdealPart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1424
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936Abs292
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

def idealSchemeDef_64 {V : Scheme.{u}} {I J : V.IdealSheafData} (h : I = J) :
    I.subscheme ≅ J.subscheme :=
  eqToIso (congrArg (fun K : V.IdealSheafData => K.subscheme) h)

@[reassoc (attr := simp)]
theorem schemes_curves_eq_of_ideal_scheme_lem_1112 {V : Scheme.{u}} {I J : V.IdealSheafData} (h : I = J) :
    (idealSchemeDef_64 h).hom ≫ J.subschemeι = I.subschemeι := by
  subst h
  simp [idealSchemeDef_64]

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]

structure SchemesCurvesNs444 (S S' : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) where
  val_fld_4550 : S.schemeDef_56 ⟶ S'.schemeDef_56
  closed_fld_10 : AlgebraicGeometry.IsClosedImmersion val_fld_4550
  prop_fld_2182 : S.emb ≫ val_fld_4550 = S'.emb
  coeff_sum_mem_of_mvpoly_poly_lem_54 : S.mvpolyPolySuppDef = S'.mvpolyPolySuppDef
  matrixDef_676 : ∀ i : ℕ, i ≤ S'.mvpolyPolySuppDef → (S.artinGaloisDef_40 i ⟶ S'.artinGaloisDef_40 i)
  val_fld_5928 :
    ∀ (i : ℕ) (hi : i ≤ S'.mvpolyPolySuppDef), AlgebraicGeometry.IsClosedImmersion (matrixDef_676 i hi)
  val_fld_252 :
    matrixDef_676 0 (Nat.zero_le _) ≫ S'.schemesCurvesDef_470.isoZero.hom =
      S.schemesCurvesDef_470.isoZero.hom ≫ val_fld_4550
  val_fld_5292 :
    ∀ (i : ℕ) (hi : i < S'.mvpolyPolySuppDef),
      matrixDef_676 (i + 1) hi ≫ S'.idealDef_10 i = S.idealDef_10 i ≫ matrixDef_676 i hi.le
  val_fld_2566 :
    ∀ (i : ℕ) (hi : i < S'.mvpolyPolySuppDef),
      S'.idealDef_184 i = idealSchemeIdealDef_14 (matrixDef_676 i hi.le) (S.idealDef_184 i)
  val_fld_1620 :
    ∀ (i : ℕ) (hi : i < S'.mvpolyPolySuppDef),
      (matrixDef_676 (i + 1) hi).ker =
        idealIdealSchemeDef_4 (S'.idealDef_10 i) (S'.idealDef_184 i) (matrixDef_676 i hi.le).ker

namespace SchemesCurvesNs444

section Basic

variable {S S' : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492}

instance h_step_hyp_36672 (P : SchemesCurvesNs444 S S') :
    AlgebraicGeometry.IsClosedImmersion P.val_fld_4550 :=
  P.closed_fld_10

instance h_step_hyp_55476 (P : SchemesCurvesNs444 S S') (i : ℕ) (hi : i ≤ S'.mvpolyPolySuppDef) :
    AlgebraicGeometry.IsClosedImmersion (P.matrixDef_676 i hi) :=
  P.val_fld_5928 i hi

theorem closed_le_lem (P : SchemesCurvesNs444 S S') {i : ℕ} (hi : i ≤ S'.mvpolyPolySuppDef) : i ≤ S.mvpolyPolySuppDef :=
  hi.trans_eq P.coeff_sum_mem_of_mvpoly_poly_lem_54.symm

end Basic

section h_step_hyp_52992

variable (S S' : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (f : S.schemeDef_56 ⟶ S'.schemeDef_56)
  [AlgebraicGeometry.IsClosedImmersion f]

private theorem closed_prop_lem_46
    (h : SchemesCurvesNs960 f S.schemesCurvesDef_470 S'.schemesCurvesDef_470) (i : ℕ) (hi : i ≤ S'.mvpolyPolySuppDef) :
    AlgebraicGeometry.IsClosedImmersion (h.2.choose i (hi.trans_eq h.1.symm)) :=
  h.2.choose_spec.1 i (hi.trans_eq h.1.symm)

private theorem schemes_curves_eq_lem_786
    (h : SchemesCurvesNs960 f S.schemesCurvesDef_470 S'.schemesCurvesDef_470) :
    h.2.choose 0 ((Nat.zero_le S'.mvpolyPolySuppDef).trans_eq h.1.symm) ≫ S'.schemesCurvesDef_470.isoZero.hom =
      S.schemesCurvesDef_470.isoZero.hom ≫ f := by
  exact h.2.choose_spec.2.1

private theorem schemes_curves_eq_lem_1598
    (h : SchemesCurvesNs960 f S.schemesCurvesDef_470 S'.schemesCurvesDef_470) (i : ℕ) (hi : i < S'.mvpolyPolySuppDef) :
    h.2.choose (i + 1) (hi.trans_eq h.1.symm) ≫ S'.idealDef_10 i =
      S.idealDef_10 i ≫ h.2.choose i (hi.le.trans_eq h.1.symm) :=
  h.2.choose_spec.2.2.1 i (hi.trans_eq h.1.symm)

private theorem schemes_curves_eq_lem_860
    (h : SchemesCurvesNs960 f S.schemesCurvesDef_470 S'.schemesCurvesDef_470) (i : ℕ) (hi : i < S'.mvpolyPolySuppDef) :
    S'.idealDef_184 i =
      idealSchemeIdealDef_14 (h.2.choose i (hi.le.trans_eq h.1.symm)) (S.idealDef_184 i) :=
  h.2.choose_spec.2.2.2.1 i (hi.trans_eq h.1.symm)

private theorem schemes_curves_eq_lem_3290
    (h : SchemesCurvesNs960 f S.schemesCurvesDef_470 S'.schemesCurvesDef_470) (i : ℕ) (hi : i < S'.mvpolyPolySuppDef) :
    (h.2.choose (i + 1) (hi.trans_eq h.1.symm)).ker =
      idealIdealSchemeDef_4 (S'.idealDef_10 i) (S'.idealDef_184 i)
        (h.2.choose i (hi.le.trans_eq h.1.symm)).ker :=
  h.2.choose_spec.2.2.2.2 i (hi.trans_eq h.1.symm)

def schemesCurvesDef_432 (h_eq_hyp_2418 : S.emb ≫ f = S'.emb)
    (h : SchemesCurvesNs960 f S.schemesCurvesDef_470 S'.schemesCurvesDef_470) : SchemesCurvesNs444 S S' where
  val_fld_4550 := f
  closed_fld_10 := inferInstance
  prop_fld_2182 := h_eq_hyp_2418
  coeff_sum_mem_of_mvpoly_poly_lem_54 := h.1
  matrixDef_676 := fun i hi => h.2.choose i (hi.trans_eq h.1.symm)
  val_fld_5928 := fun i hi => closed_prop_lem_46 S S' f h i hi
  val_fld_252 := schemes_curves_eq_lem_786 S S' f h
  val_fld_5292 := fun i hi => schemes_curves_eq_lem_1598 S S' f h i hi
  val_fld_2566 := fun i hi => schemes_curves_eq_lem_860 S S' f h i hi
  val_fld_1620 := fun i hi => schemes_curves_eq_lem_3290 S S' f h i hi

theorem schemes_curves_eq_lem_2340 (h_eq_hyp_2418 : S.emb ≫ f = S'.emb)
    (h : SchemesCurvesNs960 f S.schemesCurvesDef_470 S'.schemesCurvesDef_470) :
    (schemesCurvesDef_432 S S' f h_eq_hyp_2418 h).val_fld_4550 = f := rfl

end h_step_hyp_52992

section IsMvpolyPolyExistsPred84

variable {S S' : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492}

private theorem schemes_curves_le_lem_186 {T T' : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492}
    (P : SchemesCurvesNs444 T T') (i : ℕ) :
    ∀ hi : i ≤ T'.mvpolyPolySuppDef, (T.idealDef_222 i).map (P.matrixDef_676 i hi) = T'.idealDef_222 i := by
  induction i with
  | zero =>
    intro hi
    have key : T.schemesCurvesDef_470.isoZero.inv ≫ P.matrixDef_676 0 hi
        = P.val_fld_4550 ≫ T'.schemesCurvesDef_470.isoZero.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← P.val_fld_252, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hcomp : (T.emb ≫ T.schemesCurvesDef_470.isoZero.inv) ≫ P.matrixDef_676 0 hi
        = T'.emb ≫ T'.schemesCurvesDef_470.isoZero.inv := by
      rw [Category.assoc, key, ← Category.assoc, P.prop_fld_2182]
    rw [SchemesCurvesNs560.scheme_eq_lem_268, SchemesCurvesNs560.scheme_eq_lem_268, ← Scheme.Hom.ker_comp, hcomp]
  | succ n ih =>
    intro hi
    have hn : n < T'.mvpolyPolySuppDef := Nat.lt_of_succ_le hi
    have : AlgebraicGeometry.IsNoetherian (T.artinGaloisDef_40 (n + 1)) :=
      T.schemes_curves_prop_lem_1424 (n + 1) (P.closed_le_lem hi)
    have : AlgebraicGeometry.IsNoetherian (T'.artinGaloisDef_40 (n + 1)) :=
      T'.schemes_curves_prop_lem_1424 (n + 1) hi
    have hsq : P.matrixDef_676 (n + 1) hi ≫ T'.idealDef_10 n = T.idealDef_10 n ≫ P.matrixDef_676 n hn.le :=
      P.val_fld_5292 n hn
    have h_exists_hyp_110 : (T.idealDef_184 n).map (P.matrixDef_676 n hn.le) = T'.idealDef_184 n := by
      rw [scheme_eq_of_ideal_lem_12, P.val_fld_2566 n hn, schemes_curves_eq_of_ideal_scheme_lem_714]
    have det_exists_lem_30 : Scheme.Hom.ker (P.matrixDef_676 (n + 1) hi)
        = idealIdealSchemeDef_4 (T'.idealDef_10 n) ((T.idealDef_184 n).map (P.matrixDef_676 n hn.le))
            (Scheme.Hom.ker (P.matrixDef_676 n hn.le)) := by
      rw [h_exists_hyp_110]
      exact P.val_fld_1620 n hn
    have h_eq_hyp_1326 := schemes_curves_eq_of_ideal_closed_lem_32 (P.matrixDef_676 n hn.le)
      (T.idealDef_184 n) (T.idealDef_222 n) (T.idealDef_10 n) (T'.idealDef_10 n)
      (P.matrixDef_676 (n + 1) hi) hsq det_exists_lem_30
    rw [SchemesCurvesNs560.schemes_curves_eq_lem_2360, SchemesCurvesNs560.schemes_curves_eq_lem_2360, h_eq_hyp_1326, ih hn.le, h_exists_hyp_110]

theorem schemes_curves_eq_lem_1004 (P : SchemesCurvesNs444 S S') (i : ℕ) (hi : i ≤ S'.mvpolyPolySuppDef) :
    ∃ e : S.schemeDef_268 i ≅ S'.schemeDef_268 i,
      e.hom ≫ S'.IsSchemesCurvesLePred14 i = S.IsSchemesCurvesLePred14 i ≫ P.matrixDef_676 i hi := by
  have mvpoly_poly_coeff_eq_lem_106 := schemes_curves_le_lem_186 P i hi
  have hA : Scheme.Hom.ker (S.IsSchemesCurvesLePred14 i) = S.idealDef_222 i := by
    rw [S.schemes_curves_eq_lem_3502]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have hA' : Scheme.Hom.ker (S'.IsSchemesCurvesLePred14 i) = S'.idealDef_222 i := by
    rw [S'.schemes_curves_eq_lem_3502]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have : AlgebraicGeometry.IsClosedImmersion (S.IsSchemesCurvesLePred14 i ≫ P.matrixDef_676 i hi) := inferInstance
  have det_exists_lem_30 : Scheme.Hom.ker (S'.IsSchemesCurvesLePred14 i) = Scheme.Hom.ker (S.IsSchemesCurvesLePred14 i ≫ P.matrixDef_676 i hi) := by
    rw [Scheme.Hom.ker_comp, hA, hA', mvpoly_poly_coeff_eq_lem_106]
  have := AlgebraicGeometry.IsClosedImmersion.isIso_lift (S'.IsSchemesCurvesLePred14 i)
    (S.IsSchemesCurvesLePred14 i ≫ P.matrixDef_676 i hi) det_exists_lem_30
  refine ⟨asIso (AlgebraicGeometry.IsClosedImmersion.lift (S'.IsSchemesCurvesLePred14 i)
    (S.IsSchemesCurvesLePred14 i ≫ P.matrixDef_676 i hi) (le_of_eq det_exists_lem_30)), ?_⟩
  rw [asIso_hom, AlgebraicGeometry.IsClosedImmersion.lift_fac]

def schemesCurvesDef_740 (P : SchemesCurvesNs444 S S') (i : ℕ) (hi : i ≤ S'.mvpolyPolySuppDef) :
    S.schemeDef_268 i ≅ S'.schemeDef_268 i :=
  (P.schemes_curves_eq_lem_1004 i hi).choose

@[reassoc (attr := simp)]
theorem schemes_curves_eq_lem_2328 (P : SchemesCurvesNs444 S S') (i : ℕ) (hi : i ≤ S'.mvpolyPolySuppDef) :
    (P.schemesCurvesDef_740 i hi).hom ≫ S'.IsSchemesCurvesLePred14 i = S.IsSchemesCurvesLePred14 i ≫ P.matrixDef_676 i hi :=
  (P.schemes_curves_eq_lem_1004 i hi).choose_spec

@[reassoc]
theorem schemes_curves_eq_lem_2786 (P : SchemesCurvesNs444 S S') (i : ℕ) (hi : i < S'.mvpolyPolySuppDef) :
    (P.schemesCurvesDef_740 (i + 1) hi).hom ≫ S'.schemesCurvesDef_570 i =
      S.schemesCurvesDef_570 i ≫ (P.schemesCurvesDef_740 i hi.le).hom := by
  have hmono : Mono (S'.IsSchemesCurvesLePred14 i) := by
    rw [SchemesCurvesNs560.schemes_curves_eq_lem_3502]
    infer_instance
  rw [← cancel_mono (S'.IsSchemesCurvesLePred14 i)]
  simp only [Category.assoc]
  rw [schemes_curves_eq_lem_2328 P i hi.le, SchemesCurvesNs560.schemes_curves_eq_lem_3074 S' i, ← Category.assoc,
    schemes_curves_eq_lem_2328 P (i + 1) hi, Category.assoc, P.val_fld_5292 i hi,
    ← Category.assoc, ← SchemesCurvesNs560.schemes_curves_eq_lem_3074 S i, Category.assoc]

theorem schemes_curves_eq_lem_492 (P : SchemesCurvesNs444 S S') :
    (P.schemesCurvesDef_740 0 (Nat.zero_le _)).hom ≫ S'.schemesCurvesDef_742.hom = S.schemesCurvesDef_742.hom := by
  have key : ((P.schemesCurvesDef_740 0 (Nat.zero_le _)).hom ≫ S'.schemesCurvesDef_742.hom) ≫ S'.emb
      = S.schemesCurvesDef_742.hom ≫ S'.emb := by
    calc ((P.schemesCurvesDef_740 0 (Nat.zero_le _)).hom ≫ S'.schemesCurvesDef_742.hom) ≫ S'.emb
        = (P.schemesCurvesDef_740 0 (Nat.zero_le _)).hom ≫ (S'.schemesCurvesDef_742.hom ≫ S'.emb) := by
          rw [Category.assoc]
      _ = (P.schemesCurvesDef_740 0 (Nat.zero_le _)).hom ≫ (S'.IsSchemesCurvesLePred14 0 ≫ S'.schemesCurvesDef_470.isoZero.hom) := by
          rw [S'.schemes_curves_eq_lem_1102]
      _ = ((P.schemesCurvesDef_740 0 (Nat.zero_le _)).hom ≫ S'.IsSchemesCurvesLePred14 0) ≫ S'.schemesCurvesDef_470.isoZero.hom := by
          rw [Category.assoc]
      _ = (S.IsSchemesCurvesLePred14 0 ≫ P.matrixDef_676 0 (Nat.zero_le _)) ≫ S'.schemesCurvesDef_470.isoZero.hom := by
          rw [P.schemes_curves_eq_lem_2328 0 (Nat.zero_le _)]
      _ = S.IsSchemesCurvesLePred14 0 ≫ (P.matrixDef_676 0 (Nat.zero_le _) ≫ S'.schemesCurvesDef_470.isoZero.hom) := by
          rw [Category.assoc]
      _ = S.IsSchemesCurvesLePred14 0 ≫ (S.schemesCurvesDef_470.isoZero.hom ≫ P.val_fld_4550) := by
          rw [P.val_fld_252]
      _ = (S.IsSchemesCurvesLePred14 0 ≫ S.schemesCurvesDef_470.isoZero.hom) ≫ P.val_fld_4550 := by
          rw [Category.assoc]
      _ = (S.schemesCurvesDef_742.hom ≫ S.emb) ≫ P.val_fld_4550 := by
          rw [S.schemes_curves_eq_lem_1102]
      _ = S.schemesCurvesDef_742.hom ≫ (S.emb ≫ P.val_fld_4550) := by
          rw [Category.assoc]
      _ = S.schemesCurvesDef_742.hom ≫ S'.emb := by
          rw [P.prop_fld_2182]
  exact (cancel_mono S'.emb).mp key

private theorem schemes_curves_subset_of_closed_scheme_lem {U V W : Scheme.{u}} (f : U ⟶ W) (g : V ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (hle : Scheme.Hom.ker g ≤ Scheme.Hom.ker f) :
    Set.range ⇑f ⊆ Set.range ⇑g := by
  obtain ⟨e, he⟩ : ∃ e : U ⟶ V, e ≫ g = f :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift g f hle, by rw [IsClosedImmersion.lift_fac]⟩
  rintro y ⟨x, rfl⟩
  refine ⟨e.base x, ?_⟩
  have hx : ⇑(e ≫ g) x = ⇑f x := by rw [he]
  exact hx

private theorem supp_scheme_eq_of_closed_lem {U W : Scheme.{u}} (h : U ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion h] :
    ((Scheme.Hom.ker h).support : Set ↥W) = Set.range ⇑h := by
  have det_exists_lem_30 : Scheme.Hom.ker ((Scheme.Hom.ker h).subschemeι) = Scheme.Hom.ker h :=
    Scheme.IdealSheafData.ker_subschemeι _
  have h1 : Set.range ⇑((Scheme.Hom.ker h).subschemeι)
      = ((Scheme.Hom.ker h).support : Set ↥W) :=
    Scheme.IdealSheafData.range_subschemeι _
  rw [← h1]
  exact Set.Subset.antisymm (schemes_curves_subset_of_closed_scheme_lem _ h (le_of_eq det_exists_lem_30.symm))
    (schemes_curves_subset_of_closed_scheme_lem h _ (le_of_eq det_exists_lem_30))

theorem supp_eq_lem_64 (P : SchemesCurvesNs444 S S') (i : ℕ) (hi : i < S'.mvpolyPolySuppDef) :
    ((S'.idealDef_184 i).support : Set ↥(S'.artinGaloisDef_40 i)) =
      ⇑(P.matrixDef_676 i hi.le) '' ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) := by
  have matrix_eq_zero_lem_168 := P.val_fld_2566 i hi
  rw [schemes_curves_eq_of_ideal_scheme_lem_714] at matrix_eq_zero_lem_168
  have hI : ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i))
      = Set.range ⇑((S.idealDef_184 i).subschemeι) := by
    have h2 := supp_scheme_eq_of_closed_lem ((S.idealDef_184 i).subschemeι)
    rwa [Scheme.IdealSheafData.ker_subschemeι] at h2
  have hcomp : ⇑((S.idealDef_184 i).subschemeι ≫ P.matrixDef_676 i hi.le)
      = ⇑(P.matrixDef_676 i hi.le) ∘ ⇑((S.idealDef_184 i).subschemeι) := rfl
  rw [matrix_eq_zero_lem_168, supp_scheme_eq_of_closed_lem, hI, hcomp, Set.range_comp]

end IsMvpolyPolyExistsPred84

end SchemesCurvesNs444

end SchemesCurvesNs936

end
