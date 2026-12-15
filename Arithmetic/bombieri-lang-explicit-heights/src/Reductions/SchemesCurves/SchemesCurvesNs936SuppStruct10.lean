import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeSchemePart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart24
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs656
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936InvariantsSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936TransportIdealEqScheme
import Reductions.SchemesCurves.SchemesCurvesNs936RoundSchemesCurves464
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs634
import Reductions.SchemesCurves.SchemesCurvesNs936SuppAbsIff
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs462
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

structure SuppStruct10 (hinv : IdealSchemeStruct56.{u}) : Prop where
  cert : ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
    ∀ i < (schemesCurvesDef_546 hinv T).length,
      SchemesCurvesNs542 ((schemesCurvesDef_546 hinv T).IsAbsEqPred4 i)
        ((schemesCurvesDef_546 hinv T).schemesCurvesDef_454 i)
        ((schemesCurvesDef_546 hinv T).ideal i) T.mult
        ((schemesCurvesDef_546 hinv T).IsSuppIffPred i)
        ((schemesCurvesDef_546 hinv T).center i)
  center_nonempty : ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
    ∀ i < (schemesCurvesDef_546 hinv T).length,
      (((schemesCurvesDef_546 hinv T).center i).support :
        Set ↥((schemesCurvesDef_546 hinv T).IsAbsEqPred4 i)).Nonempty
  schemes_curves_prop_of_ideal_scheme_lem_80 : ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
    SchemesCurvesNs590.IsSchemesCurvesIffPred30 (schemesCurvesDef_546 hinv T)
  val_fld_4784 : ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
    IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅ → (schemesCurvesDef_546 hinv T).length = 0

theorem schemes_curves_eq_of_ideal_scheme_lem_606 {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData)
    (c : ℕ) (matrix_eq_zero_lem_168 : IsIdealAbsIdealIffPred2 J c = ∅) : IsIdealAbsIdealIffPred2 (J.comap (eqToHom h)) c = ∅ := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_710, matrix_eq_zero_lem_168, Set.preimage_empty]

private theorem schemes_curves_eq_of_ideal_scheme_lem_874 (hinv : IdealSchemeStruct56.{u}) {A B : Scheme.{u}}
    (e : A ≅ B) (J : B.IdealSheafData) (c : ℕ)
    (h : IsIdealAbsIdealIffPred2 (J.comap e.hom) c = ∅) : IsIdealAbsIdealIffPred2 J c = ∅ := by
  rw [hinv.schemes_curves_eq_of_ideal_scheme_lem_246] at h
  have hb : ∀ y : ↥B, (e.hom) ((e.inv) y) = y := by
    intro y
    calc (e.hom) ((e.inv) y) = (e.inv ≫ e.hom) y := by simp
      _ = (𝟙 B) y := by rw [e.inv_hom_id]
      _ = y := by simp
  rw [← Set.not_nonempty_iff_eq_empty]
  rintro ⟨y, hy⟩
  have hmem : (e.inv) y ∈ ⇑e.hom ⁻¹' IsIdealAbsIdealIffPred2 J c := by
    have hby : (e.hom) ((e.inv) y) = y := hb y
    simp only [Set.mem_preimage, hby]
    exact hy
  rw [h] at hmem
  simp at hmem

theorem schemes_curves_eq_zero_lem_34 (hinv : IdealSchemeStruct56.{u})
    (T : SchemesCurvesNs932.{u}) (f : SchemesCurvesNs54.{u}) (h : IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅) :
    (schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T f)).length = 0 := by
  simp [schemesCurvesDef_516, h, schemes_curves_eq_zero_of_ideal_scheme_lem_4]

abbrev schemesCurvesDef_94 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (f : SchemesCurvesNs54.{u}) : SchemesCurvesNs932.{u} :=
  idealDef_128 T (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T f))
    ((schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T f)).ideal (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T f)).length) T.mult

abbrev schemesCurvesDef_698 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (f : SchemesCurvesNs54.{u}) :
    SchemesCurvesDataNs
      ((schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T f)).proj (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T f)).length ≫ T.schemesCurvesDef_52)
      ((schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T f)).ideal (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T f)).length) T.mult
      ((schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T f)).boundary (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T f)).length) :=
  SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (schemesCurvesDef_546 hinv (schemesCurvesDef_94 hinv T f))

theorem schemes_curves_eq_lem_62 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (f : SchemesCurvesNs54.{u}) :
    schemesCurvesDef_438 hinv T (IsSchemesCurvesLePred30 T f) =
      (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T f)).schemesCurvesDef_40 (schemesCurvesDef_698 hinv T f) hinv :=
  schemes_curves_eq_lem_2534 hinv T (IsSchemesCurvesLePred30 T f)

private theorem schemes_curves_prop_of_ideal_supp_lem_48 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesNs590 p I m E) (i : ℕ)
    (coeff_ne_zero_of_val_lem : (((s.center i).support : Set ↥(s.IsAbsEqPred4 i))).Nonempty)
    (hc : SchemesCurvesNs542 (s.IsAbsEqPred4 i) (s.schemesCurvesDef_454 i) (s.ideal i) m (s.IsSuppIffPred i) (s.center i)) :
    SuppStruct12 m ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).log_exp_le_of_norm_lem_12 i) := by
  refine ⟨?_, ?_⟩
  · exact coeff_ne_zero_of_val_lem
  · rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3286]
    exact hc

private theorem schemes_curves_lt_of_ideal_scheme_lem_6 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesNs590 p I m E) (i : ℕ)
    (hi : i < (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).length) : i < s.length := by
  rwa [SchemesCurvesDataNs.schemes_curves_eq_lem_2732] at hi

private theorem schemes_curves_prop_lem_994 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (h_step_hyp_18768 : SuppStruct10 hinv) {n : ℕ} {A B : SchemesCurvesNs54.{u}}
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (schemesCurvesDef_438 hinv T (IsSchemesCurvesLePred30 T A)).length) :
    SuppStruct12 T.mult ((schemesCurvesDef_438 hinv T (IsSchemesCurvesLePred30 T A)).log_exp_le_of_norm_lem_12 i) := by
  have h_eq_hyp_9294 := schemes_curves_prop_lem_1542 hG hinv hspec hT hdim
  rw [schemes_curves_eq_lem_2534 hinv T (IsSchemesCurvesLePred30 T A)] at hi ⊢
  refine SchemesCurvesDataNs.schemes_curves_prop_lem_182 _ _ hinv (fun D => SuppStruct12 T.mult D)
    (schemes_curves_eq_lem_2616 hG.supp_mem_lem_6 T.mult)
    (schemes_curves_prop_lem_576 hG hinv hspec hT hdim) ?_ i hi
  intro j hj
  have hj' := schemes_curves_lt_of_ideal_scheme_lem_6
    (schemesCurvesDef_546 hinv
      (idealDef_128 T (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A))
        ((schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).ideal (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).length) T.mult))
    j hj
  exact schemes_curves_prop_of_ideal_supp_lem_48
    (schemesCurvesDef_546 hinv
      (idealDef_128 T (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A))
        ((schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).ideal (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).length) T.mult))
    j
    (h_step_hyp_18768.center_nonempty _ h_eq_hyp_9294 j hj')
    (h_step_hyp_18768.cert _ h_eq_hyp_9294 j hj')

theorem supp_nonempty_lem (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (h_step_hyp_18768 : SuppStruct10 hinv) {n : ℕ} {A B : SchemesCurvesNs54.{u}}
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).length) :
    (((schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).center i).support :
      Set ↥((schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).IsAbsEqPred4 i)).Nonempty := by
  by_cases coeff_ne_zero_of_val_lem : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty
  · rw [schemes_curves_eq_lem_1552 hinv T (IsSchemesCurvesLePred30 T A) coeff_ne_zero_of_val_lem] at hi ⊢
    exact (SchemesCurvesDataNs.supp_lt_lem_12 (schemesCurvesDef_438 hinv T (IsSchemesCurvesLePred30 T A)) T.mult
      (schemes_curves_prop_lem_994 hG hinv h_step_hyp_18768 hspec hT hdim)).1 i hi
  · exact absurd (schemes_curves_eq_zero_lem_34 hinv T A
      (Set.not_nonempty_iff_eq_empty.mp coeff_ne_zero_of_val_lem)) (by omega)

theorem schemes_curves_prop_lem_1100 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (h_step_hyp_18768 : SuppStruct10 hinv) {n : ℕ} {A B : SchemesCurvesNs54.{u}}
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).length) :
    SchemesCurvesNs542 ((schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).IsAbsEqPred4 i)
      ((schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).schemesCurvesDef_454 i)
      ((schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).ideal i) T.mult
      ((schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).IsSuppIffPred i)
      ((schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).center i) := by
  by_cases coeff_ne_zero_of_val_lem : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty
  · rw [schemes_curves_eq_lem_1552 hinv T (IsSchemesCurvesLePred30 T A) coeff_ne_zero_of_val_lem] at hi ⊢
    exact (SchemesCurvesDataNs.supp_lt_lem_12 (schemesCurvesDef_438 hinv T (IsSchemesCurvesLePred30 T A)) T.mult
      (schemes_curves_prop_lem_994 hG hinv h_step_hyp_18768 hspec hT hdim)).2 i hi
  · exact absurd (schemes_curves_eq_zero_lem_34 hinv T A
      (Set.not_nonempty_iff_eq_empty.mp coeff_ne_zero_of_val_lem)) (by omega)

private theorem schemes_curves_eq_of_ideal_scheme_lem_60 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (d : SchemesCurvesDataNs p I m E) (i j : ℕ) (h : i = j) (c : ℕ)
    (hh : IsIdealAbsIdealIffPred2 (d.ideal i) c = ∅) : IsIdealAbsIdealIffPred2 (d.ideal j) c = ∅ := by
  subst h
  exact hh

private theorem schemes_curves_eq_of_ideal_scheme_lem_782 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesNs590 p I m E) (c : ℕ) (h : IsIdealAbsIdealIffPred2 (s.ideal s.length) c = ∅) :
    IsIdealAbsIdealIffPred2 ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).ideal
      (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).length) c = ∅ := by
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2732, SchemesCurvesDataNs.schemes_curves_eq_lem_3730]
  exact h

private theorem schemes_curves_prop_of_ideal_scheme_lem_244 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E)
    (t : SchemesCurvesDataNs (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (ht : IsIdealAbsIdealIffPred2 (t.ideal t.length) m = ∅) :
    IsIdealAbsIdealIffPred2 ((s.schemesCurvesDef_40 t hinv).ideal (s.schemesCurvesDef_40 t hinv).length) m = ∅ := by
  have hlen : (s.schemesCurvesDef_40 t hinv).length = s.length + t.length :=
    SchemesCurvesDataNs.schemes_curves_le_lem_390 s t hinv
  rcases Nat.eq_zero_or_pos t.length with h0 | hpos
  · refine schemes_curves_eq_of_ideal_scheme_lem_60 (s.schemesCurvesDef_40 t hinv) s.length (s.schemesCurvesDef_40 t hinv).length
      (by omega) m ?_
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3920, SchemesCurvesDataNs.schemes_curves_eq_lem_1996 s t (le_refl s.length)]
    refine schemes_curves_eq_of_ideal_scheme_lem_606 _ _ _ ?_
    have matrix_linear_exists_lem_1318 : IsIdealAbsIdealIffPred2 (t.ideal 0) m = ∅ :=
      schemes_curves_eq_of_ideal_scheme_lem_60 t t.length 0 h0 m ht
    rw [t.matrix_linear_eq_zero_of_mvpoly_poly_lem_48] at matrix_linear_exists_lem_1318
    exact schemes_curves_eq_of_ideal_scheme_lem_874 hinv t.isoZero _ _ matrix_linear_exists_lem_1318
  · refine schemes_curves_eq_of_ideal_scheme_lem_60 (s.schemesCurvesDef_40 t hinv) (s.length + t.length)
      (s.schemesCurvesDef_40 t hinv).length hlen.symm m ?_
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3858 s t hinv hpos]
    exact schemes_curves_eq_of_ideal_scheme_lem_606 _ _ _ ht

theorem schemes_curves_prop_lem_490 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (h_step_hyp_18768 : SuppStruct10 hinv) {n : ℕ} {A B : SchemesCurvesNs54.{u}}
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (hdim : T.dim ≤ n) :
    SchemesCurvesNs590.IsSchemesCurvesIffPred30 (schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)) := by
  by_cases coeff_ne_zero_of_val_lem : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty
  · have h_eq_hyp_9294 := schemes_curves_prop_lem_1542 hG hinv hspec hT hdim
    have hres := h_step_hyp_18768.schemes_curves_prop_of_ideal_scheme_lem_80 _ h_eq_hyp_9294
    rw [SchemesCurvesNs590.schemes_curves_iff_lem_168, SchemesCurvesNs590.schemes_curves_eq_lem_1822] at hres
    rw [schemes_curves_eq_lem_1552 hinv T (IsSchemesCurvesLePred30 T A) coeff_ne_zero_of_val_lem, SchemesCurvesNs590.schemes_curves_iff_lem_168,
      SchemesCurvesNs590.schemes_curves_eq_lem_1822, SchemesCurvesDataNs.schemes_curves_eq_lem_2562,
      SchemesCurvesDataNs.schemes_curves_eq_lem_2166, schemes_curves_eq_lem_2534 hinv T (IsSchemesCurvesLePred30 T A)]
    exact schemes_curves_prop_of_ideal_scheme_lem_244 hinv _ _ (schemes_curves_eq_of_ideal_scheme_lem_782 _ T.mult hres)
  · rw [SchemesCurvesNs590.schemes_curves_iff_lem_168, SchemesCurvesNs590.schemes_curves_eq_lem_1822,
      schemes_curves_eq_zero_lem_34 hinv T A
        (Set.not_nonempty_iff_eq_empty.mp coeff_ne_zero_of_val_lem),
      SchemesCurvesNs590.matrix_linear_eq_zero_of_mvpoly_poly_lem_48, hinv.schemes_curves_eq_of_ideal_scheme_lem_246,
      Set.not_nonempty_iff_eq_empty.mp coeff_ne_zero_of_val_lem, Set.preimage_empty]

end SchemesCurvesNs936

end
