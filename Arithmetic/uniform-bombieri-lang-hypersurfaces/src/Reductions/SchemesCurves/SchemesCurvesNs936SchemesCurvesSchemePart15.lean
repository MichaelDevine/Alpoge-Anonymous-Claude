import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart24
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs656
import Reductions.SchemesCurves.SchemesCurvesNs936CombinationAbsExistsIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SuppStruct10
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936InvariantsSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936TransportIdealEqScheme
import Reductions.SchemesCurves.SchemesCurvesNs936TransportIdealAbs20
import Reductions.SchemesCurves.SchemesCurvesNs936RoundSchemesCurves464
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem SchemesCurvesNs174.schemes_curves_prop_of_scheme_lem_826 {X : Scheme.{u}} (B B' : SchemesCurvesNs174 X)
    (h : B.length = 0) (h' : B'.length = 0) : B.SchemesCurvesNs26 B' := by
  have hl : (SchemesCurvesNs430.schemesCurvesDef_538 B).length = 0 := by
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_852]; exact h
  have hl' : (SchemesCurvesNs430.schemesCurvesDef_538 B').length = 0 := by
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_852]; exact h'
  have hz : ∀ i : ℕ, i ≤ (SchemesCurvesNs430.schemesCurvesDef_538 B).length → i = 0 := by
    intro i hi
    rw [hl] at hi
    exact Nat.le_zero.mp hi
  have h_step_hyp_59030 : ∀ p : (SchemesCurvesNs430.schemesCurvesDef_538 B).obj 0 = (SchemesCurvesNs430.schemesCurvesDef_538 B).obj 0,
      eqToIso p = Iso.refl ((SchemesCurvesNs430.schemesCurvesDef_538 B).obj 0) := fun _ => rfl
  have h_step_hyp_28498 : ∀ p : (SchemesCurvesNs430.schemesCurvesDef_538 B').obj 0 = (SchemesCurvesNs430.schemesCurvesDef_538 B').obj 0,
      eqToIso p = Iso.refl ((SchemesCurvesNs430.schemesCurvesDef_538 B').obj 0) := fun _ => rfl
  have key : (SchemesCurvesNs430.schemesCurvesDef_538 B).schemesCurvesDef_28.SchemesCurvesNs26 (SchemesCurvesNs430.schemesCurvesDef_538 B').schemesCurvesDef_28 := by
    refine SchemesCurvesNs430.schemes_curves_prop_of_scheme_lem_842 (SchemesCurvesNs430.schemesCurvesDef_538 B) (SchemesCurvesNs430.schemesCurvesDef_538 B')
      (by rw [hl, hl'])
      (fun i hi => eqToIso (congrArg (SchemesCurvesNs430.schemesCurvesDef_538 B).obj (hz i hi)) ≪≫
        (SchemesCurvesNs430.schemesCurvesDef_538 B).isoZero ≪≫ (SchemesCurvesNs430.schemesCurvesDef_538 B').isoZero.symm ≪≫
          eqToIso (congrArg (SchemesCurvesNs430.schemesCurvesDef_538 B').obj (hz i hi).symm)) ?_ ?_ ?_
    · simp only [h_step_hyp_59030, h_step_hyp_28498, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Category.assoc,
        Category.id_comp, Category.comp_id, Iso.inv_hom_id]
    · intro i hi
      exact absurd hi (by rw [hl]; exact Nat.not_lt_zero i)
    · intro i hi
      exact absurd hi (by rw [hl]; exact Nat.not_lt_zero i)
  exact ((SchemesCurvesNs430.schemes_curves_prop_of_scheme_lem_860 B).symm.trans key).trans (SchemesCurvesNs430.schemes_curves_prop_of_scheme_lem_860 B')

theorem SchemesCurvesDataNs.schemes_curves_prop_of_ideal_scheme_lem_438 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (d d' : SchemesCurvesDataNs p I m E) (h : d = d') :
    d.schemesCurvesDef_138.toSchemesCurvesNs174.SchemesCurvesNs26 d'.schemesCurvesDef_138.toSchemesCurvesNs174 := by
  subst h
  exact SchemesCurvesNs174.closed_scheme_lt_lem _

theorem schemes_curves_prop_of_ideal_lem_280 (f : SchemesCurvesNs54.{u}) (T : SchemesCurvesNs932.{u})
    (p : T.scheme ⟶ Spec (CommRingCat.of T.base)) (I : T.scheme.IdealSheafData) (m : ℕ)
    (E : List T.scheme.IdealSheafData) (hp : p = T.schemesCurvesDef_52) (hI : I = T.ideal)
    (hm : m = T.mult) (hE : E = T.boundary) :
    (f { base := T.base, instField := T.instField, scheme := T.scheme, schemesCurvesDef_52 := p,
          ideal := I, mult := m, boundary := E }).toSchemesCurvesNs174.SchemesCurvesNs26 (f T).toSchemesCurvesNs174 := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact SchemesCurvesNs174.closed_scheme_lt_lem _

theorem SchemesCurvesNs590.schemes_curves_eq_of_ideal_scheme_lem_638 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {N : X.IdealSheafData} {μ : ℕ}
    {E : List X.IdealSheafData} (s : SchemesCurvesNs590 p N μ E) (i : ℕ) :
    s.idealAbsDef_20 ⊤ μ i = ⊤ := by
  induction i with
  | zero =>
      rw [SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_346]
      simp
  | succ n ih =>
      rw [SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_482, ih, Nat.sub_self, pow_zero, mul_one]
      simp

private theorem schemes_curves_prop_of_ideal_scheme_lem_244 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesDataNs p I m E)
    (t : SchemesCurvesDataNs (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IdealSchemeStruct56.{u}) (ht : 0 < t.length)
    (h : IsIdealAbsIdealIffPred2 (t.ideal t.length) m = ∅) :
    IsIdealAbsIdealIffPred2 ((s.schemesCurvesDef_40 t hinv).ideal (s.schemesCurvesDef_40 t hinv).length) m = ∅ := by
  have hlen : (s.schemesCurvesDef_40 t hinv).length = s.length + t.length :=
    SchemesCurvesDataNs.schemes_curves_le_lem_390 s t hinv
  rw [hlen, SchemesCurvesDataNs.schemes_curves_eq_lem_3858 s t hinv ht]
  exact schemes_curves_eq_of_ideal_scheme_lem_606 _ _ _ h

theorem schemes_curves_prop_lem_714 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (h_step_hyp_18768 : SuppStruct10 hinv) {n : ℕ} {A B : SchemesCurvesNs54.{u}}
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (hdim : T.dim ≤ n) (hE : T.boundary = [])
    (h_step_hyp_30152 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) :
    (schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).toSchemesCurvesNs174.SchemesCurvesNs26 (A T).toSchemesCurvesNs174 := by
  by_cases hcs : IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅
  · exact SchemesCurvesNs174.schemes_curves_prop_of_scheme_lem_826 _ _
      (schemes_curves_eq_zero_lem_34 hinv T A hcs)
      (hspec.val_fld_4784 T hT hdim h_step_hyp_30152 hcs)
  · obtain ⟨x₁, hx₁⟩ : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    have : Nonempty ↥T.scheme := ⟨x₁⟩
    obtain ⟨x₀, hx₀⟩ := schemes_curves_eq_of_ideal_lem_448 T.ideal h_step_hyp_30152
    have hmax : IsIdealAbsIdealExistsPred4 T.ideal = T.mult := by
      refine le_antisymm ?_ ?_
      · have h := h_step_hyp_30152 x₀
        rw [hx₀] at h
        exact_mod_cast h
      · have h1 : (T.mult : ℕ∞) ≤ idealIdealDef_62 T.ideal x₁ := hx₁
        have h2 := schemes_curves_le_of_ideal_lem_28 T.ideal h_step_hyp_30152 x₁
        have h3 : (T.mult : ℕ∞) ≤ ((IsIdealAbsIdealExistsPred4 T.ideal : ℕ) : ℕ∞) := le_trans h1 h2
        exact_mod_cast h3
    have h_lt_hyp_1466 : idealDef_228 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
        = T.ideal :=
      hG.schemes_curves_eq_lem_116 T hT hE
    have hμ0 : schemesCurvesDef_534 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
        = T.mult := by
      have h := congrArg (fun N => IsIdealAbsIdealExistsPred4 N) h_lt_hyp_1466
      exact h.trans hmax
    have hmem : ((schemesCurvesDef_534 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) : ℕ) : ℕ∞)
        ≤ idealIdealDef_62 (idealDef_228 T
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)) x₁ := by
      rw [hμ0, h_lt_hyp_1466]
      exact hx₁
    have hcont : IsSchemesCurvesPropPred76 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :=
      ⟨le_of_eq hμ0.symm, ⟨x₁, hmem⟩⟩
    have hlt := schemes_curves_lt_lem_6 hG hinv hspec hT hdim
      (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) hcont
    rw [hμ0] at hlt
    have hnot : ¬ IsSchemesCurvesPropPred76 T (schemesCurvesDef_774 hinv T (IsSchemesCurvesLePred30 T A)
        (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)) := by
      intro hc
      have h1 : T.mult ≤ schemesCurvesDef_534 T (schemesCurvesDef_774 hinv T (IsSchemesCurvesLePred30 T A)
        (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)) := hc.1
      omega
    have witt_subspace_eq_zero_lem_174 : IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) 0
        = idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary := by
      simp only [IsAbsLePred172]
    have h_step_hyp_1952 : ∀ j : ℕ, IsSchemesCurvesPropPred76 T (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) j) →
        IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) (j + 1)
          = schemesCurvesDef_774 hinv T (IsSchemesCurvesLePred30 T A) (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) j) := by
      intro j hj
      simp only [IsAbsLePred172]
      split_ifs with h
      · rfl
      · exact absurd hj h
    have h_step_hyp_7928 : ∀ j : ℕ, ¬ IsSchemesCurvesPropPred76 T (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) j) →
        IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) (j + 1) = IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) j := by
      intro j hj
      simp only [IsAbsLePred172]
      split_ifs with h
      · exact absurd h hj
      · rfl
    have h_eq_hyp_1346 : ∀ j : ℕ, IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) (j + 1)
        = schemesCurvesDef_774 hinv T (IsSchemesCurvesLePred30 T A)
            (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) := by
      intro j
      induction j with
      | zero =>
          rw [h_step_hyp_1952 0 (by rw [witt_subspace_eq_zero_lem_174]; exact hcont), witt_subspace_eq_zero_lem_174]
      | succ j ih =>
          rw [h_step_hyp_7928 (j + 1) (by rw [ih]; exact hnot), ih]
    have h_step_hyp_62752 : schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)
        = schemesCurvesDef_774 hinv T (IsSchemesCurvesLePred30 T A)
            (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) := by
      simp only [schemesCurvesDef_298]
      exact h_eq_hyp_1346 _
    have h_step_hyp_11108 := schemes_curves_eq_lem_642 hG hinv hspec hT hdim
      (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) hcont
    have h_lt_hyp_244 : 0 < (schemesCurvesDef_840 hG hspec hT hdim
        (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) hcont).length := by
      rw [schemes_curves_eq_lem_1068 hG hspec hT hdim _ hcont]
      exact schemes_curves_lt_lem_84 hG hspec hT hdim _ hcont
    have hcong : ∀ (Y : Scheme.{u}) (d : SchemesCurvesNs430 Y) (I₁ I₂ : Y.IdealSheafData) (m₁ m₂ j : ℕ),
        I₁ = I₂ → m₁ = m₂ → d.idealAbsDef_8 I₁ m₁ j = d.idealAbsDef_8 I₂ m₂ j := by
      intro Y d I₁ I₂ m₁ m₂ j h1 h2
      rw [h1, h2]
    have h_lt_hyp_688 : ∀ (Y : Scheme.{u}) (matrixDef_326 : Y.IdealSheafData) (m₁ m₂ : ℕ), m₁ = m₂ →
        IsIdealAbsIdealIffPred2 matrixDef_326 m₁ = ∅ → IsIdealAbsIdealIffPred2 matrixDef_326 m₂ = ∅ := by
      intro Y matrixDef_326 m₁ m₂ h hh
      subst h
      exact hh
    have hTop : (schemesCurvesDef_660 T
        (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)).CoreArithmeticModelNs :=
      schemes_curves_prop_lem_886 hG hT _ hcont
    have h_step_hyp_52542 : (schemesCurvesDef_660 T
        (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)).dim ≤ n :=
      le_trans (schemes_curves_le_of_ideal_lem_108 hG hT _ _ _) hdim
    have h_step_hyp_32230 : (schemesCurvesDef_660 T
        (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)).IsSchemesCurvesIffPred20 := by
      rw [SchemesCurvesNs932.IsSchemesCurvesIffPred20.eq_def]
      intro x
      exact schemes_curves_le_lem_214 hG hT
        (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) x
    have h_step_hyp_50824 : SchemesCurvesNs590.IsSchemesCurvesIffPred30
        (A (schemesCurvesDef_660 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary))) :=
      hspec.schemes_curves_prop_of_ideal_scheme_lem_80 _ hTop h_step_hyp_52542 h_step_hyp_32230
    have h_card_le_hyp_212 : IsIdealAbsIdealIffPred2
        ((A (schemesCurvesDef_660 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary))).ideal
          (A (schemesCurvesDef_660 T
            (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary))).length) T.mult = ∅ := by
      have h := (SchemesCurvesNs590.schemes_curves_iff_lem_168 _).mp h_step_hyp_50824
      rw [SchemesCurvesNs590.schemes_curves_eq_lem_1822] at h
      exact h_lt_hyp_688 _ _ _ _ hμ0 h
    have coreArithmeticDef_2274 : (schemesCurvesDef_840 hG hspec hT hdim
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) hcont).ideal
        (schemesCurvesDef_840 hG hspec hT hdim
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) hcont).length
        = (A (schemesCurvesDef_660 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary))).ideal
          (A (schemesCurvesDef_660 T
            (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary))).length := by
      have h1 := SchemesCurvesDataNs.schemes_curves_eq_of_ideal_scheme_lem_564
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
          (A (schemesCurvesDef_660 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary))))
        (A (schemesCurvesDef_660 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary))).length
        (le_of_eq (SchemesCurvesDataNs.schemes_curves_eq_lem_2732 _).symm)
      have h2 := SchemesCurvesDataNs.schemes_curves_eq_lem_3730
        (A (schemesCurvesDef_660 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)))
        (A (schemesCurvesDef_660 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary))).length
      have h3 := hcong _
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
          (A (schemesCurvesDef_660 T
            (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)))).toSchemesCurvesNs430
        ((idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary).ideal
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary).length)
        (idealDef_228 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary))
        T.mult (schemesCurvesDef_534 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary))
        (A (schemesCurvesDef_660 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary))).length
        h_lt_hyp_1466.symm hμ0.symm
      exact h3.trans (h1.trans h2)
    have val_fld_2938 : IsIdealAbsIdealIffPred2 ((schemesCurvesDef_840 hG hspec hT hdim
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) hcont).ideal
        (schemesCurvesDef_840 hG hspec hT hdim
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) hcont).length) T.mult = ∅ := by
      rw [coreArithmeticDef_2274]
      exact h_card_le_hyp_212
    have val_fld_4718 : IsIdealAbsIdealIffPred2 ((schemesCurvesDef_774 hinv T (IsSchemesCurvesLePred30 T A)
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)).ideal
        (schemesCurvesDef_774 hinv T (IsSchemesCurvesLePred30 T A)
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)).length) T.mult = ∅ := by
      rw [h_step_hyp_11108]
      exact schemes_curves_prop_of_ideal_scheme_lem_244 _ _ hinv h_lt_hyp_244 val_fld_2938
    have h_step_hyp_4732 : ∀ (Y : Scheme.{u}) (N : Y.IdealSheafData),
        IsIdealAbsSchemeExistsPred N (∅ : Set ↥Y) = 0 := by
      intro Y N
      rw [IsIdealAbsSchemeExistsPred.eq_def]
      simp
    have h_not_hyp_88 : ¬ IsSchemesCurvesPropPred40 T (schemesCurvesDef_774 hinv T (IsSchemesCurvesLePred30 T A)
        (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)) := by
      intro hc
      have h1 : 1 ≤ IsIdealAbsSchemeExistsPred
          (idealDef_228 T (schemesCurvesDef_774 hinv T (IsSchemesCurvesLePred30 T A)
            (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)))
          (IsIdealAbsIdealIffPred2 ((schemesCurvesDef_774 hinv T (IsSchemesCurvesLePred30 T A)
            (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)).ideal
            (schemesCurvesDef_774 hinv T (IsSchemesCurvesLePred30 T A)
              (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)).length) T.mult) := hc
      rw [val_fld_4718, h_step_hyp_4732] at h1
      omega
    have h_not_hyp_48 : ¬ IsSchemesCurvesPropPred40 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) := by
      rw [h_step_hyp_62752]
      exact h_not_hyp_88
    have h_step_hyp_8346 : ∀ (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (j : ℕ),
        ¬ IsSchemesCurvesPropPred40 T (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) s j) →
        IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) s (j + 1)
          = IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) s j := by
      intro s j hj
      simp only [IsAbsLePred198]
      split_ifs with h
      · exact absurd h hj
      · rfl
    have hp2 : ∀ j : ℕ, IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) j
        = schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A) := by
      intro j
      induction j with
      | zero => simp only [IsAbsLePred198]
      | succ j ih =>
          rw [h_step_hyp_8346 _ j (by rw [ih]; exact h_not_hyp_48), ih]
    have h_step_hyp_52264 : schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A) = schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A) := by
      simp only [schemesCurvesDef_706]
      exact hp2 _
    have val_fld_4290 : IsIdealAbsIdealIffPred2 ((schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).ideal
        (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).length) T.mult = ∅ := by
      rw [h_step_hyp_52264, h_step_hyp_62752]
      exact val_fld_4718
    have h_eq_zero_hyp_144 : (schemesCurvesDef_698 hinv T A).length = 0 := by
      show (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
        (schemesCurvesDef_546 hinv (schemesCurvesDef_94 hinv T A))).length = 0
      rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2732]
      exact h_step_hyp_18768.val_fld_4784 _
        (schemes_curves_prop_lem_1542 hG hinv hspec hT hdim) val_fld_4290
    have hAlg : schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)
        = (schemesCurvesDef_438 hinv T (IsSchemesCurvesLePred30 T A)).schemesCurvesDef_138 := by
      unfold schemesCurvesDef_516
      rw [if_neg hcs]
    rw [hAlg]
    have e1 : ((schemesCurvesDef_438 hinv T (IsSchemesCurvesLePred30 T A)).schemesCurvesDef_138).toSchemesCurvesNs174.SchemesCurvesNs26
        ((schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).schemesCurvesDef_138).toSchemesCurvesNs174 := by
      rw [schemes_curves_eq_lem_62 hinv T A]
      exact SchemesCurvesDataNs.schemes_curves_prop_of_ideal_scheme_lem_500 _ _ hinv h_eq_zero_hyp_144
    have e2 : ((schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).schemesCurvesDef_138).toSchemesCurvesNs174.SchemesCurvesNs26
        ((schemesCurvesDef_840 hG hspec hT hdim
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
          hcont).schemesCurvesDef_138).toSchemesCurvesNs174 := by
      rw [h_step_hyp_52264, h_step_hyp_62752, h_step_hyp_11108]
      exact SchemesCurvesDataNs.schemes_curves_prop_of_ideal_scheme_lem_344 T.schemesCurvesDef_52 T.ideal T.mult T.boundary _ hinv
    have matrix_linear_eq_lem_9940 : ((schemesCurvesDef_840 hG hspec hT hdim
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
          hcont).schemesCurvesDef_138).toSchemesCurvesNs174.SchemesCurvesNs26
        (A (schemesCurvesDef_660 T
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary))).toSchemesCurvesNs174 := by
      simp only [schemesCurvesDef_840, SchemesCurvesNs430.schemes_curves_eq_lem_274,
        SchemesCurvesDataNs.schemes_curves_eq_lem_2298]
      exact SchemesCurvesNs430.schemes_curves_prop_of_scheme_lem_860 _
    have matrix_linear_eq_lem_662 : (A (schemesCurvesDef_660 T
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary))).toSchemesCurvesNs174.SchemesCurvesNs26
        (A T).toSchemesCurvesNs174 :=
      schemes_curves_prop_of_ideal_lem_280 A T
        ((idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary).proj
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary).length ≫ T.schemesCurvesDef_52)
        (idealDef_228 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary))
        (schemesCurvesDef_534 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary))
        ((idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary).boundary
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary).length)
        (by rw [schemes_curves_eq_of_ideal_scheme_lem_410, Category.id_comp]) h_lt_hyp_1466 hμ0 rfl
    exact e1.trans (e2.trans (matrix_linear_eq_lem_9940.trans matrix_linear_eq_lem_662))

end SchemesCurvesNs936

end
