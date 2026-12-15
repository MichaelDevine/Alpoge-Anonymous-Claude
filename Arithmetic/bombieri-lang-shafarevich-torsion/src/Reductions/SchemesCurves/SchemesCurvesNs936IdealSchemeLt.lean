import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart56
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeSchemeStruct6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

def IsIdealSchemeLtPred (n : ℕ) (L : SchemesCurvesNs54.{u}) : Prop :=
  ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → T.dim < n →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
      ∀ (E' : List Y.IdealSheafData),
        SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E' →
        ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs →
        ((T.schemeDef_36 Y q h).idealDef_138 E').dim < n →
        SchemesCurvesNs566 h (L ((T.schemeDef_36 Y q h).idealDef_138 E')).toSchemesCurvesNs174
          (L T).toSchemesCurvesNs174

theorem schemes_curves_prop_lem_674 (n : ℕ) (L O : SchemesCurvesNs54.{u})
    (hL : SchemesCurvesNs734 (fun d => d < n) L O) : IsIdealSchemeLtPred n L := by
  intro T hV hdim Y q h polynomial_rings_eq_of_mvpoly_poly_lem_560 hq E' h_step_hyp_35208 hV' h_le_hyp_68
  have := polynomial_rings_eq_of_mvpoly_poly_lem_560
  exact hL.val_fld_6136 T hV hdim Y q h hq E' h_step_hyp_35208 hV' h_le_hyp_68

theorem schemes_curves_prop_of_scheme_lem_480 (X X' : Scheme.{u}) (φ : X' ⟶ X) (B' : SchemesCurvesNs174 X')
    (B : SchemesCurvesNs174 X) (hB' : B'.length = 0) (hB : B.length = 0) : SchemesCurvesNs566 φ B' B := by
  unfold SchemesCurvesNs566
  refine ⟨fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact B'.isoZero ≪≫ (asIso (Limits.pullback.fst φ (B.schemesCurvesDef_52 0))).symm
    | succ k => exact absurd hi (by rw [hB']; exact Nat.not_succ_le_zero k)
  · intro i hi
    rw [hB'] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i k hk hik
    rw [hB'] at hk
    exact absurd hik (by omega)
  · exact hB.symm
  · intro i hi
    rw [hB] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · rintro (_ | k) hi
    · show (B'.isoZero ≪≫ (asIso (Limits.pullback.fst φ (B.schemesCurvesDef_52 0))).symm).hom ≫
          Limits.pullback.fst φ (B.schemesCurvesDef_52 0) = B'.schemesCurvesDef_52 0
      simp [SchemesCurvesNs174.schemes_curves_eq_lem_120]
    · exact absurd hi (by rw [hB']; exact Nat.not_succ_le_zero k)
  · intro i hi _
    exact absurd hi (by rw [hB']; exact Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (by rw [hB']; exact Nat.not_lt_zero i)

private theorem schemes_curves_le_of_scheme_lem_116 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) :
    ∀ (j i : ℕ) (h : i ≤ j), (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.ideal_prime_eq_zero_lem h = s.ideal_prime_eq_zero_lem h := by
  intro j
  induction j with
  | zero =>
    intro i h
    have hi : i = 0 := Nat.le_zero.mp h
    subst hi
    exact (SchemesCurvesNs174.schemes_curves_eq_lem_2952 _ h).trans (SchemesCurvesNs174.schemes_curves_eq_lem_2952 s h).symm
  | succ k ih =>
    intro i h
    rcases Nat.eq_or_lt_of_le h with heq | hlt
    · subst heq
      exact (SchemesCurvesNs174.schemes_curves_eq_lem_2952 _ h).trans (SchemesCurvesNs174.schemes_curves_eq_lem_2952 s h).symm
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      have hb : (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.ideal_prime_eq_zero_lem (Nat.le_succ k) = s.ideal_prime_eq_zero_lem (Nat.le_succ k) := by
        have e1 : (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.schemesCurvesDef_78 k = s.schemesCurvesDef_78 k :=
          (SchemesCurvesNs430.schemes_curves_eq_lem_3706 (SchemesCurvesNs430.schemesCurvesDef_538 s) k).trans (SchemesCurvesNs430.schemes_curves_eq_lem_2070 s k)
        exact ((SchemesCurvesNs174.schemes_curves_eq_lem_2434 _ k).symm.trans e1).trans
          (SchemesCurvesNs174.schemes_curves_eq_lem_2434 s k)
      have CoreArithmeticNs3744 : (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.ideal_prime_eq_zero_lem h
          = (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.ideal_prime_eq_zero_lem (Nat.le_succ k) ≫
            (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.ideal_prime_eq_zero_lem hik :=
        (SchemesCurvesNs174.schemes_curves_eq_lem_2442 _ hik (Nat.le_succ k)).symm
      have E2 : s.ideal_prime_eq_zero_lem h = s.ideal_prime_eq_zero_lem (Nat.le_succ k) ≫ s.ideal_prime_eq_zero_lem hik :=
        (SchemesCurvesNs174.schemes_curves_eq_lem_2442 s hik (Nat.le_succ k)).symm
      have c1 := congrArg (fun g => g ≫ (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.ideal_prime_eq_zero_lem hik) hb
      have c2 := congrArg (fun g => s.ideal_prime_eq_zero_lem (Nat.le_succ k) ≫ g) (ih i hik)
      exact CoreArithmeticNs3744.trans ((c1.trans c2).trans E2.symm)

private theorem schemes_curves_eq_of_scheme_lem_176 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) {i j : ℕ} (h : i ≤ j) :
    (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.ideal_prime_eq_zero_lem h = s.ideal_prime_eq_zero_lem h :=
  schemes_curves_le_of_scheme_lem_116 s j i h

private theorem schemes_curves_eq_of_scheme_lem_522 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) :
    (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.tower = s.tower := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  have hf : (homOfLE (leOfHom f.unop)).op = f :=
    congrArg (fun g => Quiver.Hom.op g) (homOfLE_leOfHom f.unop)
  have h1 : (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.tower.map f
      = (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.ideal_prime_eq_zero_lem (leOfHom f.unop) := by
    rw [SchemesCurvesNs174.schemes_curves_eq_lem_2892, hf]
  have h2 : s.tower.map f = s.ideal_prime_eq_zero_lem (leOfHom f.unop) := by
    rw [SchemesCurvesNs174.schemes_curves_eq_lem_2892, hf]
  have key : (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.tower.map f = s.tower.map f :=
    h1.trans ((schemes_curves_eq_of_scheme_lem_176 s (leOfHom f.unop)).trans h2.symm)
  have coreArithmeticDef_2274 : s.tower.map f
      = 𝟙 (s.tower.obj a) ≫ s.tower.map f ≫ 𝟙 (s.tower.obj b) := by
    simp
  exact key.trans coreArithmeticDef_2274

private theorem schemes_curves_eq_of_scheme_lem_758 {X : Scheme.{u}} (s t : SchemesCurvesNs174 X)
    (ht : s.tower = t.tower) (hl : s.length = t.length)
    (hiso : HEq s.isoZero t.isoZero) (hc : HEq s.center t.center) : s = t := by
  obtain ⟨l₁, F, i₁, c₁, b₁⟩ := s
  obtain ⟨l₂, G, i₂, c₂, b₂⟩ := t
  have hl' : l₁ = l₂ := hl
  have ht' : F = G := ht
  subst hl'
  subst ht'
  have h_step_hyp_48018 : HEq i₁ i₂ := hiso
  have hc' : HEq c₁ c₂ := hc
  obtain rfl := eq_of_heq h_step_hyp_48018
  obtain rfl := eq_of_heq hc'
  rfl

private theorem schemes_curves_eq_of_scheme_lem_974 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) :
    (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28 = s :=
  schemes_curves_eq_of_scheme_lem_758 _ _ (schemes_curves_eq_of_scheme_lem_522 s) rfl (HEq.refl _) (HEq.refl _)

theorem schemes_curves_prop_lem_1534 (A B : SchemesCurvesNs932.{u})
    (φ : A.scheme ⟶ B.scheme) (coreArithmeticDef_2880 : A.ArtinGaloisNs56) (artin_galois_le_lem_508 : B.ArtinGaloisNs56)
    (hs : SchemesCurvesNs566 φ coreArithmeticDef_2880.toSchemesCurvesNs174 artin_galois_le_lem_508.toSchemesCurvesNs174) :
    SchemesCurvesNs566 φ (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 coreArithmeticDef_2880).toSchemesCurvesNs430.schemesCurvesDef_28
      (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 artin_galois_le_lem_508).toSchemesCurvesNs430.schemesCurvesDef_28 := by
  have hA : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 coreArithmeticDef_2880).toSchemesCurvesNs430.schemesCurvesDef_28 = coreArithmeticDef_2880.toSchemesCurvesNs174 :=
    schemes_curves_eq_of_scheme_lem_974 _
  have hB : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 artin_galois_le_lem_508).toSchemesCurvesNs430.schemesCurvesDef_28 = artin_galois_le_lem_508.toSchemesCurvesNs174 :=
    schemes_curves_eq_of_scheme_lem_974 _
  rw [hA, hB]
  exact hs

private theorem schemes_curves_eq_of_ideal_scheme_lem_52 {k : Type u} [inst : Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {m : ℕ} {E : List X.IdealSheafData}
    {I₁ I₂ : X.IdealSheafData} (hI : I₁ = I₂) :
    (@SchemesCurvesNs932.mk k inst X p I₁ m E) = (@SchemesCurvesNs932.mk k inst X p I₂ m E) := by
  rw [hI]

private theorem schemes_curves_prop_of_scheme_lem_862 (L : SchemesCurvesNs54.{u})
    {X : Scheme.{u}} (B : SchemesCurvesNs174 X) (S S' : SchemesCurvesNs932.{u}) (hS : S = S')
    (φ : S.scheme ⟶ X) (φ' : S'.scheme ⟶ X) (hφ : HEq φ φ')
    (hpb : SchemesCurvesNs566 φ (L S).toSchemesCurvesNs174 B) :
    SchemesCurvesNs566 φ' (L S').toSchemesCurvesNs174 B := by
  subst hS
  have hee : φ = φ' := eq_of_heq hφ
  subst hee
  exact hpb

private theorem schemes_curves_prop_of_ideal_scheme_lem_332 (n : ℕ) (L : SchemesCurvesNs54.{u})
    (hL : IsIdealSchemeLtPred n L) (hbc : SchemesCurvesNs70.SchemeIdealSurjStruct.{u})
    (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth h) (hq : h ≫ T.schemesCurvesDef_52 = q)
    (E' : List Y.IdealSheafData) (h_le_hyp_9772 : j < E'.length)
    (hD : E'.get ⟨j, h_le_hyp_9772⟩ = (T.boundary.get ⟨j, hj⟩).comap h)
    (I₀' : Y.IdealSheafData) (h_step_hyp_24462 : List Y.IdealSheafData)
    (hI : I₀' = I₀.comap h)
    (h_zmod_eq_hyp_14 : SchemesCurvesNs932.SchemesCurvesNs256
      (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j))))
    (h_le_hyp_5670 : (SchemesCurvesNs70.idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs)
    (h_step_hyp_20084 : (SchemesCurvesNs70.idealDef_18 T j hj I₀ E₀).dim < n)
    (h_step_hyp_13670 : (SchemesCurvesNs70.idealDef_18 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772
      I₀' h_step_hyp_24462).CoreArithmeticModelNs)
    (h_step_hyp_61422 : (SchemesCurvesNs70.idealDef_18 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772
      I₀' h_step_hyp_24462).dim < n) :
    SchemesCurvesNs566 (SchemesCurvesNs70.idealSchemeDef_4 T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD)
      (L (SchemesCurvesNs70.idealDef_18 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772
        I₀' h_step_hyp_24462)).toSchemesCurvesNs174
      (L (SchemesCurvesNs70.idealDef_18 T j hj I₀ E₀)).toSchemesCurvesNs174 := by
  have := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_le_hyp_5208 : AlgebraicGeometry.Smooth
      (SchemesCurvesNs70.idealSchemeDef_4 T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD) :=
    hbc.schemes_curves_prop_of_scheme_lem_814 T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, h_le_hyp_9772⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι h
      (SchemesCurvesNs70.idealSchemeDef_4 T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD)
      ((hbc.schemes_curves_prop_of_ideal_scheme_lem_528 T.scheme Y h (T.boundary.get ⟨j, hj⟩)
        (E'.get ⟨j, h_le_hyp_9772⟩) hD).flip) polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hic : (SchemesCurvesNs70.idealSchemeDef_4 T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD) ≫
      (T.boundary.get ⟨j, hj⟩).subschemeι = (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ h :=
    SchemesCurvesNs70.schemes_curves_eq_of_ideal_scheme_lem_878 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_hyp_9772⟩) hD
  have a1 : (SchemesCurvesNs70.idealSchemeDef_4 T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD) ≫
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52)
      = ((SchemesCurvesNs70.idealSchemeDef_4 T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD) ≫
        (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.schemesCurvesDef_52 :=
    (Category.assoc _ _ _).symm
  have a2 : ((SchemesCurvesNs70.idealSchemeDef_4 T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD) ≫
      (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.schemesCurvesDef_52
      = ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ h) ≫ T.schemesCurvesDef_52 :=
    congrArg (fun g => g ≫ T.schemesCurvesDef_52) hic
  have a3 : ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ h) ≫ T.schemesCurvesDef_52
      = (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (h ≫ T.schemesCurvesDef_52) := Category.assoc _ _ _
  have polynomial_rings_le_lem_1128 : (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (h ≫ T.schemesCurvesDef_52)
      = (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q :=
    congrArg (fun g => (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ g) hq
  have hq₀ : (SchemesCurvesNs70.idealSchemeDef_4 T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD) ≫
      (SchemesCurvesNs70.idealDef_18 T j hj I₀ E₀).schemesCurvesDef_52
      = (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q :=
    a1.trans (a2.trans (a3.trans polynomial_rings_le_lem_1128))
  have h_step_hyp_8200 : ((SchemesCurvesNs70.idealDef_18 T j hj I₀ E₀).ideal).comap
      (SchemesCurvesNs70.idealSchemeDef_4 T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD)
      = I₀'.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι := by
    rw [hI]
    exact SchemesCurvesNs70.schemes_curves_eq_of_ideal_scheme_lem_828 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_hyp_9772⟩) hD I₀
  have heq : (((SchemesCurvesNs70.idealDef_18 T j hj I₀ E₀).schemeDef_36
        (E'.get ⟨j, h_le_hyp_9772⟩).subscheme ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q)
        (SchemesCurvesNs70.idealSchemeDef_4 T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD)).idealDef_138
        (List.map (fun D => D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
          (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j))))
      = SchemesCurvesNs70.idealDef_18 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 I₀' h_step_hyp_24462 :=
    schemes_curves_eq_of_ideal_scheme_lem_52 h_step_hyp_8200
  have h_step_hyp_19454 : SchemesCurvesNs932.SchemesCurvesNs256
      (((SchemesCurvesNs70.idealDef_18 T j hj I₀ E₀).schemeDef_36
        (E'.get ⟨j, h_le_hyp_9772⟩).subscheme ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q)
        (SchemesCurvesNs70.idealSchemeDef_4 T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD)).boundary)
      (List.map (fun D => D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
        (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j))) :=
    (SchemesCurvesNs70.schemes_curves_eq_of_ideal_scheme_lem_820 h (T.boundary.get ⟨j, hj⟩)
      (E'.get ⟨j, h_le_hyp_9772⟩) hD (List.take (T.boundary.length - 1) (E₀.eraseIdx j))
      (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j)) h_zmod_eq_hyp_14).symm
  have h_step_hyp_53970 : ((((SchemesCurvesNs70.idealDef_18 T j hj I₀ E₀).schemeDef_36
        (E'.get ⟨j, h_le_hyp_9772⟩).subscheme ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q)
        (SchemesCurvesNs70.idealSchemeDef_4 T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD)).idealDef_138
        (List.map (fun D => D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
          (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j))))).CoreArithmeticModelNs := by
    rw [heq]; exact h_step_hyp_13670
  have hd₀ : ((((SchemesCurvesNs70.idealDef_18 T j hj I₀ E₀).schemeDef_36
        (E'.get ⟨j, h_le_hyp_9772⟩).subscheme ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q)
        (SchemesCurvesNs70.idealSchemeDef_4 T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD)).idealDef_138
        (List.map (fun D => D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
          (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j))))).dim < n := by
    rw [heq]; exact h_step_hyp_61422
  have h_eq_hyp_1326 := hL (SchemesCurvesNs70.idealDef_18 T j hj I₀ E₀) h_le_hyp_5670 h_step_hyp_20084
    (E'.get ⟨j, h_le_hyp_9772⟩).subscheme ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q)
    (SchemesCurvesNs70.idealSchemeDef_4 T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD) hq₀
    (List.map (fun D => D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
      (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j))) h_step_hyp_19454 h_step_hyp_53970 hd₀
  exact schemes_curves_prop_of_scheme_lem_862 L
    (L (SchemesCurvesNs70.idealDef_18 T j hj I₀ E₀)).toSchemesCurvesNs174 _ _ heq _ _
    (HEq.refl (SchemesCurvesNs70.idealSchemeDef_4 T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD)) h_eq_hyp_1326

theorem schemes_curves_prop_lem_1560
    (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (hbc : SchemesCurvesNs70.SchemeIdealSurjStruct.{u})
    (hdt : SchemesCurvesNs70.SchemeSchemeStruct6.{u})
    (n : ℕ) (L : SchemesCurvesNs54.{u}) (j : ℕ) (hL : IsIdealSchemeLtPred n L) :
    SchemesCurvesNs70.IdealSchemeStruct36 n L j := by
  refine ⟨?_, ?_, ?_⟩
  · intro T hV hdim hO h_step_hyp_40508 hj hcs Y q h polynomial_rings_eq_of_mvpoly_poly_lem_560 hq E' h_step_hyp_35208 h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 hcs' IsConvexMeasureExistsPred82 hZc
      hZ'
    have := polynomial_rings_eq_of_mvpoly_poly_lem_560
    have hIc : SchemesCurvesNs70.idealDef_126 ((T.schemeDef_36 Y q h).idealDef_138 E')
        = (SchemesCurvesNs70.idealDef_6 T j hj).comap h := by
      rw [SchemesCurvesNs70.schemes_curves_eq_of_ideal_scheme_lem_508 T Y q h E']
      exact (hdt.schemes_curves_prop_of_ideal_lem_130 T hV hO j hj Y h hZc).symm
    have h_closed_hyp_24 : SchemesCurvesNs932.SchemesCurvesNs256
        (List.take (E'.length - 1)
          ((SchemesCurvesNs70.idealDef_74 ((T.schemeDef_36 Y q h).idealDef_138 E')).eraseIdx j))
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1)
            ((SchemesCurvesNs70.idealDef_294 T j hj).eraseIdx j))) :=
      (SchemesCurvesNs70.schemes_curves_prop_of_ideal_scheme_lem_564 T j hj Y q h E' h_step_hyp_35208 h_step_hyp_61534 h_le_hyp_9772).trans
        (hdt.schemes_curves_prop_of_ideal_lem_32 T hV j hj Y h hZc).symm
    exact schemes_curves_prop_of_ideal_scheme_lem_332 n L hL hbc T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
      (SchemesCurvesNs70.idealDef_294 T j hj) Y q h polynomial_rings_eq_of_mvpoly_poly_lem_560 hq E' h_le_hyp_9772
      (SchemesCurvesNs70.schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534)
      (SchemesCurvesNs70.idealDef_126 ((T.schemeDef_36 Y q h).idealDef_138 E'))
      (SchemesCurvesNs70.idealDef_74 ((T.schemeDef_36 Y q h).idealDef_138 E'))
      hIc h_closed_hyp_24
      (h_step_hyp_52744.prop_fld_1320 T hV hO h_step_hyp_40508 j hj IsConvexMeasureExistsPred82)
      (lt_of_lt_of_le (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 T hV hcs j hj
        (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj)) hdim)
      (h_step_hyp_52744.prop_fld_1954 ((T.schemeDef_36 Y q h).idealDef_138 E') hV' h_eq_hyp_4800 h_eq_hyp_5752 j h_le_hyp_9772 hZ')
      (lt_of_lt_of_le (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 ((T.schemeDef_36 Y q h).idealDef_138 E')
        hV' hcs' j h_le_hyp_9772
        (SchemesCurvesNs70.idealDef_126 ((T.schemeDef_36 Y q h).idealDef_138 E'))
        (SchemesCurvesNs70.idealDef_74 ((T.schemeDef_36 Y q h).idealDef_138 E'))) h_le_hyp_68)
  · intro T hV hdim hO h_step_hyp_40508 hj hcs Y q h polynomial_rings_eq_of_mvpoly_poly_lem_560 hq E' h_step_hyp_35208 h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 hcs' IsConvexMeasureExistsPred82 hZ'
    have := polynomial_rings_eq_of_mvpoly_poly_lem_560
    exact schemes_curves_prop_of_ideal_scheme_lem_332 n L hL hbc T j hj (SchemesCurvesNs70.idealDef_126 T)
      (SchemesCurvesNs70.idealDef_74 T) Y q h polynomial_rings_eq_of_mvpoly_poly_lem_560 hq E' h_le_hyp_9772
      (SchemesCurvesNs70.schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534)
      (SchemesCurvesNs70.idealDef_126 ((T.schemeDef_36 Y q h).idealDef_138 E'))
      (SchemesCurvesNs70.idealDef_74 ((T.schemeDef_36 Y q h).idealDef_138 E'))
      (SchemesCurvesNs70.schemes_curves_eq_of_ideal_scheme_lem_508 T Y q h E')
      (SchemesCurvesNs70.schemes_curves_prop_of_ideal_scheme_lem_564 T j hj Y q h E' h_step_hyp_35208 h_step_hyp_61534 h_le_hyp_9772)
      (h_step_hyp_52744.prop_fld_1954 T hV hO h_step_hyp_40508 j hj IsConvexMeasureExistsPred82)
      (lt_of_lt_of_le (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 T hV hcs j hj
        (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T)) hdim)
      (h_step_hyp_52744.prop_fld_1954 ((T.schemeDef_36 Y q h).idealDef_138 E') hV' h_eq_hyp_4800 h_eq_hyp_5752 j h_le_hyp_9772 hZ')
      (lt_of_lt_of_le (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 ((T.schemeDef_36 Y q h).idealDef_138 E')
        hV' hcs' j h_le_hyp_9772
        (SchemesCurvesNs70.idealDef_126 ((T.schemeDef_36 Y q h).idealDef_138 E'))
        (SchemesCurvesNs70.idealDef_74 ((T.schemeDef_36 Y q h).idealDef_138 E'))) h_le_hyp_68)
  · intro T hV hdim hO h_step_hyp_40508 hj hcs Y q h polynomial_rings_eq_of_mvpoly_poly_lem_560 hq E' h_step_hyp_35208 h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 hcs' IsConvexMeasureExistsPred82 hZc
      hZ'
    have := polynomial_rings_eq_of_mvpoly_poly_lem_560
    have h_sum_zmod_eq_hyp : SchemesCurvesNs70.idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 ≠ ⊤ := by
      rw [hZ']; exact hZc
    exact schemes_curves_prop_of_ideal_scheme_lem_332 n L hL hbc T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
      (SchemesCurvesNs70.idealDef_294 T j hj) Y q h polynomial_rings_eq_of_mvpoly_poly_lem_560 hq E' h_le_hyp_9772
      (SchemesCurvesNs70.schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534)
      (SchemesCurvesNs70.idealDef_6 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772)
      (SchemesCurvesNs70.idealDef_294 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772)
      (hbc.prop_fld_832 T hV Y q h hq E' h_step_hyp_35208 j hj h_le_hyp_9772 h_step_hyp_61534 hV' hO hZ')
      (hbc.prop_fld_778 T hV Y q h hq E' h_step_hyp_35208 j hj h_le_hyp_9772 h_step_hyp_61534 hV' hO hZ')
      (h_step_hyp_52744.prop_fld_1320 T hV hO h_step_hyp_40508 j hj IsConvexMeasureExistsPred82)
      (lt_of_lt_of_le (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 T hV hcs j hj
        (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj)) hdim)
      (h_step_hyp_52744.prop_fld_1320 ((T.schemeDef_36 Y q h).idealDef_138 E') hV' h_eq_hyp_4800 h_eq_hyp_5752 j h_le_hyp_9772 h_sum_zmod_eq_hyp)
      (lt_of_lt_of_le (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 ((T.schemeDef_36 Y q h).idealDef_138 E')
        hV' hcs' j h_le_hyp_9772
        (SchemesCurvesNs70.idealDef_6 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772)
        (SchemesCurvesNs70.idealDef_294 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772)) h_le_hyp_68)

theorem schemes_curves_prop_lem_822
    (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (hbc : SchemesCurvesNs70.SchemeIdealSurjStruct.{u})
    (hdt : SchemesCurvesNs70.SchemeSchemeStruct6.{u})
    (n : ℕ) (L O : SchemesCurvesNs54.{u}) (hL : SchemesCurvesNs734 (fun d => d < n) L O) (j : ℕ) :
    SchemesCurvesNs70.IdealSchemeStruct36 n L j :=
  schemes_curves_prop_lem_1560 hres h_step_hyp_52744 hbc hdt n L j
    (schemes_curves_prop_lem_674 n L O hL)

theorem schemes_curves_prop_of_ideal_scheme_lem_440 (hres : SchemesCurvesNs810.{u})
    (L : SchemesCurvesNs54.{u}) (j : ℕ)
    (h_step_hyp_28732 : ∀ (T : SchemesCurvesNs932.{u}) (_hV : T.CoreArithmeticModelNs) (_hj : j < T.boundary.length)
      (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h],
      h ≫ T.schemesCurvesDef_52 = q →
      ∀ (E' : List Y.IdealSheafData),
        ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs →
        (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty →
        IsIdealAbsIdealIffPred2 ((T.schemeDef_36 Y q h).idealDef_138 E').ideal T.mult = ∅ →
        ∀ (B' : SchemesCurvesNs174 Y), B'.length = 0 →
          SchemesCurvesNs566 h B' (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).toSchemesCurvesNs174)) :
    SchemesCurvesNs70.SchemesCurvesStruct266 hres L j :=
  { prop_fld_768 := h_step_hyp_28732
    schemes_curves_prop_of_scheme_lem_480 := fun X X' φ B' B hB' hB =>
      schemes_curves_prop_of_scheme_lem_480 X X' φ B' B hB' hB
    prop_fld_2000 := fun A B φ coreArithmeticDef_2880 artin_galois_le_lem_508 hs =>
      schemes_curves_prop_lem_1534 A B φ coreArithmeticDef_2880 artin_galois_le_lem_508 hs }

end SchemesCurvesNs936
