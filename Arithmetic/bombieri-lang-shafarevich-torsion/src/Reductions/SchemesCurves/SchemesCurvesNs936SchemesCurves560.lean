import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart18
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs470
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs656
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SuppStruct10
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme68
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936InvariantsSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936TransportIdealEqScheme
import Reductions.SchemesCurves.SchemesCurvesNs936RoundSchemesCurves464
import Reductions.SchemesCurves.SchemesCurvesNs936TailSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeEq
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal20
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs462
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_prop_lem_560 (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (u : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (i : ℕ) (hi : i ≤ u.length) :
    AlgebraicGeometry.IsNoetherian (u.obj i) := by
  have hlen : i ≤ u.schemesCurvesDef_138.length := hi.trans_eq (SchemesCurvesDataNs.schemes_curves_eq_lem_2562 u).symm
  have h := SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 hT u.schemesCurvesDef_138 i hlen
  rwa [SchemesCurvesDataNs.schemes_curves_eq_lem_3960] at h

private theorem schemes_curves_nonempty_of_scheme_lem_12 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat g) (h_step_hyp_36044 : SchemesCurvesNs174 X) (sU : SchemesCurvesNs174 Y)
    (hD : h_step_hyp_36044.length = 0) (hU : sU.length = 0) :
    Nonempty (SchemesCurvesNs654 g sU h_step_hyp_36044) := by
  have := matrix_linear_exists_of_mvpoly_poly_lem_80
  refine ⟨SchemesCurvesNs654.schemesCurvesDef_140 (SchemesCurvesNs654.suppSchemeDef_4 g (SchemesCurvesNs430.schemesCurvesDef_538 h_step_hyp_36044) ?_
    (SchemesCurvesNs430.schemesCurvesDef_538 sU) ?_)⟩
  · intro i hi
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_852 h_step_hyp_36044, hD] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · exact (SchemesCurvesNs430.schemes_curves_eq_lem_852 sU).trans hU

private theorem schemes_curves_eq_zero_lem_44 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : (S : SchemesCurvesNs932.{u}) → S.dim ≤ T.dim → S.ArtinGaloisNs56) :
    (IsAbsLePred172 hinv T rc 0).schemesCurvesDef_138.toSchemesCurvesNs174.length = 0 := by
  have h : (IsAbsLePred172 hinv T rc 0).length = 0 := by
    rw [schemes_curves_eq_lem_1038, schemes_curves_eq_zero_of_ideal_scheme_lem_2]
  exact (SchemesCurvesDataNs.schemes_curves_eq_lem_2562 (IsAbsLePred172 hinv T rc 0)).trans h

private theorem schemes_curves_ne_of_ideal_scheme_lem_2 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesDataNs p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (σ : SchemesCurvesNs590 (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (hm : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 σ).SchemesCurvesNs808 (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length)) :
    idealDef_44 s J μ σ ≠ none := by
  have he : idealDef_44 s J μ σ = some ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 σ).idealSchemeDef_92
      (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) hm) := by
    unfold idealDef_44
    exact dif_pos hm
  rw [he]
  exact Option.some_ne_none _

private theorem schemes_curves_prop_of_ideal_scheme_lem_182 {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ X}
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : SchemesCurvesDataNs p I m E) (s' : SchemesCurvesDataNs q I' m' E') (hm : m' = m)
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat g)
    (hI : I' = I.comap g)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 E' (E.map fun D => D.comap g))
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j)) :
    s'.ideal s'.length = (s.ideal s.length).comap c.schemesCurvesDef_12 ∧
      SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary s'.length)
        ((s.boundary s.length).map fun D => D.comap c.schemesCurvesDef_12) := by
  subst hm
  have := matrix_linear_exists_of_mvpoly_poly_lem_80
  exact SchemesCurvesNs654.schemes_curves_prop_of_ideal_scheme_lem_326 s s' c hI hE hN hN'

private theorem schemes_curves_prop_lem_86 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (n : ℕ) (A B : SchemesCurvesNs54.{u}) (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (hT' : T'.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (h_le_hyp_68 : T'.dim ≤ n)
    (h_step_hyp_6248 : T'.mult = T.mult) (h_ideal_norm_ideal_le_hyp_10 : T'.ideal = T.ideal.comap g)
    (h_step_hyp_21574 : SchemesCurvesNs932.SchemesCurvesNs256 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (s' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (hcont : IsSchemesCurvesPropPred76 T s) :
    (IsSchemesCurvesPropPred76 T' s' ∧ Nonempty (SchemesCurvesNs654 g
        (schemesCurvesDef_774 hinv T' (IsSchemesCurvesLePred30 T' A) s').schemesCurvesDef_138.toSchemesCurvesNs174
        (schemesCurvesDef_774 hinv T (IsSchemesCurvesLePred30 T A) s).schemesCurvesDef_138.toSchemesCurvesNs174)) ∨
      Nonempty (SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174
        (schemesCurvesDef_774 hinv T (IsSchemesCurvesLePred30 T A) s).schemesCurvesDef_138.toSchemesCurvesNs174) := by
  classical
  obtain ⟨h_step_hyp_60800, h_step_hyp_56038⟩ :=
    schemes_curves_prop_of_ideal_scheme_lem_182 s s' h_step_hyp_6248 c hbc.flat h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574
      (schemes_curves_prop_lem_560 T hT s) (schemes_curves_prop_lem_560 T' hT' s')
  have hle : schemesCurvesDef_534 T' s' ≤ schemesCurvesDef_534 T s :=
    schemes_curves_prop_lem_174 hG hinv n A T T' g hT hT' hdim h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc
      s s' c h_step_hyp_60800 h_step_hyp_56038
  have hNM : idealDef_228 T' s' = (idealDef_228 T s).comap c.schemesCurvesDef_12 :=
    schemes_curves_prop_lem_1410 hG hinv n A T T' g hT hT' hdim h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10
      h_step_hyp_21574 hbc s s' c h_step_hyp_60800 h_step_hyp_56038
  have matrix_eq_zero_lem_168 : (idealDef_128 T s (idealDef_228 T s) (schemesCurvesDef_534 T s)).CoreArithmeticModelNs :=
    schemes_curves_prop_lem_886 hG hT s hcont
  have h_ne_hyp_274 : IsIdealAbsIdealIffPred2 ((idealDef_228 T s).comap c.schemesCurvesDef_12) (schemesCurvesDef_534 T s) = ∅ →
      Nonempty (SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174
        (schemesCurvesDef_774 hinv T (IsSchemesCurvesLePred30 T A) s).schemesCurvesDef_138.toSchemesCurvesNs174) := by
    intro hempty
    have hL : schemesCurvesDef_774 hinv T (IsSchemesCurvesLePred30 T A) s
        = idealDef_188 hinv T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s) := rfl
    rw [hL]
    exact schemes_curves_prop_lem_1598 hG hinv n A B hspec T T' g hT hT' hdim h_le_hyp_68
      h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc s s' c h_step_hyp_60800 h_step_hyp_56038 (idealDef_228 T s) (schemesCurvesDef_534 T s)
      matrix_eq_zero_lem_168 hempty
  by_cases hcont' : IsSchemesCurvesPropPred76 T' s'
  · by_cases heq : schemesCurvesDef_534 T' s' = schemesCurvesDef_534 T s
    · refine Or.inl ⟨hcont', ?_⟩
      refine schemes_curves_prop_lem_736 hG hinv n A B hspec T T' g hT hT' hdim
        h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc s s' c h_step_hyp_60800 h_step_hyp_56038 hcont hcont' heq ?_
      intro h h'
      refine iff_of_false ?_ ?_
      · exact schemes_curves_ne_of_ideal_scheme_lem_2 s (idealDef_228 T s) (schemesCurvesDef_534 T s) _
          (schemes_curves_prop_lem_1108 hG hspec hT hdim s hcont)
      · have h_eq_hyp_6934 := schemes_curves_prop_lem_1108 hG hspec hT' h_le_hyp_68 s' hcont'
        rw [hNM, heq] at h_eq_hyp_6934
        exact schemes_curves_ne_of_ideal_scheme_lem_2 s' ((idealDef_228 T s).comap c.schemesCurvesDef_12) (schemesCurvesDef_534 T s) _
          h_eq_hyp_6934
    · refine Or.inr (h_ne_hyp_274 ?_)
      exact schemes_curves_prop_lem_1674 hG hinv n A T T' g hT hT'
        hdim h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc s s' c h_step_hyp_60800 h_step_hyp_56038 (lt_of_le_of_ne hle heq)
  · refine Or.inr (h_ne_hyp_274 ?_)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact schemes_curves_prop_lem_1674 hG hinv n A T T' g hT hT'
        hdim h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc s s' c h_step_hyp_60800 h_step_hyp_56038 hlt
    · have h1 : T'.mult ≤ schemesCurvesDef_534 T' s' := by
        rw [h_step_hyp_6248, heq]
        exact ((schemes_curves_iff_lem_40 T s).1 hcont).1
      have h2 : ¬ (IsIdealAbsIdealIffPred2 (idealDef_228 T' s') (schemesCurvesDef_534 T' s')).Nonempty := fun hx =>
        hcont' ((schemes_curves_iff_lem_40 T' s').2 ⟨h1, hx⟩)
      have h3 := Set.not_nonempty_iff_eq_empty.mp h2
      rw [hNM, heq] at h3
      exact h3

theorem schemes_curves_prop_lem_722 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (n : ℕ) (A B : SchemesCurvesNs54.{u}) (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (hT' : T'.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (h_le_hyp_68 : T'.dim ≤ n)
    (h_step_hyp_6248 : T'.mult = T.mult) (h_ideal_norm_ideal_le_hyp_10 : T'.ideal = T.ideal.comap g)
    (h_step_hyp_21574 : SchemesCurvesNs932.SchemesCurvesNs256 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52) (f : ℕ) :
    ∃ (f' : ℕ) (c : SchemesCurvesNs654 g
        (IsAbsLePred172 hinv T' (IsSchemesCurvesLePred30 T' A) f').schemesCurvesDef_138.toSchemesCurvesNs174
        (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) f).schemesCurvesDef_138.toSchemesCurvesNs174),
      (IsAbsLePred172 hinv T' (IsSchemesCurvesLePred30 T' A) f').ideal
          (IsAbsLePred172 hinv T' (IsSchemesCurvesLePred30 T' A) f').length =
        ((IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) f).ideal
          (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) f).length).comap c.schemesCurvesDef_12 ∧
      SchemesCurvesNs932.SchemesCurvesNs256
        ((IsAbsLePred172 hinv T' (IsSchemesCurvesLePred30 T' A) f').boundary
          (IsAbsLePred172 hinv T' (IsSchemesCurvesLePred30 T' A) f').length)
        (((IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) f).boundary
          (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) f).length).map fun D => D.comap c.schemesCurvesDef_12) := by
  classical
  have key : ∀ j : ℕ, ∃ f' : ℕ, Nonempty (SchemesCurvesNs654 g
      (IsAbsLePred172 hinv T' (IsSchemesCurvesLePred30 T' A) f').schemesCurvesDef_138.toSchemesCurvesNs174
      (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) j).schemesCurvesDef_138.toSchemesCurvesNs174) := by
    intro j
    induction j with
    | zero =>
        exact ⟨0, schemes_curves_nonempty_of_scheme_lem_12 g hbc.flat _ _
          (schemes_curves_eq_zero_lem_44 hinv T (IsSchemesCurvesLePred30 T A))
          (schemes_curves_eq_zero_lem_44 hinv T' (IsSchemesCurvesLePred30 T' A))⟩
    | succ j ih =>
        obtain ⟨f', hc⟩ := ih
        obtain ⟨c⟩ := hc
        by_cases hcont : IsSchemesCurvesPropPred76 T (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) j)
        · rcases schemes_curves_prop_lem_86 hG hinv n A B hspec T T' g hT hT' hdim h_le_hyp_68 h_step_hyp_6248
            h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) j)
            (IsAbsLePred172 hinv T' (IsSchemesCurvesLePred30 T' A) f') c hcont with ⟨hcont', hcmp⟩ | hcmp
          · refine ⟨f' + 1, ?_⟩
            rw [schemes_curves_eq_lem_2330 hinv T (IsSchemesCurvesLePred30 T A) j hcont,
              schemes_curves_eq_lem_2330 hinv T' (IsSchemesCurvesLePred30 T' A) f' hcont']
            exact hcmp
          · refine ⟨f', ?_⟩
            rw [schemes_curves_eq_lem_2330 hinv T (IsSchemesCurvesLePred30 T A) j hcont]
            exact hcmp
        · refine ⟨f', ?_⟩
          rw [schemes_curves_eq_lem_346 hinv T (IsSchemesCurvesLePred30 T A) j hcont]
          exact ⟨c⟩
  obtain ⟨f', hc⟩ := key f
  obtain ⟨c⟩ := hc
  refine ⟨f', c, ?_⟩
  exact schemes_curves_prop_of_ideal_scheme_lem_182 (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) f)
    (IsAbsLePred172 hinv T' (IsSchemesCurvesLePred30 T' A) f') h_step_hyp_6248 c hbc.flat h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574
    (schemes_curves_prop_lem_560 T hT (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) f))
    (schemes_curves_prop_lem_560 T' hT' (IsAbsLePred172 hinv T' (IsSchemesCurvesLePred30 T' A) f'))

private theorem schemes_curves_prop_lem_628 (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (hT' : T'.CoreArithmeticModelNs) (matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat g)
    (h_step_hyp_6248 : T'.mult = T.mult) (h_ideal_norm_ideal_le_hyp_10 : T'.ideal = T.ideal.comap g)
    (h_step_hyp_21574 : SchemesCurvesNs932.SchemesCurvesNs256 T'.boundary (T.boundary.map fun D => D.comap g))
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (s' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174) :
    s'.ideal s'.length = (s.ideal s.length).comap c.schemesCurvesDef_12 ∧
      SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary s'.length)
        ((s.boundary s.length).map fun D => D.comap c.schemesCurvesDef_12) := by
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    have h := SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 hT s.schemesCurvesDef_138 i
      (by rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2562]; exact hi)
    rwa [SchemesCurvesDataNs.schemes_curves_eq_lem_3960] at h
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    have h := SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 hT' s'.schemesCurvesDef_138 j
      (by rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2562]; exact hj)
    rwa [SchemesCurvesDataNs.schemes_curves_eq_lem_3960] at h
  exact schemes_curves_prop_of_ideal_scheme_lem_182 s s' h_step_hyp_6248 c matrix_linear_exists_of_mvpoly_poly_lem_80 h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hN hN'

private theorem schemes_curves_eq_of_ideal_lem_382 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u})
    (hT : T.CoreArithmeticModelNs) (A : SchemesCurvesNs54.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hcont : IsSchemesCurvesPropPred40 T s) (K : (s.obj s.length).IdealSheafData) (ν : ℕ)
    (hK : idealDef_144 T s = K) (hν : T.mult * schemesCurvesDef_656 T s = ν)
    (h : (idealDef_128 T s K ν).dim ≤ T.dim) :
    ¬ (idealDef_44 s K ν (IsSchemesCurvesLePred30 T A (idealDef_128 T s K ν) h) = none) := by
  subst hK
  subst hν
  exact schemes_curves_ne_of_ideal_scheme_lem_2 s (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s)
    (IsSchemesCurvesLePred30 T A (idealDef_128 T s (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s)) h)
    (schemes_curves_prop_lem_148 hG hT A s hcont)

private theorem schemes_curves_prop_lem_1688 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (n : ℕ) (A B : SchemesCurvesNs54.{u}) (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (hT' : T'.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (h_le_hyp_68 : T'.dim ≤ n)
    (h_step_hyp_6248 : T'.mult = T.mult) (h_ideal_norm_ideal_le_hyp_10 : T'.ideal = T.ideal.comap g)
    (h_step_hyp_21574 : SchemesCurvesNs932.SchemesCurvesNs256 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52) :
    Nonempty (SchemesCurvesNs654 g
      (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)).schemesCurvesDef_138.toSchemesCurvesNs174
      (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)).schemesCurvesDef_138.toSchemesCurvesNs174) := by
  obtain ⟨f₁, c, hI, hB⟩ := schemes_curves_prop_lem_722 hG hinv n A B hspec T T' g hT
    hT' hdim h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc (IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T.boundary T.ideal) + 1)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A)
      (IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T.boundary T.ideal) + 1) = schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A) :=
    (schemes_curves_eq_lem_1006 hinv T (IsSchemesCurvesLePred30 T A)).symm
  have h_not_hyp_76 : ¬ IsSchemesCurvesPropPred76 T (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A)
      (IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T.boundary T.ideal) + 1)) := by
    rw [polynomial_rings_le_of_mvpoly_poly_lem_152]
    exact schemes_curves_not_lem_10 hG hinv hspec hT hdim
  have h_not_hyp_118 : ¬ IsSchemesCurvesPropPred76 T' (IsAbsLePred172 hinv T' (IsSchemesCurvesLePred30 T' A) f₁) := by
    intro hc
    exact h_not_hyp_76 (schemes_curves_prop_lem_428 hG hinv n A T T' g hT hT' hdim h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10
      h_step_hyp_21574 hbc
      (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) (IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T.boundary T.ideal) + 1))
      (IsAbsLePred172 hinv T' (IsSchemesCurvesLePred30 T' A) f₁) c hI hB hc)
  have h1 : IsAbsLePred172 hinv T' (IsSchemesCurvesLePred30 T' A)
      (max f₁ (IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T'.boundary T'.ideal) + 1))
      = IsAbsLePred172 hinv T' (IsSchemesCurvesLePred30 T' A) f₁ :=
    schemes_curves_le_lem_196 hinv T' (IsSchemesCurvesLePred30 T' A) f₁ h_not_hyp_118
      (max f₁ (IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T'.boundary T'.ideal) + 1)) (le_max_left _ _)
  have h2 : IsAbsLePred172 hinv T' (IsSchemesCurvesLePred30 T' A)
      (max f₁ (IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T'.boundary T'.ideal) + 1))
      = schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A) :=
    schemes_curves_eq_lem_2560 hG hinv hspec hT' h_le_hyp_68
      (max f₁ (IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T'.boundary T'.ideal) + 1)) (le_max_right _ _)
  have mvpoly_poly_ideal_exists_lem_42 : IsAbsLePred172 hinv T' (IsSchemesCurvesLePred30 T' A) f₁ = schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A) :=
    h1.symm.trans h2
  refine ⟨?_⟩
  rw [← mvpoly_poly_ideal_exists_lem_42, ← polynomial_rings_le_of_mvpoly_poly_lem_152]
  exact c

theorem schemes_curves_prop_lem_1460 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (n : ℕ) (A B : SchemesCurvesNs54.{u}) (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (hT' : T'.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (h_le_hyp_68 : T'.dim ≤ n)
    (h_step_hyp_6248 : T'.mult = T.mult) (h_ideal_norm_ideal_le_hyp_10 : T'.ideal = T.ideal.comap g)
    (h_step_hyp_21574 : SchemesCurvesNs932.SchemesCurvesNs256 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52) (f : ℕ) :
    ∃ (f' : ℕ) (c : SchemesCurvesNs654 g
        (IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A))
          f').schemesCurvesDef_138.toSchemesCurvesNs174
        (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A))
          f).schemesCurvesDef_138.toSchemesCurvesNs174),
      (IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) f').ideal
          (IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) f').length =
        ((IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) f).ideal
          (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) f).length).comap
            c.schemesCurvesDef_12 ∧
      SchemesCurvesNs932.SchemesCurvesNs256
        ((IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) f').boundary
          (IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) f').length)
        (((IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) f).boundary
          (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) f).length).map
            fun D => D.comap c.schemesCurvesDef_12) := by
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat g := hbc.flat
  have key : ∀ m : ℕ, ∃ f' : ℕ, Nonempty (SchemesCurvesNs654 g
      (IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A))
        f').schemesCurvesDef_138.toSchemesCurvesNs174
      (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A))
        m).schemesCurvesDef_138.toSchemesCurvesNs174) := by
    intro m
    induction m with
    | zero =>
        exact ⟨0, schemes_curves_prop_lem_1688 hG hinv n A B hspec T T' g hT hT' hdim h_le_hyp_68 h_step_hyp_6248
          h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc⟩
    | succ m ih =>
        obtain ⟨f₁, hc⟩ := ih
        obtain ⟨c⟩ := hc
        by_cases hcont : IsSchemesCurvesPropPred40 T
            (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m)
        · obtain ⟨hI, hB⟩ := schemes_curves_prop_lem_628 T T' g hT hT' matrix_linear_exists_of_mvpoly_poly_lem_80 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574
            (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m)
            (IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) f₁) c
          have h_eq_hyp_3102 := schemes_curves_eq_lem_2248 hinv T (IsSchemesCurvesLePred30 T A)
            (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m hcont
          have hle := schemes_curves_prop_lem_1486 hG hinv n A T T' g hT hT' hdim h_le_hyp_68 h_step_hyp_6248
            h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc
            (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m)
            (IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) f₁) c hI hB
          rcases hle.lt_or_eq with hlt | heq
          · have matrix_eq_zero_lem_168 := schemes_curves_prop_lem_1612 hG hT
              (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m) hcont
            have hempty := schemes_curves_prop_lem_938 hG hinv n A
              T T' g hT hT' hdim h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc
              (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m)
              (IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) f₁) c hI hB
              hlt
            refine ⟨f₁, ?_⟩
            rw [h_eq_hyp_3102]
            exact schemes_curves_prop_lem_1598 hG hinv n A B hspec T T' g hT hT'
              hdim h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc
              (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m)
              (IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) f₁) c hI hB
              (idealDef_144 T
                (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m))
              (T.mult * schemesCurvesDef_656 T
                (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m)) matrix_eq_zero_lem_168 hempty
          · have h_le_hyp_966 : (1 : ℕ) ≤ schemesCurvesDef_656 T
                (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m) := hcont
            have hcont' : IsSchemesCurvesPropPred40 T'
                (IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) f₁) := by
              show (1 : ℕ) ≤ schemesCurvesDef_656 T'
                (IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) f₁)
              exact le_trans h_le_hyp_966 heq.ge
            have h_eq_hyp_2952 := schemes_curves_prop_lem_1040 hG hinv n A T T' g hT hT' hdim
              h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc
              (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m)
              (IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) f₁) c hI hB
              heq
            have h_step_hyp_29378 : T'.mult * schemesCurvesDef_656 T'
                (IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) f₁)
                = T.mult * schemesCurvesDef_656 T
                  (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m) := by
              rw [h_step_hyp_6248, heq]
            refine ⟨f₁ + 1, ?_⟩
            rw [h_eq_hyp_3102, schemes_curves_eq_lem_2248 hinv T' (IsSchemesCurvesLePred30 T' A)
              (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) f₁ hcont']
            refine schemes_curves_prop_lem_960 hG hinv n A B hspec T T' g hT hT'
              hdim h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc
              (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m)
              (IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) f₁) c hI hB
              hcont hcont' heq ?_
            intro h h'
            refine iff_of_false ?_ ?_
            · exact schemes_curves_eq_of_ideal_lem_382 hG T hT A
                (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m) hcont
                (idealDef_144 T
                  (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m))
                (T.mult * schemesCurvesDef_656 T
                  (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m))
                rfl rfl h
            · exact schemes_curves_eq_of_ideal_lem_382 hG T' hT' A
                (IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) f₁) hcont'
                ((idealDef_144 T
                  (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m)).comap
                    c.schemesCurvesDef_12)
                (T.mult * schemesCurvesDef_656 T
                  (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m))
                h_eq_hyp_2952 h_step_hyp_29378 h'
        · refine ⟨f₁, ?_⟩
          rw [schemes_curves_eq_lem_2428 hinv T (IsSchemesCurvesLePred30 T A)
            (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m hcont]
          exact ⟨c⟩
  obtain ⟨f', hn⟩ := key f
  obtain ⟨c⟩ := hn
  exact ⟨f', c, schemes_curves_prop_lem_628 T T' g hT hT' matrix_linear_exists_of_mvpoly_poly_lem_80 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574
    (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) f)
    (IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) f') c⟩

private theorem schemes_curves_mem_lem_416 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs) (σ : T.ArtinGaloisNs56)
    (j : ℕ) (hj : j ≤ σ.toSchemesCurvesNs174.length) (z : ↥(σ.toSchemesCurvesNs174.IsAbsEqPred4 j))
    (hz : z ∈ IsIdealAbsIdealIffPred2 (σ.ideal j) T.mult) :
    (σ.toSchemesCurvesNs174.schemesCurvesDef_52 j).base z ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult := by
  have zmodDef_48 : ∀ l ≤ σ.toSchemesCurvesNs174.length, (T.artinGaloisDef_40 σ l).CoreArithmeticModelNs := by
    intro l hl
    exact hG.val_fld_4510.prop_fld_2056 T hT σ l hl
  have hsub := SchemesCurvesNs590.schemes_curves_subset_lem_16
    (schemes_curves_prop_lem_592 hG.val_fld_4510)
    T σ zmodDef_48 T.mult le_rfl 0 j (Nat.zero_le j) hj
  have h0 : (σ.toSchemesCurvesNs174.ideal_prime_eq_zero_lem (Nat.zero_le j)).base z ∈ IsIdealAbsIdealIffPred2 (σ.ideal 0) T.mult := hsub hz
  rw [σ.matrix_linear_eq_zero_of_mvpoly_poly_lem_48, hinv.schemes_curves_eq_of_ideal_scheme_lem_246 σ.toSchemesCurvesNs174.isoZero T.ideal T.mult] at h0
  have hcomp : (σ.toSchemesCurvesNs174.schemesCurvesDef_52 j).base z
      = (σ.toSchemesCurvesNs174.isoZero.hom).base ((σ.toSchemesCurvesNs174.ideal_prime_eq_zero_lem (Nat.zero_le j)).base z) := by
    rw [SchemesCurvesNs174.schemes_curves_eq_lem_2214]
    simp
  rw [hcomp]
  exact h0

private theorem schemes_curves_nonempty_of_supp_scheme_lem_2 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat g) (h_step_hyp_36044 : SchemesCurvesNs174 X) (sU : SchemesCurvesNs174 Y)
    (hU : sU.length = 0)
    (h_eq_hyp_9708 : ∀ i : ℕ, i < h_step_hyp_36044.length → ∀ z : ↥(h_step_hyp_36044.IsAbsEqPred4 i), z ∈ (h_step_hyp_36044.center i).support →
      ∀ y : ↥Y, g.base y ≠ (h_step_hyp_36044.schemesCurvesDef_52 i).base z) :
    Nonempty (SchemesCurvesNs654 g sU h_step_hyp_36044) := by
  have := matrix_linear_exists_of_mvpoly_poly_lem_80
  refine ⟨SchemesCurvesNs654.schemesCurvesDef_140 (SchemesCurvesNs654.suppSchemeDef_4 g (SchemesCurvesNs430.schemesCurvesDef_538 h_step_hyp_36044) ?_
    (SchemesCurvesNs430.schemesCurvesDef_538 sU) ?_)⟩
  · intro i hi z hz y
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_852 h_step_hyp_36044] at hi
    have h_step_hyp_27034 : (SchemesCurvesNs430.schemesCurvesDef_538 h_step_hyp_36044).proj i = h_step_hyp_36044.schemesCurvesDef_52 i :=
      (SchemesCurvesNs430.abs_eq_lem_860 (SchemesCurvesNs430.schemesCurvesDef_538 h_step_hyp_36044) i).symm.trans
        (SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_924 h_step_hyp_36044 i)
    rw [h_step_hyp_27034]
    exact h_eq_hyp_9708 i hi z hz y
  · exact (SchemesCurvesNs430.schemes_curves_eq_lem_852 sU).trans hU

private theorem schemes_curves_prop_lem_60 {T T' : SchemesCurvesNs932.{u}} (g : T'.scheme ⟶ T.scheme)
    (S₁ S₂ : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (R₁ R₂ : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hS : S₁ = S₂) (hR : R₁ = R₂)
    (hex : ∃ c : SchemesCurvesNs654 g S₁.schemesCurvesDef_138.toSchemesCurvesNs174 R₁.schemesCurvesDef_138.toSchemesCurvesNs174,
      S₁.ideal S₁.length = (R₁.ideal R₁.length).comap c.schemesCurvesDef_12 ∧
      SchemesCurvesNs932.SchemesCurvesNs256 (S₁.boundary S₁.length)
        ((R₁.boundary R₁.length).map fun D => D.comap c.schemesCurvesDef_12)) :
    ∃ c : SchemesCurvesNs654 g S₂.schemesCurvesDef_138.toSchemesCurvesNs174 R₂.schemesCurvesDef_138.toSchemesCurvesNs174,
      S₂.ideal S₂.length = (R₂.ideal R₂.length).comap c.schemesCurvesDef_12 ∧
      SchemesCurvesNs932.SchemesCurvesNs256 (S₂.boundary S₂.length)
        ((R₂.boundary R₂.length).map fun D => D.comap c.schemesCurvesDef_12) := by
  subst hS
  subst hR
  exact hex

private theorem schemes_curves_prop_of_ideal_lem_236 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν)
    (h : SchemesCurvesNs122.SchemesCurvesNs50 (idealDef_128 T s J μ)) :
    SchemesCurvesNs122.SchemesCurvesNs50 (idealDef_128 T s K ν) := by
  subst hJK
  subst hμν
  exact h

private theorem schemes_curves_prop_of_ideal_lem_314 (hinv : IdealSchemeStruct56.{u})
    (T T' : SchemesCurvesNs932.{u})
    (S : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (S' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (f : S'.obj S'.length ⟶ S.obj S.length)
    (J : (S.obj S.length).IdealSheafData) (μ : ℕ)
    (K₁ K₂ : (S'.obj S'.length).IdealSheafData) (ν₁ ν₂ : ℕ)
    (hK : K₁ = K₂) (hν : ν₁ = ν₂)
    (h : SchemesCurvesNs566 f (schemesCurvesDef_546 hinv (idealDef_128 T' S' K₁ ν₁)).toSchemesCurvesNs174
      (schemesCurvesDef_546 hinv (idealDef_128 T S J μ)).toSchemesCurvesNs174) :
    SchemesCurvesNs566 f (schemesCurvesDef_546 hinv (idealDef_128 T' S' K₂ ν₂)).toSchemesCurvesNs174
      (schemesCurvesDef_546 hinv (idealDef_128 T S J μ)).toSchemesCurvesNs174 := by
  subst hK
  subst hν
  exact h

private theorem schemes_curves_prop_lem_1342 (hinv : IdealSchemeStruct56.{u})
    (ideal_iff_lem_88 : SchemesCurvesNs584.{u})
    (n : ℕ) (A : SchemesCurvesNs54.{u}) (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52)
    (S : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (S' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (c : SchemesCurvesNs654 g S'.schemesCurvesDef_138.toSchemesCurvesNs174 S.schemesCurvesDef_138.toSchemesCurvesNs174)
    (h_step_hyp_6248 : T'.mult = T.mult)
    (h_step_hyp_15290 : S'.ideal S'.length = (S.ideal S.length).comap c.schemesCurvesDef_12)
    (h_step_hyp_21440 : SchemesCurvesNs932.SchemesCurvesNs256 (S'.boundary S'.length)
      ((S.boundary S.length).map fun D => D.comap c.schemesCurvesDef_12))
    (h_step_hyp_10968 : SchemesCurvesNs122.SchemesCurvesNs50 (idealDef_128 T S (S.ideal S.length) T.mult))
    (h_step_hyp_24622 : SchemesCurvesNs122.SchemesCurvesNs50
      (idealDef_128 T' S' (S'.ideal S'.length) T'.mult)) :
    SchemesCurvesNs566 c.schemesCurvesDef_12
      (schemesCurvesDef_546 hinv (idealDef_128 T' S' (S'.ideal S'.length) T'.mult)).toSchemesCurvesNs174
      (schemesCurvesDef_546 hinv (idealDef_128 T S (S.ideal S.length) T.mult)).toSchemesCurvesNs174 := by
  have h_step_hyp_34806 := SchemesCurvesNs584.schemes_curves_le_lem_410 ideal_iff_lem_88 T hT S
  have h_eq_hyp_3272 := SchemesCurvesNs584.schemes_curves_prop_lem_990 ideal_iff_lem_88 T hT S
  have h_step_hyp_49088 : SchemesCurvesNs122.SchemesCurvesNs50
      (idealDef_128 T' S' ((S.ideal S.length).comap c.schemesCurvesDef_12) T.mult) :=
    schemes_curves_prop_of_ideal_lem_236 T' S' (S'.ideal S'.length)
      ((S.ideal S.length).comap c.schemesCurvesDef_12) T'.mult T.mult h_step_hyp_15290 h_step_hyp_6248 h_step_hyp_24622
  have h_eq_hyp_1326 := hbc.val_fld_2688 (SchemesCurvesNs654.schemesCurvesDef_354 g S S' c h_step_hyp_34806 h_eq_hyp_3272) h_step_hyp_10968
    (S'.boundary S'.length) h_step_hyp_21440.symm h_step_hyp_49088
  exact schemes_curves_prop_of_ideal_lem_314 hinv T T' S S' c.schemesCurvesDef_12 (S.ideal S.length)
    T.mult ((S.ideal S.length).comap c.schemesCurvesDef_12) (S'.ideal S'.length) T.mult T'.mult h_step_hyp_15290.symm
    h_step_hyp_6248.symm h_eq_hyp_1326

private theorem schemes_curves_prop_lem_772 (hG : SchemesCurvesNs656.{u})
    (hinv : IdealSchemeStruct56.{u}) (n : ℕ)
    (A B : SchemesCurvesNs54.{u}) (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (hT' : T'.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (h_le_hyp_68 : T'.dim ≤ n)
    (h_step_hyp_6248 : T'.mult = T.mult) (h_ideal_norm_ideal_le_hyp_10 : T'.ideal = T.ideal.comap g)
    (h_step_hyp_21574 : SchemesCurvesNs932.SchemesCurvesNs256 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52) :
    SchemesCurvesNs566 g (schemesCurvesDef_516 hinv T' (IsSchemesCurvesLePred30 T' A)).toSchemesCurvesNs174
      (schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).toSchemesCurvesNs174 := by
  classical
  by_cases hemp : IsIdealAbsIdealIffPred2 T'.ideal T'.mult = ∅
  · have hU : (schemesCurvesDef_516 hinv T' (IsSchemesCurvesLePred30 T' A)).toSchemesCurvesNs174.length = 0 :=
      schemes_curves_eq_zero_lem_34 hinv T' A hemp
    have h_eq_hyp_9708 : ∀ i : ℕ, i < (schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).toSchemesCurvesNs174.length →
        ∀ z : ↥((schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).toSchemesCurvesNs174.IsAbsEqPred4 i),
          z ∈ ((schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).toSchemesCurvesNs174.center i).support →
          ∀ y : ↥T'.scheme,
            g.base y ≠ ((schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).toSchemesCurvesNs174.schemesCurvesDef_52 i).base z := by
      intro i hi z hz y hcon
      have hz' : z ∈ IsIdealAbsIdealIffPred2 ((schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).ideal i) T.mult :=
        (schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).prop_fld_1038 i hi hz
      have h_eq_hyp_322 := schemes_curves_mem_lem_416 hG hinv T hT (schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)) i
        (le_of_lt hi) z hz'
      rw [← hcon] at h_eq_hyp_322
      have h_eq_hyp_5630 := schemes_curves_eq_of_ideal_scheme_lem_838 hinv A n T hT g T'.base T'.schemesCurvesDef_52 hbc T.ideal y
      have hmem : y ∈ IsIdealAbsIdealIffPred2 T'.ideal T'.mult := by
        rw [schemes_curves_iff_of_ideal_lem_38, h_ideal_norm_ideal_le_hyp_10, h_step_hyp_6248, h_eq_hyp_5630]
        exact (schemes_curves_iff_of_ideal_lem_38 T.ideal T.mult (g.base y)).1 h_eq_hyp_322
      rw [hemp] at hmem
      simp only [Set.mem_empty_iff_false] at hmem
    obtain ⟨cc⟩ := schemes_curves_nonempty_of_supp_scheme_lem_2 g hbc.flat
      (schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).toSchemesCurvesNs174
      (schemesCurvesDef_516 hinv T' (IsSchemesCurvesLePred30 T' A)).toSchemesCurvesNs174 hU h_eq_hyp_9708
    exact cc.schemes_curves_prop_lem_64
  · have h_eq_hyp_780 : (IsIdealAbsIdealIffPred2 T'.ideal T'.mult).Nonempty := Set.nonempty_iff_ne_empty.2 hemp
    have h_ne_zero_hyp_318 : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty := by
      rcases Set.eq_empty_or_nonempty (IsIdealAbsIdealIffPred2 T.ideal T.mult) with h | h
      · exfalso
        apply hemp
        rw [h_ideal_norm_ideal_le_hyp_10, h_step_hyp_6248]
        exact schemes_curves_eq_of_scheme_lem_258 hinv A n T hT g T'.base T'.schemesCurvesDef_52 hbc h
      · exact h
    obtain ⟨f', hc⟩ := schemes_curves_prop_lem_1460 hG hinv n A B hspec T T' g hT hT'
      hdim h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc (schemesCurvesDef_656 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) + 1)
    have h_not_hyp_52 : ¬ IsSchemesCurvesPropPred40 T
        (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A))
          (schemesCurvesDef_656 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) + 1)) := by
      rw [← schemes_curves_eq_lem_3908 hinv T (IsSchemesCurvesLePred30 T A)]
      exact schemes_curves_not_lem hG hinv hspec hT hdim
    have h_not_hyp_2 : ¬ IsSchemesCurvesPropPred40 T'
        (IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) f') := by
      obtain ⟨c0, h1, h2⟩ := hc
      intro hcont
      exact h_not_hyp_52 (schemes_curves_prop_lem_62 hG hinv n A T T' g hT hT' hdim h_le_hyp_68 h_step_hyp_6248
        h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc _ _ c0 h1 h2 hcont)
    have h_not_hyp_82 : ¬ IsSchemesCurvesPropPred40 T'
        (IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A))
          (schemesCurvesDef_656 T' (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) + 1)) := by
      rw [← schemes_curves_eq_lem_3908 hinv T' (IsSchemesCurvesLePred30 T' A)]
      exact schemes_curves_not_lem hG hinv hspec hT' h_le_hyp_68
    have h_step_hyp_45134 : IsAbsLePred198 hinv T' (IsSchemesCurvesLePred30 T' A) (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) f'
        = schemesCurvesDef_706 hinv T' (IsSchemesCurvesLePred30 T' A) := by
      rw [schemes_curves_eq_lem_3908 hinv T' (IsSchemesCurvesLePred30 T' A)]
      rcases le_total f' (schemesCurvesDef_656 T' (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) + 1) with h | h
      · exact (schemes_curves_le_lem_112 hinv T' (IsSchemesCurvesLePred30 T' A)
          (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) f' h_not_hyp_2 _ h).symm
      · exact schemes_curves_le_lem_112 hinv T' (IsSchemesCurvesLePred30 T' A)
          (schemesCurvesDef_298 hinv T' (IsSchemesCurvesLePred30 T' A)) _ h_not_hyp_82 f' h
    obtain ⟨c, h_step_hyp_15290, h_step_hyp_21440⟩ := schemes_curves_prop_lem_60 g _ _ _ _ h_step_hyp_45134
      (schemes_curves_eq_lem_3908 hinv T (IsSchemesCurvesLePred30 T A)).symm hc
    have h_step_hyp_10968 : SchemesCurvesNs122.SchemesCurvesNs50
        (idealDef_128 T (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A))
          ((schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).ideal (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).length) T.mult) :=
      schemes_curves_prop_lem_1542 hG hinv hspec hT hdim
    have h_step_hyp_24622 : SchemesCurvesNs122.SchemesCurvesNs50
        (idealDef_128 T' (schemesCurvesDef_706 hinv T' (IsSchemesCurvesLePred30 T' A))
          ((schemesCurvesDef_706 hinv T' (IsSchemesCurvesLePred30 T' A)).ideal
            (schemesCurvesDef_706 hinv T' (IsSchemesCurvesLePred30 T' A)).length) T'.mult) :=
      schemes_curves_prop_lem_1542 hG hinv hspec hT' h_le_hyp_68
    have hIP := schemes_curves_prop_lem_1342 hinv hG.val_fld_4510 n A
      T T' g hT hbc (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)) (schemesCurvesDef_706 hinv T' (IsSchemesCurvesLePred30 T' A)) c h_step_hyp_6248
      h_step_hyp_15290 h_step_hyp_21440 h_step_hyp_10968 h_step_hyp_24622
    obtain ⟨cc⟩ := hIP.schemes_curves_nonempty_of_scheme_lem_2
    rw [schemes_curves_eq_lem_1552 hinv T (IsSchemesCurvesLePred30 T A) h_ne_zero_hyp_318, schemes_curves_eq_lem_1552 hinv T' (IsSchemesCurvesLePred30 T' A) h_eq_hyp_780,
      schemes_curves_eq_lem_62 hinv T A, schemes_curves_eq_lem_62 hinv T' A]
    exact schemes_curves_prop_of_ideal_scheme_lem_300 g (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)) (schemesCurvesDef_698 hinv T A)
      (schemesCurvesDef_706 hinv T' (IsSchemesCurvesLePred30 T' A)) (schemesCurvesDef_698 hinv T' A) hinv c
      (SchemesCurvesNs654.toData2 cc)

theorem schemes_curves_prop_of_ideal_scheme_lem_376 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u}) (n : ℕ)
    (A B : SchemesCurvesNs54.{u}) (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n)
    {Y : Scheme.{u}} (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 E' (T.boundary.map fun D => D.comap g))
    (hT' : (SchemesCurvesNs932.mk k' Y q (T.ideal.comap g) T.mult E').CoreArithmeticModelNs)
    (h_le_hyp_68 : (SchemesCurvesNs932.mk k' Y q (T.ideal.comap g) T.mult E').dim ≤ n)
    (hbc : SchemeStruct62 hinv A n T g k' q) :
    SchemesCurvesNs566 g
      (schemesCurvesDef_516 hinv (SchemesCurvesNs932.mk k' Y q (T.ideal.comap g) T.mult E')
        (IsSchemesCurvesLePred30 (SchemesCurvesNs932.mk k' Y q (T.ideal.comap g) T.mult E') A)).toSchemesCurvesNs174
      (schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).toSchemesCurvesNs174 :=
  schemes_curves_prop_lem_772 hG hinv n A B hspec T
    (SchemesCurvesNs932.mk k' Y q (T.ideal.comap g) T.mult E') g hT hT' hdim h_le_hyp_68 rfl rfl hE hbc

theorem schemes_curves_prop_of_ideal_scheme_lem_468 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (n : ℕ) (A B : SchemesCurvesNs54.{u}) (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n)
    {Y : Scheme.{u}} (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 E' (T.boundary.map fun D => D.comap g))
    (hT' : ((T.schemeDef_92 Y k' q g).idealDef_138 E').CoreArithmeticModelNs)
    (h_le_hyp_68 : ((T.schemeDef_92 Y k' q g).idealDef_138 E').dim ≤ n)
    (hbc : SchemeStruct62 hinv A n T g k' q) :
    SchemesCurvesNs566 g
      (schemesCurvesDef_516 hinv ((T.schemeDef_92 Y k' q g).idealDef_138 E')
        (IsSchemesCurvesLePred30 ((T.schemeDef_92 Y k' q g).idealDef_138 E') A)).toSchemesCurvesNs174
      (schemesCurvesDef_516 hinv T (IsSchemesCurvesLePred30 T A)).toSchemesCurvesNs174 := by
  have val_fld_6406 : (SchemesCurvesNs932.mk k' Y q (T.ideal.comap g) T.mult E').CoreArithmeticModelNs := hT'
  have h_le_hyp_4380 : (SchemesCurvesNs932.mk k' Y q (T.ideal.comap g) T.mult E').dim ≤ n := h_le_hyp_68
  exact schemes_curves_prop_of_ideal_scheme_lem_376 hG hinv n A B hspec T hT hdim k' q g E' hE val_fld_6406 h_le_hyp_4380 hbc

end SchemesCurvesNs936

end
