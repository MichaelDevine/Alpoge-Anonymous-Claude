import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart12
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936TailSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeEq
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal20
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs462
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves166
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves772
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves284
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart79
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart9
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def SchemesCurvesNs654.idealSchemeDef_32 {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')} (g : Y ⟶ X)
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    {I' : Y.IdealSheafData} {m' : ℕ} {E' : List Y.IdealSheafData}
    {s₁ s₂ : SchemesCurvesDataNs q I' m' E'} {t₁ t₂ : SchemesCurvesDataNs p I m E}
    (hs : s₁ = s₂) (ht : t₁ = t₂)
    (c : SchemesCurvesNs654 g s₁.schemesCurvesDef_138.toSchemesCurvesNs174 t₁.schemesCurvesDef_138.toSchemesCurvesNs174) :
    SchemesCurvesNs654 g s₂.schemesCurvesDef_138.toSchemesCurvesNs174 t₂.schemesCurvesDef_138.toSchemesCurvesNs174 := by
  subst hs
  subst ht
  exact c

noncomputable abbrev SchemesCurvesNs932.idealSchemeDef_14 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData) : SchemesCurvesNs932.{u} :=
  (T.schemeDef_92 Y k' q g).idealDef_138 E'

private theorem schemes_curves_not_of_ideal_supp_lem {X : Scheme.{u}} (y : ↥X)
    (h : y ∈ (⊤ : X.IdealSheafData).support) : False := by
  have hb : (⊤ : X.IdealSheafData).support = ⊥ :=
    (Scheme.IdealSheafData.support_eq_bot_iff _).mpr rfl
  rw [hb] at h
  have h' : y ∈ ((⊥ : TopologicalSpace.Closeds ↥X) : Set ↥X) := h
  rw [TopologicalSpace.Closeds.coe_bot] at h'
  simp at h'

private theorem schemes_curves_not_of_ideal_supp_lem_10 {A B : Scheme.{u}} (u : B ⟶ A)
    (I : A.IdealSheafData) (htop : I.comap u = ⊤) (y : ↥B) (hz : u.base y ∈ I.support) : False := by
  have hmem : y ∈ (I.comap u).support := Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr hz
  rw [htop] at hmem
  exact schemes_curves_not_of_ideal_supp_lem y hmem

private theorem schemes_curves_prop_of_scheme_lem_292 {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Flat φ] {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (c : SchemesCurvesNs654 φ s' s) : AlgebraicGeometry.Flat c.schemesCurvesDef_12 :=
  MorphismProperty.of_isPullback c.schemes_curves_prop_lem_648.flip inferInstance

private theorem schemes_curves_le_of_ideal_scheme_lem_30 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hX : AlgebraicGeometry.IsNoetherian X) (d : SchemesCurvesDataNs p I m E) :
    ∀ i ≤ d.length, AlgebraicGeometry.IsNoetherian (d.obj i) := by
  have : AlgebraicGeometry.IsNoetherian X := hX
  intro i
  induction i with
  | zero =>
      intro _
      exact schemes_curves_prop_of_scheme_lem_420 d.toSchemesCurvesNs430.isoZero.symm
  | succ n ih =>
      intro hn
      have : AlgebraicGeometry.IsNoetherian (d.obj n) := ih (le_of_lt hn)
      exact schemes_curves_prop_of_ideal_scheme_lem_56 (d.toSchemesCurvesNs430.prop_fld_1030 n hn)

private theorem schemes_curves_ne_of_ideal_scheme_lem_4 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesDataNs p I m E) (h : SchemesCurvesDataNs.IsIdealSuppExistsPred s) : s.idealDef_252 ≠ ⊤ := h.1

private theorem schemes_curves_eq_zero_lem_174 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u}) :
    (schemesCurvesDef_102 hinv T 0).length = 0 := schemes_curves_eq_zero_of_ideal_scheme_lem_2 _ _ _ _

private theorem schemes_curves_nonempty_of_scheme_lem_6 {A B : Scheme.{u}} (φ : B ⟶ A)
    (t : SchemesCurvesNs430 A) (t' : SchemesCurvesNs430 B) (ht : t.length = 1) (ht' : t'.length = 1)
    (ψ : t'.obj 0 ⟶ t.obj 0)
    (hψ : t'.isoZero.hom ≫ φ ≫ t.isoZero.inv = ψ) (matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat ψ)
    (prop_fld_860 : t'.center 0 = (t.center 0).comap ψ) (coeff_ne_zero_of_val_lem : t'.center 0 ≠ ⊤) :
    Nonempty (SchemesCurvesNs654 φ t'.schemesCurvesDef_28 t.schemesCurvesDef_28) := by
  have := matrix_linear_exists_of_mvpoly_poly_lem_80
  have hlt : (0 : ℕ) < t.length := by rw [ht]; omega
  have hlt' : (0 : ℕ) < t'.length := by rw [ht']; omega
  have hB : SchemesCurvesNs742 (t.map 0) (t.center 0) := t.prop_fld_1030 0 hlt
  have hB' : SchemesCurvesNs742 (t'.map 0) ((t.center 0).comap ψ) := by
    have h := t'.prop_fld_1030 0 hlt'
    rwa [prop_fld_860] at h
  obtain ⟨qq, -, h_step_hyp_62604⟩ := hB.schemes_curves_eq_of_ideal_scheme_lem_642 ψ hB'
  refine ⟨SchemesCurvesNs654.schemeDef_150 φ t t' ht ht' qq ?_ ?_ coeff_ne_zero_of_val_lem⟩
  · rw [hψ]
    exact h_step_hyp_62604
  · rw [hψ]
    exact prop_fld_860

private theorem schemes_curves_prop_of_ideal_scheme_lem_162 {k₁ k₂ : Type u}
    [Field k₁] [Field k₂] {X₁ X₂ : Scheme.{u}}
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {I₁ : X₁.IdealSheafData} {m₁ : ℕ}
    {E₁ : List X₁.IdealSheafData} {p₂ : X₂ ⟶ Spec (CommRingCat.of k₂)} {I₂ : X₂.IdealSheafData}
    {m₂ : ℕ} {E₂ : List X₂.IdealSheafData} (g : X₂ ⟶ X₁) (hg : AlgebraicGeometry.Flat g)
    (hinv : IdealSchemeStruct56.{u}) (S : SchemesCurvesDataNs p₁ I₁ m₁ E₁)
    (S' : SchemesCurvesDataNs p₂ I₂ m₂ E₂) (hS : SchemesCurvesDataNs.IsIdealSuppExistsPred S)
    (c : SchemesCurvesNs654 g S'.schemesCurvesDef_28 S.schemesCurvesDef_28)
    (htop : (S.idealDef_252).comap c.schemesCurvesDef_12 = ⊤) :
    Nonempty (SchemesCurvesNs654 g S'.schemesCurvesDef_28 (SchemesCurvesDataNs.schemesCurvesDef_224 hinv S).schemesCurvesDef_28) := by
  have := hg
  have : AlgebraicGeometry.Flat c.schemesCurvesDef_12 := schemes_curves_prop_of_scheme_lem_292 c
  have h_eq_hyp_9708 : ∀ i : ℕ, i < (S.schemesCurvesDef_772 hS).toSchemesCurvesNs430.length →
      ∀ z : ↥((S.schemesCurvesDef_772 hS).toSchemesCurvesNs430.obj i),
        z ∈ ((S.schemesCurvesDef_772 hS).toSchemesCurvesNs430.center i).support →
        ∀ y : ↥(S'.obj S'.length),
          c.schemesCurvesDef_12.base y ≠ ((S.schemesCurvesDef_772 hS).toSchemesCurvesNs430.proj i).base z := by
    intro i hi z hz y heq
    have hlen : (S.schemesCurvesDef_772 hS).toSchemesCurvesNs430.length = 1 :=
      SchemesCurvesDataNs.schemes_curves_eq_lem_1378 ..
    have matrix_linear_eq_zero_lem_1390 : i = 0 := by omega
    subst matrix_linear_eq_zero_lem_1390
    have h_eq_hyp_7932 : ((S.schemesCurvesDef_772 hS).toSchemesCurvesNs430.proj 0).base z ∈ S.idealDef_252.support := hz
    have hz2 : c.schemesCurvesDef_12.base y ∈ S.idealDef_252.support := by
      rw [heq]
      exact h_eq_hyp_7932
    exact schemes_curves_not_of_ideal_supp_lem_10 c.schemesCurvesDef_12 S.idealDef_252 htop y hz2
  have h_step_hyp_4904 : (idealSchemeDef_94 (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toSchemesCurvesNs430.length = 0 := schemes_curves_eq_zero_of_ideal_scheme_lem_2 _ _ _ _
  have e := SchemesCurvesNs654.suppSchemeDef_4 c.schemesCurvesDef_12 (S.schemesCurvesDef_772 hS).toSchemesCurvesNs430 h_eq_hyp_9708
    (idealSchemeDef_94 (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toSchemesCurvesNs430 h_step_hyp_4904
  have c2 := SchemesCurvesNs654.schemesCurvesDef_40 S.toSchemesCurvesNs430 (S.schemesCurvesDef_772 hS).toSchemesCurvesNs430
    S'.toSchemesCurvesNs430
    (idealSchemeDef_94 (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toSchemesCurvesNs430 c e
  refine ⟨?_⟩
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_936 hinv S hS, SchemesCurvesDataNs.schemes_curves_eq_lem_806]
  exact SchemesCurvesNs654.schemeDef_264 g S'.toSchemesCurvesNs430
    (S.schemesCurvesDef_854 (S.schemesCurvesDef_772 hS)).schemesCurvesDef_28
    (idealSchemeDef_94 (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toSchemesCurvesNs430 h_step_hyp_4904 c2

private theorem schemes_curves_prop_of_ideal_scheme_lem_16 {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    {X₁ X₂ : Scheme.{u}}
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {I₁ : X₁.IdealSheafData} {m₁ : ℕ}
    {E₁ : List X₁.IdealSheafData} {p₂ : X₂ ⟶ Spec (CommRingCat.of k₂)} {I₂ : X₂.IdealSheafData}
    {m₂ : ℕ} {E₂ : List X₂.IdealSheafData} (g : X₂ ⟶ X₁) (hg : AlgebraicGeometry.Flat g)
    (hinv : IdealSchemeStruct56.{u}) (S : SchemesCurvesDataNs p₁ I₁ m₁ E₁)
    (S' : SchemesCurvesDataNs p₂ I₂ m₂ E₂) (hS : SchemesCurvesDataNs.IsIdealSuppExistsPred S)
    (hS' : SchemesCurvesDataNs.IsIdealSuppExistsPred S') (c : SchemesCurvesNs654 g S'.schemesCurvesDef_28 S.schemesCurvesDef_28)
    (prop_fld_860 : S'.idealDef_252 = (S.idealDef_252).comap c.schemesCurvesDef_12) :
    Nonempty (SchemesCurvesNs654 g (SchemesCurvesDataNs.schemesCurvesDef_224 hinv S').schemesCurvesDef_28
      (SchemesCurvesDataNs.schemesCurvesDef_224 hinv S).schemesCurvesDef_28) := by
  have := hg
  have : AlgebraicGeometry.Flat c.schemesCurvesDef_12 := schemes_curves_prop_of_scheme_lem_292 c
  have h1 : (S'.schemesCurvesDef_772 hS').toSchemesCurvesNs430.isoZero.hom ≫ c.schemesCurvesDef_12 ≫
      (S.schemesCurvesDef_772 hS).toSchemesCurvesNs430.isoZero.inv
      = c.schemesCurvesDef_12 ≫ (S.schemesCurvesDef_772 hS).toSchemesCurvesNs430.isoZero.inv :=
    Category.id_comp _
  have h2 : c.schemesCurvesDef_12 ≫ (S.schemesCurvesDef_772 hS).toSchemesCurvesNs430.isoZero.inv = c.schemesCurvesDef_12 :=
    Category.comp_id _
  have hconj : (S'.schemesCurvesDef_772 hS').toSchemesCurvesNs430.isoZero.hom ≫ c.schemesCurvesDef_12 ≫
      (S.schemesCurvesDef_772 hS).toSchemesCurvesNs430.isoZero.inv = c.schemesCurvesDef_12 := h1.trans h2
  obtain ⟨e⟩ := schemes_curves_nonempty_of_scheme_lem_6 c.schemesCurvesDef_12
    (S.schemesCurvesDef_772 hS).toSchemesCurvesNs430
    (S'.schemesCurvesDef_772 hS').toSchemesCurvesNs430 (SchemesCurvesDataNs.schemes_curves_eq_lem_1378 ..)
    (SchemesCurvesDataNs.schemes_curves_eq_lem_1378 ..) c.schemesCurvesDef_12 hconj
    (schemes_curves_prop_of_scheme_lem_292 c) prop_fld_860 (schemes_curves_ne_of_ideal_scheme_lem_4 S' hS')
  refine ⟨?_⟩
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_936 hinv S hS,
    SchemesCurvesDataNs.schemes_curves_eq_lem_936 hinv S' hS',
    SchemesCurvesDataNs.schemes_curves_eq_lem_806, SchemesCurvesDataNs.schemes_curves_eq_lem_806]
  exact SchemesCurvesNs654.schemesCurvesDef_40 S.toSchemesCurvesNs430 (S.schemesCurvesDef_772 hS).toSchemesCurvesNs430
    S'.toSchemesCurvesNs430 (S'.schemesCurvesDef_772 hS').toSchemesCurvesNs430 c e

private theorem schemes_curves_prop_of_ideal_scheme_lem_202 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    (MatrixLinearNs1736 : SchemesCurvesNs932.{u})
    (h_scheme_hyp_6 : Scheme.{u}) (k' : Type u) [h_step_hyp_15310 : Field k'] (matrix_linear_exists_lem_1350 : h_scheme_hyp_6 ⟶ Spec (CommRingCat.of k'))
    (φ : h_scheme_hyp_6 ⟶ MatrixLinearNs1736.scheme) (hφ : AlgebraicGeometry.Flat φ)
    (I' : h_scheme_hyp_6.IdealSheafData) (E2 : List h_scheme_hyp_6.IdealSheafData)
    (h_eq_hyp_5220 : SchemesCurvesNs122.SchemesCurvesNs50 MatrixLinearNs1736)
    (h_step_hyp_1460 : SchemesCurvesNs122.SchemesCurvesNs50 (@SchemesCurvesNs932.mk k' h_step_hyp_15310 h_scheme_hyp_6 matrix_linear_exists_lem_1350 I' MatrixLinearNs1736.mult E2))
    (hI' : I' = MatrixLinearNs1736.ideal.comap φ)
    (val_fld_1674 : SchemesCurvesNs932.SchemesCurvesNs256 E2 (MatrixLinearNs1736.boundary.map fun D => D.comap φ))
    (h_step_hyp_30398 : ∀ (A : MatrixLinearNs1736.scheme.IdealSheafData) (y : ↥h_scheme_hyp_6),
      idealIdealDef_62 (A.comap φ) y = idealIdealDef_62 A (φ y)) :
    (IsIdealAbsIdealExistsPred12 I' MatrixLinearNs1736.mult E2 ≠ 0 → IsIdealAbsIdealExistsPred12 MatrixLinearNs1736.ideal MatrixLinearNs1736.mult MatrixLinearNs1736.boundary ≠ 0) ∧
      (IsIdealAbsIdealExistsPred12 MatrixLinearNs1736.ideal MatrixLinearNs1736.mult MatrixLinearNs1736.boundary ≠ 0 →
        ((idealSchemeIdealDef_12 MatrixLinearNs1736.ideal MatrixLinearNs1736.mult MatrixLinearNs1736.boundary).comap φ = ⊤ ∨
          (IsIdealAbsIdealExistsPred12 I' MatrixLinearNs1736.mult E2 ≠ 0 ∧
            idealSchemeIdealDef_12 I' MatrixLinearNs1736.mult E2 = (idealSchemeIdealDef_12 MatrixLinearNs1736.ideal MatrixLinearNs1736.mult MatrixLinearNs1736.boundary).comap φ))) := by
  classical
  have := hφ
  subst hI'
  have h_step_hyp_24992 : (@SchemesCurvesNs932.mk k' h_step_hyp_15310 h_scheme_hyp_6 matrix_linear_exists_lem_1350 (MatrixLinearNs1736.ideal.comap φ) MatrixLinearNs1736.mult E2).idealDef_138
      (MatrixLinearNs1736.boundary.map fun D => D.comap φ) = MatrixLinearNs1736.schemeDef_92 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ :=
    SchemesCurvesNs932.tendsto_abs_iff_lem h_scheme_hyp_6 MatrixLinearNs1736.mult rfl rfl rfl
  have h_step_hyp_50540 : SchemesCurvesNs122.SchemesCurvesNs50 (MatrixLinearNs1736.schemeDef_92 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ) := by
    rw [← h_step_hyp_24992]
    exact SchemesCurvesNs122.schemes_curves_prop_of_ideal_lem_2 h_step_hyp_854 _ h_step_hyp_1460 _ val_fld_1674
  have hP : SchemesCurvesNs122.SchemesCurvesNs648 MatrixLinearNs1736 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ :=
    SchemesCurvesNs122.SchemesCurvesNs648.schemes_curves_prop_of_ideal_scheme_lem_6 h_step_hyp_854 MatrixLinearNs1736 h_eq_hyp_5220.valid h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ h_step_hyp_50540.valid h_step_hyp_30398
  have artin_galois_exists_of_submodule_matrix_lem : IsIdealAbsIdealExistsPred12 (MatrixLinearNs1736.schemeDef_92 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ).ideal (MatrixLinearNs1736.schemeDef_92 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ).mult
      (MatrixLinearNs1736.schemeDef_92 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ).boundary = IsIdealAbsIdealExistsPred12 (MatrixLinearNs1736.ideal.comap φ) MatrixLinearNs1736.mult E2 :=
    (SchemesCurvesNs122.schemes_curves_eq_of_ideal_scheme_lem_742 (MatrixLinearNs1736.ideal.comap φ) MatrixLinearNs1736.mult val_fld_1674).symm
  have h_step_hyp_47242 : idealSchemeIdealDef_12 (MatrixLinearNs1736.schemeDef_92 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ).ideal (MatrixLinearNs1736.schemeDef_92 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ).mult
      (MatrixLinearNs1736.schemeDef_92 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ).boundary = idealSchemeIdealDef_12 (MatrixLinearNs1736.ideal.comap φ) MatrixLinearNs1736.mult E2 :=
    (SchemesCurvesNs122.schemes_curves_eq_of_ideal_scheme_lem_140 (MatrixLinearNs1736.ideal.comap φ) MatrixLinearNs1736.mult val_fld_1674).symm
  refine ⟨?_, ?_⟩
  · intro coeff_ne_zero_of_val_lem
    have hne' : IsIdealAbsIdealExistsPred12 (MatrixLinearNs1736.schemeDef_92 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ).ideal (MatrixLinearNs1736.schemeDef_92 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ).mult
        (MatrixLinearNs1736.schemeDef_92 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ).boundary ≠ 0 := by
      rw [artin_galois_exists_of_submodule_matrix_lem]
      exact coeff_ne_zero_of_val_lem
    exact (SchemesCurvesNs122.schemes_curves_ne_zero_of_scheme_lem h_step_hyp_854 MatrixLinearNs1736 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ h_eq_hyp_5220 h_step_hyp_50540 hP hne').1
  · intro h0
    by_cases hz : IsIdealAbsIdealExistsPred12 (MatrixLinearNs1736.schemeDef_92 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ).ideal (MatrixLinearNs1736.schemeDef_92 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ).mult
        (MatrixLinearNs1736.schemeDef_92 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ).boundary = 0
    · exact Or.inl (SchemesCurvesNs122.schemes_curves_prop_of_scheme_lem_34 h_step_hyp_854 MatrixLinearNs1736 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ h_eq_hyp_5220 h_step_hyp_50540 hP h0
        (Or.inl hz))
    · have hle := (SchemesCurvesNs122.schemes_curves_eq_zero_of_scheme_lem_18 h_step_hyp_854 MatrixLinearNs1736 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ h_eq_hyp_5220 h_step_hyp_50540
        hP).resolve_left hz
      rw [SchemesCurvesNs122.schemes_curves_iff_of_ideal_scheme_lem_8] at hle
      rcases hle with hlt | ⟨hm, hx, hs⟩
      · exact Or.inl (SchemesCurvesNs122.schemes_curves_prop_of_scheme_lem_34 h_step_hyp_854 MatrixLinearNs1736 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ h_eq_hyp_5220 h_step_hyp_50540 hP h0
          (Or.inr hlt))
      · refine Or.inr ⟨?_, ?_⟩
        · rw [← artin_galois_exists_of_submodule_matrix_lem]
          exact hz
        · rw [← h_step_hyp_47242]
          exact SchemesCurvesNs122.schemes_curves_prop_of_scheme_lem_402 h_step_hyp_854 MatrixLinearNs1736 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ h_eq_hyp_5220 h_step_hyp_50540 hP
            hm.symm hx.symm
            (SchemesCurvesNs122.schemes_curves_eq_of_scheme_lem_744 MatrixLinearNs1736 h_scheme_hyp_6 k' matrix_linear_exists_lem_1350 φ hs)

private theorem schemes_curves_prop_of_ideal_scheme_lem_64
    (h_step_hyp_854 : SchemesCurvesNs584.{u}) (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hg : AlgebraicGeometry.Flat g) (E' : List Y.IdealSheafData)
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 E' (T.boundary.map fun D => D.comap g))
    (hT' : SchemesCurvesNs122.SchemesCurvesNs50 (T.idealSchemeDef_14 Y k' q g E'))
    (h_step_hyp_30152 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.schemesCurvesDef_52 = pB →
      ∀ (MatrixLinearNs1146 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@SchemesCurvesNs932.mk T.base T.instField B pB MatrixLinearNs1146 T.mult EB).CoreArithmeticModelNs →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), idealIdealDef_62 (A.comap a) z = idealIdealDef_62 A (a z))
    (S : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (S' : SchemesCurvesDataNs (T.idealSchemeDef_14 Y k' q g E').schemesCurvesDef_52
      (T.idealSchemeDef_14 Y k' q g E').ideal (T.idealSchemeDef_14 Y k' q g E').mult
      (T.idealSchemeDef_14 Y k' q g E').boundary)
    (h_eq_hyp_5220 : SchemesCurvesNs122.SchemesCurvesNs50 (schemesCurvesDef_166 T S))
    (h_step_hyp_1460 : SchemesCurvesNs122.SchemesCurvesNs50
      (schemesCurvesDef_166 (T.idealSchemeDef_14 Y k' q g E') S'))
    (c : SchemesCurvesNs654 g S'.schemesCurvesDef_28 S.schemesCurvesDef_28) :
    (SchemesCurvesDataNs.IsIdealSuppExistsPred S' →
        IsIdealAbsIdealExistsPred12 (schemesCurvesDef_166 T S).ideal (schemesCurvesDef_166 T S).mult
          (schemesCurvesDef_166 T S).boundary ≠ 0) ∧
      (SchemesCurvesDataNs.IsIdealSuppExistsPred S →
        Nonempty (SchemesCurvesNs654 g S'.schemesCurvesDef_28
            (SchemesCurvesDataNs.schemesCurvesDef_224 hinv S).schemesCurvesDef_28) ∨
          (SchemesCurvesDataNs.IsIdealSuppExistsPred S' ∧
            Nonempty (SchemesCurvesNs654 g
              (SchemesCurvesDataNs.schemesCurvesDef_224 hinv S').schemesCurvesDef_28
              (SchemesCurvesDataNs.schemesCurvesDef_224 hinv S).schemesCurvesDef_28))) := by
  classical
  have h_eq_hyp_1302 : AlgebraicGeometry.Flat g := hg
  have h_eq_hyp_1898 : @AlgebraicGeometry.Flat (T.idealSchemeDef_14 Y k' q g E').scheme T.scheme g := hg
  have hflt : AlgebraicGeometry.Flat c.schemesCurvesDef_12 := schemes_curves_prop_of_scheme_lem_292 c
  have hN : ∀ i : ℕ, i ≤ S.length → AlgebraicGeometry.IsNoetherian (S.obj i) :=
    schemes_curves_le_of_ideal_scheme_lem_30 hT.valid.schemes_curves_eq_lem_40 S
  have hN' : ∀ i : ℕ, i ≤ S'.length → AlgebraicGeometry.IsNoetherian (S'.obj i) :=
    schemes_curves_le_of_ideal_scheme_lem_30 hT'.valid.schemes_curves_eq_lem_40 S'
  obtain ⟨h_step_hyp_8200, h_step_hyp_52156⟩ := SchemesCurvesNs654.schemes_curves_prop_of_ideal_scheme_lem_326 S S' c rfl hE hN hN'
  have hsq : IsPullback c.schemesCurvesDef_12 (S'.proj S'.length) (S.proj S.length) g := by
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3462 S S.length,
      SchemesCurvesDataNs.schemes_curves_eq_lem_3462 S' S'.length]
    exact c.schemes_curves_prop_lem_648
  have h_step_hyp_30398 : ∀ (A : (S.obj S.length).IdealSheafData) (y : ↥(S'.obj S'.length)),
      idealIdealDef_62 (A.comap c.schemesCurvesDef_12) y = idealIdealDef_62 A (c.schemesCurvesDef_12 y) :=
    fun A y => h_step_hyp_30152 (S.obj S.length) (S.proj S.length) (S.proj S.length ≫ T.schemesCurvesDef_52) rfl
      (S.ideal S.length) (S.boundary S.length) h_eq_hyp_5220.valid (S'.obj S'.length) c.schemesCurvesDef_12
      (S'.proj S'.length) hsq A y
  have h_norm_lt_hyp_26 := schemes_curves_prop_of_ideal_scheme_lem_202 h_step_hyp_854 (schemesCurvesDef_166 T S)
    (S'.obj S'.length) k' (S'.proj S'.length ≫ q) c.schemesCurvesDef_12
    (schemes_curves_prop_of_scheme_lem_292 c) (S'.ideal S'.length) (S'.boundary S'.length)
    h_eq_hyp_5220 h_step_hyp_1460 h_step_hyp_8200 h_step_hyp_52156 h_step_hyp_30398
  refine ⟨fun h_eq_hyp_4860 => h_norm_lt_hyp_26.1
    (schemes_curves_ne_zero_lem_68 (T.idealSchemeDef_14 Y k' q g E') S' h_eq_hyp_4860), ?_⟩
  intro h_step_hyp_7150
  have h0 := schemes_curves_ne_zero_lem_68 T S h_step_hyp_7150
  rcases h_norm_lt_hyp_26.2 h0 with h_eq_hyp_9708 | ⟨hne', h_step_hyp_53008⟩
  · exact Or.inl
      (schemes_curves_prop_of_ideal_scheme_lem_162 g hg hinv S S' h_step_hyp_7150 c h_eq_hyp_9708)
  · have h_eq_hyp_4860 : SchemesCurvesDataNs.IsIdealSuppExistsPred S' :=
      schemes_curves_prop_lem_344 h_step_hyp_854 (T.idealSchemeDef_14 Y k' q g E') S'
        h_step_hyp_1460 hne'
    exact Or.inr ⟨h_eq_hyp_4860, schemes_curves_prop_of_ideal_scheme_lem_16 g hg hinv S S' h_step_hyp_7150 h_eq_hyp_4860 c h_step_hyp_53008⟩

private theorem schemes_curves_prop_of_ideal_scheme_lem_28
    (h_step_hyp_854 : SchemesCurvesNs584.{u}) (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hg : AlgebraicGeometry.Flat g) (E' : List Y.IdealSheafData)
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 E' (T.boundary.map fun D => D.comap g))
    (hT' : SchemesCurvesNs122.SchemesCurvesNs50 (T.idealSchemeDef_14 Y k' q g E'))
    (h_step_hyp_30152 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.schemesCurvesDef_52 = pB →
      ∀ (MatrixLinearNs1146 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@SchemesCurvesNs932.mk T.base T.instField B pB MatrixLinearNs1146 T.mult EB).CoreArithmeticModelNs →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), idealIdealDef_62 (A.comap a) z = idealIdealDef_62 A (a z))
    (n : ℕ) :
    n ≤ schemesCurvesDef_818 hinv T →
    ∃ j : ℕ,
      (∀ j' : ℕ, j' < j →
        SchemesCurvesDataNs.IsIdealSuppExistsPred (schemesCurvesDef_102 hinv (T.idealSchemeDef_14 Y k' q g E') j')) ∧
      Nonempty (SchemesCurvesNs654 g
        (schemesCurvesDef_102 hinv (T.idealSchemeDef_14 Y k' q g E') j).schemesCurvesDef_28
        (schemesCurvesDef_102 hinv T n).schemesCurvesDef_28) := by
  have := hg
  induction n with
  | zero =>
    intro _
    refine ⟨0, fun j' hj' => absurd hj' (Nat.not_lt_zero j'), ⟨?_⟩⟩
    refine SchemesCurvesNs654.suppSchemeDef_4 g (schemesCurvesDef_102 hinv T 0).toSchemesCurvesNs430 ?_
      (schemesCurvesDef_102 hinv (T.idealSchemeDef_14 Y k' q g E') 0).toSchemesCurvesNs430
      (schemes_curves_eq_zero_lem_174 hinv (T.idealSchemeDef_14 Y k' q g E'))
    intro i hi
    exact absurd hi (by rw [schemes_curves_eq_zero_lem_174 hinv T]; exact Nat.not_lt_zero i)
  | succ n ih =>
    intro hn
    have hn' : n < schemesCurvesDef_818 hinv T := lt_of_lt_of_le (Nat.lt_succ_self n) hn
    obtain ⟨j, h_step_hyp_41326, hc⟩ := ih (le_of_lt hn')
    obtain ⟨c⟩ := hc
    have h_step_hyp_7150 : SchemesCurvesDataNs.IsIdealSuppExistsPred (schemesCurvesDef_102 hinv T n) :=
      schemes_curves_prop_of_ideal_lem_186 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary n hn'
    rcases (schemes_curves_prop_of_ideal_scheme_lem_64 h_step_hyp_854 hinv T Y k' q g hg E' hT hE hT' h_step_hyp_30152
      (schemesCurvesDef_102 hinv T n)
      (schemesCurvesDef_102 hinv (T.idealSchemeDef_14 Y k' q g E') j)
      (schemes_curves_prop_lem_594 h_step_hyp_854 hinv T hT n)
      (schemes_curves_prop_lem_594 h_step_hyp_854 hinv
        (T.idealSchemeDef_14 Y k' q g E') hT' j) c).2 h_step_hyp_7150 with h | ⟨h_eq_hyp_4860, h⟩
    · exact ⟨j, h_step_hyp_41326, h⟩
    · refine ⟨j + 1, ?_, h⟩
      intro j' hj'
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with h1 | h1
      · exact h_step_hyp_41326 j' h1
      · rw [h1]
        exact h_eq_hyp_4860

theorem schemes_curves_prop_of_ideal_scheme_lem_20
    (h_step_hyp_854 : SchemesCurvesNs584.{u}) (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g] (E' : List Y.IdealSheafData)
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 E' (T.boundary.map fun D => D.comap g))
    (hT' : SchemesCurvesNs122.SchemesCurvesNs50 (T.idealSchemeDef_14 Y k' q g E'))
    (h_step_hyp_30152 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.schemesCurvesDef_52 = pB →
      ∀ (MatrixLinearNs1146 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@SchemesCurvesNs932.mk T.base T.instField B pB MatrixLinearNs1146 T.mult EB).CoreArithmeticModelNs →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), idealIdealDef_62 (A.comap a) z = idealIdealDef_62 A (a z)) :
    SchemesCurvesNs566 g
      (schemesCurvesDef_546 hinv (T.idealSchemeDef_14 Y k' q g E')).toSchemesCurvesNs174
      (schemesCurvesDef_546 hinv T).toSchemesCurvesNs174 := by
  classical
  have hg : AlgebraicGeometry.Flat g := inferInstance
  obtain ⟨j, h_step_hyp_41326, hc⟩ := schemes_curves_prop_of_ideal_scheme_lem_28 h_step_hyp_854 hinv T Y k' q g hg E'
    hT hE hT' h_step_hyp_30152 (schemesCurvesDef_818 hinv T) le_rfl
  obtain ⟨c⟩ := hc
  have h_not_hyp_66 : ¬ SchemesCurvesDataNs.IsIdealSuppExistsPred
      (schemesCurvesDef_102 hinv (T.idealSchemeDef_14 Y k' q g E') j) := by
    intro h_eq_hyp_4860
    refine (schemes_curves_prop_of_ideal_scheme_lem_64 h_step_hyp_854 hinv T Y k' q g hg E' hT hE hT' h_step_hyp_30152
      (schemesCurvesDef_102 hinv T (schemesCurvesDef_818 hinv T))
      (schemesCurvesDef_102 hinv (T.idealSchemeDef_14 Y k' q g E') j)
      (schemes_curves_prop_lem_594 h_step_hyp_854 hinv T hT
        (schemesCurvesDef_818 hinv T))
      (schemes_curves_prop_lem_594 h_step_hyp_854 hinv
        (T.idealSchemeDef_14 Y k' q g E') hT' j) c).1 h_eq_hyp_4860 ?_
    exact schemes_curves_eq_zero_lem_144 h_step_hyp_854 hinv T hT
  have h_sum_mem_hyp_144 : idealDef_200 hinv (T.idealSchemeDef_14 Y k' q g E').schemesCurvesDef_52
      (T.idealSchemeDef_14 Y k' q g E').ideal (T.idealSchemeDef_14 Y k' q g E').mult
      (T.idealSchemeDef_14 Y k' q g E').boundary = j :=
    schemes_curves_eq_of_ideal_lem_122 hinv (T.idealSchemeDef_14 Y k' q g E').schemesCurvesDef_52
      (T.idealSchemeDef_14 Y k' q g E').ideal (T.idealSchemeDef_14 Y k' q g E').mult
      (T.idealSchemeDef_14 Y k' q g E').boundary j
      ((SchemesCurvesDataNs.schemes_curves_iff_lem_44 hinv
        (idealSchemeDef_94 (T.idealSchemeDef_14 Y k' q g E').schemesCurvesDef_52
          (T.idealSchemeDef_14 Y k' q g E').ideal (T.idealSchemeDef_14 Y k' q g E').mult
          (T.idealSchemeDef_14 Y k' q g E').boundary) j).mpr h_not_hyp_66) h_step_hyp_41326
  rw [schemes_curves_eq_lem_742, schemes_curves_eq_lem_742, schemes_curves_eq_of_ideal_lem_492,
    schemes_curves_eq_of_ideal_lem_492, h_sum_mem_hyp_144]
  exact SchemesCurvesNs654.schemes_curves_prop_lem_64 c

private theorem schemes_curves_prop_of_scheme_lem_150 {X Y B Q : Scheme.{u}} {hm : Y ⟶ X}
    [AlgebraicGeometry.Smooth hm] {b : B ⟶ X} {a : Q ⟶ B} {b' : Q ⟶ Y}
    (hsq : IsPullback a b' b hm) : AlgebraicGeometry.Smooth a :=
  MorphismProperty.of_isPullback hsq.flip inferInstance

theorem schemes_curves_prop_of_ideal_scheme_lem_86
    (h_step_hyp_854 : SchemesCurvesNs584.{u}) (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (_hq : h ≫ T.schemesCurvesDef_52 = q) (E' : List Y.IdealSheafData)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E')
    (hT' : SchemesCurvesNs122.SchemesCurvesNs50 ((T.schemeDef_36 Y q h).idealDef_138 E')) :
    SchemesCurvesNs566 h
      (schemesCurvesDef_546 hinv ((T.schemeDef_36 Y q h).idealDef_138 E')).toSchemesCurvesNs174
      (schemesCurvesDef_546 hinv T).toSchemesCurvesNs174 := by
  have : AlgebraicGeometry.Flat h := inferInstance
  have val_fld_1674 : SchemesCurvesNs932.SchemesCurvesNs256 E' (T.boundary.map fun D => D.comap h) := hE.symm
  have val_fld_6406 : SchemesCurvesNs122.SchemesCurvesNs50 (T.idealSchemeDef_14 Y T.base q h E') := hT'
  have h_step_hyp_30152 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.schemesCurvesDef_52 = pB →
      ∀ (MatrixLinearNs1146 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@SchemesCurvesNs932.mk T.base T.instField B pB MatrixLinearNs1146 T.mult EB).CoreArithmeticModelNs →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b h →
          ∀ (A : B.IdealSheafData) (z : ↥Q), idealIdealDef_62 (A.comap a) z = idealIdealDef_62 A (a z) := by
    intro B b pB abelian_heights_eq_lem_1782 MatrixLinearNs1146 EB hvalid Q a b' hsq A z
    have : CharZero T.base := hvalid.charZero
    have : AlgebraicGeometry.Smooth pB := hvalid.smooth
    have : AlgebraicGeometry.Smooth a := schemes_curves_prop_of_scheme_lem_150 hsq
    exact schemes_curves_eq_of_ideal_scheme_lem_772 T.base pB a A z
  exact schemes_curves_prop_of_ideal_scheme_lem_20 h_step_hyp_854 hinv T Y T.base q h E' hT val_fld_1674 val_fld_6406 h_step_hyp_30152

end SchemesCurvesNs936

end
