import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

noncomputable def idealSchemeDef_10 {V W : Scheme.{u}} (f : V ⟶ W) (D : W.IdealSheafData) :
    (D.comap f).subscheme ⟶ D.subscheme :=
  Scheme.IdealSheafData.subschemeMap (D.comap f) D f (D.le_map_comap f)

theorem schemes_curves_eq_of_ideal_scheme_lem_258 {V W : Scheme.{u}} (f : V ⟶ W) (D : W.IdealSheafData) :
    idealSchemeDef_10 f D ≫ D.subschemeι = (D.comap f).subschemeι ≫ f := by
  simp [idealSchemeDef_10]

theorem schemes_curves_eq_of_ideal_scheme_lem_360 {V W T : Scheme.{u}} (f : V ⟶ W) (D : W.IdealSheafData)
    (g : W ⟶ T) :
    idealSchemeDef_10 f D ≫ D.subschemeι ≫ g = (D.comap f).subschemeι ≫ f ≫ g := by
  rw [← Category.assoc, schemes_curves_eq_of_ideal_scheme_lem_258, Category.assoc]

structure IdealSchemeIdealStruct (k : Type u) [Field k] : Prop where
  val_fld_1000 :
    ∀ {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] (J : W.IdealSheafData),
      SchemesCurvesNs420 J → SchemesCurvesNs420 (J.comap f)
  val_fld_1386 :
    ∀ {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] (D : W.IdealSheafData),
      IsOpenImmersion (idealSchemeDef_10 f D)
  val_fld_502 :
    ∀ {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f]
      (p : W ⟶ Spec (CommRingCat.of k)) (D : W.IdealSheafData),
      IsIdealSchemePropPred2 p D → IsIdealSchemePropPred2 (f ≫ p) (D.comap f)

private theorem supp_eq_of_ideal_scheme_lem_34 {V W : Scheme.{u}} (f : V ⟶ W) (Z : W.IdealSheafData) :
    ((Z.comap f).support : Set ↥V) = ⇑f.base ⁻¹' ((Z.support : Set ↥W)) := by
  rw [Scheme.IdealSheafData.support_comap]; rfl

private theorem schemes_curves_eq_of_scheme_lem_458 {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (S : Set ↥C) :
    ⇑(a ≫ b).base ⁻¹' S = ⇑a.base ⁻¹' (⇑b.base ⁻¹' S) := by
  ext w
  exact Iff.rfl

private theorem schemes_curves_eq_of_scheme_lem_962 {A B C D : Scheme.{u}} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C}
    {d : C ⟶ D} (e : a ≫ b = c ≫ d) (S : Set ↥D) :
    ⇑a.base ⁻¹' (⇑b.base ⁻¹' S) = ⇑c.base ⁻¹' (⇑d.base ⁻¹' S) := by
  rw [← schemes_curves_eq_of_scheme_lem_458, ← schemes_curves_eq_of_scheme_lem_458, e]

private theorem schemes_curves_prop_of_ideal_scheme_lem_348 {k : Type u} [Field k] {A : Scheme.{u}}
    {p₁ p₂ : A ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : A.IdealSheafData} {m : ℕ}
    {h_step_hyp_7544 h_step_hyp_10120 : Set ↥A} {Z₁ Z₂ : A.IdealSheafData}
    (h : SchemesCurvesNs542 A p₁ I₁ m h_step_hyp_7544 Z₁) (hp : p₁ = p₂) (hI : I₁ = I₂) (hM : h_step_hyp_7544 = h_step_hyp_10120)
    (IsConvexMeasureExistsPred82 : Z₁ = Z₂) : SchemesCurvesNs542 A p₂ I₂ m h_step_hyp_10120 Z₂ := by
  subst hp; subst hI; subst hM; subst IsConvexMeasureExistsPred82; exact h

private theorem schemes_curves_prop_of_ideal_scheme_lem_566 {k : Type u} [Field k] {A : Scheme.{u}}
    {p₁ p₂ : A ⟶ Spec (CommRingCat.of k)} {N₁ N₂ : A.IdealSheafData} {μ : ℕ}
    {h_step_hyp_7544 h_step_hyp_10120 : Set ↥A} {Z₁ Z₂ : A.IdealSheafData}
    (h : SchemesCurvesNs130 A p₁ N₁ μ h_step_hyp_7544 Z₁) (hp : p₁ = p₂) (hN : N₁ = N₂) (hM : h_step_hyp_7544 = h_step_hyp_10120)
    (IsConvexMeasureExistsPred82 : Z₁ = Z₂) : SchemesCurvesNs130 A p₂ N₂ μ h_step_hyp_10120 Z₂ := by
  subst hp; subst hN; subst hM; subst IsConvexMeasureExistsPred82; exact h

private def IsIdealSchemePropPred10 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  ∀ (V : Scheme.{u}) (f : V ⟶ W), IsOpenImmersion f →
    SchemesCurvesNs542 V (f ≫ p) (I.comap f) m (⇑f.base ⁻¹' Mem) (Z.comap f)

private def IsIdealSchemePropPred4 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  ∀ (V : Scheme.{u}) (f : V ⟶ W), IsOpenImmersion f →
    SchemesCurvesNs130 V (f ≫ p) (N.comap f) μ (⇑f.base ⁻¹' Mem) (Z.comap f)

private theorem schemes_curves_prop_of_ideal_supp_lem_28 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : ((Z.support : Set ↥W)) ⊆ Mem) :
    IsIdealSchemePropPred10 W p I m Mem Z := by
  intro V f _hf
  refine SchemesCurvesNs542.val_fld_2724 ?_
  rw [supp_eq_of_ideal_scheme_lem_34]
  exact Set.preimage_mono h

private theorem schemes_curves_prop_of_ideal_supp_lem_42 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : ((Z.support : Set ↥W)) ⊆ Mem) :
    IsIdealSchemePropPred4 W p N μ Mem Z := by
  intro V f _hf
  refine SchemesCurvesNs130.val_fld_2724 ?_
  rw [supp_eq_of_ideal_scheme_lem_34]
  exact Set.preimage_mono h

private theorem schemes_curves_prop_of_ideal_scheme_lem_494 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (hm : 2 ≤ m) : IsIdealSchemePropPred10 W p I m Mem Z := by
  intro V f _hf
  exact SchemesCurvesNs542.abs_le_lem_2164 hm

private theorem schemes_curves_prop_of_ideal_scheme_lem_416 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h_eq_hyp_9392 : 2 ≤ μ) : IsIdealSchemePropPred4 W p N μ Mem Z := by
  intro V f _hf
  exact SchemesCurvesNs130.abs_le_lem_2164 h_eq_hyp_9392

private theorem schemes_curves_prop_of_ideal_supp_lem_20 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (M N : W.IdealSheafData) (μ : ℕ) (hI : I = M * N)
    (hM : ((M.support : Set ↥W)) ⊆ Mem) (h_eq_hyp_9392 : m ≤ μ)
    (IsConvexMeasureExistsPred82 : ((Z.support : Set ↥W)) ⊆ IsIdealAbsIdealIffPred2 N μ) (ih : IsIdealSchemePropPred4 W p N μ Mem Z) :
    IsIdealSchemePropPred10 W p I m Mem Z := by
  intro V f hf
  refine SchemesCurvesNs542.val_fld_1954 (M.comap f) (N.comap f) μ ?_ ?_ h_eq_hyp_9392 ?_ (ih V f hf)
  · rw [hI, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502]
  · rw [supp_eq_of_ideal_scheme_lem_34]
    exact Set.preimage_mono hM
  · rw [supp_eq_of_ideal_scheme_lem_34]
    intro y hy
    rw [schemes_curves_iff_of_ideal_lem_38]
    exact le_trans ((schemes_curves_iff_of_ideal_lem_38 N μ (f.base y)).mp (IsConvexMeasureExistsPred82 hy))
      (schemes_curves_le_of_ideal_scheme_lem_180 f N y)

private theorem schemes_curves_prop_of_ideal_supp_lem_30 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support),
      IsIdealSchemePropPred10 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
    IsIdealSchemePropPred10 W p I m Mem Z := by
  intro V f hf
  have : IsOpenImmersion f := hf
  have hsup : ∀ (y : ↥V), y ∈ (Z.comap f).support → f.base y ∈ Z.support := by
    intro y hy
    have h1 : y ∈ ((Z.comap f).support : Set ↥V) := hy
    rw [supp_eq_of_ideal_scheme_lem_34] at h1
    exact h1
  refine SchemesCurvesNs542.localize (fun y hy => f ⁻¹ᵁ U (f.base y) (hsup y hy))
    (fun y hy => hU _ _) ?_
  intro y hy
  have e1 : (f ∣_ U (f.base y) (hsup y hy)) ≫ (U (f.base y) (hsup y hy)).ι
      = (f ⁻¹ᵁ U (f.base y) (hsup y hy)).ι ≫ f := morphismRestrict_ι ..
  refine schemes_curves_prop_of_ideal_scheme_lem_348 (ih (f.base y) (hsup y hy) _ (f ∣_ U (f.base y) (hsup y hy))
    inferInstance) ?_ ?_ ?_ ?_
  · rw [← Category.assoc, e1, Category.assoc]
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  · exact schemes_curves_eq_of_scheme_lem_962 e1 Mem
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]

private theorem schemes_curves_prop_of_ideal_supp_lem_68 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support),
      IsIdealSchemePropPred4 (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
    IsIdealSchemePropPred4 W p N μ Mem Z := by
  intro V f hf
  have : IsOpenImmersion f := hf
  have hsup : ∀ (y : ↥V), y ∈ (Z.comap f).support → f.base y ∈ Z.support := by
    intro y hy
    have h1 : y ∈ ((Z.comap f).support : Set ↥V) := hy
    rw [supp_eq_of_ideal_scheme_lem_34] at h1
    exact h1
  refine SchemesCurvesNs130.val_fld_8 (fun y hy => f ⁻¹ᵁ U (f.base y) (hsup y hy))
    (fun y hy => hU _ _) ?_
  intro y hy
  have e1 : (f ∣_ U (f.base y) (hsup y hy)) ≫ (U (f.base y) (hsup y hy)).ι
      = (f ⁻¹ᵁ U (f.base y) (hsup y hy)).ι ≫ f := morphismRestrict_ι ..
  refine schemes_curves_prop_of_ideal_scheme_lem_566 (ih (f.base y) (hsup y hy) _ (f ∣_ U (f.base y) (hsup y hy))
    inferInstance) ?_ ?_ ?_ ?_
  · rw [← Category.assoc, e1, Category.assoc]
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  · exact schemes_curves_eq_of_scheme_lem_962 e1 Mem
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]

private theorem schemes_curves_dvd_of_ideal_scheme_lem_10 {k : Type u} [Field k] (core_arithmetic_prop_lem_2620 : IdealSchemeIdealStruct k)
    {V W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (f : V ⟶ W) [IsOpenImmersion f]
    (U' : W.Opens) (CoreArithmeticNs3214 : U'.toScheme.IdealSheafData)
    (h : IsIdealSchemePropPred2 (U'.ι ≫ p) CoreArithmeticNs3214) :
    IsIdealSchemePropPred2 ((f ⁻¹ᵁ U').ι ≫ (f ≫ p)) (CoreArithmeticNs3214.comap (f ∣_ U')) := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have h2 := core_arithmetic_prop_lem_2620.val_fld_502 (f ∣_ U') (U'.ι ≫ p) CoreArithmeticNs3214 h
  have matrix_linear_eq_lem_662 : (f ∣_ U') ≫ (U'.ι ≫ p) = (f ⁻¹ᵁ U').ι ≫ (f ≫ p) := by
    rw [← Category.assoc, e1, Category.assoc]
  rwa [matrix_linear_eq_lem_662] at h2

private theorem supp_scheme_subset_of_ideal_lem {V W : Scheme.{u}} (f : V ⟶ W) (U' : W.Opens)
    (CoreArithmeticNs3214 : U'.toScheme.IdealSheafData) (K : W.IdealSheafData)
    (h : ((K.comap U'.ι).support : Set ↥U'.toScheme) ⊆ ((CoreArithmeticNs3214.support : Set ↥U'.toScheme))) :
    ((((K.comap f).comap (f ⁻¹ᵁ U').ι).support : Set ↥(f ⁻¹ᵁ U').toScheme)) ⊆
      (((CoreArithmeticNs3214.comap (f ∣_ U')).support : Set ↥(f ⁻¹ᵁ U').toScheme)) := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have matrix_linear_eq_lem_8308 : (K.comap f).comap (f ⁻¹ᵁ U').ι = (K.comap U'.ι).comap (f ∣_ U') := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  rw [matrix_linear_eq_lem_8308, supp_eq_of_ideal_scheme_lem_34 (f ∣_ U') (K.comap U'.ι), supp_eq_of_ideal_scheme_lem_34 (f ∣_ U') CoreArithmeticNs3214]
  exact Set.preimage_mono h

private theorem supp_scheme_dvd_of_ideal_lem_2 {V W : Scheme.{u}} (f : V ⟶ W) (U' : W.Opens)
    (CoreArithmeticNs3214 : U'.toScheme.IdealSheafData) (K : W.IdealSheafData)
    (h : IsOpen (⇑CoreArithmeticNs3214.subschemeι.base ⁻¹'
      (((K.comap U'.ι).support : Set ↥U'.toScheme)))) :
    IsOpen (⇑(CoreArithmeticNs3214.comap (f ∣_ U')).subschemeι.base ⁻¹'
      ((((K.comap f).comap (f ⁻¹ᵁ U').ι).support : Set ↥(f ⁻¹ᵁ U').toScheme))) := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have matrix_linear_eq_lem_8308 : (K.comap f).comap (f ⁻¹ᵁ U').ι = (K.comap U'.ι).comap (f ∣_ U') := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  rw [matrix_linear_eq_lem_8308, supp_eq_of_ideal_scheme_lem_34 (f ∣_ U') (K.comap U'.ι),
    schemes_curves_eq_of_scheme_lem_962 (schemes_curves_eq_of_ideal_scheme_lem_258 (f ∣_ U') CoreArithmeticNs3214).symm
      (((K.comap U'.ι).support : Set ↥U'.toScheme))]
  exact h.preimage (idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214).base.hom.continuous

private theorem schemes_curves_dvd_of_ideal_scheme_lem {k : Type u} [Field k] (core_arithmetic_prop_lem_2620 : IdealSchemeIdealStruct k)
    {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] (U' : W.Opens)
    (CoreArithmeticNs3214 : U'.toScheme.IdealSheafData) (CoreArithmeticNs598 : CoreArithmeticNs3214.subscheme.IdealSheafData)
    (h : SchemesCurvesNs420 CoreArithmeticNs598) :
    SchemesCurvesNs420 (CoreArithmeticNs598.comap (idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214)) := by
  have : IsOpenImmersion (idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214) :=
    core_arithmetic_prop_lem_2620.val_fld_1386 (f ∣_ U') CoreArithmeticNs3214
  exact core_arithmetic_prop_lem_2620.val_fld_1000 (idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214) CoreArithmeticNs598 h

private theorem schemes_curves_prop_of_ideal_scheme_lem_96 {V W : Scheme.{u}} (f : V ⟶ W) (U' : W.Opens)
    (CoreArithmeticNs3214 : U'.toScheme.IdealSheafData) (N : W.IdealSheafData) (Mem : Set ↥W)
    (CoreArithmeticNs598 : CoreArithmeticNs3214.subscheme.IdealSheafData)
    (h : ∀ x : ↥CoreArithmeticNs3214.subscheme, (CoreArithmeticNs3214.subschemeι ≫ U'.ι).base x ∉ Mem →
      ∃ V₀ : CoreArithmeticNs3214.subscheme.Opens, x ∈ V₀ ∧
        CoreArithmeticNs598.comap V₀.ι = ((N.comap U'.ι).comap CoreArithmeticNs3214.subschemeι).comap V₀.ι)
    (x : ↥(CoreArithmeticNs3214.comap (f ∣_ U')).subscheme)
    (hx : ((CoreArithmeticNs3214.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base x ∉ ⇑f.base ⁻¹' Mem) :
    ∃ V₁ : (CoreArithmeticNs3214.comap (f ∣_ U')).subscheme.Opens, x ∈ V₁ ∧
      (CoreArithmeticNs598.comap (idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214)).comap V₁.ι =
        (((N.comap f).comap (f ⁻¹ᵁ U').ι).comap
          (CoreArithmeticNs3214.comap (f ∣_ U')).subschemeι).comap V₁.ι := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have e2 : idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214 ≫ CoreArithmeticNs3214.subschemeι
      = (CoreArithmeticNs3214.comap (f ∣_ U')).subschemeι ≫ (f ∣_ U') := schemes_curves_eq_of_ideal_scheme_lem_258 ..
  have matrix_linear_eq_lem_9940 : idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214 ≫ CoreArithmeticNs3214.subschemeι ≫ U'.ι
      = (CoreArithmeticNs3214.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι ≫ f := by
    rw [← Category.assoc, e2, Category.assoc, e1]
  have h_eq_hyp_32 : (CoreArithmeticNs3214.subschemeι ≫ U'.ι).base ((idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214).base x)
      = f.base (((CoreArithmeticNs3214.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base x) :=
    congrArg (fun t : (CoreArithmeticNs3214.comap (f ∣_ U')).subscheme ⟶ W => t.base x) matrix_linear_eq_lem_9940
  have hx' : (CoreArithmeticNs3214.subschemeι ≫ U'.ι).base ((idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214).base x) ∉ Mem := by
    intro hmem
    apply hx
    show f.base (((CoreArithmeticNs3214.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base x) ∈ Mem
    rw [← h_eq_hyp_32]
    exact hmem
  obtain ⟨V₀, h_step_hyp_14810, h_step_hyp_53970⟩ := h _ hx'
  refine ⟨(idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214) ⁻¹ᵁ V₀, h_step_hyp_14810, ?_⟩
  have hc := congrArg (fun K => Scheme.IdealSheafData.comap K
      ((idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214) ∣_ V₀)) h_step_hyp_53970
  have h_eq_hyp_5750 : ((idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214) ⁻¹ᵁ V₀).ι ≫ idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214
      = ((idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214) ∣_ V₀) ≫ V₀.ι := (morphismRestrict_ι ..).symm
  have witt_subspace_eq_lem_2668 : ((idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214) ⁻¹ᵁ V₀).ι ≫ (CoreArithmeticNs3214.comap (f ∣_ U')).subschemeι ≫
        (f ⁻¹ᵁ U').ι ≫ f
      = ((idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214) ∣_ V₀) ≫ V₀.ι ≫ CoreArithmeticNs3214.subschemeι ≫ U'.ι := by
    rw [← matrix_linear_eq_lem_9940, ← Category.assoc, h_eq_hyp_5750, Category.assoc]
  simp only [← Scheme.IdealSheafData.comap_comp] at hc ⊢
  rw [h_eq_hyp_5750, witt_subspace_eq_lem_2668]
  exact hc

private theorem schemes_curves_prop_of_ideal_scheme_lem_418 {k : Type u} [Field k] (core_arithmetic_prop_lem_2620 : IdealSchemeIdealStruct k)
    {V W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (f : V ⟶ W) [IsOpenImmersion f]
    (U' : W.Opens) (CoreArithmeticNs3214 : U'.toScheme.IdealSheafData) (Z : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (CoreArithmeticNs598 : CoreArithmeticNs3214.subscheme.IdealSheafData)
    (h : IsIdealSchemePropPred10 CoreArithmeticNs3214.subscheme (CoreArithmeticNs3214.subschemeι ≫ (U'.ι ≫ p)) CoreArithmeticNs598 μ
      (⇑(CoreArithmeticNs3214.subschemeι ≫ U'.ι).base ⁻¹' Mem) ((Z.comap U'.ι).comap CoreArithmeticNs3214.subschemeι)) :
    SchemesCurvesNs542 (CoreArithmeticNs3214.comap (f ∣_ U')).subscheme
      ((CoreArithmeticNs3214.comap (f ∣_ U')).subschemeι ≫ ((f ⁻¹ᵁ U').ι ≫ (f ≫ p)))
      (CoreArithmeticNs598.comap (idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214)) μ
      (⇑((CoreArithmeticNs3214.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base ⁻¹' (⇑f.base ⁻¹' Mem))
      (((Z.comap f).comap (f ⁻¹ᵁ U').ι).comap (CoreArithmeticNs3214.comap (f ∣_ U')).subschemeι) := by
  have hq : IsOpenImmersion (idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214) :=
    core_arithmetic_prop_lem_2620.val_fld_1386 (f ∣_ U') CoreArithmeticNs3214
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have e2 : idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214 ≫ CoreArithmeticNs3214.subschemeι
      = (CoreArithmeticNs3214.comap (f ∣_ U')).subschemeι ≫ (f ∣_ U') := schemes_curves_eq_of_ideal_scheme_lem_258 ..
  have matrix_linear_eq_lem_9940 : idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214 ≫ CoreArithmeticNs3214.subschemeι ≫ U'.ι
      = (CoreArithmeticNs3214.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι ≫ f := by
    rw [← Category.assoc, e2, Category.assoc, e1]
  have h_sum_hyp_146 : idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214 ≫ (CoreArithmeticNs3214.subschemeι ≫ U'.ι)
      = ((CoreArithmeticNs3214.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι) ≫ f := by
    rw [Category.assoc]; exact matrix_linear_eq_lem_9940
  refine schemes_curves_prop_of_ideal_scheme_lem_348 (h _ (idealSchemeDef_10 (f ∣_ U') CoreArithmeticNs3214) hq) ?_ rfl ?_ ?_
  · have h5 := congrArg (fun t : (CoreArithmeticNs3214.comap (f ∣_ U')).subscheme ⟶ W => t ≫ p) matrix_linear_eq_lem_9940
    simpa only [Category.assoc] using h5
  · exact schemes_curves_eq_of_scheme_lem_962 h_sum_hyp_146 Mem
  · simp only [← Scheme.IdealSheafData.comap_comp]
    rw [matrix_linear_eq_lem_9940]

private theorem schemes_curves_prop_of_ideal_supp_lem_84 {k : Type u} [Field k] (core_arithmetic_prop_lem_2620 : IdealSchemeIdealStruct k)
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
    (hH : ∀ (z : ↥W) (hz : z ∈ Z.support), IsIdealSchemePropPred2 ((U z hz).ι ≫ p) (H z hz))
    (h_abs_hyp_8 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      (((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
        (((H z hz).support : Set ↥(U z hz).toScheme)))
    (h_step_hyp_13196 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
        (((H z hz).support : Set ↥(U z hz).toScheme)))
    (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (H z hz).subscheme.IdealSheafData)
    (h_step_hyp_62206 : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
      IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
        (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme))))
    (h_step_hyp_60320 : ∀ (z : ↥W) (hz : z ∈ Z.support) (CoreArithmeticNs598 : (H z hz).subscheme.IdealSheafData),
      J z hz = some CoreArithmeticNs598 → SchemesCurvesNs420 CoreArithmeticNs598)
    (h_step_hyp_13894 : ∀ (z : ↥W) (hz : z ∈ Z.support) (CoreArithmeticNs598 : (H z hz).subscheme.IdealSheafData),
      J z hz = some CoreArithmeticNs598 → ∀ x : ↥(H z hz).subscheme,
        ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
        ∃ V₀ : (H z hz).subscheme.Opens, x ∈ V₀ ∧
          CoreArithmeticNs598.comap V₀.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V₀.ι)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (CoreArithmeticNs598 : (H z hz).subscheme.IdealSheafData),
      J z hz = some CoreArithmeticNs598 →
      IsIdealSchemePropPred10 (H z hz).subscheme ((H z hz).subschemeι ≫ ((U z hz).ι ≫ p)) CoreArithmeticNs598 μ
        (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
        ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)) :
    IsIdealSchemePropPred4 W p N μ Mem Z := by
  intro V f hf
  have : IsOpenImmersion f := hf
  have hsup : ∀ (y : ↥V), y ∈ (Z.comap f).support → f.base y ∈ Z.support := by
    intro y hy
    have h1 : y ∈ ((Z.comap f).support : Set ↥V) := hy
    rw [supp_eq_of_ideal_scheme_lem_34] at h1
    exact h1
  refine SchemesCurvesNs130.core_arithmetic_prop_lem_28 (fun y hy => f ⁻¹ᵁ U (f.base y) (hsup y hy))
    (fun y hy => hU _ _)
    (fun y hy => (H (f.base y) (hsup y hy)).comap (f ∣_ U (f.base y) (hsup y hy)))
    (fun y hy => schemes_curves_dvd_of_ideal_scheme_lem_10 core_arithmetic_prop_lem_2620 f (U (f.base y) (hsup y hy))
      (H (f.base y) (hsup y hy)) (hH _ _))
    (fun y hy => supp_scheme_subset_of_ideal_lem f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) N
      (h_abs_hyp_8 _ _))
    (fun y hy => supp_scheme_subset_of_ideal_lem f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) Z
      (h_step_hyp_13196 _ _))
    (fun y hy => (J (f.base y) (hsup y hy)).map (fun CoreArithmeticNs598 =>
      CoreArithmeticNs598.comap (idealSchemeDef_10 (f ∣_ U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)))))
    ?_ ?_ ?_ ?_
  · intro y hy hnone
    have h_exists_hyp_54 : J (f.base y) (hsup y hy) = none := by
      cases matrix_eq_zero_lem_168 : J (f.base y) (hsup y hy) with
      | none => rfl
      | some CoreArithmeticNs598 =>
          rw [matrix_eq_zero_lem_168] at hnone
          simp at hnone
    exact supp_scheme_dvd_of_ideal_lem_2 f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) Z
      (h_step_hyp_62206 _ _ h_exists_hyp_54)
  · intro y hy h_step_hyp_18774 hsome
    cases matrix_eq_zero_lem_168 : J (f.base y) (hsup y hy) with
    | none =>
        rw [matrix_eq_zero_lem_168] at hsome
        simp at hsome
    | some CoreArithmeticNs598 =>
        rw [matrix_eq_zero_lem_168] at hsome
        have h_card_hyp_38 : CoreArithmeticNs598.comap (idealSchemeDef_10 (f ∣_ U (f.base y) (hsup y hy))
            (H (f.base y) (hsup y hy))) = h_step_hyp_18774 := Option.some.inj hsome
        subst h_card_hyp_38
        exact schemes_curves_dvd_of_ideal_scheme_lem core_arithmetic_prop_lem_2620 f (U (f.base y) (hsup y hy))
          (H (f.base y) (hsup y hy)) CoreArithmeticNs598 (h_step_hyp_60320 _ _ CoreArithmeticNs598 matrix_eq_zero_lem_168)
  · intro y hy h_step_hyp_18774 hsome x hx
    cases matrix_eq_zero_lem_168 : J (f.base y) (hsup y hy) with
    | none =>
        rw [matrix_eq_zero_lem_168] at hsome
        simp at hsome
    | some CoreArithmeticNs598 =>
        rw [matrix_eq_zero_lem_168] at hsome
        have h_card_hyp_38 : CoreArithmeticNs598.comap (idealSchemeDef_10 (f ∣_ U (f.base y) (hsup y hy))
            (H (f.base y) (hsup y hy))) = h_step_hyp_18774 := Option.some.inj hsome
        subst h_card_hyp_38
        exact schemes_curves_prop_of_ideal_scheme_lem_96 f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) N Mem CoreArithmeticNs598
          (h_step_hyp_13894 _ _ CoreArithmeticNs598 matrix_eq_zero_lem_168) x hx
  · intro y hy h_step_hyp_18774 hsome
    cases matrix_eq_zero_lem_168 : J (f.base y) (hsup y hy) with
    | none =>
        rw [matrix_eq_zero_lem_168] at hsome
        simp at hsome
    | some CoreArithmeticNs598 =>
        rw [matrix_eq_zero_lem_168] at hsome
        have h_card_hyp_38 : CoreArithmeticNs598.comap (idealSchemeDef_10 (f ∣_ U (f.base y) (hsup y hy))
            (H (f.base y) (hsup y hy))) = h_step_hyp_18774 := Option.some.inj hsome
        subst h_card_hyp_38
        exact schemes_curves_prop_of_ideal_scheme_lem_418 core_arithmetic_prop_lem_2620 f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) Z μ Mem
          CoreArithmeticNs598 (ih _ _ CoreArithmeticNs598 matrix_eq_zero_lem_168)

private theorem schemes_curves_prop_of_ideal_scheme_lem_166 {k : Type u} [Field k] (core_arithmetic_prop_lem_2620 : IdealSchemeIdealStruct k)
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : SchemesCurvesNs542 W p I m Mem Z) :
    IsIdealSchemePropPred10 W p I m Mem Z :=
  SchemesCurvesNs542.rec (motive_1 := fun W p I m Mem Z _ => IsIdealSchemePropPred10 W p I m Mem Z)
    (motive_2 := fun W p N μ Mem Z _ => IsIdealSchemePropPred4 W p N μ Mem Z)
    (fun h => schemes_curves_prop_of_ideal_supp_lem_28 h)
    (fun hm => schemes_curves_prop_of_ideal_scheme_lem_494 hm)
    (fun M N μ hI hM h_eq_hyp_9392 IsConvexMeasureExistsPred82 _ ih => schemes_curves_prop_of_ideal_supp_lem_20 M N μ hI hM h_eq_hyp_9392 IsConvexMeasureExistsPred82 ih)
    (fun U hU _ ih => schemes_curves_prop_of_ideal_supp_lem_30 U hU ih)
    (fun h => schemes_curves_prop_of_ideal_supp_lem_42 h)
    (fun h_eq_hyp_9392 => schemes_curves_prop_of_ideal_scheme_lem_416 h_eq_hyp_9392)
    (fun U hU _ ih => schemes_curves_prop_of_ideal_supp_lem_68 U hU ih)
    (fun U hU H hH h_abs_hyp_8 h_step_hyp_13196 J h_step_hyp_62206 h_step_hyp_60320 h_step_hyp_13894 _ ih =>
      schemes_curves_prop_of_ideal_supp_lem_84 core_arithmetic_prop_lem_2620 U hU H hH h_abs_hyp_8 h_step_hyp_13196 J h_step_hyp_62206 h_step_hyp_60320 h_step_hyp_13894 ih)
    h

private theorem schemes_curves_prop_of_ideal_scheme_lem_24 {k : Type u} [Field k] (core_arithmetic_prop_lem_2620 : IdealSchemeIdealStruct k)
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : SchemesCurvesNs130 W p N μ Mem Z) :
    IsIdealSchemePropPred4 W p N μ Mem Z :=
  SchemesCurvesNs130.rec (motive_1 := fun W p I m Mem Z _ => IsIdealSchemePropPred10 W p I m Mem Z)
    (motive_2 := fun W p N μ Mem Z _ => IsIdealSchemePropPred4 W p N μ Mem Z)
    (fun h => schemes_curves_prop_of_ideal_supp_lem_28 h)
    (fun hm => schemes_curves_prop_of_ideal_scheme_lem_494 hm)
    (fun M N μ hI hM h_eq_hyp_9392 IsConvexMeasureExistsPred82 _ ih => schemes_curves_prop_of_ideal_supp_lem_20 M N μ hI hM h_eq_hyp_9392 IsConvexMeasureExistsPred82 ih)
    (fun U hU _ ih => schemes_curves_prop_of_ideal_supp_lem_30 U hU ih)
    (fun h => schemes_curves_prop_of_ideal_supp_lem_42 h)
    (fun h_eq_hyp_9392 => schemes_curves_prop_of_ideal_scheme_lem_416 h_eq_hyp_9392)
    (fun U hU _ ih => schemes_curves_prop_of_ideal_supp_lem_68 U hU ih)
    (fun U hU H hH h_abs_hyp_8 h_step_hyp_13196 J h_step_hyp_62206 h_step_hyp_60320 h_step_hyp_13894 _ ih =>
      schemes_curves_prop_of_ideal_supp_lem_84 core_arithmetic_prop_lem_2620 U hU H hH h_abs_hyp_8 h_step_hyp_13196 J h_step_hyp_62206 h_step_hyp_60320 h_step_hyp_13894 ih)
    h

theorem SchemesCurvesNs542.schemes_curves_prop_of_ideal_scheme_lem_424 {k : Type u} [Field k]
    (core_arithmetic_prop_lem_2620 : IdealSchemeIdealStruct k) {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : SchemesCurvesNs542 W p I m Mem Z)
    {V : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] :
    SchemesCurvesNs542 V (f ≫ p) (I.comap f) m (f.base ⁻¹' Mem) (Z.comap f) :=
  schemes_curves_prop_of_ideal_scheme_lem_166 core_arithmetic_prop_lem_2620 h V f inferInstance

theorem SchemesCurvesNs130.schemes_curves_prop_of_ideal_scheme_lem_424 {k : Type u} [Field k]
    (core_arithmetic_prop_lem_2620 : IdealSchemeIdealStruct k) {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : SchemesCurvesNs130 W p N μ Mem Z)
    {V : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] :
    SchemesCurvesNs130 V (f ≫ p) (N.comap f) μ (f.base ⁻¹' Mem) (Z.comap f) :=
  schemes_curves_prop_of_ideal_scheme_lem_24 core_arithmetic_prop_lem_2620 h V f inferInstance

theorem SchemesCurvesNs542.core_arithmetic_prop_of_inj_lem {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : SchemesCurvesNs542 W p I m Mem Z)
    (core_arithmetic_prop_lem_2620 : IdealSchemeIdealStruct k) (U : W.Opens) :
    SchemesCurvesNs542 U.toScheme (U.ι ≫ p) (I.comap U.ι) m (U.ι.base ⁻¹' Mem) (Z.comap U.ι) :=
  h.schemes_curves_prop_of_ideal_scheme_lem_424 core_arithmetic_prop_lem_2620 U.ι

theorem SchemesCurvesNs130.core_arithmetic_prop_of_inj_lem {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : SchemesCurvesNs130 W p N μ Mem Z)
    (core_arithmetic_prop_lem_2620 : IdealSchemeIdealStruct k) (U : W.Opens) :
    SchemesCurvesNs130 U.toScheme (U.ι ≫ p) (N.comap U.ι) μ (U.ι.base ⁻¹' Mem) (Z.comap U.ι) :=
  h.schemes_curves_prop_of_ideal_scheme_lem_424 core_arithmetic_prop_lem_2620 U.ι

end SchemesCurvesNs936
