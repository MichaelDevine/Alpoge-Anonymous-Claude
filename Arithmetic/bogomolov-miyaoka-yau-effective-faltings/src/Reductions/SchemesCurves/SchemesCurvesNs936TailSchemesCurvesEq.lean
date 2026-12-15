import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs654

private theorem schemes_curves_eq_of_scheme_lem_884 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by
  simp

private theorem schemes_curves_eq_of_scheme_lem_868 {A B C : Scheme.{u}} (h : A = B) (h' : B = C)
    (x : ↥A) : (eqToHom h').base ((eqToHom h).base x) = (eqToHom (h.trans h')).base x := by
  subst h
  subst h'
  simp

private theorem schemes_curves_eq_of_scheme_lem_1092 {A : Scheme.{u}} (h : A = A) (x : ↥A) :
    (eqToHom h).base x = x := by
  simp

private theorem schemes_curves_eq_of_scheme_lem_1098 {A B : Scheme.{u}} (e : A ≅ B) (x : ↥A) :
    e.inv.base (e.hom.base x) = x := by
  simp

private theorem supp_mem_of_scheme_lem_2 {X : Scheme.{u}} (d : SchemesCurvesNs430 X) {a b : ℕ}
    (hab : a = b) (h : d.obj a = d.obj b) (z : ↥(d.obj a))
    (hz : z ∈ (d.center a).support) : (eqToHom h).base z ∈ (d.center b).support := by
  subst hab
  simpa using hz

private theorem schemes_curves_eq_of_scheme_lem_494 {X : Scheme.{u}} (d : SchemesCurvesNs430 X) {a b : ℕ}
    (hab : a = b) (h : d.obj a = d.obj b) (z : ↥(d.obj a)) :
    (d.proj b).base ((eqToHom h).base z) = (d.proj a).base z := by
  subst hab
  simp

section WittSubspaceNs278

private def IsAbsSchemeLePred {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X) (t' : SchemesCurvesNs430 Y)
    (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1) :
    (j : ℕ) → j ≤ t'.schemesCurvesDef_28.length → (t'.schemesCurvesDef_28.IsAbsEqPred4 j ⟶ t.schemesCurvesDef_28.IsAbsEqPred4 j)
  | 0, _ =>
      eqToHom (t'.schemes_curves_eq_lem_2034 0) ≫ (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
        eqToHom (t.schemes_curves_eq_lem_2034 0).symm
  | 1, _ => eqToHom (t'.schemes_curves_eq_lem_2034 1) ≫ q ≫ eqToHom (t.schemes_curves_eq_lem_2034 1).symm
  | (_ + 2), h => absurd h (by rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652, ht']; omega)

private theorem schemes_curves_eq_of_scheme_lem_214 {X Y : Scheme.{u}} (t : SchemesCurvesNs430 X) (t' : SchemesCurvesNs430 Y)
    (ht : t.length = 1) (ht' : t'.length = 1) : t'.schemesCurvesDef_28.length = t.schemesCurvesDef_28.length := by
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652, SchemesCurvesNs430.schemes_curves_eq_lem_1652, ht', ht]

private theorem schemes_curves_lt_of_scheme_lem_24 {X Y : Scheme.{u}} (t : SchemesCurvesNs430 X) (t' : SchemesCurvesNs430 Y)
    (ht : t.length = 1) (ht' : t'.length = 1) :
    ∀ j : ℕ, j < t'.schemesCurvesDef_28.length → j < t.schemesCurvesDef_28.length := by
  intro j hj
  rw [schemes_curves_eq_of_scheme_lem_214 t t' ht ht'] at hj
  exact hj

private theorem schemes_curves_lt_of_scheme_lem_38 {Y : Scheme.{u}} (t' : SchemesCurvesNs430 Y)
    (h_step_hyp_46504 : t'.length = 1) : ∀ j : ℕ, j < t'.schemesCurvesDef_28.length → j < j + 1 :=
  fun j _ => Nat.lt_succ_self j

private theorem schemes_curves_le_of_scheme_lem {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X)
    (t' : SchemesCurvesNs430 Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j ≤ t'.schemesCurvesDef_28.length),
      IsPullback (IsAbsSchemeLePred g t t' ht' q j hj) (t'.schemesCurvesDef_28.schemesCurvesDef_52 j) (t.schemesCurvesDef_28.schemesCurvesDef_52 j) g := by
  have hlen : t'.schemesCurvesDef_28.length = 1 := by rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652, ht']
  have witt_subspace_eq_zero_lem_174 : IsPullback (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) t'.isoZero.hom
      t.isoZero.hom g := by
    have hsq : CommSq t'.isoZero.hom (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) g t.isoZero.hom := by
      constructor
      simp
    exact (IsPullback.of_horiz_isIso hsq).flip
  have h_ne_zero_hyp_1960 : t'.schemesCurvesDef_28.schemesCurvesDef_52 0 = t'.isoZero.hom := by
    rw [SchemesCurvesNs430.abs_eq_lem_860, SchemesCurvesNs430.schemes_curves_eq_lem_10]
  have hs0 : t.schemesCurvesDef_28.schemesCurvesDef_52 0 = t.isoZero.hom := by
    rw [SchemesCurvesNs430.abs_eq_lem_860, SchemesCurvesNs430.schemes_curves_eq_lem_10]
  have h_ne_zero_hyp_1010 : t'.schemesCurvesDef_28.schemesCurvesDef_52 1 = t'.map 0 ≫ t'.isoZero.hom := by
    rw [SchemesCurvesNs430.abs_eq_lem_860]
    show t'.proj (0 + 1) = t'.map 0 ≫ t'.isoZero.hom
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_1588, SchemesCurvesNs430.schemes_curves_eq_lem_10]
  have hs1 : t.schemesCurvesDef_28.schemesCurvesDef_52 1 = t.map 0 ≫ t.isoZero.hom := by
    rw [SchemesCurvesNs430.abs_eq_lem_860]
    show t.proj (0 + 1) = t.map 0 ≫ t.isoZero.hom
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_1588, SchemesCurvesNs430.schemes_curves_eq_lem_10]
  intro j hj
  have hj1 : j = 0 ∨ j = 1 := by omega
  rcases hj1 with rfl | rfl
  · have mvpoly_poly_coeff_eq_lem_106 : IsAbsSchemeLePred g t t' ht' q 0 hj = t'.isoZero.hom ≫ g ≫ t.isoZero.inv :=
      (Category.id_comp ((t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
          eqToHom (t.schemes_curves_eq_lem_2034 0).symm)).trans
        (Category.comp_id (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    rw [mvpoly_poly_coeff_eq_lem_106, hs0, h_ne_zero_hyp_1960]
    exact witt_subspace_eq_zero_lem_174
  · have mvpoly_poly_coeff_eq_lem_106 : IsAbsSchemeLePred g t t' ht' q 1 hj = q :=
      (Category.id_comp (q ≫ eqToHom (t.schemes_curves_eq_lem_2034 1).symm)).trans (Category.comp_id q)
    rw [mvpoly_poly_coeff_eq_lem_106, hs1, h_ne_zero_hyp_1010]
    exact hq.paste_vert witt_subspace_eq_zero_lem_174

private theorem schemes_curves_lt_of_scheme_lem_34 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X)
    (t' : SchemesCurvesNs430 Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j < t'.schemesCurvesDef_28.length),
      t'.schemesCurvesDef_28.schemesCurvesDef_78 j ≫ IsAbsSchemeLePred g t t' ht' q j (le_of_lt hj) =
        IsAbsSchemeLePred g t t' ht' q (j + 1) hj ≫
          t.schemesCurvesDef_28.ideal_prime_eq_zero_lem (le_of_lt (schemes_curves_lt_of_scheme_lem_38 t' ht' j hj)) := by
  intro j hj
  have hlen : t'.schemesCurvesDef_28.length = t'.length := t'.schemes_curves_eq_lem_1652
  have hj0 : j = 0 := by omega
  subst hj0
  have h1 : t'.schemesCurvesDef_28.schemesCurvesDef_78 0 = t'.map 0 := t'.schemes_curves_eq_lem_3706 0
  have h2 : t.schemesCurvesDef_28.ideal_prime_eq_zero_lem (le_of_lt (schemes_curves_lt_of_scheme_lem_38 t' ht' 0 hj)) = t.map 0 :=
    (t.schemesCurvesDef_28.schemes_curves_eq_lem_2434 0).symm.trans (t.schemes_curves_eq_lem_3706 0)
  rw [h1, h2]
  show t'.map 0 ≫ (𝟙 (t'.obj 0) ≫ (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫ 𝟙 (t.obj 0)) =
    (𝟙 (t'.obj 1) ≫ q ≫ 𝟙 (t.obj 1)) ≫ t.map 0
  simp only [Category.id_comp, Category.comp_id]
  exact hq.w.symm

private theorem schemes_curves_lt_of_scheme_lem_16 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X)
    (t' : SchemesCurvesNs430 Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (prop_fld_860 : t'.center 0 = (t.center 0).comap (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j < t'.schemesCurvesDef_28.length),
      t'.schemesCurvesDef_28.center j = (t.schemesCurvesDef_28.center j).comap (IsAbsSchemeLePred g t t' ht' q j (le_of_lt hj)) := by
  have hlen : t'.schemesCurvesDef_28.length = 1 := by rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652, ht']
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have mvpoly_poly_coeff_eq_lem_106 : IsAbsSchemeLePred g t t' ht' q 0 (le_of_lt hj) =
      t'.isoZero.hom ≫ g ≫ t.isoZero.inv :=
    (Category.id_comp ((t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
        eqToHom (t.schemes_curves_eq_lem_2034 0).symm)).trans
      (Category.comp_id (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
  rw [mvpoly_poly_coeff_eq_lem_106, SchemesCurvesNs430.schemes_curves_eq_lem_1950, SchemesCurvesNs430.schemes_curves_eq_lem_1950]
  exact prop_fld_860

private theorem schemes_curves_ne_of_scheme_lem_12 {Y : Scheme.{u}} (t' : SchemesCurvesNs430 Y)
    (ht' : t'.length = 1) (coeff_ne_zero_of_val_lem : t'.center 0 ≠ ⊤) :
    ∀ j : ℕ, j < t'.schemesCurvesDef_28.length → t'.schemesCurvesDef_28.center j ≠ ⊤ := by
  have hlen : t'.schemesCurvesDef_28.length = 1 := by rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652, ht']
  intro j hj
  rw [hlen] at hj
  have hj0 : j = 0 := by omega
  subst hj0
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1950]
  exact coeff_ne_zero_of_val_lem

private theorem schemes_curves_ne_of_supp_scheme_lem {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X)
    (t' : SchemesCurvesNs430 Y) (ht : t.length = 1) (ht' : t'.length = 1) :
    ∀ i : ℕ, i < t.schemesCurvesDef_28.length → (∀ j : ℕ, j < t'.schemesCurvesDef_28.length → j ≠ i) →
      ∀ z : ↥(t.schemesCurvesDef_28.IsAbsEqPred4 i), z ∈ (t.schemesCurvesDef_28.center i).support →
        ∀ x' : ↥Y, g.base x' ≠ (t.schemesCurvesDef_28.schemesCurvesDef_52 i).base z := by
  have hlen : t.schemesCurvesDef_28.length = 1 := t.schemes_curves_eq_lem_1652.trans ht
  have hlen' : t'.schemesCurvesDef_28.length = 1 := t'.schemes_curves_eq_lem_1652.trans ht'
  intro i hi h_step_hyp_49642
  have matrix_linear_eq_zero_lem_1390 : i = 0 := by omega
  have h0 : (0 : ℕ) < t'.schemesCurvesDef_28.length := by omega
  exact absurd matrix_linear_eq_zero_lem_1390.symm (h_step_hyp_49642 0 h0)

def schemeDef_150 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X) (t' : SchemesCurvesNs430 Y)
    (ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    (prop_fld_860 : t'.center 0 = (t.center 0).comap (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    (coeff_ne_zero_of_val_lem : t'.center 0 ≠ ⊤) :
    SchemesCurvesNs654 g t'.schemesCurvesDef_28 t.schemesCurvesDef_28 where
  idx := fun j => j
  map := IsAbsSchemeLePred g t t' ht' q
  val_fld_276 := schemes_curves_eq_of_scheme_lem_214 t t' ht ht'
  prop_fld_948 := schemes_curves_lt_of_scheme_lem_24 t t' ht ht'
  prop_fld_1242 := schemes_curves_lt_of_scheme_lem_38 t' ht'
  isPullback := schemes_curves_le_of_scheme_lem g t t' ht ht' q hq
  step := schemes_curves_lt_of_scheme_lem_34 g t t' ht ht' q hq
  prop_fld_154 := schemes_curves_lt_of_scheme_lem_16 g t t' ht ht' q prop_fld_860
  schemes_curves_ne_of_scheme_lem_2 := schemes_curves_ne_of_scheme_lem_12 t' ht' coeff_ne_zero_of_val_lem
  omitted := schemes_curves_ne_of_supp_scheme_lem g t t' ht ht'

end WittSubspaceNs278

theorem schemes_curves_eq_of_ideal_supp_lem_16 {X Y T : Scheme.{u}} (g : Y ⟶ X) (π : T ⟶ X)
    (I : T.IdealSheafData)
    (h_eq_hyp_9708 : ∀ z : ↥T, z ∈ I.support → ∀ y : ↥Y, g.base y ≠ π.base z)
    (u : Y ⟶ T) (hu : IsPullback u (𝟙 Y) π g) : I.comap u = ⊤ := by
  have hcomm : u ≫ π = g := by
    have h := hu.w
    rwa [Category.id_comp] at h
  have hb : ∀ y : ↥Y, π.base (u.base y) = g.base y := by
    intro y
    have h1 : (u ≫ π).base y = g.base y := by rw [hcomm]
    simpa using h1
  have hsupp : (I.comap u).support = ⊥ := by
    rw [Scheme.IdealSheafData.support_comap]
    refine le_antisymm ?_ bot_le
    intro y hy
    have hz : u.base y ∈ I.support := hy
    exact absurd (hb y).symm (h_eq_hyp_9708 (u.base y) hz y)
  exact (Scheme.IdealSheafData.support_eq_bot_iff _).mp hsupp

section IsCoreArithmeticEqZeroPred40

private def IsCoreArithmeticEqZeroPred40 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X) : Prop :=
  ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
    ∀ y : ↥Y, g.base y ≠ (t.proj i).base z

private theorem schemes_curves_prop_of_scheme_lem_722 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemesCurvesNs430 X) (h_eq_hyp_9708 : IsCoreArithmeticEqZeroPred40 g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) : IsIso (pullback.snd (t.map i) u) := by
  have hB : SchemesCurvesNs742 (t.map i) (t.center i) := t.prop_fld_1030 i hi
  have htop : (t.center i).comap u = ⊤ :=
    schemes_curves_eq_of_ideal_supp_lem_16 g (t.proj i) (t.center i) (h_eq_hyp_9708 i hi) u hu
  have h_step_hyp_22614 : SchemesCurvesNs714 ((t.center i).comap u) := by
    rw [htop]
    exact ideal_prop_of_scheme_lem_4 Y
  obtain ⟨k, hk, -⟩ := hB.schemes_curves_eq_of_ideal_scheme_lem Y u h_step_hyp_22614
  have hw : k ≫ t.map i = 𝟙 Y ≫ u := by rw [hk, Category.id_comp]
  have h_step_hyp_47086 : SchemesCurvesNs714 ((t.center i).comap (pullback.snd (t.map i) u ≫ u)) := by
    have hc : (t.center i).comap (pullback.snd (t.map i) u ≫ u) =
        ((t.center i).comap u).comap (pullback.snd (t.map i) u) := by
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hc, htop]
    exact ideal_prop_of_scheme_lem_8 _
  refine ⟨⟨pullback.lift k (𝟙 Y) hw, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      refine hB.inj_eq_of_mvpoly_poly_lem h_step_hyp_47086 ?_ pullback.condition
      rw [Category.assoc, hk]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  · rw [pullback.lift_snd]

private noncomputable def schemeDef_164 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemesCurvesNs430 X) (h_eq_hyp_9708 : IsCoreArithmeticEqZeroPred40 g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) : Y ⟶ t.obj (i + 1) :=
  letI := schemes_curves_prop_of_scheme_lem_722 g t h_eq_hyp_9708 i hi u hu
  inv (pullback.snd (t.map i) u) ≫ pullback.fst (t.map i) u

private theorem schemes_curves_prop_of_scheme_lem_768 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemesCurvesNs430 X) (h_eq_hyp_9708 : IsCoreArithmeticEqZeroPred40 g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) :
    IsPullback (schemeDef_164 g t h_eq_hyp_9708 i hi u hu) (𝟙 Y) (t.proj (i + 1)) g := by
  have hiso : IsIso (pullback.snd (t.map i) u) := schemes_curves_prop_of_scheme_lem_722 g t h_eq_hyp_9708 i hi u hu
  have hsq : IsPullback (inv (pullback.snd (t.map i) u) ≫ pullback.fst (t.map i) u) (𝟙 Y)
      (t.map i) u := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (pullback.snd (t.map i) u)).symm ?_ ?_
    · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.id_comp]
    · simp
    · simp
  have h_step_hyp_48722 := hsq.paste_vert hu
  simp only [Category.comp_id] at h_step_hyp_48722
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1588]
  exact h_step_hyp_48722

private theorem schemes_curves_prop_of_scheme_lem_152 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X) :
    IsPullback (g ≫ t.isoZero.inv) (𝟙 Y) (t.proj 0) g := by
  have hiso : IsIso (t.proj 0) := by
    rw [t.schemes_curves_eq_lem_10]
    infer_instance
  have hsq : CommSq (𝟙 Y) (g ≫ t.isoZero.inv) g (t.proj 0) := by
    constructor
    simp [t.schemes_curves_eq_lem_10]
  exact (IsPullback.of_horiz_isIso hsq).flip

private noncomputable def IsAbsSchemeLtPred {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemesCurvesNs430 X) (h_eq_hyp_9708 : IsCoreArithmeticEqZeroPred40 g t) :
    (i : ℕ) → i ≤ t.length → {u : Y ⟶ t.obj i // IsPullback u (𝟙 Y) (t.proj i) g}
  | 0, _ => ⟨g ≫ t.isoZero.inv, schemes_curves_prop_of_scheme_lem_152 g t⟩
  | (i + 1), h =>
      let hi : i < t.length := by omega
      let IsCoreArithmeticIffPred82 := IsAbsSchemeLtPred g t h_eq_hyp_9708 i hi.le
      ⟨schemeDef_164 g t h_eq_hyp_9708 i hi IsCoreArithmeticIffPred82.1 IsCoreArithmeticIffPred82.2, schemes_curves_prop_of_scheme_lem_768 g t h_eq_hyp_9708 i hi IsCoreArithmeticIffPred82.1 IsCoreArithmeticIffPred82.2⟩

private noncomputable def schemeDef_162 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemesCurvesNs430 X) (h_eq_hyp_9708 : IsCoreArithmeticEqZeroPred40 g t) : Y ⟶ t.obj t.length :=
  (IsAbsSchemeLtPred g t h_eq_hyp_9708 t.length le_rfl).1

private theorem schemes_curves_eq_of_scheme_lem_380 {Y : Scheme.{u}} (e : SchemesCurvesNs430 Y) (he : e.length = 0) (j : ℕ)
    (hj : j ≤ e.schemesCurvesDef_28.length) : e.schemesCurvesDef_28.IsAbsEqPred4 j = e.obj 0 := by
  have hlen : e.schemesCurvesDef_28.length = 0 := e.schemes_curves_eq_lem_1652.trans he
  have hj0 : j = 0 := by omega
  subst hj0
  exact e.schemes_curves_eq_lem_2034 0

private noncomputable def schemeDef_46 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemesCurvesNs430 X) (h_eq_hyp_9708 : IsCoreArithmeticEqZeroPred40 g t) (e : SchemesCurvesNs430 Y) (he : e.length = 0)
    (j : ℕ) (hj : j ≤ e.schemesCurvesDef_28.length) : e.schemesCurvesDef_28.IsAbsEqPred4 j ⟶ t.schemesCurvesDef_28.IsAbsEqPred4 t.length :=
  eqToHom (schemes_curves_eq_of_scheme_lem_380 e he j hj) ≫ e.isoZero.hom ≫ schemeDef_162 g t h_eq_hyp_9708 ≫
    eqToHom (t.schemes_curves_eq_lem_2034 t.length).symm

private theorem schemes_curves_eq_of_scheme_lem_472 {X : Scheme.{u}} (t : SchemesCurvesNs430 X) :
    t.length = t.schemesCurvesDef_28.length := (t.schemes_curves_eq_lem_1652).symm

private theorem schemes_curves_lt_of_scheme_lem_36 {X Y : Scheme.{u}} (t : SchemesCurvesNs430 X) (e : SchemesCurvesNs430 Y)
    (he : e.length = 0) : ∀ j : ℕ, j < e.schemesCurvesDef_28.length → t.length < t.schemesCurvesDef_28.length := by
  intro j hj
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem schemes_curves_lt_of_scheme_lem_6 {X Y : Scheme.{u}} (t : SchemesCurvesNs430 X) (e : SchemesCurvesNs430 Y)
    (he : e.length = 0) : ∀ j : ℕ, j < e.schemesCurvesDef_28.length → t.length < t.length := by
  intro j hj
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem schemes_curves_le_of_scheme_lem_6 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemesCurvesNs430 X) (h_eq_hyp_9708 : IsCoreArithmeticEqZeroPred40 g t) (e : SchemesCurvesNs430 Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j ≤ e.schemesCurvesDef_28.length),
      IsPullback (schemeDef_46 g t h_eq_hyp_9708 e he j hj) (e.schemesCurvesDef_28.schemesCurvesDef_52 j)
        (t.schemesCurvesDef_28.schemesCurvesDef_52 t.length) g := by
  have hlen : e.schemesCurvesDef_28.length = 0 := e.schemes_curves_eq_lem_1652.trans he
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hpb : IsPullback (schemeDef_162 g t h_eq_hyp_9708) (𝟙 Y) (t.proj t.length) g :=
    (IsAbsSchemeLtPred g t h_eq_hyp_9708 t.length le_rfl).2
  have hiso : IsPullback e.isoZero.hom e.isoZero.hom (𝟙 Y) (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have hcomp := hiso.paste_horiz hpb
  simp only [Category.id_comp] at hcomp
  have mvpoly_poly_coeff_eq_lem_106 : schemeDef_46 g t h_eq_hyp_9708 e he 0 hj = e.isoZero.hom ≫ schemeDef_162 g t h_eq_hyp_9708 := by
    show 𝟙 (e.obj 0) ≫ e.isoZero.hom ≫ schemeDef_162 g t h_eq_hyp_9708 ≫ 𝟙 (t.obj t.length) =
      e.isoZero.hom ≫ schemeDef_162 g t h_eq_hyp_9708
    simp
  have hs : e.schemesCurvesDef_28.schemesCurvesDef_52 0 = e.isoZero.hom :=
    (e.abs_eq_lem_860 0).trans e.schemes_curves_eq_lem_10
  have hf : t.schemesCurvesDef_28.schemesCurvesDef_52 t.length = t.proj t.length := t.abs_eq_lem_860 t.length
  rw [mvpoly_poly_coeff_eq_lem_106, hs, hf]
  exact hcomp

private theorem schemes_curves_lt_of_scheme_lem_4 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemesCurvesNs430 X) (h_eq_hyp_9708 : IsCoreArithmeticEqZeroPred40 g t) (e : SchemesCurvesNs430 Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.schemesCurvesDef_28.length),
      e.schemesCurvesDef_28.schemesCurvesDef_78 j ≫ schemeDef_46 g t h_eq_hyp_9708 e he j (le_of_lt hj) =
        schemeDef_46 g t h_eq_hyp_9708 e he (j + 1) hj ≫
          t.schemesCurvesDef_28.ideal_prime_eq_zero_lem (le_of_lt (schemes_curves_lt_of_scheme_lem_6 t e he j hj)) := by
  intro j hj
  have hlen : e.schemesCurvesDef_28.length = 0 := e.schemes_curves_eq_lem_1652.trans he
  exact absurd hj (by rw [hlen]; exact Nat.not_lt_zero j)

private theorem schemes_curves_lt_of_scheme_lem_30 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemesCurvesNs430 X) (h_eq_hyp_9708 : IsCoreArithmeticEqZeroPred40 g t) (e : SchemesCurvesNs430 Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.schemesCurvesDef_28.length),
      e.schemesCurvesDef_28.center j =
        (t.schemesCurvesDef_28.center t.length).comap (schemeDef_46 g t h_eq_hyp_9708 e he j (le_of_lt hj)) := by
  have hlen : e.schemesCurvesDef_28.length = 0 := e.schemes_curves_eq_lem_1652.trans he
  intro j hj
  exact absurd hj (by omega)

private theorem schemes_curves_ne_of_scheme_lem_10 {Y : Scheme.{u}} (e : SchemesCurvesNs430 Y) (he : e.length = 0) :
    ∀ j : ℕ, j < e.schemesCurvesDef_28.length → e.schemesCurvesDef_28.center j ≠ ⊤ := by
  intro j hj
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem schemes_curves_ne_of_supp_scheme_lem_8 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X)
    (h_eq_hyp_9708 : IsCoreArithmeticEqZeroPred40 g t) (e : SchemesCurvesNs430 Y) (h_step_hyp_26352 : e.length = 0) :
    ∀ i : ℕ, i < t.schemesCurvesDef_28.length → (∀ j : ℕ, j < e.schemesCurvesDef_28.length → t.length ≠ i) →
      ∀ z : ↥(t.schemesCurvesDef_28.IsAbsEqPred4 i), z ∈ (t.schemesCurvesDef_28.center i).support →
        ∀ x' : ↥Y, g.base x' ≠ (t.schemesCurvesDef_28.schemesCurvesDef_52 i).base z := by
  intro i hi h_step_hyp_51342 z hz x'
  have hi' : i < t.length := by
    rwa [SchemesCurvesNs430.schemes_curves_eq_lem_1652] at hi
  have hz' : z ∈ (t.center i).support := by
    rwa [SchemesCurvesNs430.schemes_curves_eq_lem_1950] at hz
  have coeff_ne_zero_of_val_lem := h_eq_hyp_9708 i hi' z hz' x'
  rwa [SchemesCurvesNs430.abs_eq_lem_860]

noncomputable def suppSchemeDef_4 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemesCurvesNs430 X)
    (h_eq_hyp_9708 : ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z)
    (e : SchemesCurvesNs430 Y) (he : e.length = 0) :
    SchemesCurvesNs654 g e.schemesCurvesDef_28 t.schemesCurvesDef_28 where
  idx := fun _ => t.length
  map := schemeDef_46 g t h_eq_hyp_9708 e he
  val_fld_276 := schemes_curves_eq_of_scheme_lem_472 t
  prop_fld_948 := schemes_curves_lt_of_scheme_lem_36 t e he
  prop_fld_1242 := schemes_curves_lt_of_scheme_lem_6 t e he
  isPullback := schemes_curves_le_of_scheme_lem_6 g t h_eq_hyp_9708 e he
  step := schemes_curves_lt_of_scheme_lem_4 g t h_eq_hyp_9708 e he
  prop_fld_154 := schemes_curves_lt_of_scheme_lem_30 g t h_eq_hyp_9708 e he
  schemes_curves_ne_of_scheme_lem_2 := schemes_curves_ne_of_scheme_lem_10 e he
  omitted := schemes_curves_ne_of_supp_scheme_lem_8 g t h_eq_hyp_9708 e he

end IsCoreArithmeticEqZeroPred40

section Tail

private theorem schemes_curves_eq_of_scheme_lem_228 {X' : Scheme.{u}} (s' : SchemesCurvesNs430 X')
    (n : SchemesCurvesNs430 (s'.obj s'.length)) (j : ℕ) (hj : j ≤ s'.schemesCurvesDef_28.length) :
    s'.schemesCurvesDef_28.IsAbsEqPred4 j = (s'.schemesCurvesDef_40 n).schemesCurvesDef_28.IsAbsEqPred4 j := by
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652] at hj
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_2034 s' j, SchemesCurvesNs430.schemes_curves_eq_lem_2034 (s'.schemesCurvesDef_40 n) j,
    SchemesCurvesNs430.schemes_curves_lt_lem_2 s' n hj]

private theorem integral_le_lem_122 {X' : Scheme.{u}} (s' : SchemesCurvesNs430 X')
    (n : SchemesCurvesNs430 (s'.obj s'.length)) (hn : n.length = 0) (j : ℕ) (hj : j ≤ s'.schemesCurvesDef_28.length) :
    j ≤ (s'.schemesCurvesDef_40 n).schemesCurvesDef_28.length := by
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652] at hj
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652, SchemesCurvesNs430.schemes_curves_le_lem_390, hn]
  omega

private noncomputable def contDef_46 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemesCurvesNs430 X')
    (s : SchemesCurvesNs174 X) (n : SchemesCurvesNs430 (s'.obj s'.length)) (hn : n.length = 0)
    (c : SchemesCurvesNs654 φ (s'.schemesCurvesDef_40 n).schemesCurvesDef_28 s) (j : ℕ) (hj : j ≤ s'.schemesCurvesDef_28.length) :
    s'.schemesCurvesDef_28.IsAbsEqPred4 j ⟶ s.IsAbsEqPred4 (c.idx j) :=
  eqToHom (schemes_curves_eq_of_scheme_lem_228 s' n j hj) ≫ c.map j (integral_le_lem_122 s' n hn j hj)

private theorem schemes_curves_eq_of_scheme_lem_104 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemesCurvesNs430 X')
    (s : SchemesCurvesNs174 X) (n : SchemesCurvesNs430 (s'.obj s'.length)) (hn : n.length = 0)
    (c : SchemesCurvesNs654 φ (s'.schemesCurvesDef_40 n).schemesCurvesDef_28 s) : c.idx s'.schemesCurvesDef_28.length = s.length := by
  have h1 : (s'.schemesCurvesDef_40 n).schemesCurvesDef_28.length = s'.schemesCurvesDef_28.length := by
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652, SchemesCurvesNs430.schemes_curves_eq_lem_1652, SchemesCurvesNs430.schemes_curves_le_lem_390, hn]
    omega
  rw [← h1]
  exact c.val_fld_276

private theorem schemes_curves_lt_of_scheme_lem_32 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemesCurvesNs430 X')
    (s : SchemesCurvesNs174 X) (n : SchemesCurvesNs430 (s'.obj s'.length)) (hn : n.length = 0)
    (c : SchemesCurvesNs654 φ (s'.schemesCurvesDef_40 n).schemesCurvesDef_28 s) :
    ∀ j : ℕ, j < s'.schemesCurvesDef_28.length → c.idx j < s.length := by
  intro j hj
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652] at hj
  have h : j < (s'.schemesCurvesDef_40 n).schemesCurvesDef_28.length := by
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652, SchemesCurvesNs430.schemes_curves_le_lem_390, hn]
    omega
  exact c.prop_fld_948 j h

private theorem schemes_curves_lt_of_scheme_lem_12 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemesCurvesNs430 X')
    (s : SchemesCurvesNs174 X) (n : SchemesCurvesNs430 (s'.obj s'.length)) (hn : n.length = 0)
    (c : SchemesCurvesNs654 φ (s'.schemesCurvesDef_40 n).schemesCurvesDef_28 s) :
    ∀ j : ℕ, j < s'.schemesCurvesDef_28.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652] at hj
  refine c.prop_fld_1242 j ?_
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652, SchemesCurvesNs430.schemes_curves_le_lem_390, hn]
  omega

private theorem schemes_curves_eq_of_scheme_lem_340 {A B C : Scheme.{u}} (h : A = B) (h' : B = A)
    (g : A ⟶ C) : eqToHom h ≫ eqToHom h' ≫ g = g := by
  subst h
  simp

private theorem schemes_curves_eq_of_scheme_lem_88 {X' : Scheme.{u}} (s' : SchemesCurvesNs430 X')
    (n : SchemesCurvesNs430 (s'.obj s'.length)) (j : ℕ) (hj : j ≤ s'.schemesCurvesDef_28.length) :
    eqToHom (schemes_curves_eq_of_scheme_lem_228 s' n j hj) ≫ (s'.schemesCurvesDef_40 n).schemesCurvesDef_28.schemesCurvesDef_52 j = s'.schemesCurvesDef_28.schemesCurvesDef_52 j := by
  have hjl : j ≤ s'.length := by rwa [SchemesCurvesNs430.schemes_curves_eq_lem_1652] at hj
  have h1 : (s'.schemesCurvesDef_40 n).schemesCurvesDef_28.schemesCurvesDef_52 j = (s'.schemesCurvesDef_40 n).proj j :=
    SchemesCurvesNs430.abs_eq_lem_860 (s'.schemesCurvesDef_40 n) j
  have h2 : s'.schemesCurvesDef_28.schemesCurvesDef_52 j = s'.proj j := SchemesCurvesNs430.abs_eq_lem_860 s' j
  rw [h1, h2, SchemesCurvesNs430.schemes_curves_eq_lem_236 s' n hjl]
  exact schemes_curves_eq_of_scheme_lem_340 _ _ _

private theorem schemes_curves_le_of_scheme_lem_120 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemesCurvesNs430 X')
    (s : SchemesCurvesNs174 X) (n : SchemesCurvesNs430 (s'.obj s'.length)) (hn : n.length = 0)
    (c : SchemesCurvesNs654 φ (s'.schemesCurvesDef_40 n).schemesCurvesDef_28 s) :
    ∀ (j : ℕ) (hj : j ≤ s'.schemesCurvesDef_28.length),
      IsPullback (contDef_46 φ s' s n hn c j hj) (s'.schemesCurvesDef_28.schemesCurvesDef_52 j) (s.schemesCurvesDef_52 (c.idx j)) φ := by
  intro j hj
  have hc := c.isPullback j (integral_le_lem_122 s' n hn j hj)
  have hsq : CommSq (eqToHom (schemes_curves_eq_of_scheme_lem_228 s' n j hj)) (s'.schemesCurvesDef_28.schemesCurvesDef_52 j)
      ((s'.schemesCurvesDef_40 n).schemesCurvesDef_28.schemesCurvesDef_52 j) (𝟙 X') := by
    constructor
    rw [Category.comp_id]
    exact schemes_curves_eq_of_scheme_lem_88 s' n j hj
  have hiso : IsPullback (eqToHom (schemes_curves_eq_of_scheme_lem_228 s' n j hj)) (s'.schemesCurvesDef_28.schemesCurvesDef_52 j)
      ((s'.schemesCurvesDef_40 n).schemesCurvesDef_28.schemesCurvesDef_52 j) (𝟙 X') := IsPullback.of_horiz_isIso hsq
  have h_step_hyp_48722 := hiso.paste_horiz hc
  rw [Category.id_comp] at h_step_hyp_48722
  exact h_step_hyp_48722

private theorem schemes_curves_eq_of_scheme_lem_474 {A B A' B' : Scheme.{u}} (f : A ⟶ B) (f' : A' ⟶ B')
    (hA : A = A') (hB : B = B') (h : f' = eqToHom hA.symm ≫ f ≫ eqToHom hB) :
    f ≫ eqToHom hB = eqToHom hA ≫ f' := by
  subst hA
  subst hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  exact h.symm

private theorem schemes_curves_lt_of_scheme_lem_8 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemesCurvesNs430 X')
    (s : SchemesCurvesNs174 X) (n : SchemesCurvesNs430 (s'.obj s'.length)) (hn : n.length = 0)
    (c : SchemesCurvesNs654 φ (s'.schemesCurvesDef_40 n).schemesCurvesDef_28 s) :
    ∀ (j : ℕ) (hj : j < s'.schemesCurvesDef_28.length),
      s'.schemesCurvesDef_28.schemesCurvesDef_78 j ≫ contDef_46 φ s' s n hn c j (le_of_lt hj) =
        contDef_46 φ s' s n hn c (j + 1) hj ≫
          s.ideal_prime_eq_zero_lem (le_of_lt (schemes_curves_lt_of_scheme_lem_12 φ s' s n hn c j hj)) := by
  intro j hj
  have hjl : j < s'.length := by rwa [SchemesCurvesNs430.schemes_curves_eq_lem_1652] at hj
  have hjc : j < (s'.schemesCurvesDef_40 n).schemesCurvesDef_28.length := by
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652, SchemesCurvesNs430.schemes_curves_le_lem_390, hn]
    omega
  have h_eq_hyp_322 : s'.schemesCurvesDef_28.schemesCurvesDef_78 j ≫ eqToHom (schemes_curves_eq_of_scheme_lem_228 s' n j (le_of_lt hj)) =
      eqToHom (schemes_curves_eq_of_scheme_lem_228 s' n (j + 1) hj) ≫ (s'.schemesCurvesDef_40 n).schemesCurvesDef_28.schemesCurvesDef_78 j := by
    refine schemes_curves_eq_of_scheme_lem_474 (s'.schemesCurvesDef_28.schemesCurvesDef_78 j) ((s'.schemesCurvesDef_40 n).schemesCurvesDef_28.schemesCurvesDef_78 j)
      (schemes_curves_eq_of_scheme_lem_228 s' n (j + 1) hj) (schemes_curves_eq_of_scheme_lem_228 s' n j (le_of_lt hj)) ?_
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_3706, SchemesCurvesNs430.schemes_curves_eq_lem_3706]
    exact SchemesCurvesNs430.schemes_curves_eq_lem_240 s' n hjl
  have core_arithmetic_exists_lem_630 : (s'.schemesCurvesDef_40 n).schemesCurvesDef_28.schemesCurvesDef_78 j ≫ c.map j (integral_le_lem_122 s' n hn j (le_of_lt hj)) =
      c.map (j + 1) (integral_le_lem_122 s' n hn (j + 1) hj) ≫
        s.ideal_prime_eq_zero_lem (le_of_lt (schemes_curves_lt_of_scheme_lem_12 φ s' s n hn c j hj)) := c.step j hjc
  show s'.schemesCurvesDef_28.schemesCurvesDef_78 j ≫
      eqToHom (schemes_curves_eq_of_scheme_lem_228 s' n j (le_of_lt hj)) ≫ c.map j (integral_le_lem_122 s' n hn j (le_of_lt hj)) =
    (eqToHom (schemes_curves_eq_of_scheme_lem_228 s' n (j + 1) hj) ≫ c.map (j + 1) (integral_le_lem_122 s' n hn (j + 1) hj)) ≫
      s.ideal_prime_eq_zero_lem (le_of_lt (schemes_curves_lt_of_scheme_lem_12 φ s' s n hn c j hj))
  rw [← Category.assoc, h_eq_hyp_322, Category.assoc, core_arithmetic_exists_lem_630, Category.assoc]

private theorem schemes_curves_eq_of_ideal_scheme_lem_510 {A B : Scheme.{u}} (h : A = B) (h' : B = A)
    (I : A.IdealSheafData) : (I.comap (eqToHom h')).comap (eqToHom h) = I := by
  subst h
  simp

private theorem schemes_curves_lt_of_scheme_lem_14 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemesCurvesNs430 X')
    (s : SchemesCurvesNs174 X) (n : SchemesCurvesNs430 (s'.obj s'.length)) (hn : n.length = 0)
    (c : SchemesCurvesNs654 φ (s'.schemesCurvesDef_40 n).schemesCurvesDef_28 s) :
    ∀ (j : ℕ) (hj : j < s'.schemesCurvesDef_28.length),
      s'.schemesCurvesDef_28.center j = (s.center (c.idx j)).comap (contDef_46 φ s' s n hn c j (le_of_lt hj)) := by
  intro j hj
  have hjl : j < s'.length := by rwa [SchemesCurvesNs430.schemes_curves_eq_lem_1652] at hj
  have hj' : j < (s'.schemesCurvesDef_40 n).schemesCurvesDef_28.length := by
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652, SchemesCurvesNs430.schemes_curves_le_lem_390, hn]
    omega
  have hc : (s'.schemesCurvesDef_40 n).schemesCurvesDef_28.center j =
      (s.center (c.idx j)).comap (c.map j (integral_le_lem_122 s' n hn j (le_of_lt hj))) :=
    c.prop_fld_154 j hj'
  show s'.schemesCurvesDef_28.center j =
      (s.center (c.idx j)).comap
        (eqToHom (schemes_curves_eq_of_scheme_lem_228 s' n j (le_of_lt hj)) ≫ c.map j (integral_le_lem_122 s' n hn j (le_of_lt hj)))
  rw [Scheme.IdealSheafData.comap_comp, ← hc, SchemesCurvesNs430.schemes_curves_eq_lem_1950 s' j,
    SchemesCurvesNs430.schemes_curves_eq_lem_1950 (s'.schemesCurvesDef_40 n) j, SchemesCurvesNs430.schemes_curves_eq_lem_2402 s' n hjl]
  exact (schemes_curves_eq_of_ideal_scheme_lem_510 _ _ _).symm

private theorem schemes_curves_ne_of_scheme_lem {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemesCurvesNs430 X')
    (s : SchemesCurvesNs174 X) (n : SchemesCurvesNs430 (s'.obj s'.length)) (hn : n.length = 0)
    (c : SchemesCurvesNs654 φ (s'.schemesCurvesDef_40 n).schemesCurvesDef_28 s) :
    ∀ j : ℕ, j < s'.schemesCurvesDef_28.length → s'.schemesCurvesDef_28.center j ≠ ⊤ := by
  intro j hj
  have hjl : j < s'.length := by rwa [SchemesCurvesNs430.schemes_curves_eq_lem_1652] at hj
  have hjc : j < (s'.schemesCurvesDef_40 n).schemesCurvesDef_28.length := by
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652, SchemesCurvesNs430.schemes_curves_le_lem_390, hn]
    omega
  have coeff_ne_zero_of_val_lem := c.schemes_curves_ne_of_scheme_lem_2 j hjc
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1950, SchemesCurvesNs430.schemes_curves_eq_lem_2402 s' n hjl] at coeff_ne_zero_of_val_lem
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1950]
  intro htop
  rw [htop] at coeff_ne_zero_of_val_lem
  exact coeff_ne_zero_of_val_lem (Scheme.IdealSheafData.comap_top _)

private theorem schemes_curves_ne_of_supp_scheme_lem_6 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemesCurvesNs430 X')
    (s : SchemesCurvesNs174 X) (n : SchemesCurvesNs430 (s'.obj s'.length)) (hn : n.length = 0)
    (c : SchemesCurvesNs654 φ (s'.schemesCurvesDef_40 n).schemesCurvesDef_28 s) :
    ∀ i : ℕ, i < s.length → (∀ j : ℕ, j < s'.schemesCurvesDef_28.length → c.idx j ≠ i) →
      ∀ z : ↥(s.IsAbsEqPred4 i), z ∈ (s.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ (s.schemesCurvesDef_52 i).base z := by
  intro i hi h_step_hyp_49642
  refine c.omitted i hi ?_
  intro j hj
  refine h_step_hyp_49642 j ?_
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652, SchemesCurvesNs430.schemes_curves_le_lem_390, hn] at hj
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652]
  omega

noncomputable def schemeDef_264 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemesCurvesNs430 X')
    (s : SchemesCurvesNs174 X) (n : SchemesCurvesNs430 (s'.obj s'.length)) (hn : n.length = 0)
    (c : SchemesCurvesNs654 φ (s'.schemesCurvesDef_40 n).schemesCurvesDef_28 s) :
    SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s where
  idx := c.idx
  map := contDef_46 φ s' s n hn c
  val_fld_276 := schemes_curves_eq_of_scheme_lem_104 φ s' s n hn c
  prop_fld_948 := schemes_curves_lt_of_scheme_lem_32 φ s' s n hn c
  prop_fld_1242 := schemes_curves_lt_of_scheme_lem_12 φ s' s n hn c
  isPullback := schemes_curves_le_of_scheme_lem_120 φ s' s n hn c
  step := schemes_curves_lt_of_scheme_lem_8 φ s' s n hn c
  prop_fld_154 := schemes_curves_lt_of_scheme_lem_14 φ s' s n hn c
  schemes_curves_ne_of_scheme_lem_2 := schemes_curves_ne_of_scheme_lem φ s' s n hn c
  omitted := schemes_curves_ne_of_supp_scheme_lem_6 φ s' s n hn c

end Tail

section Lifts

theorem schemes_curves_prop_of_ideal_scheme_lem_210 {Y T T' : Scheme.{u}} {π : T' ⟶ T}
    {I : T.IdealSheafData} (hB : SchemesCurvesNs742 π I) (u : Y ⟶ T) (htop : I.comap u = ⊤) :
    IsIso (pullback.snd π u) := by
  have h_step_hyp_22614 : SchemesCurvesNs714 (I.comap u) := by
    rw [htop]
    exact ideal_prop_of_scheme_lem_4 Y
  obtain ⟨k, hk, -⟩ := hB.schemes_curves_eq_of_ideal_scheme_lem Y u h_step_hyp_22614
  have hw : k ≫ π = 𝟙 Y ≫ u := by rw [hk, Category.id_comp]
  have h_step_hyp_47086 : SchemesCurvesNs714 (I.comap (pullback.snd π u ≫ u)) := by
    have hc : I.comap (pullback.snd π u ≫ u) = (I.comap u).comap (pullback.snd π u) := by
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hc, htop]
    exact ideal_prop_of_scheme_lem_8 _
  refine ⟨⟨pullback.lift k (𝟙 Y) hw, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      refine hB.inj_eq_of_mvpoly_poly_lem h_step_hyp_47086 ?_ pullback.condition
      rw [Category.assoc, hk]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  · rw [pullback.lift_snd]

theorem schemes_curves_eq_of_ideal_scheme_lem_904 {Y T T' : Scheme.{u}} {π : T' ⟶ T}
    {I : T.IdealSheafData} (hB : SchemesCurvesNs742 π I) (u : Y ⟶ T) (htop : I.comap u = ⊤) :
    ∃ v : Y ⟶ T', IsPullback v (𝟙 Y) π u ∧ v ≫ π = u := by
  have hiso : IsIso (pullback.snd π u) := schemes_curves_prop_of_ideal_scheme_lem_210 hB u htop
  refine ⟨inv (pullback.snd π u) ≫ pullback.fst π u, ?_, ?_⟩
  · refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (pullback.snd π u)).symm ?_ ?_
    · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.id_comp]
    · simp
    · simp
  · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]

theorem schemes_curves_eq_of_scheme_lem_20 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (t : SchemesCurvesNs430 X) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) (htop : (t.center i).comap u = ⊤) :
    ∃ v : Y ⟶ t.obj (i + 1), IsPullback v (𝟙 Y) (t.proj (i + 1)) g ∧ v ≫ t.map i = u := by
  obtain ⟨v, core_arithmetic_eq_lem_15176, hvc⟩ := schemes_curves_eq_of_ideal_scheme_lem_904 (t.prop_fld_1030 i hi) u htop
  refine ⟨v, ?_, hvc⟩
  have h_step_hyp_48722 := core_arithmetic_eq_lem_15176.paste_vert hu
  simp only [Category.comp_id] at h_step_hyp_48722
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1588]
  exact h_step_hyp_48722

theorem schemes_curves_prop_of_scheme_lem_248 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X)
    (h : ∀ i : ℕ, i < t.length → ∀ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g →
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i ≤ t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g := by
  intro i
  induction i with
  | zero =>
      intro _
      exact ⟨g ≫ t.isoZero.inv, schemes_curves_prop_of_scheme_lem_152 g t⟩
  | succ i ih =>
      intro hi
      have hi' : i < t.length := by omega
      obtain ⟨u, hu⟩ := ih (le_of_lt hi')
      obtain ⟨v, core_arithmetic_eq_lem_15176, -⟩ :=
        schemes_curves_eq_of_scheme_lem_20 g t i hi' u hu (h i hi' u hu)
      exact ⟨v, core_arithmetic_eq_lem_15176⟩

theorem schemes_curves_prop_of_supp_scheme_lem {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : SchemesCurvesNs430 X)
    (h_eq_hyp_9708 : ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z) :
    ∀ i : ℕ, i ≤ t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g := by
  intro i hi
  exact ⟨(IsAbsSchemeLtPred g t h_eq_hyp_9708 i hi).1, (IsAbsSchemeLtPred g t h_eq_hyp_9708 i hi).2⟩

theorem schemes_curves_ne_of_ideal_supp_lem_6 {X Y T : Scheme.{u}} (g : Y ⟶ X) (π : T ⟶ X)
    (I : T.IdealSheafData) (u : Y ⟶ T) (hu : IsPullback u (𝟙 Y) π g)
    (htop : I.comap u = ⊤) :
    ∀ z : ↥T, z ∈ I.support → ∀ y : ↥Y, g.base y ≠ π.base z := by
  intro z hz y hy
  obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback z y hy.symm
  have h5 : (hu.isoPullback.inv ≫ u).base w = (pullback.fst π g).base w :=
    congrArg (fun f : pullback π g ⟶ T => f.base w) hu.isoPullback_inv_fst
  have h4 : u.base (hu.isoPullback.inv.base w) = z :=
    ((schemes_curves_eq_of_scheme_lem_884 hu.isoPullback.inv u w).symm.trans h5).trans hw1
  have hmem : hu.isoPullback.inv.base w ∈ (I.comap u).support :=
    Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr (by rw [h4]; exact hz)
  have hsupp : (I.comap u).support = ⊥ :=
    (Scheme.IdealSheafData.support_eq_bot_iff _).mpr htop
  rw [hsupp] at hmem
  have h_mem_hyp_2002 : hu.isoPullback.inv.base w ∈ ((⊥ : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := hmem
  rw [TopologicalSpace.Closeds.coe_bot] at h_mem_hyp_2002
  simp at h_mem_hyp_2002

theorem schemes_curves_ne_of_supp_scheme_lem_4 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X)
    (h : ∀ i : ℕ, i < t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g ∧
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z := by
  intro i hi
  obtain ⟨u, hu, htop⟩ := h i hi
  exact schemes_curves_ne_of_ideal_supp_lem_6 g (t.proj i) (t.center i) u hu htop

theorem schemes_curves_ne_of_supp_scheme_lem_2 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X)
    (h : ∀ i : ℕ, i < t.length → ∀ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g →
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z := by
  refine schemes_curves_ne_of_supp_scheme_lem_4 g t ?_
  intro i hi
  obtain ⟨u, hu⟩ := schemes_curves_prop_of_scheme_lem_248 g t h i (le_of_lt hi)
  exact ⟨u, hu, h i hi u hu⟩

end Lifts

section h_step_hyp_26346

private theorem supp_mem_of_scheme_lem_4 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (n : SchemesCurvesNs430 (s.obj s.length)) :
    ∀ (i : ℕ) (z : ↥(n.obj i)), z ∈ (n.center i).support →
      ∃ z' : ↥((s.schemesCurvesDef_40 n).obj (s.length + i)),
        z' ∈ ((s.schemesCurvesDef_40 n).center (s.length + i)).support ∧
          ((s.schemesCurvesDef_40 n).proj (s.length + i)).base z' =
            (s.proj s.length).base ((n.proj i).base z) := by
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | h_step_hyp_37166
  · intro z hz
    simp only [Nat.add_zero]
    have hh : (s.schemesCurvesDef_40 n).obj s.length = s.obj s.length :=
      SchemesCurvesNs430.schemes_curves_lt_lem_2 s n (le_refl s.length)
    refine ⟨(eqToHom hh.symm).base (n.isoZero.hom.base z), ?_, ?_⟩
    · rw [SchemesCurvesNs430.schemes_curves_eq_lem_2336]
      refine Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr ?_
      rw [schemes_curves_eq_of_scheme_lem_868, schemes_curves_eq_of_scheme_lem_1092]
      refine Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr ?_
      rw [schemes_curves_eq_of_scheme_lem_1098]
      exact hz
    · rw [SchemesCurvesNs430.schemes_curves_eq_lem_236 s n (le_refl s.length), schemes_curves_eq_of_scheme_lem_884,
        schemes_curves_eq_of_scheme_lem_868, schemes_curves_eq_of_scheme_lem_1092, SchemesCurvesNs430.schemes_curves_eq_lem_10]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨i - 1, by omega⟩
    intro z hz
    have hgt : s.length < s.length + (k + 1) := by omega
    have h1 : (s.schemesCurvesDef_40 n).obj (s.length + (k + 1)) =
        n.obj (s.length + (k + 1) - s.length) := SchemesCurvesNs430.schemes_curves_eq_lem_602 s n hgt
    have hsub : s.length + (k + 1) - s.length = k + 1 := by omega
    have hobj : n.obj (k + 1) = (s.schemesCurvesDef_40 n).obj (s.length + (k + 1)) := by
      rw [h1, hsub]
    refine ⟨(eqToHom hobj).base z, ?_, ?_⟩
    · rw [SchemesCurvesNs430.schemes_curves_eq_lem_2042 s n hgt]
      refine Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr ?_
      rw [schemes_curves_eq_of_scheme_lem_868]
      exact supp_mem_of_scheme_lem_2 n hsub.symm _ z hz
    · rw [SchemesCurvesNs430.schemes_curves_eq_lem_824 s n hgt, schemes_curves_eq_of_scheme_lem_884, schemes_curves_eq_of_scheme_lem_884,
        schemes_curves_eq_of_scheme_lem_868, schemes_curves_eq_of_scheme_lem_494 n hsub.symm]

private theorem schemes_curves_prop_of_supp_scheme_lem_2 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemesCurvesNs430 X')
    (s : SchemesCurvesNs430 X) (n : SchemesCurvesNs430 (s.obj s.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (h_step_hyp_49642 : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.schemesCurvesDef_40 n).obj i), z ∈ ((s.schemesCurvesDef_40 n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.schemesCurvesDef_40 n).proj i).base z) :
    IsCoreArithmeticEqZeroPred40 c.schemesCurvesDef_12 n := by
  intro i hi z hz y h_step_hyp_48096
  obtain ⟨z', hz', hp⟩ := supp_mem_of_scheme_lem_4 s n i z hz
  have hst : s.schemesCurvesDef_28.schemesCurvesDef_52 s.schemesCurvesDef_28.length = s.proj s.length :=
    SchemesCurvesNs430.abs_eq_lem_860 s s.length
  have hw : c.schemesCurvesDef_12 ≫ s.schemesCurvesDef_28.schemesCurvesDef_52 s.schemesCurvesDef_28.length
      = s'.schemesCurvesDef_28.schemesCurvesDef_52 s'.schemesCurvesDef_28.length ≫ φ := c.schemes_curves_prop_lem_648.w
  have h0 := congrArg (fun f : s'.schemesCurvesDef_28.IsAbsEqPred4 s'.schemesCurvesDef_28.length ⟶ X => f.base y) hw
  have hA := schemes_curves_eq_of_scheme_lem_884 c.schemesCurvesDef_12 (s.schemesCurvesDef_28.schemesCurvesDef_52 s.schemesCurvesDef_28.length) y
  have hB := schemes_curves_eq_of_scheme_lem_884 (s'.schemesCurvesDef_28.schemesCurvesDef_52 s'.schemesCurvesDef_28.length) φ y
  have h1 : (s.schemesCurvesDef_28.schemesCurvesDef_52 s.schemesCurvesDef_28.length).base (c.schemesCurvesDef_12.base y)
      = φ.base ((s'.schemesCurvesDef_28.schemesCurvesDef_52 s'.schemesCurvesDef_28.length).base y) :=
    hA.symm.trans (h0.trans hB)
  have h3 : (s.schemesCurvesDef_28.schemesCurvesDef_52 s.schemesCurvesDef_28.length).base (c.schemesCurvesDef_12.base y)
      = (s.proj s.length).base (c.schemesCurvesDef_12.base y) :=
    congrArg (fun f : s.obj s.length ⟶ X => f.base (c.schemesCurvesDef_12.base y)) hst
  refine h_step_hyp_49642 (s.length + i) (Nat.le_add_right _ _) (by omega) z' hz'
      ((s'.schemesCurvesDef_28.schemesCurvesDef_52 s'.schemesCurvesDef_28.length).base y) ?_
  exact (h1.symm.trans h3).trans
    ((congrArg (fun w : ↥(s.obj s.length) => (s.proj s.length).base w) h_step_hyp_48096).trans hp.symm)

private theorem schemes_curves_prop_of_scheme_lem_38 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X)
    (h_eq_hyp_9708 : IsCoreArithmeticEqZeroPred40 g t) :
    ∃ u : Y ⟶ t.obj t.length, IsPullback u (𝟙 Y) (t.proj t.length) g :=
  schemes_curves_prop_of_scheme_lem_248 g t
    (fun i hi u hu => schemes_curves_eq_of_ideal_supp_lem_16 g (t.proj i) (t.center i) (h_eq_hyp_9708 i hi) u hu)
    t.length le_rfl

private noncomputable def schemeDef_190 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X)
    (h_eq_hyp_9708 : IsCoreArithmeticEqZeroPred40 g t) : Y ⟶ t.obj t.length :=
  (schemes_curves_prop_of_scheme_lem_38 g t h_eq_hyp_9708).choose

private theorem schemes_curves_prop_of_scheme_lem_360 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X)
    (h_eq_hyp_9708 : IsCoreArithmeticEqZeroPred40 g t) :
    IsPullback (schemeDef_190 g t h_eq_hyp_9708) (𝟙 Y) (t.proj t.length) g :=
  (schemes_curves_prop_of_scheme_lem_38 g t h_eq_hyp_9708).choose_spec

private noncomputable def schemeDef_38 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X)
    (h_eq_hyp_9708 : IsCoreArithmeticEqZeroPred40 g t) (e : SchemesCurvesNs430 Y) (he : e.length = 0)
    (j : ℕ) (hj : j ≤ e.schemesCurvesDef_28.length) : e.schemesCurvesDef_28.IsAbsEqPred4 j ⟶ t.schemesCurvesDef_28.IsAbsEqPred4 t.length :=
  eqToHom (schemes_curves_eq_of_scheme_lem_380 e he j hj) ≫ e.isoZero.hom ≫ schemeDef_190 g t h_eq_hyp_9708 ≫
    eqToHom (t.schemes_curves_eq_lem_2034 t.length).symm

private theorem schemes_curves_le_of_scheme_lem_8 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X)
    (h_eq_hyp_9708 : IsCoreArithmeticEqZeroPred40 g t) (e : SchemesCurvesNs430 Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j ≤ e.schemesCurvesDef_28.length),
      IsPullback (schemeDef_38 g t h_eq_hyp_9708 e he j hj) (e.schemesCurvesDef_28.schemesCurvesDef_52 j)
        (t.schemesCurvesDef_28.schemesCurvesDef_52 t.length) g := by
  have hlen : e.schemesCurvesDef_28.length = 0 := e.schemes_curves_eq_lem_1652.trans he
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hpb : IsPullback (schemeDef_190 g t h_eq_hyp_9708) (𝟙 Y) (t.proj t.length) g :=
    schemes_curves_prop_of_scheme_lem_360 g t h_eq_hyp_9708
  have hiso : IsPullback e.isoZero.hom e.isoZero.hom (𝟙 Y) (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have hcomp := hiso.paste_horiz hpb
  simp only [Category.id_comp] at hcomp
  have mvpoly_poly_coeff_eq_lem_106 : schemeDef_38 g t h_eq_hyp_9708 e he 0 hj =
      e.isoZero.hom ≫ schemeDef_190 g t h_eq_hyp_9708 := by
    show 𝟙 (e.obj 0) ≫ e.isoZero.hom ≫ schemeDef_190 g t h_eq_hyp_9708 ≫ 𝟙 (t.obj t.length) =
      e.isoZero.hom ≫ schemeDef_190 g t h_eq_hyp_9708
    simp
  have hs : e.schemesCurvesDef_28.schemesCurvesDef_52 0 = e.isoZero.hom :=
    (e.abs_eq_lem_860 0).trans e.schemes_curves_eq_lem_10
  have hf : t.schemesCurvesDef_28.schemesCurvesDef_52 t.length = t.proj t.length := t.abs_eq_lem_860 t.length
  rw [mvpoly_poly_coeff_eq_lem_106, hs, hf]
  exact hcomp

private theorem schemes_curves_lt_of_scheme_lem_22 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X)
    (h_eq_hyp_9708 : IsCoreArithmeticEqZeroPred40 g t) (e : SchemesCurvesNs430 Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.schemesCurvesDef_28.length),
      e.schemesCurvesDef_28.schemesCurvesDef_78 j ≫ schemeDef_38 g t h_eq_hyp_9708 e he j (le_of_lt hj) =
        schemeDef_38 g t h_eq_hyp_9708 e he (j + 1) hj ≫
          t.schemesCurvesDef_28.ideal_prime_eq_zero_lem (le_of_lt (schemes_curves_lt_of_scheme_lem_6 t e he j hj)) := by
  intro j hj
  have hlen : e.schemesCurvesDef_28.length = 0 := e.schemes_curves_eq_lem_1652.trans he
  exact absurd hj (by rw [hlen]; exact Nat.not_lt_zero j)

private theorem schemes_curves_lt_of_scheme_lem_2 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X)
    (h_eq_hyp_9708 : IsCoreArithmeticEqZeroPred40 g t) (e : SchemesCurvesNs430 Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.schemesCurvesDef_28.length),
      e.schemesCurvesDef_28.center j =
        (t.schemesCurvesDef_28.center t.length).comap (schemeDef_38 g t h_eq_hyp_9708 e he j (le_of_lt hj)) := by
  have hlen : e.schemesCurvesDef_28.length = 0 := e.schemes_curves_eq_lem_1652.trans he
  intro j hj
  exact absurd hj (by omega)

private noncomputable def schemeDef_194 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : SchemesCurvesNs430 X)
    (h_eq_hyp_9708 : IsCoreArithmeticEqZeroPred40 g t) (e : SchemesCurvesNs430 Y) (he : e.length = 0) :
    SchemesCurvesNs654 g e.schemesCurvesDef_28 t.schemesCurvesDef_28 where
  idx := fun _ => t.length
  map := schemeDef_38 g t h_eq_hyp_9708 e he
  val_fld_276 := schemes_curves_eq_of_scheme_lem_472 t
  prop_fld_948 := schemes_curves_lt_of_scheme_lem_36 t e he
  prop_fld_1242 := schemes_curves_lt_of_scheme_lem_6 t e he
  isPullback := schemes_curves_le_of_scheme_lem_8 g t h_eq_hyp_9708 e he
  step := schemes_curves_lt_of_scheme_lem_22 g t h_eq_hyp_9708 e he
  prop_fld_154 := schemes_curves_lt_of_scheme_lem_2 g t h_eq_hyp_9708 e he
  schemes_curves_ne_of_scheme_lem_2 := schemes_curves_ne_of_scheme_lem_10 e he
  omitted := schemes_curves_ne_of_supp_scheme_lem_8 g t h_eq_hyp_9708 e he

theorem schemes_curves_nonempty_of_supp_scheme_lem {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemesCurvesNs430 X')
    (s : SchemesCurvesNs430 X) (n : SchemesCurvesNs430 (s.obj s.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (h_step_hyp_49642 : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.schemesCurvesDef_40 n).obj i), z ∈ ((s.schemesCurvesDef_40 n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.schemesCurvesDef_40 n).proj i).base z) :
    Nonempty (SchemesCurvesNs654 φ s'.schemesCurvesDef_28 (s.schemesCurvesDef_40 n).schemesCurvesDef_28) := by
  have h_eq_hyp_9708 : IsCoreArithmeticEqZeroPred40 c.schemesCurvesDef_12 n := schemes_curves_prop_of_supp_scheme_lem_2 φ s' s n c h_step_hyp_49642
  have hE : (schemeDef_30 (s'.obj s'.length)).length = 0 :=
    scheme_eq_zero_lem_2 (s'.obj s'.length)
  have e₀ : SchemesCurvesNs654 c.schemesCurvesDef_12 (schemeDef_30 (s'.obj s'.length)).schemesCurvesDef_28 n.schemesCurvesDef_28 :=
    schemeDef_194 c.schemesCurvesDef_12 n h_eq_hyp_9708 (schemeDef_30 (s'.obj s'.length)) hE
  exact ⟨schemeDef_264 φ s' (s.schemesCurvesDef_40 n).schemesCurvesDef_28 (schemeDef_30 (s'.obj s'.length)) hE
    (SchemesCurvesNs654.schemesCurvesDef_40 s n s' (schemeDef_30 (s'.obj s'.length)) c e₀)⟩

noncomputable def suppSchemeDef_2 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemesCurvesNs430 X')
    (s : SchemesCurvesNs430 X) (n : SchemesCurvesNs430 (s.obj s.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (h_step_hyp_49642 : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.schemesCurvesDef_40 n).obj i), z ∈ ((s.schemesCurvesDef_40 n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.schemesCurvesDef_40 n).proj i).base z) :
    SchemesCurvesNs654 φ s'.schemesCurvesDef_28 (s.schemesCurvesDef_40 n).schemesCurvesDef_28 :=
  (schemes_curves_nonempty_of_supp_scheme_lem φ s' s n c h_step_hyp_49642).some

end h_step_hyp_26346

end SchemesCurvesNs654

end SchemesCurvesNs936

end
