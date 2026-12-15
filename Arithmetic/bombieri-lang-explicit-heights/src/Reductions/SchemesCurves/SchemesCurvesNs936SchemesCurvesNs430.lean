import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

structure SchemesCurvesNs430 (X : Scheme.{u}) : Type (u + 1) where
  length : ℕ
  obj : ℕ → Scheme.{u}
  map : ∀ i : ℕ, obj (i + 1) ⟶ obj i
  isoZero : obj 0 ≅ X
  center : ∀ i : ℕ, (obj i).IdealSheafData
  prop_fld_1030 : ∀ i, i < length → SchemesCurvesNs742 (map i) (center i)

namespace SchemesCurvesNs430

variable {X : Scheme.{u}}

def proj (d : SchemesCurvesNs430 X) : ∀ i : ℕ, d.obj i ⟶ X
  | 0 => d.isoZero.hom
  | (i + 1) => d.map i ≫ proj d i

@[simp]
theorem schemes_curves_eq_lem_10 (d : SchemesCurvesNs430 X) : proj d 0 = d.isoZero.hom := rfl

@[simp]
theorem schemes_curves_eq_lem_1588 (d : SchemesCurvesNs430 X) (i : ℕ) :
    proj d (i + 1) = d.map i ≫ proj d i := rfl

private def absDef_226 (d : SchemesCurvesNs430 X) (i : ℕ) : ∀ k : ℕ, d.obj (i + k) ⟶ d.obj i
  | 0 => 𝟙 (d.obj i)
  | (k + 1) => d.map (i + k) ≫ absDef_226 d i k

private def primeDef_206 (d : SchemesCurvesNs430 X) {i j : ℕ} (h : i ≤ j) : d.obj j ⟶ d.obj i :=
  eqToHom (congrArg d.obj (Nat.add_sub_cancel' h).symm) ≫ absDef_226 d i (j - i)

private theorem schemes_curves_eq_lem_1136 (d : SchemesCurvesNs430 X) (i k : ℕ)
    (h : d.obj i = d.obj (i + k)) (hk : k = 0) :
    eqToHom h ≫ absDef_226 d i k = 𝟙 (d.obj i) := by
  subst hk
  have h1 : absDef_226 d i 0 = 𝟙 (d.obj i) := rfl
  have h2 : eqToHom h = 𝟙 (d.obj i) := rfl
  rw [h1, h2]
  exact Category.id_comp (𝟙 (d.obj i))

private theorem schemes_curves_eq_lem_3198 (d : SchemesCurvesNs430 X) (i : ℕ) :
    primeDef_206 d (le_refl i) = 𝟙 (d.obj i) :=
  schemes_curves_eq_lem_1136 d i (i - i)
    (congrArg d.obj (Nat.add_sub_cancel' (le_refl i)).symm) (Nat.sub_self i)

private theorem schemes_curves_eq_lem_3844 (d : SchemesCurvesNs430 X) (i : ℕ) :
    absDef_226 d i 0 = 𝟙 (d.obj i) := rfl

private theorem schemes_curves_eq_lem_3712 (d : SchemesCurvesNs430 X) (i k : ℕ) :
    absDef_226 d i (k + 1) = d.map (i + k) ≫ absDef_226 d i k := rfl

private theorem schemes_curves_eq_lem_3126 (d : SchemesCurvesNs430 X) {n m : ℕ} (h : n = m) :
    d.map n ≫ eqToHom (congrArg d.obj h) =
      eqToHom (show d.obj (n + 1) = d.obj (m + 1) by rw [h]) ≫ d.map m := by
  subst h
  simp

private theorem schemes_curves_eq_lem_2462 (d : SchemesCurvesNs430 X) (i : ℕ) {k k' : ℕ} (h : k = k') :
    absDef_226 d i k =
      eqToHom (show d.obj (i + k) = d.obj (i + k') by rw [h]) ≫ absDef_226 d i k' := by
  subst h
  simp

private theorem schemes_curves_eq_lem_1414 (d : SchemesCurvesNs430 X) {i i' : ℕ} (h : i = i') (k : ℕ) :
    absDef_226 d i k =
      eqToHom (show d.obj (i + k) = d.obj (i' + k) by rw [h]) ≫ absDef_226 d i' k ≫
        eqToHom (show d.obj i' = d.obj i by rw [h]) := by
  subst h
  simp

private theorem schemes_curves_eq_lem_1066 (d : SchemesCurvesNs430 X) (i a b : ℕ) :
    absDef_226 d (i + a) b ≫ absDef_226 d i a =
      eqToHom (congrArg d.obj (Nat.add_assoc i a b)) ≫ absDef_226 d i (a + b) := by
  induction b with
  | zero =>
      show absDef_226 d (i + a) 0 ≫ absDef_226 d i a
          = eqToHom (rfl : d.obj (i + a) = d.obj (i + a)) ≫ absDef_226 d i a
      rw [schemes_curves_eq_lem_3844, eqToHom_refl, Category.id_comp]
      exact Category.id_comp _
  | succ b ih =>
      rw [schemes_curves_eq_lem_3712, Category.assoc, ih, ← Category.assoc,
        schemes_curves_eq_lem_3126 d (Nat.add_assoc i a b), Category.assoc]
      rfl

private theorem schemes_curves_eq_lem_4026 (d : SchemesCurvesNs430 X) {i j : ℕ} (h : i ≤ j) (k : ℕ)
    (hk : j = i + k) :
    primeDef_206 d h = eqToHom (congrArg d.obj hk) ≫ absDef_226 d i k := by
  subst hk
  unfold primeDef_206
  rw [schemes_curves_eq_lem_2462 d i (show i + k - i = k by omega)]
  simp

private theorem schemes_curves_eq_lem_2572 (d : SchemesCurvesNs430 X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    primeDef_206 d hjl ≫ primeDef_206 d hij = primeDef_206 d (hij.trans hjl) := by
  rw [schemes_curves_eq_lem_4026 d hjl (l - j) (by omega), schemes_curves_eq_lem_4026 d hij (j - i) (by omega),
    schemes_curves_eq_lem_4026 d (hij.trans hjl) ((j - i) + (l - j)) (by omega),
    schemes_curves_eq_lem_1414 d (show j = i + (j - i) by omega) (l - j)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [schemes_curves_eq_lem_1066 d i (j - i) (l - j)]
  simp

def tower (d : SchemesCurvesNs430 X) : ℕᵒᵖ ⥤ Scheme.{u} where
  obj n := d.obj n.unop
  map f := primeDef_206 d (leOfHom f.unop)
  map_id n := schemes_curves_eq_lem_3198 d n.unop
  map_comp f g := (schemes_curves_eq_lem_2572 d (leOfHom g.unop) (leOfHom f.unop)).symm

@[simp]
theorem schemes_curves_eq_lem_1078 (d : SchemesCurvesNs430 X) (i : ℕ) : d.tower.obj (op i) = d.obj i := rfl

private theorem schemes_curves_eq_lem_2726 (d : SchemesCurvesNs430 X) (i : ℕ) :
    absDef_226 d i 1 = d.map i := by
  show d.map (i + 0) ≫ absDef_226 d i 0 = d.map i
  exact Category.comp_id _

private theorem schemes_curves_eq_lem_2822 (d : SchemesCurvesNs430 X) (i : ℕ) {k k' : ℕ} (h : k = k')
    (hobj : d.obj (i + k) = d.obj (i + k')) :
    eqToHom hobj ≫ absDef_226 d i k' = absDef_226 d i k := by
  subst h
  simp

private theorem schemes_curves_eq_lem_1362 (d : SchemesCurvesNs430 X) (i : ℕ) (h : i ≤ i + 1) :
    primeDef_206 d h = d.map i := by
  have h1 : i + 1 - i = 1 := by omega
  have h2 := schemes_curves_eq_lem_2822 d i h1
    (show d.obj (i + (i + 1 - i)) = d.obj (i + 1) by rw [h1])
  unfold primeDef_206
  rw [← h2, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  exact schemes_curves_eq_lem_2726 d i

@[simp]
theorem schemes_curves_eq_lem_1458 (d : SchemesCurvesNs430 X) (i : ℕ) :
    d.tower.map (homOfLE (Nat.le_succ i)).op = d.map i :=
  schemes_curves_eq_lem_1362 d i (Nat.le_succ i)

theorem schemes_curves_prop_lem_850 (d : SchemesCurvesNs430 X) (i : ℕ) (hi : i < d.length) :
    SchemesCurvesNs742 (d.tower.map (homOfLE (Nat.le_succ i)).op) (d.center i) := by
  have h := d.prop_fld_1030 i hi
  rw [schemes_curves_eq_lem_1458]
  exact h

def schemesCurvesDef_28 (d : SchemesCurvesNs430 X) : SchemesCurvesNs174 X where
  length := d.length
  tower := d.tower
  isoZero := d.isoZero
  center := d.center
  prop_fld_1030 := fun i hi => schemes_curves_prop_lem_850 d i hi

@[simp]
theorem schemes_curves_eq_lem_1652 (d : SchemesCurvesNs430 X) : d.schemesCurvesDef_28.length = d.length := rfl

@[simp]
theorem schemes_curves_eq_lem_1670 (d : SchemesCurvesNs430 X) : d.schemesCurvesDef_28.tower = d.tower := rfl

theorem schemes_curves_eq_lem_2034 (d : SchemesCurvesNs430 X) (i : ℕ) : d.schemesCurvesDef_28.IsAbsEqPred4 i = d.obj i := rfl

@[simp]
theorem schemes_curves_eq_lem_1950 (d : SchemesCurvesNs430 X) (i : ℕ) : d.schemesCurvesDef_28.center i = d.center i := rfl

@[simp]
theorem schemes_curves_eq_lem_2642 (d : SchemesCurvesNs430 X) : d.schemesCurvesDef_28.isoZero = d.isoZero := rfl

@[simp]
theorem schemes_curves_eq_lem_3706 (d : SchemesCurvesNs430 X) (i : ℕ) : d.schemesCurvesDef_28.schemesCurvesDef_78 i = d.map i :=
  schemes_curves_eq_lem_1458 d i

@[simp]
theorem abs_eq_lem_860 (d : SchemesCurvesNs430 X) (i : ℕ) : d.schemesCurvesDef_28.schemesCurvesDef_52 i = proj d i := by
  induction i with
  | zero =>
      have h0 : d.schemesCurvesDef_28.ideal_prime_eq_zero_lem (Nat.zero_le 0) = 𝟙 (d.schemesCurvesDef_28.IsAbsEqPred4 0) :=
        d.schemesCurvesDef_28.tower.map_id (op 0)
      have h1 : d.schemesCurvesDef_28.schemesCurvesDef_52 0 = d.schemesCurvesDef_28.ideal_prime_eq_zero_lem (Nat.zero_le 0) ≫ d.schemesCurvesDef_28.isoZero.hom :=
        SchemesCurvesNs174.schemes_curves_eq_lem_2214 d.schemesCurvesDef_28 0
      have h2 : d.schemesCurvesDef_28.schemesCurvesDef_52 0 = d.schemesCurvesDef_28.isoZero.hom := by
        rw [h1, h0, Category.id_comp]
      exact h2
  | succ j ih =>
      have h2 : d.schemesCurvesDef_28.ideal_prime_eq_zero_lem (Nat.le_succ j) = d.map j :=
        (SchemesCurvesNs174.schemes_curves_eq_lem_2892 d.schemesCurvesDef_28 (Nat.le_succ j)).trans (schemes_curves_eq_lem_1458 d j)
      have h3 : d.schemesCurvesDef_28.ideal_prime_eq_zero_lem (Nat.le_succ j) ≫ d.schemesCurvesDef_28.schemesCurvesDef_52 j
          = d.schemesCurvesDef_28.schemesCurvesDef_52 (j + 1) :=
        SchemesCurvesNs174.schemes_curves_eq_lem_1100 d.schemesCurvesDef_28 (Nat.le_succ j)
      have h5 : d.schemesCurvesDef_28.ideal_prime_eq_zero_lem (Nat.le_succ j) ≫ d.schemesCurvesDef_28.schemesCurvesDef_52 j
          = d.map j ≫ proj d j := by
        rw [h2, ih]
        exact rfl
      exact h3.symm.trans h5

def schemesCurvesDef_538 (s : SchemesCurvesNs174 X) : SchemesCurvesNs430 X where
  length := s.length
  obj := s.IsAbsEqPred4
  map := s.schemesCurvesDef_78
  isoZero := s.isoZero
  center := s.center
  prop_fld_1030 := fun i hi => s.schemes_curves_prop_lem_1402 i hi

@[simp]
theorem schemes_curves_eq_lem_852 (s : SchemesCurvesNs174 X) : (schemesCurvesDef_538 s).length = s.length := rfl

@[simp]
theorem schemes_curves_eq_lem_1352 (s : SchemesCurvesNs174 X) (i : ℕ) : (schemesCurvesDef_538 s).obj i = s.IsAbsEqPred4 i := rfl

@[simp]
theorem schemes_curves_eq_lem_2070 (s : SchemesCurvesNs174 X) (i : ℕ) : (schemesCurvesDef_538 s).map i = s.schemesCurvesDef_78 i := rfl

@[simp]
theorem schemes_curves_eq_lem_3862 (s : SchemesCurvesNs174 X) (i : ℕ) : (schemesCurvesDef_538 s).center i = s.center i := rfl

@[simp]
theorem schemes_curves_eq_lem_3472 (s : SchemesCurvesNs174 X) : (schemesCurvesDef_538 s).isoZero = s.isoZero := rfl

theorem abs_eq_lem_490 (s : SchemesCurvesNs174 X) (i : ℕ) : proj (schemesCurvesDef_538 s) i = s.schemesCurvesDef_52 i := by
  induction i with
  | zero =>
    have h1 : s.tower.map (homOfLE (le_refl (0 : ℕ))).op = 𝟙 (s.tower.obj (Opposite.op 0)) :=
      s.tower.map_id (Opposite.op 0)
    have h2 : s.schemesCurvesDef_52 0 = s.isoZero.hom := by
      rw [SchemesCurvesNs174.schemes_curves_eq_lem_2214, SchemesCurvesNs174.schemes_curves_eq_lem_2892, h1, Category.id_comp]
    exact h2.symm
  | succ i ih =>
    show (schemesCurvesDef_538 s).map i ≫ proj (schemesCurvesDef_538 s) i = s.schemesCurvesDef_52 (i + 1)
    rw [ih]
    show s.schemesCurvesDef_78 i ≫ s.schemesCurvesDef_52 i = s.schemesCurvesDef_52 (i + 1)
    rw [SchemesCurvesNs174.schemes_curves_eq_lem_2434, SchemesCurvesNs174.schemes_curves_eq_lem_1100]

end SchemesCurvesNs430

def schemeDef_30 (X : Scheme.{u}) : SchemesCurvesNs430 X where
  length := 0
  obj := fun _ => X
  map := fun _ => 𝟙 X
  isoZero := Iso.refl X
  center := fun _ => ⊤
  prop_fld_1030 := fun i hi => absurd hi (Nat.not_lt_zero i)

@[simp]
theorem scheme_eq_zero_lem_2 (X : Scheme.{u}) : (schemeDef_30 X).length = 0 := rfl

@[simp]
theorem scheme_eq_lem_226 (X : Scheme.{u}) (i : ℕ) : (schemeDef_30 X).obj i = X := rfl

@[simp]
theorem scheme_eq_lem_186 (X : Scheme.{u}) (i : ℕ) : (schemeDef_30 X).map i = 𝟙 X := rfl

@[simp]
theorem scheme_eq_lem_10 (X : Scheme.{u}) (i : ℕ) : (schemeDef_30 X).center i = ⊤ := rfl

@[simp]
theorem schemes_curves_eq_of_scheme_lem_162 (X : Scheme.{u}) :
    (schemeDef_30 X).isoZero = Iso.refl X := rfl

structure SchemesCurvesDataNs {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) extends SchemesCurvesNs430 X where
  proj : ∀ i : ℕ, toSchemesCurvesNs430.obj i ⟶ X
  proj_zero : proj 0 = toSchemesCurvesNs430.isoZero.hom
  schemes_curves_eq_lem_1588 : ∀ i : ℕ, proj (i + 1) = toSchemesCurvesNs430.map i ≫ proj i
  ideal : ∀ i : ℕ, (toSchemesCurvesNs430.obj i).IdealSheafData
  boundary : ∀ i : ℕ, List (toSchemesCurvesNs430.obj i).IdealSheafData
  matrix_linear_eq_zero_of_mvpoly_poly_lem_48 : ideal 0 = I.comap toSchemesCurvesNs430.isoZero.hom
  boundary_zero : boundary 0 = E.map (fun D => D.comap toSchemesCurvesNs430.isoZero.hom)
  prop_fld_1038 : ∀ i, i < toSchemesCurvesNs430.length →
    ((toSchemesCurvesNs430.center i).support : Set ↥(toSchemesCurvesNs430.obj i)) ⊆ IsIdealAbsIdealIffPred2 (ideal i) m
  schemes_curves_subset_lem_8 : ∀ i, i < toSchemesCurvesNs430.length →
    AlgebraicGeometry.Smooth ((toSchemesCurvesNs430.center i).subschemeι ≫ proj i ≫ p)
  schemes_curves_subset_lem : ∀ i, i < toSchemesCurvesNs430.length →
    SchemesCurvesBaseNs2 (proj i ≫ p) (toSchemesCurvesNs430.center i) (boundary i)
  prop_fld_1732 : ∀ i, i < toSchemesCurvesNs430.length →
    idealIdealSchemeDef_24 (toSchemesCurvesNs430.map i) (toSchemesCurvesNs430.center i) ^ m * ideal (i + 1) =
      (ideal i).comap (toSchemesCurvesNs430.map i)
  prop_fld_34 : ∀ i, i < toSchemesCurvesNs430.length →
    boundary (i + 1) =
      (boundary i).map (idealIdealSchemeDef_4 (toSchemesCurvesNs430.map i) (toSchemesCurvesNs430.center i)) ++
        [idealIdealSchemeDef_24 (toSchemesCurvesNs430.map i) (toSchemesCurvesNs430.center i)]

namespace SchemesCurvesDataNs

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem schemes_curves_eq_lem_12 (d : SchemesCurvesDataNs p I m E) (i : ℕ) :
    d.proj i = SchemesCurvesNs430.proj d.toSchemesCurvesNs430 i := by
  induction i with
  | zero =>
      rw [SchemesCurvesNs430.schemes_curves_eq_lem_10]
      exact d.proj_zero
  | succ i ih =>
      rw [d.schemes_curves_eq_lem_1588 i, SchemesCurvesNs430.schemes_curves_eq_lem_1588, ih]

theorem schemes_curves_eq_lem_3462 (d : SchemesCurvesDataNs p I m E) (i : ℕ) :
    d.proj i = d.toSchemesCurvesNs430.schemesCurvesDef_28.schemesCurvesDef_52 i :=
  (d.schemes_curves_eq_lem_12 i).trans (SchemesCurvesNs430.abs_eq_lem_860 d.toSchemesCurvesNs430 i).symm

private theorem supp_subset_lem_62 (d : SchemesCurvesDataNs p I m E) (i : ℕ)
    (hi : i < d.toSchemesCurvesNs430.length) :
    ((d.toSchemesCurvesNs430.center i).support : Set ↥(d.toSchemesCurvesNs430.obj i)) ⊆
      IsIdealAbsIdealIffPred2 (d.ideal i) m :=
  d.prop_fld_1038 i hi

private theorem schemes_curves_prop_lem_794 (d : SchemesCurvesDataNs p I m E) (i : ℕ)
    (hi : i < d.toSchemesCurvesNs430.length) :
    AlgebraicGeometry.Smooth
      ((d.toSchemesCurvesNs430.center i).subschemeι ≫ d.toSchemesCurvesNs430.schemesCurvesDef_28.schemesCurvesDef_52 i ≫ p) := by
  have h := d.schemes_curves_subset_lem_8 i hi
  rw [schemes_curves_eq_lem_3462 d i] at h
  exact h

private theorem schemes_curves_prop_lem_942 (d : SchemesCurvesDataNs p I m E) (i : ℕ)
    (hi : i < d.toSchemesCurvesNs430.length) :
    SchemesCurvesBaseNs2 (d.toSchemesCurvesNs430.schemesCurvesDef_28.schemesCurvesDef_52 i ≫ p) (d.toSchemesCurvesNs430.center i)
      (d.boundary i) := by
  have h := d.schemes_curves_subset_lem i hi
  rw [d.schemes_curves_eq_lem_3462 i] at h
  exact h

private theorem ideal_eq_lem_382 (d : SchemesCurvesDataNs p I m E) (i : ℕ)
    (hi : i < d.toSchemesCurvesNs430.length) :
    idealIdealSchemeDef_24 (d.toSchemesCurvesNs430.schemesCurvesDef_28.schemesCurvesDef_78 i)
          (show (d.toSchemesCurvesNs430.schemesCurvesDef_28.IsAbsEqPred4 i).IdealSheafData from d.toSchemesCurvesNs430.center i) ^ m *
        (show (d.toSchemesCurvesNs430.schemesCurvesDef_28.IsAbsEqPred4 (i + 1)).IdealSheafData from d.ideal (i + 1)) =
      (show (d.toSchemesCurvesNs430.schemesCurvesDef_28.IsAbsEqPred4 i).IdealSheafData from d.ideal i).comap
        (d.toSchemesCurvesNs430.schemesCurvesDef_28.schemesCurvesDef_78 i) := by
  have key := d.prop_fld_1732 i hi
  have h : d.toSchemesCurvesNs430.schemesCurvesDef_28.schemesCurvesDef_78 i = d.toSchemesCurvesNs430.map i :=
    SchemesCurvesNs430.schemes_curves_eq_lem_3706 d.toSchemesCurvesNs430 i
  rw [h]
  exact key

private theorem schemes_curves_eq_lem_2712 (d : SchemesCurvesDataNs p I m E) (i : ℕ)
    (hi : i < d.toSchemesCurvesNs430.length) :
    d.boundary (i + 1) =
      (d.boundary i).map
          (idealIdealSchemeDef_4 (d.toSchemesCurvesNs430.schemesCurvesDef_28.schemesCurvesDef_78 i) (d.toSchemesCurvesNs430.center i)) ++
        [idealIdealSchemeDef_24 (d.toSchemesCurvesNs430.schemesCurvesDef_28.schemesCurvesDef_78 i) (d.toSchemesCurvesNs430.center i)] := by
  have key := d.prop_fld_34 i hi
  have h : d.toSchemesCurvesNs430.schemesCurvesDef_28.schemesCurvesDef_78 i = d.toSchemesCurvesNs430.map i :=
    SchemesCurvesNs430.schemes_curves_eq_lem_3706 d.toSchemesCurvesNs430 i
  rw [h]
  exact key

def schemesCurvesDef_138 (d : SchemesCurvesDataNs p I m E) : SchemesCurvesNs590 p I m E where
  toSchemesCurvesNs174 := d.toSchemesCurvesNs430.schemesCurvesDef_28
  ideal := d.ideal
  boundary := d.boundary
  matrix_linear_eq_zero_of_mvpoly_poly_lem_48 := d.matrix_linear_eq_zero_of_mvpoly_poly_lem_48
  boundary_zero := d.boundary_zero
  schemes_curves_subset_lem_8 := fun i hi => schemes_curves_prop_lem_794 d i hi
  schemes_curves_subset_lem := fun i hi => schemes_curves_prop_lem_942 d i hi
  prop_fld_1038 := fun i hi => supp_subset_lem_62 d i hi
  prop_fld_1732 := fun i hi => ideal_eq_lem_382 d i hi
  prop_fld_34 := fun i hi => schemes_curves_eq_lem_2712 d i hi

@[simp]
theorem schemes_curves_eq_lem_406 (d : SchemesCurvesDataNs p I m E) :
    d.schemesCurvesDef_138.toSchemesCurvesNs174 = d.toSchemesCurvesNs430.schemesCurvesDef_28 := rfl

@[simp]
theorem schemes_curves_eq_lem_2562 (d : SchemesCurvesDataNs p I m E) :
    d.schemesCurvesDef_138.toSchemesCurvesNs174.length = d.toSchemesCurvesNs430.length := rfl

theorem schemes_curves_eq_lem_3960 (d : SchemesCurvesDataNs p I m E) (i : ℕ) :
    d.schemesCurvesDef_138.toSchemesCurvesNs174.IsAbsEqPred4 i = d.toSchemesCurvesNs430.obj i := rfl

@[simp]
theorem schemes_curves_eq_lem_2166 (d : SchemesCurvesDataNs p I m E) (i : ℕ) :
    d.schemesCurvesDef_138.ideal i = d.ideal i := rfl

@[simp]
theorem schemes_curves_eq_lem_314 (d : SchemesCurvesDataNs p I m E) (i : ℕ) :
    d.schemesCurvesDef_138.boundary i = d.boundary i := rfl

@[simp]
theorem schemes_curves_eq_lem_2120 (d : SchemesCurvesDataNs p I m E) (i : ℕ) :
    d.schemesCurvesDef_138.toSchemesCurvesNs174.center i = d.toSchemesCurvesNs430.center i := rfl

theorem schemes_curves_eq_lem_2978 (d : SchemesCurvesDataNs p I m E) (i : ℕ) :
    d.schemesCurvesDef_138.toSchemesCurvesNs174.schemesCurvesDef_78 i = d.toSchemesCurvesNs430.map i :=
  SchemesCurvesNs430.schemes_curves_eq_lem_3706 d.toSchemesCurvesNs430 i

theorem schemes_curves_eq_lem_2364 (d : SchemesCurvesDataNs p I m E) (i : ℕ) :
    d.schemesCurvesDef_138.toSchemesCurvesNs174.schemesCurvesDef_52 i = d.proj i :=
  (SchemesCurvesNs430.abs_eq_lem_860 d.toSchemesCurvesNs430 i).trans (d.schemes_curves_eq_lem_12 i).symm

@[simp]
theorem schemes_curves_eq_lem_432 (d : SchemesCurvesDataNs p I m E) (i : ℕ) :
    d.schemesCurvesDef_138.schemesCurvesDef_454 i = d.proj i ≫ p := by
  rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644, schemes_curves_eq_lem_2364]
  rfl

@[simp]
theorem schemes_curves_eq_lem_2936 (d : SchemesCurvesDataNs p I m E) :
    d.schemesCurvesDef_138.idealDef_48 = d.ideal d.toSchemesCurvesNs430.length := rfl

private theorem schemes_curves_eq_lem_1846 (s : SchemesCurvesNs590 p I m E) :
    s.toSchemesCurvesNs174.schemesCurvesDef_52 0 = (SchemesCurvesNs430.schemesCurvesDef_538 s.toSchemesCurvesNs174).isoZero.hom := by
  have h1 : s.toSchemesCurvesNs174.tower.map (homOfLE (le_refl (0 : ℕ))).op
      = 𝟙 (s.toSchemesCurvesNs174.tower.obj (Opposite.op 0)) :=
    s.toSchemesCurvesNs174.tower.map_id (Opposite.op 0)
  show s.toSchemesCurvesNs174.schemesCurvesDef_52 0 = s.toSchemesCurvesNs174.isoZero.hom
  rw [SchemesCurvesNs174.schemes_curves_eq_lem_2214, SchemesCurvesNs174.schemes_curves_eq_lem_2892, h1, Category.id_comp]

private theorem schemes_curves_eq_lem_3470 (s : SchemesCurvesNs590 p I m E) (i : ℕ) :
    s.toSchemesCurvesNs174.schemesCurvesDef_52 (i + 1) =
      (SchemesCurvesNs430.schemesCurvesDef_538 s.toSchemesCurvesNs174).map i ≫ s.toSchemesCurvesNs174.schemesCurvesDef_52 i := by
  show s.toSchemesCurvesNs174.schemesCurvesDef_52 (i + 1)
      = s.toSchemesCurvesNs174.schemesCurvesDef_78 i ≫ s.toSchemesCurvesNs174.schemesCurvesDef_52 i
  rw [SchemesCurvesNs174.schemes_curves_eq_lem_2434, SchemesCurvesNs174.schemes_curves_eq_lem_1100]

def schemes_curves_prop_lem_1118 (s : SchemesCurvesNs590 p I m E) : SchemesCurvesDataNs p I m E where
  toSchemesCurvesNs430 := SchemesCurvesNs430.schemesCurvesDef_538 s.toSchemesCurvesNs174
  proj := fun i => s.toSchemesCurvesNs174.schemesCurvesDef_52 i
  proj_zero := schemes_curves_eq_lem_1846 s
  schemes_curves_eq_lem_1588 := fun i => schemes_curves_eq_lem_3470 s i
  ideal := s.ideal
  boundary := s.boundary
  matrix_linear_eq_zero_of_mvpoly_poly_lem_48 := s.matrix_linear_eq_zero_of_mvpoly_poly_lem_48
  boundary_zero := s.boundary_zero
  prop_fld_1038 := fun i hi => s.prop_fld_1038 i hi
  schemes_curves_subset_lem_8 := fun i hi => s.schemes_curves_subset_lem_8 i hi
  schemes_curves_subset_lem := fun i hi => s.schemes_curves_subset_lem i hi
  prop_fld_1732 := fun i hi => s.prop_fld_1732 i hi
  prop_fld_34 := fun i hi => s.prop_fld_34 i hi

@[simp]
theorem schemes_curves_eq_lem_2298 (s : SchemesCurvesNs590 p I m E) :
    (schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 = SchemesCurvesNs430.schemesCurvesDef_538 s.toSchemesCurvesNs174 := rfl

@[simp]
theorem schemes_curves_eq_lem_2732 (s : SchemesCurvesNs590 p I m E) :
    (schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.length = s.toSchemesCurvesNs174.length := rfl

@[simp]
theorem schemes_curves_eq_lem_4052 (s : SchemesCurvesNs590 p I m E) (i : ℕ) :
    (schemes_curves_prop_lem_1118 s).proj i = s.toSchemesCurvesNs174.schemesCurvesDef_52 i := rfl

@[simp]
theorem schemes_curves_eq_lem_4056 (s : SchemesCurvesNs590 p I m E) (i : ℕ) :
    (schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.map i = s.toSchemesCurvesNs174.schemesCurvesDef_78 i := rfl

@[simp]
theorem schemes_curves_eq_lem_3730 (s : SchemesCurvesNs590 p I m E) (i : ℕ) :
    (schemes_curves_prop_lem_1118 s).ideal i = s.ideal i := rfl

@[simp]
theorem schemes_curves_eq_lem_1526 (s : SchemesCurvesNs590 p I m E) (i : ℕ) :
    (schemes_curves_prop_lem_1118 s).boundary i = s.boundary i := rfl

@[simp]
theorem schemes_curves_eq_lem_2814 (s : SchemesCurvesNs590 p I m E) (i : ℕ) :
    (schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.center i = s.toSchemesCurvesNs174.center i := rfl

end SchemesCurvesDataNs

def idealSchemeDef_94 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : SchemesCurvesDataNs p I m E where
  toSchemesCurvesNs430 := schemeDef_30 X
  proj := fun _ => 𝟙 X
  proj_zero := rfl
  schemes_curves_eq_lem_1588 := fun _ => (Category.id_comp _).symm
  ideal := fun _ => I
  boundary := fun _ => E
  matrix_linear_eq_zero_of_mvpoly_poly_lem_48 := (Scheme.IdealSheafData.comap_id I).symm
  boundary_zero := by simp [Scheme.IdealSheafData.comap_id]
  prop_fld_1038 := fun i hi => absurd hi (Nat.not_lt_zero i)
  schemes_curves_subset_lem_8 := fun i hi => absurd hi (Nat.not_lt_zero i)
  schemes_curves_subset_lem := fun i hi => absurd hi (Nat.not_lt_zero i)
  prop_fld_1732 := fun i hi => absurd hi (Nat.not_lt_zero i)
  prop_fld_34 := fun i hi => absurd hi (Nat.not_lt_zero i)

@[simp]
theorem schemes_curves_eq_of_ideal_scheme_lem_254 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (idealSchemeDef_94 p I m E).toSchemesCurvesNs430 = schemeDef_30 X := rfl

@[simp]
theorem schemes_curves_eq_zero_of_ideal_scheme_lem_2 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (idealSchemeDef_94 p I m E).toSchemesCurvesNs430.length = 0 := rfl

@[simp]
theorem schemes_curves_eq_of_ideal_scheme_lem_802 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (idealSchemeDef_94 p I m E).toSchemesCurvesNs430.obj i = X := rfl

@[simp]
theorem schemes_curves_eq_of_ideal_scheme_lem_340 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (idealSchemeDef_94 p I m E).toSchemesCurvesNs430.center i = ⊤ := rfl

@[simp]
theorem schemes_curves_eq_of_ideal_scheme_lem_410 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (idealSchemeDef_94 p I m E).proj i = 𝟙 X := rfl

@[simp]
theorem schemes_curves_eq_of_ideal_scheme_lem_376 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (idealSchemeDef_94 p I m E).ideal i = I := rfl

@[simp]
theorem schemes_curves_eq_of_ideal_scheme_lem_444 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (idealSchemeDef_94 p I m E).boundary i = E := rfl

@[simp]
theorem schemes_curves_eq_zero_of_ideal_scheme_lem_8 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (idealSchemeDef_94 p I m E).schemesCurvesDef_138.toSchemesCurvesNs174.length = 0 := rfl

end SchemesCurvesNs936
