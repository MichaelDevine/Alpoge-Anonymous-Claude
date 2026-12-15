import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdeal74
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace SchemesCurvesNs936

private theorem ideal_prop_lem_20 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    SchemesCurvesNs932.SchemesCurvesNs256 (L ++ [⊤]) L := by
  rw [SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14]
  induction L with
  | nil => simp [SchemesCurvesNs932.idealSchemeIdealDef]
  | cons D t ih =>
      simp only [SchemesCurvesNs932.idealSchemeIdealDef, List.cons_append, List.filter_cons] at ih ⊢
      rw [ih]

private theorem schemes_curves_prop_of_ideal_scheme_lem_580 {X : Scheme.{u}} {A B C : List X.IdealSheafData}
    (h : SchemesCurvesNs932.SchemesCurvesNs256 A B) (e : C = B) : SchemesCurvesNs932.SchemesCurvesNs256 A C := by
  subst e
  exact h

private theorem ideal_eq_of_scheme_lem_86 {X : Scheme.{u}} (J : X.IdealSheafData) (m : ℕ) :
    (⊤ : X.IdealSheafData) ^ m * J = J := by
  have e : (1 : X.IdealSheafData) = ⊤ := rfl
  rw [← e, one_pow, one_mul]

private theorem schemes_curves_eq_of_ideal_scheme_lem_276 {F : ℕ → Scheme.{u}} (G : ∀ n, (F n).IdealSheafData)
    {a b : ℕ} (h : a = b) {W : Scheme.{u}} (f : W ⟶ F a) :
    (G b).comap (f ≫ eqToHom (congrArg F h)) = (G a).comap f := by
  cases h
  have e : (eqToHom (congrArg F (rfl : a = a)) : F a ⟶ F a) = 𝟙 (F a) := rfl
  rw [e, Category.comp_id]

private theorem schemes_curves_eq_of_ideal_scheme_lem_402 {F : ℕ → Scheme.{u}} (G : ∀ n, List (F n).IdealSheafData)
    {a b : ℕ} (h : a = b) {W : Scheme.{u}} (f : W ⟶ F a) :
    (G b).map (fun D => D.comap (f ≫ eqToHom (congrArg F h)))
      = (G a).map (fun D => D.comap f) := by
  cases h
  have e : (eqToHom (congrArg F (rfl : a = a)) : F a ⟶ F a) = 𝟙 (F a) := rfl
  rw [e]
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_234 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesDataNs p I m E) (n : ℕ) (hn : n < s.length)
    {W : Scheme.{u}} (f : W ⟶ s.obj (n + 1))
    (h_step_hyp_30736 : AlgebraicGeometry.IsNoetherian (s.obj (n + 1)))
    (hf : (s.center n).comap (f ≫ s.map n) = ⊤) :
    (s.ideal n).comap (f ≫ s.map n) = (s.ideal (n + 1)).comap f ∧
      SchemesCurvesNs932.SchemesCurvesNs256 ((s.boundary (n + 1)).map (fun D => D.comap f))
        ((s.boundary n).map (fun D => D.comap (f ≫ s.map n))) := by
  have := h_step_hyp_30736
  have he : ((s.center n).comap (s.map n)).comap f = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp]
    exact hf
  have hST : ∀ D : (s.obj n).IdealSheafData,
      (idealIdealSchemeDef_4 (s.map n) (s.center n) D).comap f = D.comap (f ≫ s.map n) := by
    intro D
    rw [schemes_curves_eq_of_ideal_scheme_lem_792 (s.map n) (s.center n) D f he,
      ← Scheme.IdealSheafData.comap_comp]
  constructor
  · have h1 := s.prop_fld_1732 n hn
    simp only [schemes_curves_eq_of_ideal_scheme_lem_404] at h1
    have h2 := congrArg (fun J : (s.obj (n + 1)).IdealSheafData => J.comap f) h1
    rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36, he,
      ideal_eq_of_scheme_lem_86] at h2
    simpa [Scheme.IdealSheafData.comap_comp] using h2.symm
  · have h_eq_hyp_9734 : ((fun D : (s.obj (n + 1)).IdealSheafData => D.comap f) ∘
        idealIdealSchemeDef_4 (s.map n) (s.center n))
        = fun D => D.comap (f ≫ s.map n) := by
      funext D
      exact hST D
    rw [s.prop_fld_34 n hn, List.map_append, List.map_map, List.map_cons, List.map_nil,
      schemes_curves_eq_of_ideal_scheme_lem_404, he, h_eq_hyp_9734]
    exact ideal_prop_lem_20 _

namespace SchemesCurvesNs654

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

def schemesCurvesDef_638 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (c : SchemesCurvesNs654 φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) : s'.IsAbsEqPred4 j ⟶ s.IsAbsEqPred4 i :=
  c.map j hj ≫ s.ideal_prime_eq_zero_lem hi

theorem schemes_curves_eq_lem_210 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (c : SchemesCurvesNs654 φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    c.schemesCurvesDef_638 j hj i hi = c.map j hj ≫ s.ideal_prime_eq_zero_lem hi := rfl

theorem schemes_curves_eq_lem_1226 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (c : SchemesCurvesNs654 φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) :
    c.schemesCurvesDef_638 j hj (c.idx j) le_rfl = c.map j hj := by
  rw [schemes_curves_eq_lem_210, SchemesCurvesNs174.schemes_curves_eq_lem_3418, Category.comp_id]

theorem schemes_curves_eq_lem_2194 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (c : SchemesCurvesNs654 φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i < c.idx j) :
    c.schemesCurvesDef_638 j hj i (le_of_lt hi) = c.schemesCurvesDef_638 j hj (i + 1) hi ≫ s.schemesCurvesDef_78 i := by
  simp only [schemes_curves_eq_lem_210, SchemesCurvesNs174.schemes_curves_eq_lem_2434, Category.assoc, SchemesCurvesNs174.schemes_curves_eq_lem_2442]

theorem schemes_curves_eq_lem_2288 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (c : SchemesCurvesNs654 φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    c.schemesCurvesDef_638 j hj i hi ≫ s.schemesCurvesDef_52 i = s'.schemesCurvesDef_52 j ≫ φ := by
  rw [schemes_curves_eq_lem_210, Category.assoc, SchemesCurvesNs174.schemes_curves_eq_lem_1100]
  exact (c.isPullback j hj).w

private theorem schemes_curves_le_lem_458 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (c : SchemesCurvesNs654 φ s' s) :
    ∀ b : ℕ, b ≤ s'.length → ∀ a : ℕ, a ≤ b → c.idx a ≤ c.idx b := by
  intro b
  induction b with
  | zero =>
      intro _ a ha
      rw [Nat.le_zero.1 ha]
  | succ n ih =>
      intro hb a ha
      rcases Nat.lt_or_ge a (n + 1) with h | h
      · exact le_trans (ih (Nat.le_of_succ_le hb) a (Nat.lt_succ_iff.1 h))
          (le_of_lt (c.prop_fld_1242 n hb))
      · have hae : a = n + 1 := le_antisymm ha h
        subst hae
        exact le_rfl

theorem schemes_curves_le_lem_156 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (c : SchemesCurvesNs654 φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) : c.idx j ≤ s.length := by
  rcases Nat.lt_or_ge j s'.length with h | h
  · exact le_of_lt (c.prop_fld_948 j h)
  · have h_le_hyp_13486 : j = s'.length := le_antisymm hj h
    subst h_le_hyp_13486
    exact le_of_eq c.val_fld_276

theorem schemes_curves_eq_lem_1244 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (c : SchemesCurvesNs654 φ s' s) (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i < c.idx j)
    (h_step_hyp_49642 : ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i) :
    (s.center i).comap (c.schemesCurvesDef_638 j hj i (le_of_lt hi)) = ⊤ := by
  have hilt : i < s.length := lt_of_lt_of_le hi (c.schemes_curves_le_lem_156 j hj)
  have hw : c.schemesCurvesDef_638 j hj i (le_of_lt hi) ≫ s.schemesCurvesDef_52 i = s'.schemesCurvesDef_52 j ≫ φ :=
    c.schemes_curves_eq_lem_2288 j hj i (le_of_lt hi)
  rw [Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10]
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  rw [Scheme.IdealSheafData.support_comap] at hy
  refine c.omitted i hilt h_step_hyp_49642 _ hy ((s'.schemesCurvesDef_52 j).base y) ?_
  have hb : (c.schemesCurvesDef_638 j hj i (le_of_lt hi) ≫ s.schemesCurvesDef_52 i).base y
      = (s'.schemesCurvesDef_52 j ≫ φ).base y := by rw [hw]
  simpa using hb.symm

theorem schemes_curves_ne_lem_74 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (c : SchemesCurvesNs654 φ s' s) (j : ℕ) (hj : j + 1 ≤ s'.length) (i : ℕ)
    (hlo : c.idx j < i) (hhi : i < c.idx (j + 1)) :
    ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i := by
  intro j' hj' h_zmod_eq_hyp_14
  rcases Nat.lt_or_ge j' (j + 1) with h | h
  · have hm := schemes_curves_le_lem_458 c j (Nat.le_of_succ_le hj) j' (Nat.lt_succ_iff.1 h)
    omega
  · have hm := schemes_curves_le_lem_458 c j' (le_of_lt hj') (j + 1) h
    omega

theorem schemes_curves_ne_lem_36 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (c : SchemesCurvesNs654 φ s' s) (i : ℕ) (hi : i < c.idx 0) :
    ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i := by
  intro j' hj' h_zmod_eq_hyp_14
  have hm := schemes_curves_le_lem_458 c j' (le_of_lt hj') 0 (Nat.zero_le _)
  omega

theorem matrix_linear_eq_of_matrix_lem_1364 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (c : SchemesCurvesNs654 φ s' s)
    [AlgebraicGeometry.Flat φ] (j : ℕ) (hj : j ≤ s'.length) :
    AlgebraicGeometry.Flat (c.map j hj) := by
  have h : MorphismProperty.IsStableUnderBaseChange (@AlgebraicGeometry.Flat) := inferInstance
  exact h.of_isPullback (c.isPullback j hj).flip inferInstance

theorem schemes_curves_prop_lem_522 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (c : SchemesCurvesNs654 φ s' s)
    [AlgebraicGeometry.Flat φ] (j : ℕ) (hj : j < s'.length) :
    IsPullback (c.schemesCurvesDef_638 (j + 1) hj (c.idx j + 1) (c.prop_fld_1242 j hj))
      (s'.schemesCurvesDef_78 j) (s.schemesCurvesDef_78 (c.idx j)) (c.map j (le_of_lt hj)) := by
  have h_lt_hyp_1326 : c.idx j < s.length := c.prop_fld_948 j hj
  have hbl : SchemesCurvesNs742 (s.schemesCurvesDef_78 (c.idx j)) (s.center (c.idx j)) :=
    s.schemes_curves_prop_lem_1402 _ h_lt_hyp_1326
  have : AlgebraicGeometry.Flat (c.map j (le_of_lt hj)) := c.matrix_linear_eq_of_matrix_lem_1364 j (le_of_lt hj)
  have hbj : SchemesCurvesNs742 (s'.schemesCurvesDef_78 j) (s'.center j) := s'.schemes_curves_prop_lem_1402 j hj
  have h_step_hyp_25040 : SchemesCurvesNs742 (s'.schemesCurvesDef_78 j) ((s.center (c.idx j)).comap (c.map j (le_of_lt hj))) := by
    rw [← c.prop_fld_154 j hj]
    exact hbj
  obtain ⟨q, hq, hsq⟩ := hbl.schemes_curves_eq_of_ideal_scheme_lem_642 (c.map j (le_of_lt hj)) h_step_hyp_25040
  have h_step_hyp_19324 : SchemesCurvesNs714 ((s'.center j).comap (s'.schemesCurvesDef_78 j)) := by
    unfold SchemesCurvesNs936.SchemesCurvesNs742 at hbj
    exact hbj.1
  have h_step_hyp_53988 : SchemesCurvesNs714
      ((s.center (c.idx j)).comap (s'.schemesCurvesDef_78 j ≫ c.map j (le_of_lt hj))) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, ← c.prop_fld_154 j hj]
    exact h_step_hyp_19324
  have core_arithmetic_exists_lem_630 : c.schemesCurvesDef_638 (j + 1) hj (c.idx j + 1) (c.prop_fld_1242 j hj) ≫ s.schemesCurvesDef_78 (c.idx j)
      = s'.schemesCurvesDef_78 j ≫ c.map j (le_of_lt hj) := by
    rw [← c.schemes_curves_eq_lem_2194 (j + 1) hj (c.idx j) (c.prop_fld_1242 j hj), schemes_curves_eq_lem_210]
    exact (c.step j hj).symm
  have heq : c.schemesCurvesDef_638 (j + 1) hj (c.idx j + 1) (c.prop_fld_1242 j hj) = q :=
    hbl.inj_eq_of_mvpoly_poly_lem h_step_hyp_53988 core_arithmetic_exists_lem_630 hq
  rw [heq]
  exact hsq

private def idealSchemeDef_54 {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : SchemesCurvesDataNs p I m E) (s' : SchemesCurvesDataNs q I' m E')
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) : s'.obj j ⟶ s.obj i :=
  c.schemesCurvesDef_638 j hj i hi

private def idealSchemeDef_100 {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : SchemesCurvesDataNs p I m E) (s' : SchemesCurvesDataNs q I' m E')
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (j : ℕ) (hj : j ≤ s'.length) : s'.obj j ⟶ s.obj (c.idx j) :=
  c.map j hj

private theorem schemes_curves_eq_of_ideal_scheme_lem_330 {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : SchemesCurvesDataNs p I m E) (s' : SchemesCurvesDataNs q I' m E')
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    idealSchemeDef_54 s s' c j hj i hi ≫ s.proj i = s'.proj j ≫ g := by
  have h := c.schemes_curves_eq_lem_2288 j hj i hi
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2364, SchemesCurvesDataNs.schemes_curves_eq_lem_2364] at h
  exact h

private theorem schemes_curves_eq_of_ideal_scheme_lem_208 {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : SchemesCurvesDataNs p I m E) (s' : SchemesCurvesDataNs q I' m E')
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (j : ℕ) (hj : j ≤ s'.length) :
    idealSchemeDef_54 s s' c j hj (c.idx j) le_rfl = idealSchemeDef_100 s s' c j hj :=
  c.schemes_curves_eq_lem_1226 j hj

theorem schemes_curves_prop_of_ideal_scheme_lem_326 {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')}
    {g : Y ⟶ X} [AlgebraicGeometry.Flat g]
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : SchemesCurvesDataNs p I m E) (s' : SchemesCurvesDataNs q I' m E')
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (hI : I' = I.comap g)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 E' (E.map (fun D => D.comap g)))
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j)) :
    s'.ideal s'.length = (s.ideal s.length).comap c.schemesCurvesDef_12 ∧
      SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary s'.length)
        ((s.boundary s.length).map (fun D => D.comap c.schemesCurvesDef_12)) := by
  subst hI
  have h_step_hyp_57742 : ∀ (j : ℕ) (hj : j ≤ s'.length) (b : ℕ) (hb : b ≤ c.idx j) (a : ℕ) (hab : a ≤ b),
      (∀ t : ℕ, a ≤ t → t < b → ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ t) →
        (s.ideal a).comap (idealSchemeDef_54 s s' c j hj a (le_trans hab hb)) =
            (s.ideal b).comap (idealSchemeDef_54 s s' c j hj b hb) ∧
          SchemesCurvesNs932.SchemesCurvesNs256
            ((s.boundary a).map (fun D => D.comap (idealSchemeDef_54 s s' c j hj a (le_trans hab hb))))
            ((s.boundary b).map (fun D => D.comap (idealSchemeDef_54 s s' c j hj b hb))) := by
    intro j hj b
    induction b with
    | zero =>
        intro hb a hab _
        have ha0 : a = 0 := Nat.le_zero.1 hab
        subst ha0
        exact ⟨rfl, SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 _⟩
    | succ nn ihb =>
        intro hb a hab h_nat_deg_hyp_74
        rcases Nat.lt_or_ge a (nn + 1) with h | h
        · have han : a ≤ nn := Nat.lt_succ_iff.1 h
          have hnb : nn ≤ c.idx j := le_trans (Nat.le_succ nn) hb
          obtain ⟨core_arithmetic_le_lem_4728, mvpoly_poly_eq_lem_1986⟩ := ihb hnb a han (fun t ht polynomial_rings_eq_lem_2624 => h_nat_deg_hyp_74 t ht (Nat.lt_succ_of_lt polynomial_rings_eq_lem_2624))
          have hnlt : nn < c.idx j := lt_of_lt_of_le (Nat.lt_succ_self nn) hb
          have hlen : c.idx j ≤ s.length := c.schemes_curves_le_lem_156 j hj
          have h_lt_hyp_1780 : nn < s.length := lt_of_lt_of_le hnlt hlen
          have h_eq_hyp_8340 : (s.center nn).comap (idealSchemeDef_54 s s' c j hj nn hnb) = ⊤ := by
            have h0 := c.schemes_curves_eq_lem_1244 j hj nn hnlt (h_nat_deg_hyp_74 nn han (Nat.lt_succ_self nn))
            rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2120] at h0
            exact h0
          have hmt : idealSchemeDef_54 s s' c j hj nn hnb
              = idealSchemeDef_54 s s' c j hj (nn + 1) hb ≫ s.map nn := by
            have h0 := c.schemes_curves_eq_lem_2194 j hj nn hnlt
            rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2978] at h0
            exact h0
          have h_eq_hyp_8274 : (s.center nn).comap
              (idealSchemeDef_54 s s' c j hj (nn + 1) hb ≫ s.map nn) = ⊤ := by
            rw [← hmt]
            exact h_eq_hyp_8340
          obtain ⟨core_arithmetic_le_lem_2850, polynomial_rings_eq_lem_4406⟩ := schemes_curves_eq_of_ideal_scheme_lem_234 s nn h_lt_hyp_1780 (idealSchemeDef_54 s s' c j hj (nn + 1) hb)
            (hN (nn + 1) h_lt_hyp_1780) h_eq_hyp_8274
          constructor
          · refine core_arithmetic_le_lem_4728.trans ?_
            rw [hmt]
            exact core_arithmetic_le_lem_2850
          · refine mvpoly_poly_eq_lem_1986.trans ?_
            rw [hmt]
            exact polynomial_rings_eq_lem_4406.symm
        · have hae : a = nn + 1 := le_antisymm hab h
          subst hae
          exact ⟨rfl, SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 _⟩
  have main : ∀ (j : ℕ) (hj : j ≤ s'.length),
      s'.ideal j = (s.ideal (c.idx j)).comap (idealSchemeDef_100 s s' c j hj) ∧
        SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary j)
          ((s.boundary (c.idx j)).map (fun D => D.comap (idealSchemeDef_100 s s' c j hj))) := by
    intro j
    induction j with
    | zero =>
        intro hj0
        have hz : (0 : ℕ) ≤ c.idx 0 := Nat.zero_le _
        obtain ⟨r1, r2⟩ := h_step_hyp_57742 0 hj0 (c.idx 0) le_rfl 0 hz
          (fun t _ ht => c.schemes_curves_ne_lem_36 t ht)
        have hmi : idealSchemeDef_54 s s' c 0 hj0 (c.idx 0) le_rfl = idealSchemeDef_100 s s' c 0 hj0 :=
          schemes_curves_eq_of_ideal_scheme_lem_208 s s' c 0 hj0
        have e1 : s'.ideal 0 = (s.ideal 0).comap (idealSchemeDef_54 s s' c 0 hj0 0 hz) := by
          rw [s'.matrix_linear_eq_zero_of_mvpoly_poly_lem_48, s.matrix_linear_eq_zero_of_mvpoly_poly_lem_48, ← s.proj_zero, ← s'.proj_zero,
            ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
            schemes_curves_eq_of_ideal_scheme_lem_330]
        constructor
        · refine e1.trans ?_
          rw [← hmi]
          exact r1
        · have mvpoly_poly_coeff_eq_lem_106 : SchemesCurvesNs932.SchemesCurvesNs256
              (E'.map (fun D => D.comap (s'.proj 0)))
              ((E.map (fun D => D.comap g)).map (fun D => D.comap (s'.proj 0))) :=
            SchemesCurvesNs932.SchemesCurvesNs256.map _ (by simp) hE
          have hlist : (E.map (fun D => D.comap g)).map (fun D => D.comap (s'.proj 0))
              = (E.map (fun D => D.comap (s.proj 0))).map
                (fun D => D.comap (idealSchemeDef_54 s s' c 0 hj0 0 hz)) := by
            simp only [List.map_map]
            apply List.map_congr_left
            intro D _
            simp only [Function.comp_apply]
            rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
              schemes_curves_eq_of_ideal_scheme_lem_330]
          have polynomial_rings_eq_lem_496 : s'.boundary 0 = E'.map (fun D => D.comap (s'.proj 0)) := by
            rw [s'.boundary_zero, ← s'.proj_zero]
          have h_step_hyp_53920 : s.boundary 0 = E.map (fun D => D.comap (s.proj 0)) := by
            rw [s.boundary_zero, ← s.proj_zero]
          rw [polynomial_rings_eq_lem_496]
          refine mvpoly_poly_coeff_eq_lem_106.trans ?_
          rw [hlist, ← h_step_hyp_53920, ← hmi]
          exact r2
    | succ n ih =>
        intro hj
        have hn : n < s'.length := hj
        have hnle : n ≤ s'.length := le_of_lt hn
        obtain ⟨h_step_hyp_17458, h_step_hyp_59888⟩ := ih hnle
        have h_lt_hyp_1326 : c.idx n < s.length := c.prop_fld_948 n hn
        have h_eq_hyp_5870 : c.idx n < c.idx (n + 1) := c.prop_fld_1242 n hn
        have prop_fld_860 : s'.center n = (s.center (c.idx n)).comap (idealSchemeDef_100 s s' c n hnle) := by
          have h0 := c.prop_fld_154 n hn
          rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2120, SchemesCurvesDataNs.schemes_curves_eq_lem_2120] at h0
          exact h0
        have hsq : IsPullback (idealSchemeDef_54 s s' c (n + 1) hj (c.idx n + 1) h_eq_hyp_5870) (s'.map n)
            (s.map (c.idx n)) (idealSchemeDef_100 s s' c n hnle) := by
          have h0 := c.schemes_curves_prop_lem_522 n hn
          rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2978, SchemesCurvesDataNs.schemes_curves_eq_lem_2978] at h0
          exact h0
        have hw := hsq.w
        have h_step_hyp_41356 : (s'.center n).comap (s'.map n)
            = ((s.center (c.idx n)).comap (s.map (c.idx n))).comap
              (idealSchemeDef_54 s s' c (n + 1) hj (c.idx n + 1) h_eq_hyp_5870) := by
          rw [prop_fld_860, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hw]
        have val_fld_2040 : SchemesCurvesNs742 (s.map (c.idx n)) (s.center (c.idx n)) := s.prop_fld_1030 _ h_lt_hyp_1326
        have hb' : SchemesCurvesNs742 (s'.map n) (s'.center n) := s'.prop_fld_1030 n hn
        have h_step_hyp_53988 : SchemesCurvesNs714 ((s'.center n).comap (s'.map n)) := by
          unfold SchemesCurvesNs936.SchemesCurvesNs742 at hb'
          exact hb'.1
        have h_step_hyp_32056 : s'.ideal (n + 1)
            = (s.ideal (c.idx n + 1)).comap
              (idealSchemeDef_54 s s' c (n + 1) hj (c.idx n + 1) h_eq_hyp_5870) := by
          refine (h_step_hyp_53988.pow m).schemes_curves_eq_of_ideal_lem_188 ?_
          have h1 := s'.prop_fld_1732 n hn
          have h2 := s.prop_fld_1732 (c.idx n) h_lt_hyp_1326
          simp only [schemes_curves_eq_of_ideal_scheme_lem_404] at h1 h2
          rw [h1, h_step_hyp_17458, ← Scheme.IdealSheafData.comap_comp, ← hw,
            Scheme.IdealSheafData.comap_comp, ← h2, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502,
            Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36, ← h_step_hyp_41356]
        have : AlgebraicGeometry.Flat (idealSchemeDef_100 s s' c n hnle) := c.matrix_linear_eq_of_matrix_lem_1364 n hnle
        have := hN (c.idx n + 1) h_lt_hyp_1326
        have := hN' (n + 1) hj
        have hST : ∀ D : (s.obj (c.idx n)).IdealSheafData,
            (idealIdealSchemeDef_4 (s.map (c.idx n)) (s.center (c.idx n)) D).comap
                (idealSchemeDef_54 s s' c (n + 1) hj (c.idx n + 1) h_eq_hyp_5870)
              = idealIdealSchemeDef_4 (s'.map n) (s'.center n) (D.comap (idealSchemeDef_100 s s' c n hnle)) := by
          intro D
          rw [schemes_curves_eq_of_ideal_scheme_lem_794 (s.map (c.idx n))
            (idealSchemeDef_100 s s' c n hnle) (s'.map n)
            (idealSchemeDef_54 s s' c (n + 1) hj (c.idx n + 1) h_eq_hyp_5870) hsq
            (s.center (c.idx n)) D val_fld_2040, ← prop_fld_860]
        have val_fld_2436 : ((s.boundary (c.idx n)).map (fun D => D.comap (idealSchemeDef_100 s s' c n hnle))).map
              (idealIdealSchemeDef_4 (s'.map n) (s'.center n)) ++ [(s'.center n).comap (s'.map n)]
            = (s.boundary (c.idx n + 1)).map
              (fun D => D.comap (idealSchemeDef_54 s s' c (n + 1) hj (c.idx n + 1) h_eq_hyp_5870)) := by
          rw [s.prop_fld_34 (c.idx n) h_lt_hyp_1326, List.map_append, List.map_map, List.map_map,
            List.map_cons, List.map_nil, schemes_curves_eq_of_ideal_scheme_lem_404, ← h_step_hyp_41356]
          congr 1
          apply List.map_congr_left
          intro D _
          exact (hST D).symm
        have hB1 : SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary (n + 1))
            (((s.boundary (c.idx n)).map (fun D => D.comap (idealSchemeDef_100 s s' c n hnle))).map
              (idealIdealSchemeDef_4 (s'.map n) (s'.center n)) ++
                [(s'.center n).comap (s'.map n)]) := by
          rw [s'.prop_fld_34 n hn, schemes_curves_eq_of_ideal_scheme_lem_404]
          exact SchemesCurvesNs122.schemes_curves_prop_of_ideal_lem_402
            (SchemesCurvesNs932.SchemesCurvesNs256.map _ (ideal_eq_of_scheme_lem_102 _ _) h_step_hyp_59888)
            (SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 _)
        obtain ⟨r1, r2⟩ := h_step_hyp_57742 (n + 1) hj (c.idx (n + 1)) le_rfl (c.idx n + 1) h_eq_hyp_5870
          (fun t ht polynomial_rings_eq_lem_2624 => c.schemes_curves_ne_lem_74 n hj t (by omega) polynomial_rings_eq_lem_2624)
        have hmi :
            idealSchemeDef_54 s s' c (n + 1) hj (c.idx (n + 1)) le_rfl = idealSchemeDef_100 s s' c (n + 1) hj :=
          schemes_curves_eq_of_ideal_scheme_lem_208 s s' c (n + 1) hj
        constructor
        · refine h_step_hyp_32056.trans ?_
          rw [← hmi]
          exact r1
        · refine hB1.trans ?_
          rw [val_fld_2436, ← hmi]
          exact r2
  obtain ⟨h_ne_zero_hyp_884, h_abs_le_hyp_60⟩ := main s'.length le_rfl
  have e1 : (s.ideal s.length).comap c.schemesCurvesDef_12
      = (s.ideal (c.idx s'.length)).comap (idealSchemeDef_100 s s' c s'.length le_rfl) :=
    schemes_curves_eq_of_ideal_scheme_lem_276 (F := s.schemesCurvesDef_138.toSchemesCurvesNs174.IsAbsEqPred4) (fun n => s.ideal n) c.val_fld_276
      (c.map s'.length le_rfl)
  have e2 : (s.boundary s.length).map (fun D => D.comap c.schemesCurvesDef_12)
      = (s.boundary (c.idx s'.length)).map
        (fun D => D.comap (idealSchemeDef_100 s s' c s'.length le_rfl)) :=
    schemes_curves_eq_of_ideal_scheme_lem_402 (F := s.schemesCurvesDef_138.toSchemesCurvesNs174.IsAbsEqPred4) (fun n => s.boundary n) c.val_fld_276
      (c.map s'.length le_rfl)
  exact ⟨h_ne_zero_hyp_884.trans e1.symm, schemes_curves_prop_of_ideal_scheme_lem_580 h_abs_le_hyp_60 e2⟩

end SchemesCurvesNs654

end SchemesCurvesNs936

end
