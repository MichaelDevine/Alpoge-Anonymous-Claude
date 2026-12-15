import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs430

variable {X : Scheme.{u}}

def ideal_prime_eq_zero_lem (d : SchemesCurvesNs430 X) {i i' : ℕ} (h : i ≤ i') : d.obj i' ⟶ d.obj i :=
  d.schemesCurvesDef_28.ideal_prime_eq_zero_lem h

theorem schemes_curves_eq_lem_3978 (d : SchemesCurvesNs430 X) {i i' : ℕ} (h : i ≤ i') :
    d.schemesCurvesDef_28.ideal_prime_eq_zero_lem h = d.ideal_prime_eq_zero_lem h := rfl

theorem schemes_curves_eq_lem_38 (d : SchemesCurvesNs430 X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    d.ideal_prime_eq_zero_lem hjl ≫ d.ideal_prime_eq_zero_lem hij = d.ideal_prime_eq_zero_lem (hij.trans hjl) :=
  d.schemesCurvesDef_28.schemes_curves_eq_lem_2442 hij hjl

theorem schemes_curves_eq_lem_886 (d : SchemesCurvesNs430 X) (i : ℕ) : d.ideal_prime_eq_zero_lem (le_refl i) = 𝟙 (d.obj i) := by
  exact d.schemesCurvesDef_28.schemes_curves_eq_lem_3418 (le_refl i)

theorem schemes_curves_eq_lem_3496 (d : SchemesCurvesNs430 X) (i : ℕ) : d.ideal_prime_eq_zero_lem (Nat.le_succ i) = d.map i := by
  have h1 : d.schemesCurvesDef_28.schemesCurvesDef_78 i = d.map i := d.schemes_curves_eq_lem_3706 i
  have h2 : d.schemesCurvesDef_28.schemesCurvesDef_78 i = d.schemesCurvesDef_28.ideal_prime_eq_zero_lem (Nat.le_succ i) :=
    d.schemesCurvesDef_28.schemes_curves_eq_lem_2434 i
  exact h2.symm.trans h1

@[reassoc]
theorem schemes_curves_eq_lem_2824 (d : SchemesCurvesNs430 X) (n : ℕ) :
    d.ideal_prime_eq_zero_lem (Nat.zero_le n) ≫ d.isoZero.hom = d.proj n := by
  have h := d.schemesCurvesDef_28.schemes_curves_eq_lem_2214 n
  rw [SchemesCurvesNs430.abs_eq_lem_860, SchemesCurvesNs430.schemes_curves_eq_lem_3978, SchemesCurvesNs430.schemes_curves_eq_lem_2642] at h
  exact h.symm

private theorem schemes_curves_eq_lem_3748 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length)) :
    (s.schemesCurvesDef_40 t).obj (s.length + 0) = s.obj s.length := by
  have h : s.length + 0 ≤ s.length := le_of_eq (Nat.add_zero _)
  exact (schemes_curves_lt_lem_2 s t h).trans (congrArg s.obj (Nat.add_zero _))

private theorem schemes_curves_eq_lem_332 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (i : ℕ) : (s.schemesCurvesDef_40 t).obj (s.length + (i + 1)) = t.obj (i + 1) := by
  have h : s.length < s.length + (i + 1) := by omega
  have h2 : s.length + (i + 1) - s.length = i + 1 := by omega
  rw [schemes_curves_eq_lem_602 s t h, h2]

def absSchemeDef_2 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length)) :
    ∀ i : ℕ, (s.schemesCurvesDef_40 t).obj (s.length + i) ≅ t.obj i
  | 0 => eqToIso (schemes_curves_eq_lem_3748 s t) ≪≫ t.isoZero.symm
  | (i + 1) => eqToIso (schemes_curves_eq_lem_332 s t i)

private theorem schemes_curves_eq_of_scheme_lem_638 {Y : Scheme.{u}} (d : SchemesCurvesNs430 Y) {U V : Scheme.{u}}
    (h1 : U = d.obj 1) (h2 : Y = V) (h3 : V = Y) (h4 : U = d.obj 1) :
    (eqToHom h1 ≫ d.map 0 ≫ d.isoZero.hom ≫ eqToHom h2) ≫ eqToHom h3 ≫ d.isoZero.inv =
      eqToHom h4 ≫ d.map 0 := by
  subst h2
  simp

private theorem schemes_curves_eq_of_scheme_lem_496 {Y : Scheme.{u}} (d : SchemesCurvesNs430 Y) {a b : ℕ} (hab : a = b)
    {U V : Scheme.{u}} (hU : U = d.obj (a + 1)) (hV : V = d.obj a)
    (e1 : V = d.obj b) (e2 : U = d.obj (b + 1)) :
    (eqToHom hU ≫ d.map a ≫ eqToHom hV.symm) ≫ eqToHom e1 = eqToHom e2 ≫ d.map b := by
  subst hab
  subst hU
  subst hV
  simp

private theorem schemes_curves_eq_lem_3328 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length)) :
    (s.schemesCurvesDef_40 t).map s.length ≫ (absSchemeDef_2 s t 0).hom =
      (absSchemeDef_2 s t 1).hom ≫ t.map 0 := by
  rw [schemes_curves_eq_lem_378 s t]
  exact schemes_curves_eq_of_scheme_lem_638 t (schemes_curves_lt_lem_132 s t)
    (schemes_curves_lt_lem_2 s t (le_refl s.length)).symm (schemes_curves_eq_lem_3748 s t)
    (schemes_curves_eq_lem_332 s t 0)

private theorem schemes_curves_eq_lem_484 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length)) (k : ℕ) :
    (s.schemesCurvesDef_40 t).map (s.length + (k + 1)) ≫ (absSchemeDef_2 s t (k + 1)).hom =
      (absSchemeDef_2 s t (k + 1 + 1)).hom ≫ t.map (k + 1) := by
  have hgt : s.length < s.length + (k + 1) := by omega
  have hab : s.length + (k + 1) - s.length = k + 1 := by omega
  rw [schemes_curves_eq_lem_3992 s t hgt]
  exact schemes_curves_eq_of_scheme_lem_496 t hab (schemes_curves_eq_lem_3232 s t hgt) (schemes_curves_eq_lem_602 s t hgt)
    (schemes_curves_eq_lem_332 s t k) (schemes_curves_eq_lem_332 s t (k + 1))

@[reassoc]
theorem schemes_curves_eq_lem_2762 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length)) (i : ℕ) :
    (s.schemesCurvesDef_40 t).map (s.length + i) ≫ (absSchemeDef_2 s t i).hom =
      (absSchemeDef_2 s t (i + 1)).hom ≫ t.map i := by
  cases i with
  | zero => exact schemes_curves_eq_lem_3328 s t
  | succ k => exact schemes_curves_eq_lem_484 s t k

@[reassoc]
theorem schemes_curves_eq_lem_1678 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length)) {i i' : ℕ}
    (h : i ≤ i') :
    (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem (Nat.add_le_add_left h s.length) ≫ (absSchemeDef_2 s t i).hom =
      (absSchemeDef_2 s t i').hom ≫ t.ideal_prime_eq_zero_lem h := by
  induction i', h using Nat.le_induction with
  | base =>
      rw [schemes_curves_eq_lem_886, schemes_curves_eq_lem_886, Category.id_comp, Category.comp_id]
  | succ n hn ih =>
      have e1 : (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem (Nat.le_succ (s.length + n)) ≫
            (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem (Nat.add_le_add_left hn s.length) =
          (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem (Nat.add_le_add_left (Nat.le_succ_of_le hn) s.length) :=
        (s.schemesCurvesDef_40 t).schemes_curves_eq_lem_38 (Nat.add_le_add_left hn s.length) (Nat.le_succ (s.length + n))
      have e2 : (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem (Nat.le_succ (s.length + n)) =
          (s.schemesCurvesDef_40 t).map (s.length + n) :=
        (s.schemesCurvesDef_40 t).schemes_curves_eq_lem_3496 (s.length + n)
      have matrix_linear_eq_lem_9940 : t.ideal_prime_eq_zero_lem (Nat.le_succ n) ≫ t.ideal_prime_eq_zero_lem hn = t.ideal_prime_eq_zero_lem (Nat.le_succ_of_le hn) :=
        t.schemes_curves_eq_lem_38 hn (Nat.le_succ n)
      have matrix_linear_eq_lem_662 : t.ideal_prime_eq_zero_lem (Nat.le_succ n) = t.map n := t.schemes_curves_eq_lem_3496 n
      calc (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem (Nat.add_le_add_left (Nat.le_succ_of_le hn) s.length) ≫
            (absSchemeDef_2 s t i).hom
          = ((s.schemesCurvesDef_40 t).map (s.length + n) ≫
              (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem (Nat.add_le_add_left hn s.length)) ≫
              (absSchemeDef_2 s t i).hom := by
            rw [← e2, e1]
        _ = (s.schemesCurvesDef_40 t).map (s.length + n) ≫
              ((s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem (Nat.add_le_add_left hn s.length) ≫ (absSchemeDef_2 s t i).hom) :=
            Category.assoc _ _ _
        _ = (s.schemesCurvesDef_40 t).map (s.length + n) ≫ ((absSchemeDef_2 s t n).hom ≫ t.ideal_prime_eq_zero_lem hn) := by
            rw [ih]
        _ = ((s.schemesCurvesDef_40 t).map (s.length + n) ≫ (absSchemeDef_2 s t n).hom) ≫ t.ideal_prime_eq_zero_lem hn :=
            (Category.assoc _ _ _).symm
        _ = ((absSchemeDef_2 s t (n + 1)).hom ≫ t.map n) ≫ t.ideal_prime_eq_zero_lem hn := by
            rw [schemes_curves_eq_lem_2762]
        _ = (absSchemeDef_2 s t (n + 1)).hom ≫ (t.map n ≫ t.ideal_prime_eq_zero_lem hn) := Category.assoc _ _ _
        _ = (absSchemeDef_2 s t (n + 1)).hom ≫ t.ideal_prime_eq_zero_lem (Nat.le_succ_of_le hn) := by
            rw [← matrix_linear_eq_lem_662, matrix_linear_eq_lem_9940]

end SchemesCurvesNs430

structure SchemesCurvesNs654 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemesCurvesNs174 X')
    (s : SchemesCurvesNs174 X) where
  idx : ℕ → ℕ
  map : ∀ j : ℕ, j ≤ s'.length → (s'.IsAbsEqPred4 j ⟶ s.IsAbsEqPred4 (idx j))
  val_fld_276 : idx s'.length = s.length
  prop_fld_948 : ∀ j : ℕ, j < s'.length → idx j < s.length
  prop_fld_1242 : ∀ j : ℕ, j < s'.length → idx j < idx (j + 1)
  isPullback : ∀ (j : ℕ) (hj : j ≤ s'.length),
    IsPullback (map j hj) (s'.schemesCurvesDef_52 j) (s.schemesCurvesDef_52 (idx j)) φ
  step : ∀ (j : ℕ) (hj : j < s'.length),
    s'.schemesCurvesDef_78 j ≫ map j (le_of_lt hj) =
      map (j + 1) hj ≫ s.ideal_prime_eq_zero_lem (le_of_lt (prop_fld_1242 j hj))
  prop_fld_154 : ∀ (j : ℕ) (hj : j < s'.length),
    s'.center j = (s.center (idx j)).comap (map j (le_of_lt hj))
  schemes_curves_ne_of_scheme_lem_2 : ∀ j : ℕ, j < s'.length → s'.center j ≠ ⊤
  omitted : ∀ (i : ℕ), i < s.length → (∀ j : ℕ, j < s'.length → idx j ≠ i) →
    ∀ z : ↥(s.IsAbsEqPred4 i), z ∈ (s.center i).support → ∀ x' : ↥X',
      φ.base x' ≠ (s.schemesCurvesDef_52 i).base z

namespace SchemesCurvesNs654

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

def schemesCurvesDef_12 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (c : SchemesCurvesNs654 φ s' s) :
    s'.IsAbsEqPred4 s'.length ⟶ s.IsAbsEqPred4 s.length :=
  c.map s'.length le_rfl ≫ eqToHom (congrArg s.IsAbsEqPred4 c.val_fld_276)

private theorem schemes_curves_prop_of_scheme_lem_344 {A B Y : Scheme.{u}} {ψ : B ⟶ A} {t : SchemesCurvesNs174 A}
    {n m : ℕ} (hn : n = m) (f : Y ⟶ t.IsAbsEqPred4 n) (g : Y ⟶ B)
    (h : IsPullback f g (t.schemesCurvesDef_52 n) ψ) :
    IsPullback (f ≫ eqToHom (congrArg t.IsAbsEqPred4 hn)) g (t.schemesCurvesDef_52 m) ψ := by
  subst hn
  rw [eqToHom_refl, Category.comp_id]
  exact h

theorem schemes_curves_prop_lem_648 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (c : SchemesCurvesNs654 φ s' s) :
    IsPullback c.schemesCurvesDef_12 (s'.schemesCurvesDef_52 s'.length) (s.schemesCurvesDef_52 s.length) φ := by
  show IsPullback (c.map s'.length le_rfl ≫ eqToHom (congrArg s.IsAbsEqPred4 c.val_fld_276))
      (s'.schemesCurvesDef_52 s'.length) (s.schemesCurvesDef_52 s.length) φ
  exact schemes_curves_prop_of_scheme_lem_344 c.val_fld_276 _ _ (c.isPullback s'.length le_rfl)

private theorem schemes_curves_le_lem_274 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (c : SchemesCurvesNs654 φ s' s) :
    ∀ i j : ℕ, j ≤ s'.length → i < j → c.idx i < c.idx j := by
  intro i j
  induction j with
  | zero => intro _ h; exact absurd h (Nat.not_lt_zero i)
  | succ n ih =>
      intro hn hij
      have hn' : n < s'.length := Nat.lt_of_succ_le hn
      have core_arithmetic_exists_lem_630 : c.idx n < c.idx (n + 1) := c.prop_fld_1242 n hn'
      by_cases h_mem_hyp_3830 : i < n
      · exact lt_trans (ih (le_of_lt hn') h_mem_hyp_3830) core_arithmetic_exists_lem_630
      · have h_eq_hyp_2712 : i = n := by omega
        subst h_eq_hyp_2712
        exact core_arithmetic_exists_lem_630

private theorem schemes_curves_eq_of_scheme_lem_718 {Y Z W : Scheme.{u}} (f : Y ⟶ W) (g : Z ⟶ W)
    (x : ↥(pullback f g)) :
    f.base ((pullback.fst f g).base x) = g.base ((pullback.snd f g).base x) := by
  have h : (pullback.fst f g ≫ f).base x = (pullback.snd f g ≫ g).base x := by
    rw [pullback.condition]
  simpa using h

private theorem supp_mem_of_ideal_scheme_lem_4 {Y : Scheme.{u}} (J : Y.IdealSheafData) (h : J ≠ ⊤) :
    ∃ x : ↥Y, x ∈ J.support := by
  by_contra hc
  push Not at hc
  have hb : J.support = ⊥ := by
    ext y
    simpa using hc y
  exact h ((AlgebraicGeometry.Scheme.IdealSheafData.support_eq_bot_iff J).mp hb)

private def schemesCurvesDef_624 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (c : SchemesCurvesNs654 φ s' s)
    (i : ℕ) (hi : i ≤ s'.length) : s'.IsAbsEqPred4 i ≅ pullback φ (s.schemesCurvesDef_52 (c.idx i)) :=
  ((c.isPullback i hi).flip).isoPullback

private theorem schemes_curves_eq_lem_3152 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (c : SchemesCurvesNs654 φ s' s) (i : ℕ) (hi : i ≤ s'.length) :
    (schemesCurvesDef_624 c i hi).hom ≫ pullback.fst φ (s.schemesCurvesDef_52 (c.idx i)) = s'.schemesCurvesDef_52 i :=
  IsPullback.isoPullback_hom_fst _

private theorem schemes_curves_eq_lem_3518 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (c : SchemesCurvesNs654 φ s' s) (i : ℕ) (hi : i ≤ s'.length) :
    (schemesCurvesDef_624 c i hi).hom ≫ pullback.snd φ (s.schemesCurvesDef_52 (c.idx i)) = c.map i hi :=
  IsPullback.isoPullback_hom_snd _

theorem schemes_curves_prop_lem_64 {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (c : SchemesCurvesNs654 φ s' s) : SchemesCurvesNs566 φ s' s := by
  refine ⟨c.idx, fun i hi => schemesCurvesDef_624 c i hi, c.prop_fld_948, schemes_curves_le_lem_274 c, c.val_fld_276,
    ?_, ?_, ?_, ?_⟩
  · intro i hi
    constructor
    · rintro ⟨x, hx⟩
      by_contra hcon
      push Not at hcon
      exact c.omitted i hi hcon _ (Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp hx) _
        (schemes_curves_eq_of_scheme_lem_718 φ (s.schemesCurvesDef_52 i) x)
    · rintro ⟨j, hj, rfl⟩
      refine supp_mem_of_ideal_scheme_lem_4 _ ?_
      intro htop
      refine c.schemes_curves_ne_of_scheme_lem_2 j hj ?_
      rw [c.prop_fld_154 j hj, ← schemes_curves_eq_lem_3518 c j (le_of_lt hj),
        Scheme.IdealSheafData.comap_comp, htop,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_top]
  · intro i hi
    exact schemes_curves_eq_lem_3152 c i hi
  · intro i hi hr
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, schemes_curves_eq_lem_3152, Category.assoc, SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_292,
        schemes_curves_eq_lem_3152, SchemesCurvesNs174.schemes_curves_eq_lem_2434, SchemesCurvesNs174.schemes_curves_eq_lem_1100]
    · rw [Category.assoc, schemes_curves_eq_lem_3518, Category.assoc, SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_984,
        ← Category.assoc, schemes_curves_eq_lem_3518]
      exact c.step i hi
  · intro i hi
    rw [schemes_curves_eq_lem_3518]
    exact c.prop_fld_154 i hi

theorem schemes_curves_lt_lem_40 {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (j : ℕ) (hj : j < d'.length) :
    c.idx j < d.length := by
  have h : j < d'.schemesCurvesDef_28.length := by
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652]
    exact hj
  have h2 := c.prop_fld_948 j h
  rwa [SchemesCurvesNs430.schemes_curves_eq_lem_1652] at h2

theorem schemes_curves_lt_lem_76 {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (j : ℕ) (hj : j < d'.length) :
    c.idx j < c.idx (j + 1) :=
  c.prop_fld_1242 j (by rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652]; exact hj)

theorem schemes_curves_eq_lem_2316 {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) : c.idx d'.length = d.length := by
  simpa only [SchemesCurvesNs430.schemes_curves_eq_lem_1652] using c.val_fld_276

@[reassoc]
theorem schemes_curves_eq_lem_2478 {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (j : ℕ) (hj : j < d'.length) :
    d'.map j ≫ c.map j (le_of_lt hj) =
      c.map (j + 1) hj ≫ d.ideal_prime_eq_zero_lem (le_of_lt (c.schemes_curves_lt_lem_76 j hj)) := by
  have hj' : j < d'.schemesCurvesDef_28.length := by
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652]
    exact hj
  have h := c.step j hj'
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_3706] at h
  exact h

section h_step_hyp_23348

def schemesCurvesDef_42 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (j : ℕ) : ℕ :=
  if j < s'.length then c.idx j else s.length + e.idx (j - s'.length)

theorem schemes_curves_eq_lem_626 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (j : ℕ) (h : j < s'.length) :
    schemesCurvesDef_42 s t s' t' c e j = c.idx j := if_pos h

theorem schemes_curves_eq_lem_2060 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (j : ℕ) (h : s'.length ≤ j) :
    schemesCurvesDef_42 s t s' t' c e j = s.length + e.idx (j - s'.length) := if_neg (not_lt.2 h)

private theorem schemes_curves_eq_lem_722 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (j : ℕ) (h : j < s'.length) :
    s.obj (c.idx j) = (s.schemesCurvesDef_40 t).obj (schemesCurvesDef_42 s t s' t' c e j) := by
  rw [schemes_curves_eq_lem_626 s t s' t' c e j h]
  exact (SchemesCurvesNs430.schemes_curves_lt_lem_2 s t (le_of_lt (c.schemes_curves_lt_lem_40 j h))).symm

private theorem schemes_curves_eq_lem_3476 (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (j : ℕ) (h : s'.length ≤ j) :
    (s'.schemesCurvesDef_40 t').obj j = (s'.schemesCurvesDef_40 t').obj (s'.length + (j - s'.length)) := by
  have h2 : s'.length + (j - s'.length) = j := by omega
  rw [h2]

private theorem schemes_curves_eq_lem_2162 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (j : ℕ) (h : s'.length ≤ j) :
    (s.schemesCurvesDef_40 t).obj (s.length + e.idx (j - s'.length)) =
      (s.schemesCurvesDef_40 t).obj (schemesCurvesDef_42 s t s' t' c e j) := by
  rw [schemes_curves_eq_lem_2060 s t s' t' c e j h]

private theorem schemes_curves_le_lem_280 (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (j : ℕ) (hj : j ≤ s'.length + t'.length) : j - s'.length ≤ t'.length := by
  omega

def schemesCurvesDef_214 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (j : ℕ) (h : j < s'.length) :
    (s'.schemesCurvesDef_40 t').obj j ⟶ (s.schemesCurvesDef_40 t).obj (schemesCurvesDef_42 s t s' t' c e j) :=
  eqToHom (SchemesCurvesNs430.schemes_curves_lt_lem_2 s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
    eqToHom (schemes_curves_eq_lem_722 s t s' t' c e j h)

def schemesCurvesDef_394 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (i : ℕ) (hi : i ≤ t'.length) :
    (s'.schemesCurvesDef_40 t').obj (s'.length + i) ⟶ (s.schemesCurvesDef_40 t).obj (s.length + e.idx i) :=
  (SchemesCurvesNs430.absSchemeDef_2 s' t' i).hom ≫ e.map i hi ≫ (SchemesCurvesNs430.absSchemeDef_2 s t (e.idx i)).inv

def IsIdealLtPred6 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) :
    (s'.schemesCurvesDef_40 t').obj j ⟶ (s.schemesCurvesDef_40 t).obj (schemesCurvesDef_42 s t s' t' c e j) :=
  if h : j < s'.length then schemesCurvesDef_214 s t s' t' c e j h
  else
    eqToHom (schemes_curves_eq_lem_3476 s' t' j (not_lt.1 h)) ≫
      schemesCurvesDef_394 s t s' t' c e (j - s'.length) (schemes_curves_le_lem_280 s' t' j hj) ≫
      eqToHom (schemes_curves_eq_lem_2162 s t s' t' c e j (not_lt.1 h))

private theorem schemes_curves_eq_lem_3570 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) :
    schemesCurvesDef_42 s t s' t' c e (s'.length + t'.length) = s.length + t.length := by
  rw [schemes_curves_eq_lem_2060 s t s' t' c e (s'.length + t'.length) (Nat.le_add_right _ _)]
  have h : s'.length + t'.length - s'.length = t'.length := by omega
  rw [h, e.schemes_curves_eq_lem_2316]

private theorem schemes_curves_lt_lem_114 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    schemesCurvesDef_42 s t s' t' c e j < s.length + t.length := by
  by_cases h : j < s'.length
  · rw [schemes_curves_eq_lem_626 s t s' t' c e j h]
    have hc := c.schemes_curves_lt_lem_40 j h
    omega
  · have IsSumExistsPred28 : s'.length ≤ j := not_lt.1 h
    rw [schemes_curves_eq_lem_2060 s t s' t' c e j IsSumExistsPred28]
    have hlt : j - s'.length < t'.length := by omega
    have he := e.schemes_curves_lt_lem_40 (j - s'.length) hlt
    omega

private theorem schemes_curves_lt_lem_96 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    schemesCurvesDef_42 s t s' t' c e j < schemesCurvesDef_42 s t s' t' c e (j + 1) := by
  by_cases h : j < s'.length
  · rw [schemes_curves_eq_lem_626 s t s' t' c e j h]
    by_cases h2 : j + 1 < s'.length
    · rw [schemes_curves_eq_lem_626 s t s' t' c e (j + 1) h2]
      exact c.schemes_curves_lt_lem_76 j h
    · rw [schemes_curves_eq_lem_2060 s t s' t' c e (j + 1) (by omega)]
      have hlt : c.idx j < s.length := c.schemes_curves_lt_lem_40 j h
      omega
  · have IsSumExistsPred28 : s'.length ≤ j := by omega
    rw [schemes_curves_eq_lem_2060 s t s' t' c             e j IsSumExistsPred28,
      schemes_curves_eq_lem_2060 s t s' t' c e             (j + 1) (by omega)]
    have hsub : j + 1 - s'.length =     (j - s'.length) + 1 := by omega
    rw [hsub]
    have hlt : j - s'.length < t'.length := by omega
    have core_arithmetic_exists_lem_630 : e.idx (j - s'.length) < e.idx ((j - s'.length) + 1) :=
      e.schemes_curves_lt_lem_76 (j - s'.length)         hlt
    omega

private theorem schemes_curves_prop_of_scheme_lem_732 {A A' B Y Z : Scheme.{u}} (u : A' ≅ A)
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z} (h : IsPullback f g k ψ) :
    IsPullback (u.hom ≫ f) (u.hom ≫ g) k ψ := by
  have h1 : IsPullback u.hom (u.hom ≫ g) g (𝟙 Y) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h2 := h1.paste_horiz h
  simpa using h2

private theorem schemes_curves_prop_of_scheme_lem_660 {A B B' Y Z : Scheme.{u}} (v : B ≅ B')
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z} (h : IsPullback f g k ψ) :
    IsPullback (f ≫ v.hom) g (v.inv ≫ k) ψ := by
  have h1 : IsPullback v.hom k (v.inv ≫ k) (𝟙 Z) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h2 := h.paste_horiz h1
  simpa using h2

private theorem schemes_curves_prop_of_scheme_lem_534 {A A' B B' Y Z : Scheme.{u}} (u : A' ≅ A) (v : B ≅ B')
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z}
    {F : A' ⟶ B'} {G : A' ⟶ Y} {K : B' ⟶ Z} (h : IsPullback f g k ψ)
    (hF : F = u.hom ≫ f ≫ v.hom) (hG : G = u.hom ≫ g) (hK : K = v.inv ≫ k) :
    IsPullback F G K ψ := by
  subst hF
  subst hG
  subst hK
  exact schemes_curves_prop_of_scheme_lem_732 u (schemes_curves_prop_of_scheme_lem_660 v h)

private theorem schemes_curves_eq_of_scheme_lem_164 {A B C D E F : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C)
    (f : C ⟶ D) (g : D ⟶ E) (w : E ⟶ F) :
    p ≫ (q ≫ f ≫ g) ≫ w = (p ≫ q) ≫ f ≫ g ≫ w := by
  simp

private theorem schemes_curves_eq_of_scheme_lem_122 {Y : Scheme.{u}} (a : SchemesCurvesNs430 Y)
    (b : SchemesCurvesNs430 (a.obj a.length)) :
    (a.schemesCurvesDef_40 b).proj (a.length + 0) =
      (SchemesCurvesNs430.absSchemeDef_2 a b 0).hom ≫ b.proj 0 ≫ a.proj a.length := by
  have h1 := SchemesCurvesNs430.schemes_curves_eq_lem_236 a b (le_refl a.length)
  have h2 : (SchemesCurvesNs430.absSchemeDef_2 a b 0).hom =
      eqToHom (SchemesCurvesNs430.schemes_curves_eq_lem_3748 a b) ≫ b.isoZero.inv := rfl
  show (a.schemesCurvesDef_40 b).proj a.length =
      (SchemesCurvesNs430.absSchemeDef_2 a b 0).hom ≫ b.proj 0 ≫ a.proj a.length
  rw [h1, h2, b.schemes_curves_eq_lem_10]
  simp

private theorem schemes_curves_eq_of_scheme_lem_508 {Y : Scheme.{u}} (a : SchemesCurvesNs430 Y)
    (b : SchemesCurvesNs430 (a.obj a.length)) (n : ℕ) :
    (a.schemesCurvesDef_40 b).proj (a.length + (n + 1)) =
      (SchemesCurvesNs430.absSchemeDef_2 a b (n + 1)).hom ≫ b.proj (n + 1) ≫ a.proj a.length := by
  have hgt : a.length < a.length + (n + 1) := by omega
  have hsub : a.length + (n + 1) - a.length = n + 1 := by omega
  have h1 := SchemesCurvesNs430.schemes_curves_eq_lem_824 a b hgt
  have h2 := SchemesCurvesNs430.convex_measure_eq_of_closed_lem_2 b hsub
  have h3 : (SchemesCurvesNs430.absSchemeDef_2 a b (n + 1)).hom =
      eqToHom (SchemesCurvesNs430.schemes_curves_eq_lem_332 a b n) := rfl
  rw [h1, h2, h3]
  simp

private theorem schemes_curves_eq_of_scheme_lem_890 {Y : Scheme.{u}} (a : SchemesCurvesNs430 Y)
    (b : SchemesCurvesNs430 (a.obj a.length)) (i : ℕ) :
    (a.schemesCurvesDef_40 b).proj (a.length + i) =
      (SchemesCurvesNs430.absSchemeDef_2 a b i).hom ≫ b.proj i ≫ a.proj a.length := by
  cases i with
  | zero => exact schemes_curves_eq_of_scheme_lem_122 a b
  | succ n => exact schemes_curves_eq_of_scheme_lem_508 a b n

private theorem schemes_curves_eq_of_scheme_lem_1086 {Y : Scheme.{u}} (a : SchemesCurvesNs430 Y)
    (b : SchemesCurvesNs430 (a.obj a.length)) {n i : ℕ} (hni : n = i) (hi : i ≤ a.length)
    (hobj : a.obj i = (a.schemesCurvesDef_40 b).obj n) :
    (a.schemesCurvesDef_40 b).schemesCurvesDef_28.schemesCurvesDef_52 n = eqToHom hobj.symm ≫ a.schemesCurvesDef_28.schemesCurvesDef_52 i := by
  subst hni
  have h1 := SchemesCurvesNs430.schemes_curves_eq_lem_236 a b hi
  simp only [SchemesCurvesNs430.abs_eq_lem_860, h1]
  rfl

private theorem schemes_curves_eq_of_scheme_lem_204 {Y : Scheme.{u}} (a : SchemesCurvesNs430 Y)
    (b : SchemesCurvesNs430 (a.obj a.length)) {n i : ℕ} (hni : n = a.length + i)
    (hobj : (a.schemesCurvesDef_40 b).obj n = (a.schemesCurvesDef_40 b).obj (a.length + i)) :
    (a.schemesCurvesDef_40 b).schemesCurvesDef_28.schemesCurvesDef_52 n =
      (eqToHom hobj ≫ (SchemesCurvesNs430.absSchemeDef_2 a b i).hom) ≫
        b.schemesCurvesDef_28.schemesCurvesDef_52 i ≫ a.schemesCurvesDef_28.schemesCurvesDef_52 a.length := by
  subst hni
  simp only [SchemesCurvesNs430.abs_eq_lem_860, schemes_curves_eq_of_scheme_lem_890 a b i, eqToHom_refl, Category.id_comp]
  rfl

private theorem schemes_curves_prop_lem_578 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) :
    IsPullback (IsIdealLtPred6 s t s' t' c e j hj) ((s'.schemesCurvesDef_40 t').schemesCurvesDef_28.schemesCurvesDef_52 j)
      ((s.schemesCurvesDef_40 t).schemesCurvesDef_28.schemesCurvesDef_52 (schemesCurvesDef_42 s t s' t' c e j)) φ := by
  by_cases h : j < s'.length
  · have mvpoly_poly_coeff_eq_lem_106 : IsIdealLtPred6 s t s' t' c e j hj = schemesCurvesDef_214 s t s' t' c e j h := dif_pos h
    have hidx : schemesCurvesDef_42 s t s' t' c e j = c.idx j := schemes_curves_eq_lem_626 s t s' t' c e j h
    have hobj : s.obj (c.idx j) = (s.schemesCurvesDef_40 t).obj (schemesCurvesDef_42 s t s' t' c e j) :=
      schemes_curves_eq_lem_722 s t s' t' c e j h
    refine schemes_curves_prop_of_scheme_lem_534 (eqToIso (SchemesCurvesNs430.schemes_curves_lt_lem_2 s' t' (le_of_lt h)))
      (eqToIso hobj) (c.isPullback j (le_of_lt h)) ?_ ?_ ?_
    · exact mvpoly_poly_coeff_eq_lem_106
    · exact schemes_curves_eq_of_scheme_lem_1086 s' t' (show j = j from rfl) (le_of_lt h)
        (SchemesCurvesNs430.schemes_curves_lt_lem_2 s' t' (le_of_lt h)).symm
    · exact schemes_curves_eq_of_scheme_lem_1086 s t hidx (le_of_lt (c.schemes_curves_lt_lem_40 j h)) hobj
  · have IsSumExistsPred28 : s'.length ≤ j := not_lt.1 h
    have hji : j = s'.length + (j - s'.length) := by omega
    have hidx : schemesCurvesDef_42 s t s' t' c e j = s.length + e.idx (j - s'.length) :=
      schemes_curves_eq_lem_2060 s t s' t' c e j IsSumExistsPred28
    have mvpoly_poly_coeff_eq_lem_106 : IsIdealLtPred6 s t s' t' c e j hj =
        eqToHom (schemes_curves_eq_lem_3476 s' t' j IsSumExistsPred28) ≫
          schemesCurvesDef_394 s t s' t' c e (j - s'.length) (schemes_curves_le_lem_280 s' t' j hj) ≫
          eqToHom (schemes_curves_eq_lem_2162 s t s' t' c e j IsSumExistsPred28) := dif_neg h
    refine schemes_curves_prop_of_scheme_lem_534
      (eqToIso (schemes_curves_eq_lem_3476 s' t' j IsSumExistsPred28) ≪≫
        SchemesCurvesNs430.absSchemeDef_2 s' t' (j - s'.length))
      ((SchemesCurvesNs430.absSchemeDef_2 s t (e.idx (j - s'.length))).symm ≪≫
        eqToIso (schemes_curves_eq_lem_2162 s t s' t' c e j IsSumExistsPred28))
      ((e.isPullback (j - s'.length) (schemes_curves_le_lem_280 s' t' j hj)).paste_vert
        c.schemes_curves_prop_lem_648) ?_ ?_ ?_
    · rw [mvpoly_poly_coeff_eq_lem_106]
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
      exact schemes_curves_eq_of_scheme_lem_164 _ _ _ _ _
    · exact schemes_curves_eq_of_scheme_lem_204 s' t' hji (schemes_curves_eq_lem_3476 s' t' j IsSumExistsPred28)
    · exact schemes_curves_eq_of_scheme_lem_204 s t hidx (schemes_curves_eq_lem_2162 s t s' t' c e j IsSumExistsPred28).symm

private theorem schemes_curves_eq_of_scheme_lem_1162 {A B C D E F : Scheme.{u}}
    (f1 : A ⟶ B) (f2 : B ⟶ C) (linear_recurrence_eq_lem_228 : C ⟶ D) (linear_recurrence_eq_lem_836 : D ⟶ E) (linear_recurrence_eq_lem_360 : E ⟶ F) :
    f1 ≫ f2 ≫ linear_recurrence_eq_lem_228 ≫ linear_recurrence_eq_lem_836 ≫ linear_recurrence_eq_lem_360 = f1 ≫ (f2 ≫ linear_recurrence_eq_lem_228) ≫ linear_recurrence_eq_lem_836 ≫ linear_recurrence_eq_lem_360 := by
  rw [Category.assoc]

private def schemesCurvesDef_306 {s' : SchemesCurvesNs430 X'} {s : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28) (j : ℕ) (hj : j ≤ s'.length) :
    s'.obj j ⟶ s.obj (c.idx j) := c.map j hj

private def schemesCurvesDef_334 {s' : SchemesCurvesNs430 X'} {s : SchemesCurvesNs430 X}
    {t' : SchemesCurvesNs430 (s'.obj s'.length)} {t : SchemesCurvesNs430 (s.obj s.length)}
    {c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28}
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (i : ℕ) (hi : i ≤ t'.length) :
    t'.obj i ⟶ t.obj (e.idx i) := e.map i hi

private theorem schemes_curves_eq_lem_3650 {s' : SchemesCurvesNs430 X'} {s : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28) (j : ℕ) (hj : j < s'.length) :
    s'.map j ≫ schemesCurvesDef_306 c j (le_of_lt hj) =
      schemesCurvesDef_306 c (j + 1) hj ≫ s.ideal_prime_eq_zero_lem (le_of_lt (c.schemes_curves_lt_lem_76 j hj)) :=
  c.schemes_curves_eq_lem_2478 j hj

private theorem schemes_curves_eq_of_scheme_lem_656 {s' : SchemesCurvesNs430 X'} {s : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28) (j : ℕ) (hj : j < s'.length)
    {W : Scheme.{u}} (g : s.obj (c.idx j) ⟶ W) :
    s'.map j ≫ schemesCurvesDef_306 c j (le_of_lt hj) ≫ g =
      schemesCurvesDef_306 c (j + 1) hj ≫ s.ideal_prime_eq_zero_lem (le_of_lt (c.schemes_curves_lt_lem_76 j hj)) ≫ g := by
  rw [← Category.assoc, schemes_curves_eq_lem_3650, Category.assoc]

private theorem schemes_curves_eq_lem_858 {s' : SchemesCurvesNs430 X'} {s : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28) {a b : ℕ} (hab : a = b)
    (ha : a ≤ s'.length) (hb : b ≤ s'.length)
    (CoreArithmeticNs3744 : s'.obj a = s'.obj b) (E2 : s.obj (c.idx b) = s.obj (c.idx a)) :
    schemesCurvesDef_306 c a ha = eqToHom CoreArithmeticNs3744 ≫ schemesCurvesDef_306 c b hb ≫ eqToHom E2 := by
  subst hab
  simp

private theorem schemes_curves_eq_lem_1908 {s' : SchemesCurvesNs430 X'} {s : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (E : s.obj (c.idx s'.length) = s.obj s.length) :
    c.schemesCurvesDef_12 = schemesCurvesDef_306 c s'.length le_rfl ≫ eqToHom E := rfl

private theorem schemes_curves_eq_lem_3192 {s' : SchemesCurvesNs430 X'} {s : SchemesCurvesNs430 X}
    {t' : SchemesCurvesNs430 (s'.obj s'.length)} {t : SchemesCurvesNs430 (s.obj s.length)}
    {c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28}
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (i : ℕ) (hi : i < t'.length) :
    t'.map i ≫ schemesCurvesDef_334 e i (le_of_lt hi) =
      schemesCurvesDef_334 e (i + 1) hi ≫ t.ideal_prime_eq_zero_lem (le_of_lt (e.schemes_curves_lt_lem_76 i hi)) :=
  e.schemes_curves_eq_lem_2478 i hi

private theorem schemes_curves_eq_of_scheme_lem_830 {s' : SchemesCurvesNs430 X'} {s : SchemesCurvesNs430 X}
    {t' : SchemesCurvesNs430 (s'.obj s'.length)} {t : SchemesCurvesNs430 (s.obj s.length)}
    {c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28}
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (i : ℕ) (hi : i < t'.length)
    {W : Scheme.{u}} (g : t.obj (e.idx i) ⟶ W) :
    t'.map i ≫ schemesCurvesDef_334 e i (le_of_lt hi) ≫ g =
      schemesCurvesDef_334 e (i + 1) hi ≫ t.ideal_prime_eq_zero_lem (le_of_lt (e.schemes_curves_lt_lem_76 i hi)) ≫ g := by
  rw [← Category.assoc, schemes_curves_eq_lem_3192, Category.assoc]

private theorem schemes_curves_eq_lem_3426 {s' : SchemesCurvesNs430 X'} {s : SchemesCurvesNs430 X}
    {t' : SchemesCurvesNs430 (s'.obj s'.length)} {t : SchemesCurvesNs430 (s.obj s.length)}
    {c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28}
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) :
    schemesCurvesDef_334 e 0 (Nat.zero_le _) ≫ t.ideal_prime_eq_zero_lem (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom =
      t'.isoZero.hom ≫ c.schemesCurvesDef_12 := by
  have e1 : t.ideal_prime_eq_zero_lem (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom = t.schemesCurvesDef_28.schemesCurvesDef_52 (e.idx 0) :=
    (SchemesCurvesNs430.schemes_curves_eq_lem_2824 t (e.idx 0)).trans
      (SchemesCurvesNs430.abs_eq_lem_860 t (e.idx 0)).symm
  have e2 : t'.schemesCurvesDef_28.schemesCurvesDef_52 0 = t'.isoZero.hom :=
    (SchemesCurvesNs430.abs_eq_lem_860 t' 0).trans (SchemesCurvesNs430.schemes_curves_eq_lem_10 t')
  have hw := (e.isPullback 0 (Nat.zero_le _)).w
  have A : schemesCurvesDef_334 e 0 (Nat.zero_le _) ≫ t.ideal_prime_eq_zero_lem (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom =
      e.map 0 (Nat.zero_le _) ≫ t.schemesCurvesDef_28.schemesCurvesDef_52 (e.idx 0) :=
    congrArg (fun g => e.map 0 (Nat.zero_le _) ≫ g) e1
  have B : t'.schemesCurvesDef_28.schemesCurvesDef_52 0 ≫ c.schemesCurvesDef_12 = t'.isoZero.hom ≫ c.schemesCurvesDef_12 :=
    congrArg (fun g => g ≫ c.schemesCurvesDef_12) e2
  exact A.trans (hw.trans B)

private theorem schemes_curves_eq_of_scheme_lem_766 {s' : SchemesCurvesNs430 X'} {s : SchemesCurvesNs430 X}
    {t' : SchemesCurvesNs430 (s'.obj s'.length)} {t : SchemesCurvesNs430 (s.obj s.length)}
    {c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28}
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) {W : Scheme.{u}}
    (g : s.obj s.length ⟶ W) :
    schemesCurvesDef_334 e 0 (Nat.zero_le _) ≫ t.ideal_prime_eq_zero_lem (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom ≫ g =
      t'.isoZero.hom ≫ c.schemesCurvesDef_12 ≫ g := by
  have h := schemes_curves_eq_lem_3426 e
  calc schemesCurvesDef_334 e 0 (Nat.zero_le _) ≫ t.ideal_prime_eq_zero_lem (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom ≫ g
      = (schemesCurvesDef_334 e 0 (Nat.zero_le _) ≫ t.ideal_prime_eq_zero_lem (Nat.zero_le (e.idx 0)) ≫
          t.isoZero.hom) ≫ g := by
        simp only [Category.assoc]
    _ = (t'.isoZero.hom ≫ c.schemesCurvesDef_12) ≫ g := congrArg (fun m => m ≫ g) h
    _ = t'.isoZero.hom ≫ c.schemesCurvesDef_12 ≫ g := Category.assoc _ _ _

private theorem schemes_curves_eq_of_scheme_lem_48 {Y : Scheme.{u}} (d : SchemesCurvesNs430 Y) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b')
    (CoreArithmeticNs3744 : d.obj b = d.obj b') (E2 : d.obj a' = d.obj a) :
    d.ideal_prime_eq_zero_lem h = eqToHom CoreArithmeticNs3744 ≫ d.ideal_prime_eq_zero_lem h' ≫ eqToHom E2 := by
  subst ha
  subst hb
  simp

private theorem schemes_curves_eq_of_scheme_lem_488 {Y : Scheme.{u}} (s : SchemesCurvesNs430 Y)
    (t : SchemesCurvesNs430 (s.obj s.length)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ s.length) :
    (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem hab =
      eqToHom (SchemesCurvesNs430.schemes_curves_lt_lem_2 s t hb) ≫ s.ideal_prime_eq_zero_lem hab ≫
        eqToHom (SchemesCurvesNs430.schemes_curves_lt_lem_2 s t (le_trans hab hb)).symm := by
  revert hb
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      rw [SchemesCurvesNs430.schemes_curves_eq_lem_886, SchemesCurvesNs430.schemes_curves_eq_lem_886]
      simp
  | succ m hm ih =>
      intro hb
      have h_lt_hyp_2150 : m < s.length := hb
      have hm' : m ≤ s.length := le_of_lt h_lt_hyp_2150
      rw [← SchemesCurvesNs430.schemes_curves_eq_lem_38 (s.schemesCurvesDef_40 t) hm (Nat.le_succ m), SchemesCurvesNs430.schemes_curves_eq_lem_3496,
        SchemesCurvesNs430.schemes_curves_eq_lem_240 s t h_lt_hyp_2150, ih hm', ← SchemesCurvesNs430.schemes_curves_eq_lem_38 s hm (Nat.le_succ m),
        ← SchemesCurvesNs430.schemes_curves_eq_lem_3496 s m]
      simp

private theorem schemes_curves_eq_of_scheme_lem_1152 {Y : Scheme.{u}} (s : SchemesCurvesNs430 Y)
    (t : SchemesCurvesNs430 (s.obj s.length)) {a b : ℕ} (h : a ≤ b) (hd : s.length + a ≤ s.length + b) :
    (SchemesCurvesNs430.absSchemeDef_2 s t b).inv ≫ (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem hd =
      t.ideal_prime_eq_zero_lem h ≫ (SchemesCurvesNs430.absSchemeDef_2 s t a).inv := by
  have key := SchemesCurvesNs430.schemes_curves_eq_lem_1678 s t h
  calc (SchemesCurvesNs430.absSchemeDef_2 s t b).inv ≫ (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem hd
      = (SchemesCurvesNs430.absSchemeDef_2 s t b).inv ≫
          ((s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem hd ≫ (SchemesCurvesNs430.absSchemeDef_2 s t a).hom) ≫
            (SchemesCurvesNs430.absSchemeDef_2 s t a).inv := by simp
    _ = (SchemesCurvesNs430.absSchemeDef_2 s t b).inv ≫
          ((SchemesCurvesNs430.absSchemeDef_2 s t b).hom ≫ t.ideal_prime_eq_zero_lem h) ≫
            (SchemesCurvesNs430.absSchemeDef_2 s t a).inv := by rw [key]
    _ = t.ideal_prime_eq_zero_lem h ≫ (SchemesCurvesNs430.absSchemeDef_2 s t a).inv := by simp

private theorem schemes_curves_eq_of_scheme_lem_306 {Y : Scheme.{u}} (s : SchemesCurvesNs430 Y)
    (t : SchemesCurvesNs430 (s.obj s.length)) {a b : ℕ} (h : a ≤ b) (hd : s.length + a ≤ s.length + b)
    {W : Scheme.{u}} (g : (s.schemesCurvesDef_40 t).obj (s.length + a) ⟶ W) :
    (SchemesCurvesNs430.absSchemeDef_2 s t b).inv ≫ (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem hd ≫ g =
      t.ideal_prime_eq_zero_lem h ≫ (SchemesCurvesNs430.absSchemeDef_2 s t a).inv ≫ g := by
  rw [← Category.assoc, schemes_curves_eq_of_scheme_lem_1152 s t h hd, Category.assoc]

private theorem schemes_curves_eq_of_scheme_lem_446 {Y : Scheme.{u}} (s : SchemesCurvesNs430 Y)
    (t : SchemesCurvesNs430 (s.obj s.length)) {m i : ℕ} (hm : m ≤ s.length) (h : m ≤ s.length + i) :
    (SchemesCurvesNs430.absSchemeDef_2 s t i).inv ≫ (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem h =
      t.ideal_prime_eq_zero_lem (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.ideal_prime_eq_zero_lem hm ≫
        eqToHom (SchemesCurvesNs430.schemes_curves_lt_lem_2 s t hm).symm := by
  have h2 : (SchemesCurvesNs430.absSchemeDef_2 s t 0).inv =
      t.isoZero.hom ≫ eqToHom (SchemesCurvesNs430.schemes_curves_lt_lem_2 s t (le_refl s.length)).symm := rfl
  have h1 : (SchemesCurvesNs430.absSchemeDef_2 s t i).inv ≫ (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem (Nat.le_add_right s.length i) =
      t.ideal_prime_eq_zero_lem (Nat.zero_le i) ≫ (SchemesCurvesNs430.absSchemeDef_2 s t 0).inv :=
    schemes_curves_eq_of_scheme_lem_1152 s t (Nat.zero_le i) (Nat.le_add_right s.length i)
  have h3 : (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem hm =
      eqToHom (SchemesCurvesNs430.schemes_curves_lt_lem_2 s t (le_refl s.length)) ≫ s.ideal_prime_eq_zero_lem hm ≫
        eqToHom (SchemesCurvesNs430.schemes_curves_lt_lem_2 s t hm).symm :=
    schemes_curves_eq_of_scheme_lem_488 s t hm (le_refl s.length)
  calc (SchemesCurvesNs430.absSchemeDef_2 s t i).inv ≫ (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem h
      = (SchemesCurvesNs430.absSchemeDef_2 s t i).inv ≫
          (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem (Nat.le_add_right s.length i) ≫ (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem hm := by
        rw [SchemesCurvesNs430.schemes_curves_eq_lem_38]
    _ = (t.ideal_prime_eq_zero_lem (Nat.zero_le i) ≫ (SchemesCurvesNs430.absSchemeDef_2 s t 0).inv) ≫
          (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem hm := by
        rw [← Category.assoc, h1]
    _ = t.ideal_prime_eq_zero_lem (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.ideal_prime_eq_zero_lem hm ≫
          eqToHom (SchemesCurvesNs430.schemes_curves_lt_lem_2 s t hm).symm := by
        rw [h2, h3]
        simp

private theorem schemes_curves_eq_of_scheme_lem_436 {Y : Scheme.{u}} (s : SchemesCurvesNs430 Y)
    (t : SchemesCurvesNs430 (s.obj s.length)) {m i : ℕ} (hm : m ≤ s.length) (h : m ≤ s.length + i)
    {W : Scheme.{u}} (g : (s.schemesCurvesDef_40 t).obj m ⟶ W) :
    (SchemesCurvesNs430.absSchemeDef_2 s t i).inv ≫ (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem h ≫ g =
      t.ideal_prime_eq_zero_lem (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.ideal_prime_eq_zero_lem hm ≫
        eqToHom (SchemesCurvesNs430.schemes_curves_lt_lem_2 s t hm).symm ≫ g := by
  rw [← Category.assoc, schemes_curves_eq_of_scheme_lem_446 s t hm h]
  simp

private theorem schemes_curves_eq_of_scheme_lem_722 {Y : Scheme.{u}} (s : SchemesCurvesNs430 Y)
    (t : SchemesCurvesNs430 (s.obj s.length)) :
    (SchemesCurvesNs430.absSchemeDef_2 s t 0).hom =
      eqToHom (SchemesCurvesNs430.schemes_curves_eq_lem_3748 s t) ≫ t.isoZero.inv := rfl

private def schemesCurvesDef_490 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (i : ℕ) (hi : i ≤ t'.length) :
    (s'.schemesCurvesDef_40 t').obj (s'.length + i) ⟶ (s.schemesCurvesDef_40 t).obj (s.length + e.idx i) :=
  (SchemesCurvesNs430.absSchemeDef_2 s' t' i).hom ≫ schemesCurvesDef_334 e i hi ≫
    (SchemesCurvesNs430.absSchemeDef_2 s t (e.idx i)).inv

private theorem schemes_curves_prop_lem_554 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) {j r q : ℕ} (hr : r = q)
    (h_card_le_hyp_374 : r ≤ t'.length) (hq : q ≤ t'.length)
    (A : (s'.schemesCurvesDef_40 t').obj j = (s'.schemesCurvesDef_40 t').obj (s'.length + r))
    (B : (s.schemesCurvesDef_40 t).obj (s.length + e.idx r) = (s.schemesCurvesDef_40 t).obj (schemesCurvesDef_42 s t s' t' c e j))
    (CoreArithmeticNs3744 : (s'.schemesCurvesDef_40 t').obj j = (s'.schemesCurvesDef_40 t').obj (s'.length + q))
    (E2 : (s.schemesCurvesDef_40 t).obj (s.length + e.idx q) =
      (s.schemesCurvesDef_40 t).obj (schemesCurvesDef_42 s t s' t' c e j)) :
    eqToHom A ≫ schemesCurvesDef_490 s t s' t' c e r h_card_le_hyp_374 ≫ eqToHom B =
      eqToHom CoreArithmeticNs3744 ≫ schemesCurvesDef_490 s t s' t' c e q hq ≫ eqToHom E2 := by
  subst hr
  rfl

private theorem schemes_curves_eq_lem_606 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) (h : j < s'.length)
    (A : (s'.schemesCurvesDef_40 t').obj j = s'.obj j)
    (B : s.obj (c.idx j) = (s.schemesCurvesDef_40 t).obj (schemesCurvesDef_42 s t s' t' c e j)) :
    IsIdealLtPred6 s t s' t' c e j hj = eqToHom A ≫ schemesCurvesDef_306 c j (le_of_lt h) ≫ eqToHom B :=
  dif_pos h

private theorem schemes_curves_prop_lem_1070 (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) (s' : SchemesCurvesNs430 X')
    (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (j q : ℕ)
    (hj : j ≤ s'.length + t'.length) (IsSumExistsPred28 : s'.length ≤ j) (h_mem_hyp_2638 : j - s'.length = q)
    (hq : q ≤ t'.length)
    (CoreArithmeticNs3744 : (s'.schemesCurvesDef_40 t').obj j = (s'.schemesCurvesDef_40 t').obj (s'.length + q))
    (E2 : (s.schemesCurvesDef_40 t).obj (s.length + e.idx q) =
      (s.schemesCurvesDef_40 t).obj (schemesCurvesDef_42 s t s' t' c e j)) :
    IsIdealLtPred6 s t s' t' c e j hj =
      eqToHom CoreArithmeticNs3744 ≫ schemesCurvesDef_490 s t s' t' c e q hq ≫ eqToHom E2 := by
  have h0 : IsIdealLtPred6 s t s' t' c e j hj =
      eqToHom (schemes_curves_eq_lem_3476 s' t' j IsSumExistsPred28) ≫
        schemesCurvesDef_490 s t s' t' c e (j - s'.length) (schemes_curves_le_lem_280 s' t' j hj) ≫
        eqToHom (schemes_curves_eq_lem_2162 s t s' t' c e j IsSumExistsPred28) := dif_neg (not_lt.2 IsSumExistsPred28)
  exact h0.trans (schemes_curves_prop_lem_554 s t s' t' c e h_mem_hyp_2638 (schemes_curves_le_lem_280 s' t' j hj) hq
    (schemes_curves_eq_lem_3476 s' t' j IsSumExistsPred28) (schemes_curves_eq_lem_2162 s t s' t' c e j IsSumExistsPred28) CoreArithmeticNs3744 E2)

private theorem schemes_curves_eq_lem_2708 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (j : ℕ)
    (hj : j < s'.length + t'.length)
    (hd : schemesCurvesDef_42 s t s' t' c e j ≤ schemesCurvesDef_42 s t s' t' c e (j + 1)) :
    (s'.schemesCurvesDef_40 t').map j ≫ IsIdealLtPred6 s t s' t' c e j (le_of_lt hj) =
      IsIdealLtPred6 s t s' t' c e (j + 1) hj ≫ (s.schemesCurvesDef_40 t).ideal_prime_eq_zero_lem hd := by
  by_cases hlt : j < s'.length
  · by_cases h1 : j + 1 < s'.length
    · have hcj : c.idx j < s.length := c.schemes_curves_lt_lem_40 j hlt
      have hc1 : c.idx (j + 1) < s.length := c.schemes_curves_lt_lem_40 (j + 1) h1
      have hmono : c.idx j ≤ c.idx (j + 1) := le_of_lt (c.schemes_curves_lt_lem_76 j hlt)
      rw [SchemesCurvesNs430.schemes_curves_eq_lem_240 s' t' hlt,
        schemes_curves_eq_lem_606 s t s' t' c e j (le_of_lt hj) hlt
          (SchemesCurvesNs430.schemes_curves_lt_lem_2 s' t' (le_of_lt hlt))
          (schemes_curves_eq_lem_722 s t s' t' c e j hlt),
        schemes_curves_eq_lem_606 s t s' t' c e (j + 1) hj h1
          (SchemesCurvesNs430.schemes_curves_lt_lem_2 s' t' (le_of_lt h1))
          (schemes_curves_eq_lem_722 s t s' t' c e (j + 1) h1),
        schemes_curves_eq_of_scheme_lem_48 (s.schemesCurvesDef_40 t) (schemes_curves_eq_lem_626 s t s' t' c e j hlt)
          (schemes_curves_eq_lem_626 s t s' t' c e (j + 1) h1) hd hmono
          (congrArg (s.schemesCurvesDef_40 t).obj (schemes_curves_eq_lem_626 s t s' t' c e (j + 1) h1))
          (congrArg (s.schemesCurvesDef_40 t).obj (schemes_curves_eq_lem_626 s t s' t' c e j hlt)).symm,
        schemes_curves_eq_of_scheme_lem_488 s t hmono (le_of_lt hc1)]
      simp [schemes_curves_eq_of_scheme_lem_656 c j hlt]
    · have hjn : j + 1 = s'.length := by omega
      have hcj : c.idx j < s.length := c.schemes_curves_lt_lem_40 j hlt
      have h_step_hyp_50846 : c.idx s'.length = s.length := c.schemes_curves_eq_lem_2316
      have h_step_hyp_62844 : c.idx (j + 1) = s.length := by rw [hjn]; exact h_step_hyp_50846
      have h_lt_hyp_1266 : schemesCurvesDef_42 s t s' t' c e j = c.idx j := schemes_curves_eq_lem_626 s t s' t' c e j hlt
      have hidx1 : schemesCurvesDef_42 s t s' t' c e  (j + 1) = s.length + e.idx 0 := by
        rw [schemes_curves_eq_lem_2060 s t s' t' c e         (j + 1) (le_of_eq hjn.symm),
          show j + 1 - s'.length = 0 by omega]
      have h_le_hyp_7622 : c.idx j ≤ s.length + e.idx 0 :=
        le_trans (le_of_lt hcj) (Nat.le_add_right _ _)
      rw [SchemesCurvesNs430.schemes_curves_eq_lem_240 s' t' hlt,
        schemes_curves_eq_lem_606 s t s' t' c               e j (le_of_lt hj) hlt
          (SchemesCurvesNs430.schemes_curves_lt_lem_2 s' t'          (le_of_lt hlt))
          (schemes_curves_eq_lem_722 s t s' t' c e          j hlt),
        schemes_curves_prop_lem_1070 s t s'                    t' c e (j + 1) 0 hj (le_of_eq hjn.symm)
          (show j + 1 - s'.length = 0 by omega) (Nat.zero_le _)
          (congrArg (s'.schemesCurvesDef_40 t').obj (show j + 1 = s'.length + 0 by omega))
          (congrArg (s.schemesCurvesDef_40 t).obj hidx1.symm),
        schemes_curves_eq_of_scheme_lem_48 (s.schemesCurvesDef_40 t) h_lt_hyp_1266 hidx1 hd h_le_hyp_7622
          (congrArg (s.schemesCurvesDef_40 t).obj hidx1)
          (congrArg (s.schemesCurvesDef_40 t).obj h_lt_hyp_1266).symm]
      simp only [schemesCurvesDef_490, schemes_curves_eq_of_scheme_lem_722,        Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      rw [schemes_curves_eq_of_scheme_lem_436                         s t (le_of_lt hcj) h_le_hyp_7622, schemes_curves_eq_of_scheme_lem_766 e,
        schemes_curves_eq_of_scheme_lem_656 c j hlt,
        schemes_curves_eq_lem_858 c hjn hlt le_rfl (congrArg s'.obj hjn)
          (congrArg (fun n => s.obj (c.idx n)) hjn.symm),
        schemes_curves_eq_of_scheme_lem_48 s (rfl : c.idx j = c.idx  j) h_step_hyp_62844
          (le_of_lt (c.schemes_curves_lt_lem_76 j          hlt)) (le_of_lt hcj)
          (congrArg s.obj h_step_hyp_62844) rfl,
        schemes_curves_eq_lem_1908 c (congrArg s.obj         h_step_hyp_50846)]
      simp
      all_goals exact schemes_curves_eq_of_scheme_lem_1162 _ _         _ _ _
  · have IsSumExistsPred28 : s'.length ≤ j := not_lt.1 hlt
    obtain ⟨q, rfl⟩ : ∃ q, j = s'.length + q := ⟨j - s'.length, by omega⟩
    have polynomial_rings_eq_lem_774 : q < t'.length := by omega
    have hmono : e.idx q < e.idx (q + 1) := e.schemes_curves_lt_lem_76 q polynomial_rings_eq_lem_774
    have h_step_hyp_45228 : schemesCurvesDef_42 s t s' t' c e (s'.length + q) = s.length + e.idx q := by
      rw [schemes_curves_eq_lem_2060 s t s' t' c e (s'.length + q) (Nat.le_add_right _ _),
        show s'.length + q - s'.length = q by omega]
    have h_step_hyp_46386 : schemesCurvesDef_42 s t s' t' c e (s'.length + q + 1) = s.length + e.idx (q + 1) := by
      rw [schemes_curves_eq_lem_2060 s t s' t' c e (s'.length + q + 1) (by omega),
        show s'.length + q + 1 - s'.length = q + 1 by omega]
    rw [schemes_curves_prop_lem_1070 s t s' t' c e (s'.length + q) q (le_of_lt hj)
        (Nat.le_add_right _ _)
        (show s'.length + q - s'.length = q by omega) (le_of_lt polynomial_rings_eq_lem_774) rfl
        (congrArg (s.schemesCurvesDef_40 t).obj h_step_hyp_45228.symm),
      schemes_curves_prop_lem_1070 s t s' t' c e (s'.length + q + 1) (q + 1) hj (by omega)
        (show s'.length + q + 1 - s'.length = q + 1 by omega) polynomial_rings_eq_lem_774 rfl
        (congrArg (s.schemesCurvesDef_40 t).obj h_step_hyp_46386.symm),
      schemes_curves_eq_of_scheme_lem_48 (s.schemesCurvesDef_40 t) h_step_hyp_45228 h_step_hyp_46386 hd
        (show s.length + e.idx q ≤ s.length + e.idx (q + 1) by omega)
        (congrArg (s.schemesCurvesDef_40 t).obj h_step_hyp_46386) (congrArg (s.schemesCurvesDef_40 t).obj h_step_hyp_45228).symm]
    simp only [schemesCurvesDef_490, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_2762_assoc, schemes_curves_eq_of_scheme_lem_830 e q polynomial_rings_eq_lem_774,
      schemes_curves_eq_of_scheme_lem_306 s t (le_of_lt hmono)]

private theorem schemes_curves_eq_lem_2036 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    (s'.schemesCurvesDef_40 t').schemesCurvesDef_28.schemesCurvesDef_78 j ≫ IsIdealLtPred6 s t s' t' c e j (le_of_lt hj) =
      IsIdealLtPred6 s t s' t' c e (j + 1) hj ≫
        (s.schemesCurvesDef_40 t).schemesCurvesDef_28.ideal_prime_eq_zero_lem (le_of_lt (schemes_curves_lt_lem_96 s t s' t' c e j hj)) := by
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_3706]
  exact schemes_curves_eq_lem_2708 s t s' t' c e j hj _

private theorem schemes_curves_eq_of_scheme_lem_1192 {A B C D : Scheme.{u}} (g : A ⟶ B) (m : B ⟶ C) (ι : D ≅ C) :
    (g ≫ m ≫ ι.inv) ≫ ι.hom = g ≫ m := by
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem schemes_curves_eq_of_scheme_lem_654 {A B C D : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C)
    (h1 : C = D) (h2 : D = C) :
    (g ≫ f ≫ eqToHom h1) ≫ eqToHom h2 = g ≫ f := by
  subst h1
  simp only [eqToHom_refl, Category.comp_id]

private theorem schemes_curves_eq_lem_3522 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (i : ℕ) (hi : i ≤ t'.length) :
    schemesCurvesDef_394 s t s' t' c e i hi ≫ (SchemesCurvesNs430.absSchemeDef_2 s t (e.idx i)).hom =
      (SchemesCurvesNs430.absSchemeDef_2 s' t' i).hom ≫ e.map i hi :=
  schemes_curves_eq_of_scheme_lem_1192 (SchemesCurvesNs430.absSchemeDef_2 s' t' i).hom (e.map i hi)
    (SchemesCurvesNs430.absSchemeDef_2 s t (e.idx i))

private theorem schemes_curves_eq_of_scheme_lem_630 {Y : Scheme.{u}} (d : SchemesCurvesNs430 Y) {a b : ℕ}
    (hab : a = b) {W : Scheme.{u}} (hW : W = d.obj a) (hW' : W = d.obj b) :
    (d.center a).comap (eqToHom hW) = (d.center b).comap (eqToHom hW') := by
  subst hab
  rfl

private theorem schemes_curves_eq_of_scheme_lem_118 {Y : Scheme.{u}} (d : SchemesCurvesNs430 Y) {a b : ℕ}
    (hab : a = b) {Z Z' W : Scheme.{u}} (p : Z ⟶ Z') (f : Z' ⟶ W)
    (hW : W = d.obj a) (hW' : W = d.obj b) :
    (d.center a).comap (p ≫ f ≫ eqToHom hW) = (d.center b).comap (p ≫ f ≫ eqToHom hW') := by
  subst hab
  rfl

private theorem schemes_curves_eq_of_scheme_lem_992 {Y : Scheme.{u}} (d : SchemesCurvesNs430 Y) {a b : ℕ}
    (hab : b = a) {Z : Scheme.{u}} (v : Z ⟶ d.obj b) (q : d.obj b = d.obj a) :
    (d.center a).comap (v ≫ eqToHom q) = (d.center b).comap v := by
  subst hab
  simp

private theorem schemes_curves_eq_lem_3052 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (n : ℕ) :
    (s.schemesCurvesDef_40 t).center (s.length + n) =
      (t.center n).comap (SchemesCurvesNs430.absSchemeDef_2 s t n).hom := by
  cases n with
  | zero =>
    refine Eq.trans (SchemesCurvesNs430.schemes_curves_eq_lem_2336 s t) ?_
    exact (Scheme.IdealSheafData.comap_comp (t.center 0)
      (eqToHom (SchemesCurvesNs430.schemes_curves_lt_lem_2 s t (le_refl s.length))) t.isoZero.inv).symm
  | succ k =>
    have hlt : s.length < s.length + (k + 1) := by omega
    have hsub : s.length + (k + 1) - s.length = k + 1 := by omega
    refine Eq.trans (SchemesCurvesNs430.schemes_curves_eq_lem_2042 s t hlt) ?_
    exact schemes_curves_eq_of_scheme_lem_630 t hsub (SchemesCurvesNs430.schemes_curves_eq_lem_602 s t hlt)
      (SchemesCurvesNs430.schemes_curves_eq_lem_332 s t k)

private theorem schemes_curves_prop_of_scheme_lem_242 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) {a b : ℕ} (hab : a = b)
    (ha : a ≤ t'.length) (hb : b ≤ t'.length) {W : Scheme.{u}}
    (h1 : (s'.schemesCurvesDef_40 t').obj (s'.length + b) = (s'.schemesCurvesDef_40 t').obj (s'.length + a))
    (h2 : (s.schemesCurvesDef_40 t).obj (s.length + e.idx a) = W)
    (h2' : (s.schemesCurvesDef_40 t).obj (s.length + e.idx b) = W) :
    eqToHom h1 ≫ schemesCurvesDef_394 s t s' t' c e a ha ≫ eqToHom h2 =
      schemesCurvesDef_394 s t s' t' c e b hb ≫ eqToHom h2' := by
  subst hab
  rw [eqToHom_refl, Category.id_comp]

private theorem schemes_curves_eq_lem_2058 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) (h : j < s'.length) :
    IsIdealLtPred6 s t s' t' c e j hj =
      eqToHom (SchemesCurvesNs430.schemes_curves_lt_lem_2 s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
        eqToHom (schemes_curves_eq_lem_722 s t s' t' c e j h) := dif_pos h

private theorem schemes_curves_eq_lem_208 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    (s'.schemesCurvesDef_40 t').schemesCurvesDef_28.center j =
      ((s.schemesCurvesDef_40 t).schemesCurvesDef_28.center (schemesCurvesDef_42 s t s' t' c e j)).comap
        (IsIdealLtPred6 s t s' t' c e j (le_of_lt hj)) := by
  show (s'.schemesCurvesDef_40 t').center j =
      ((s.schemesCurvesDef_40 t).center (schemesCurvesDef_42 s t s' t' c e j)).comap
        (IsIdealLtPred6 s t s' t' c e j (le_of_lt hj))
  by_cases h : j < s'.length
  · have hci : c.idx j < s.length := c.schemes_curves_lt_lem_40 j h
    have h_step_hyp_23978 : schemesCurvesDef_42 s t s' t' c e j = c.idx j := schemes_curves_eq_lem_626 s t s' t' c e j h
    have hc : s'.center j = (s.center (c.idx j)).comap (c.map j (le_of_lt h)) :=
      c.prop_fld_154 j (by rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652]; exact h)
    have h_le_hyp_14552 : (eqToHom (SchemesCurvesNs430.schemes_curves_lt_lem_2 s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
          eqToHom (SchemesCurvesNs430.schemes_curves_lt_lem_2 s t (le_of_lt hci)).symm) ≫
          eqToHom (SchemesCurvesNs430.schemes_curves_lt_lem_2 s t (le_of_lt hci)) =
        eqToHom (SchemesCurvesNs430.schemes_curves_lt_lem_2 s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) :=
      schemes_curves_eq_of_scheme_lem_654 _ _ _ _
    rw [schemes_curves_eq_lem_2058 s t s' t' c e j (le_of_lt hj) h,
      schemes_curves_eq_of_scheme_lem_118 (s.schemesCurvesDef_40 t) h_step_hyp_23978
        (eqToHom (SchemesCurvesNs430.schemes_curves_lt_lem_2 s' t' (le_of_lt h))) (c.map j (le_of_lt h))
        (schemes_curves_eq_lem_722 s t s' t' c e j h)
        (SchemesCurvesNs430.schemes_curves_lt_lem_2 s t (le_of_lt hci)).symm,
      SchemesCurvesNs430.schemes_curves_eq_lem_2402 s t hci, ← Scheme.IdealSheafData.comap_comp, h_le_hyp_14552,
      SchemesCurvesNs430.schemes_curves_eq_lem_2402 s' t' h, hc]
    exact (Scheme.IdealSheafData.comap_comp _ _ _).symm
  · have IsSumExistsPred28 : s'.length ≤ j := not_lt.1 h
    obtain ⟨i, rfl⟩ : ∃ i, j = s'.length + i := ⟨j - s'.length, by omega⟩
    have core_arithmetic_le_of_exp_norm_lem : i < t'.length := by omega
    have h_le_hyp_15256 : i ≤ t'.length := le_of_lt core_arithmetic_le_of_exp_norm_lem
    have hsub : s'.length + i - s'.length = i := by omega
    have hidx : schemesCurvesDef_42 s t s' t' c e (s'.length + i) = s.length + e.idx i := by
      rw [schemes_curves_eq_lem_2060 s t s' t' c e (s'.length + i) IsSumExistsPred28, hsub]
    have h_step_hyp_14462 : IsIdealLtPred6 s t s' t' c e (s'.length + i) (le_of_lt hj) =
        eqToHom (schemes_curves_eq_lem_3476 s' t' (s'.length + i) IsSumExistsPred28) ≫
          schemesCurvesDef_394 s t s' t' c e (s'.length + i - s'.length)
            (schemes_curves_le_lem_280 s' t' (s'.length + i) (le_of_lt hj)) ≫
          eqToHom (schemes_curves_eq_lem_2162 s t s' t' c e (s'.length + i) IsSumExistsPred28) :=
      dif_neg (not_lt.2 IsSumExistsPred28)
    have hshift := schemes_curves_prop_of_scheme_lem_242 s t s' t' c e hsub
      (schemes_curves_le_lem_280 s' t' (s'.length + i) (le_of_lt hj)) h_le_hyp_15256
      (schemes_curves_eq_lem_3476 s' t' (s'.length + i) IsSumExistsPred28)
      (schemes_curves_eq_lem_2162 s t s' t' c e (s'.length + i) IsSumExistsPred28)
      (congrArg (s.schemesCurvesDef_40 t).obj hidx.symm)
    have h_eq_hyp_5218 : schemesCurvesDef_394 s t s' t' c e i h_le_hyp_15256 ≫ (SchemesCurvesNs430.absSchemeDef_2 s t (e.idx i)).hom =
        (SchemesCurvesNs430.absSchemeDef_2 s' t' i).hom ≫ e.map i h_le_hyp_15256 :=
      schemes_curves_eq_lem_3522 s t s' t' c e i h_le_hyp_15256
    have prop_fld_860 : t'.center i = (t.center (e.idx i)).comap (e.map i h_le_hyp_15256) :=
      e.prop_fld_154 i (by rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652]; exact core_arithmetic_le_of_exp_norm_lem)
    rw [h_step_hyp_14462, hshift,
      schemes_curves_eq_of_scheme_lem_992 (s.schemesCurvesDef_40 t) hidx.symm (schemesCurvesDef_394 s t s' t' c e i h_le_hyp_15256)
        (congrArg (s.schemesCurvesDef_40 t).obj hidx.symm),
      schemes_curves_eq_lem_3052 s t (e.idx i), ← Scheme.IdealSheafData.comap_comp, h_eq_hyp_5218,
      schemes_curves_eq_lem_3052 s' t' i, prop_fld_860]
    exact (Scheme.IdealSheafData.comap_comp _ _ _).symm

private theorem schemes_curves_ne_of_ideal_scheme_lem_6 {Y Z : Scheme.{u}} (g : Y ≅ Z) (J : Z.IdealSheafData)
    (matrix_eq_zero_lem_168 : J ≠ ⊤) : J.comap g.hom ≠ ⊤ := by
  obtain ⟨x, hx⟩ := supp_mem_of_ideal_scheme_lem_4 J matrix_eq_zero_lem_168
  have h1 : (g.inv ≫ g.hom).base x ∈ J.support := by
    rw [g.inv_hom_id]
    simpa using hx
  have h2 : g.hom.base (g.inv.base x) ∈ J.support := by simpa using h1
  exact AlgebraicGeometry.Scheme.IdealSheafData.supp_ne_of_ideal_lem (J.comap g.hom)
    (g.inv.base x) (AlgebraicGeometry.Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr h2)

private theorem schemes_curves_ne_of_ideal_scheme_lem_8 {Y Z : Scheme.{u}} (h : Y = Z) (J : Z.IdealSheafData)
    (matrix_eq_zero_lem_168 : J ≠ ⊤) : J.comap (eqToHom h) ≠ ⊤ :=
  schemes_curves_ne_of_ideal_scheme_lem_6 (eqToIso h) J matrix_eq_zero_lem_168

private theorem schemes_curves_ne_lem_68 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (j : ℕ)
    (hj : j < s'.length + t'.length) : (s'.schemesCurvesDef_40 t').schemesCurvesDef_28.center j ≠ ⊤ := by
  show (s'.schemesCurvesDef_40 t').center j ≠ ⊤
  rcases lt_trichotomy j s'.length with h | h | h
  · have coeff_ne_zero_of_val_lem : s'.center j ≠ ⊤ :=
      c.schemes_curves_ne_of_scheme_lem_2 j (by rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652]; exact h)
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_2402 s' t' h]
    exact schemes_curves_ne_of_ideal_scheme_lem_8 _ _ coeff_ne_zero_of_val_lem
  · subst h
    have ht : 0 < t'.length := by omega
    have h0 : t'.center 0 ≠ ⊤ :=
      e.schemes_curves_ne_of_scheme_lem_2 0 (by rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652]; exact ht)
    have h2' : (t'.center 0).comap t'.isoZero.inv ≠ ⊤ :=
      schemes_curves_ne_of_ideal_scheme_lem_6 t'.isoZero.symm (t'.center 0) h0
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_2336 s' t']
    exact schemes_curves_ne_of_ideal_scheme_lem_8 _ _ h2'
  · have hsub : j - s'.length < t'.length := by omega
    have coeff_ne_zero_of_val_lem : t'.center (j - s'.length) ≠ ⊤ :=
      e.schemes_curves_ne_of_scheme_lem_2 (j - s'.length) (by rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652]; exact hsub)
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_2042 s' t' h]
    exact schemes_curves_ne_of_ideal_scheme_lem_8 _ _ coeff_ne_zero_of_val_lem

private theorem schemes_curves_eq_of_scheme_lem_1182 {A A' Z Z' : Scheme.{u}} {p : A' ⟶ A} {q : A' ⟶ Z'}
    {f : A ⟶ Z} {g : Z' ⟶ Z} (h : IsPullback p q f g) (a : ↥A) (b : ↥Z')
    (hab : f.base a = g.base b) : ∃ a' : ↥A', p.base a' = a := by
  obtain ⟨w, hw1, h_step_hyp_60750⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback a b hab
  refine ⟨h.isoPullback.inv.base w, ?_⟩
  have h2 : h.isoPullback.hom ≫ pullback.fst f g = p := h.isoPullback_hom_fst
  have key : h.isoPullback.inv ≫ p = pullback.fst f g := by
    calc h.isoPullback.inv ≫ p
        = h.isoPullback.inv ≫ h.isoPullback.hom ≫ pullback.fst f g := by rw [h2]
      _ = pullback.fst f g := by rw [Iso.inv_hom_id_assoc]
  calc p.base (h.isoPullback.inv.base w)
      = (h.isoPullback.inv ≫ p).base w := rfl
    _ = (pullback.fst f g).base w := by rw [key]
    _ = a := hw1

private theorem supp_mem_of_scheme_lem_6 {Y : Scheme.{u}} (d : SchemesCurvesNs430 Y) (i : ℕ)
    (w : ↥(d.schemesCurvesDef_28.IsAbsEqPred4 i)) (hw : w ∈ (d.center i).support) :
    w ∈ (d.schemesCurvesDef_28.center i).support := by
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1950]
  exact hw

private theorem schemes_curves_eq_of_scheme_lem_280 {Y : Scheme.{u}} (s : SchemesCurvesNs430 Y)
    (t : SchemesCurvesNs430 (s.obj s.length))
    (h1 : (s.schemesCurvesDef_40 t).obj (s.length + 0) = s.obj (s.length + 0))
    (h2 : (s.schemesCurvesDef_40 t).obj (s.length + 0) = s.obj s.length) :
    eqToHom h1 ≫ s.proj (s.length + 0) = eqToHom h2 ≫ s.proj s.length := rfl

private theorem schemes_curves_eq_of_scheme_lem_170 {Y : Scheme.{u}} (s : SchemesCurvesNs430 Y)
    (t : SchemesCurvesNs430 (s.obj s.length)) (n : ℕ) :
    (s.schemesCurvesDef_40 t).proj (s.length + n) =
      (SchemesCurvesNs430.absSchemeDef_2 s t n).hom ≫ t.proj n ≫ s.proj s.length := by
  induction n with
  | zero =>
      have hA : (SchemesCurvesNs430.absSchemeDef_2 s t 0).hom ≫ t.proj 0 ≫ s.proj s.length =
          eqToHom (SchemesCurvesNs430.schemes_curves_eq_lem_3748 s t) ≫ s.proj s.length := by
        rw [schemes_curves_eq_of_scheme_lem_722, SchemesCurvesNs430.schemes_curves_eq_lem_10, Category.assoc, Iso.inv_hom_id_assoc]
      exact ((SchemesCurvesNs430.schemes_curves_eq_lem_236 s t (le_of_eq (Nat.add_zero s.length))).trans
        (schemes_curves_eq_of_scheme_lem_280 s t _ _)).trans hA.symm
  | succ n ih =>
      have hs : (s.schemesCurvesDef_40 t).proj (s.length + (n + 1)) =
          (s.schemesCurvesDef_40 t).map (s.length + n) ≫ (s.schemesCurvesDef_40 t).proj (s.length + n) :=
        SchemesCurvesNs430.schemes_curves_eq_lem_1588 (s.schemesCurvesDef_40 t) (s.length + n)
      rw [hs, ih, SchemesCurvesNs430.schemes_curves_eq_lem_2762_assoc, ← Category.assoc (t.map n),
        ← SchemesCurvesNs430.schemes_curves_eq_lem_1588]

private theorem schemes_curves_ne_of_supp_lem_2 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) (i : ℕ)
    (hi : i < s.length + t.length)
    (h_step_hyp_49642 : ∀ j : ℕ, j < s'.length + t'.length → schemesCurvesDef_42 s t s' t' c e j ≠ i)
    (z : ↥((s.schemesCurvesDef_40 t).schemesCurvesDef_28.IsAbsEqPred4 i)) (hz : z ∈ ((s.schemesCurvesDef_40 t).schemesCurvesDef_28.center i).support)
    (x' : ↥X') :
    φ.base x' ≠ ((s.schemesCurvesDef_40 t).schemesCurvesDef_28.schemesCurvesDef_52 i).base z := by
  intro heq
  have deriv_card_coeff_prop_lem : z ∈ ((s.schemesCurvesDef_40 t).center i).support := by
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_1950] at hz
    exact hz
  have h_sum_mem_hyp_96 : φ.base x' = ((s.schemesCurvesDef_40 t).proj i).base z :=
    heq.trans (congrArg (fun m : (s.schemesCurvesDef_40 t).schemesCurvesDef_28.IsAbsEqPred4 i ⟶ X => m.base z)
      (SchemesCurvesNs430.abs_eq_lem_860 (s.schemesCurvesDef_40 t) i))
  by_cases hlt : i < s.length
  · have hobj : (s.schemesCurvesDef_40 t).obj i = s.obj i := SchemesCurvesNs430.schemes_curves_lt_lem_2 s t (le_of_lt hlt)
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_2402 s t hlt] at deriv_card_coeff_prop_lem
    have hzs : (eqToHom hobj).base z ∈ (s.center i).support :=
      Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp deriv_card_coeff_prop_lem
    have heq2 : φ.base x' = (s.proj i).base ((eqToHom hobj).base z) :=
      (h_sum_mem_hyp_96.trans (congrArg (fun m : (s.schemesCurvesDef_40 t).obj i ⟶ X => m.base z)
          (SchemesCurvesNs430.schemes_curves_eq_lem_236 s t (le_of_lt hlt)))).trans rfl
    refine c.omitted i ?_ ?_ ((eqToHom hobj).base z) ?_ x' ?_
    · rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652]
      exact hlt
    · intro j hj hji
      rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652] at hj
      exact h_step_hyp_49642 j (by omega) ((schemes_curves_eq_lem_626 s t s' t' c e j hj).trans hji)
    · exact supp_mem_of_scheme_lem_6 s i _ hzs
    · exact heq2.trans (congrArg (fun m : s.obj i ⟶ X => m.base ((eqToHom hobj).base z))
        (SchemesCurvesNs430.abs_eq_lem_860 s i)).symm
  · have IsSumExistsPred28 : s.length ≤ i := not_lt.1 hlt
    obtain ⟨n, rfl⟩ : ∃ n, i = s.length + n := ⟨i - s.length, by omega⟩
    have hn : n < t.length := by omega
    rw [schemes_curves_eq_lem_3052 s t n] at deriv_card_coeff_prop_lem
    have hzt : ((SchemesCurvesNs430.absSchemeDef_2 s t n).hom).base z ∈ (t.center n).support :=
      Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp deriv_card_coeff_prop_lem
    have heq2 : φ.base x' =
        (s.proj s.length).base ((t.proj n).base (((SchemesCurvesNs430.absSchemeDef_2 s t n).hom).base z)) :=
      (h_sum_mem_hyp_96.trans (congrArg (fun m : (s.schemesCurvesDef_40 t).obj (s.length + n) ⟶ X => m.base z)
          (schemes_curves_eq_of_scheme_lem_170 s t n))).trans rfl
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (s.schemesCurvesDef_28.schemesCurvesDef_52 s.schemesCurvesDef_28.length).base
        ((t.proj n).base (((SchemesCurvesNs430.absSchemeDef_2 s t n).hom).base z)) = φ.base x' :=
      (congrArg (fun m : s.obj s.length ⟶ X =>
          m.base ((t.proj n).base (((SchemesCurvesNs430.absSchemeDef_2 s t n).hom).base z)))
        (SchemesCurvesNs430.abs_eq_lem_860 s s.schemesCurvesDef_28.length)).trans heq2.symm
    obtain ⟨a', ha'⟩ := schemes_curves_eq_of_scheme_lem_1182 c.schemes_curves_prop_lem_648
      ((t.proj n).base (((SchemesCurvesNs430.absSchemeDef_2 s t n).hom).base z)) x' polynomial_rings_eq_of_mvpoly_poly_lem_560
    refine e.omitted n ?_ ?_ (((SchemesCurvesNs430.absSchemeDef_2 s t n).hom).base z) ?_ a' ?_
    · rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652]
      exact hn
    · intro m hm hmn
      rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652] at hm
      refine h_step_hyp_49642 (s'.length + m) (by omega) ?_
      rw [schemes_curves_eq_lem_2060 s t s' t' c e (s'.length + m) (Nat.le_add_right _ _),
        show s'.length + m - s'.length = m by omega, hmn]
    · exact supp_mem_of_scheme_lem_6 t n _ hzt
    · exact ha'.trans (congrArg (fun m : t.obj n ⟶ s.obj s.length =>
        m.base (((SchemesCurvesNs430.absSchemeDef_2 s t n).hom).base z))
        (SchemesCurvesNs430.abs_eq_lem_860 t n)).symm

def schemesCurvesDef_40 (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (s' : SchemesCurvesNs430 X') (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (c : SchemesCurvesNs654 φ s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) :
    SchemesCurvesNs654 φ (s'.schemesCurvesDef_40 t').schemesCurvesDef_28 (s.schemesCurvesDef_40 t).schemesCurvesDef_28 where
  idx := schemesCurvesDef_42 s t s' t' c e
  map := IsIdealLtPred6 s t s' t' c e
  val_fld_276 := schemes_curves_eq_lem_3570 s t s' t' c e
  prop_fld_948 := schemes_curves_lt_lem_114 s t s' t' c e
  prop_fld_1242 := schemes_curves_lt_lem_96 s t s' t' c e
  isPullback := schemes_curves_prop_lem_578 s t s' t' c e
  step := schemes_curves_eq_lem_2036 s t s' t' c e
  prop_fld_154 := schemes_curves_eq_lem_208 s t s' t' c e
  schemes_curves_ne_of_scheme_lem_2 := schemes_curves_ne_lem_68 s t s' t' c e
  omitted := schemes_curves_ne_of_supp_lem_2 s t s' t' c e

end h_step_hyp_23348

end SchemesCurvesNs654

theorem SchemesCurvesNs566.schemes_curves_nonempty_of_scheme_lem_2 {X X' : Scheme.{u}} {φ : X' ⟶ X}
    {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (h : SchemesCurvesNs566 φ s' s) :
    Nonempty (SchemesCurvesNs654 φ s' s) := by
  obtain ⟨idx, e, hlt, hmono, hlen, hsup, hfst, core_arithmetic_exists_lem_630, prop_fld_860⟩ := h
  refine ⟨{
    idx := idx
    map := fun j hj => (e j hj).hom ≫ pullback.snd φ (s.schemesCurvesDef_52 (idx j))
    val_fld_276 := hlen
    prop_fld_948 := hlt
    prop_fld_1242 := fun j hj => hmono j (j + 1) hj (Nat.lt_succ_self j)
    isPullback := ?_
    step := ?_
    prop_fld_154 := ?_
    schemes_curves_ne_of_scheme_lem_2 := ?_
    omitted := ?_ }⟩
  · intro j hj
    have hp : IsPullback ((e j hj).hom ≫ pullback.snd φ (s.schemesCurvesDef_52 (idx j)))
        ((e j hj).hom ≫ pullback.fst φ (s.schemesCurvesDef_52 (idx j))) (s.schemesCurvesDef_52 (idx j)) φ :=
      SchemesCurvesNs654.schemes_curves_prop_of_scheme_lem_732 (e j hj)
        (IsPullback.of_hasPullback φ (s.schemesCurvesDef_52 (idx j))).flip
    rw [hfst j hj] at hp
    exact hp
  · intro j hj
    have hr : idx j ≤ idx (j + 1) := le_of_lt (hmono j (j + 1) hj (Nat.lt_succ_self j))
    have det_eq_lem_132 : (s'.schemesCurvesDef_78 j ≫ (e j (le_of_lt hj)).hom) ≫
          pullback.snd φ (s.schemesCurvesDef_52 (idx j)) =
        ((e (j + 1) hj).hom ≫ s.schemeDef_2 φ hr) ≫ pullback.snd φ (s.schemesCurvesDef_52 (idx j)) :=
      congrArg (fun m => m ≫ pullback.snd φ (s.schemesCurvesDef_52 (idx j))) (core_arithmetic_exists_lem_630 j hj hr)
    calc s'.schemesCurvesDef_78 j ≫ ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.schemesCurvesDef_52 (idx j)))
        = (s'.schemesCurvesDef_78 j ≫ (e j (le_of_lt hj)).hom) ≫
            pullback.snd φ (s.schemesCurvesDef_52 (idx j)) := (Category.assoc _ _ _).symm
      _ = ((e (j + 1) hj).hom ≫ s.schemeDef_2 φ hr) ≫
            pullback.snd φ (s.schemesCurvesDef_52 (idx j)) := det_eq_lem_132
      _ = (e (j + 1) hj).hom ≫
            (s.schemeDef_2 φ hr ≫ pullback.snd φ (s.schemesCurvesDef_52 (idx j))) := Category.assoc _ _ _
      _ = (e (j + 1) hj).hom ≫
            (pullback.snd φ (s.schemesCurvesDef_52 (idx (j + 1))) ≫ s.ideal_prime_eq_zero_lem hr) := by
              rw [SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_984]
      _ = ((e (j + 1) hj).hom ≫ pullback.snd φ (s.schemesCurvesDef_52 (idx (j + 1)))) ≫
            s.ideal_prime_eq_zero_lem hr := (Category.assoc _ _ _).symm
  · exact prop_fld_860
  · intro j hj htop
    obtain ⟨x, hx⟩ := (hsup (idx j) (hlt j hj)).mpr ⟨j, hj, rfl⟩
    refine AlgebraicGeometry.Scheme.IdealSheafData.supp_ne_of_ideal_lem _ x hx ?_
    have h1 : (s.center (idx j)).comap
        ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.schemesCurvesDef_52 (idx j))) = ⊤ :=
      (prop_fld_860 j hj).symm.trans htop
    have h2 : ((s.center (idx j)).comap
          ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.schemesCurvesDef_52 (idx j)))).comap
          (e j (le_of_lt hj)).inv =
        (⊤ : (s'.IsAbsEqPred4 j).IdealSheafData).comap (e j (le_of_lt hj)).inv := by
      rw [h1]
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id_assoc,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_top] at h2
    exact h2
  · intro i hi h_step_hyp_49642 z hz x' heq
    obtain ⟨w, _, core_arithmetic_exists_lem_718⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback x' z heq
    have hmem : w ∈ ((s.center i).comap (pullback.snd φ (s.schemesCurvesDef_52 i))).support := by
      have hw : (pullback.snd φ (s.schemesCurvesDef_52 i)).base w ∈ (s.center i).support := by
        rw [core_arithmetic_exists_lem_718]
        exact hz
      exact AlgebraicGeometry.Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr hw
    obtain ⟨j, hj, hji⟩ := (hsup i hi).mp ⟨w, hmem⟩
    exact h_step_hyp_49642 j hj hji

theorem schemes_curves_prop_of_ideal_scheme_lem_552 {k : Type u} [Field k] {X X' : Scheme.{u}} (φ : X' ⟶ X)
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData}
    {p' : X' ⟶ Spec (CommRingCat.of k)} {I' : X'.IdealSheafData} {m' : ℕ}
    {E' : List X'.IdealSheafData}
    (S : SchemesCurvesDataNs p I m E)
    (T : SchemesCurvesDataNs (S.proj S.toSchemesCurvesNs430.length ≫ p) (S.ideal S.toSchemesCurvesNs430.length) m
      (S.boundary S.toSchemesCurvesNs430.length))
    (S' : SchemesCurvesDataNs p' I' m' E')
    (T' : SchemesCurvesDataNs (S'.proj S'.toSchemesCurvesNs430.length ≫ p') (S'.ideal S'.toSchemesCurvesNs430.length)
      m' (S'.boundary S'.toSchemesCurvesNs430.length))
    (hinv : IdealSchemeStruct56.{u})
    (c : SchemesCurvesNs654 φ S'.toSchemesCurvesNs430.schemesCurvesDef_28 S.toSchemesCurvesNs430.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 T'.toSchemesCurvesNs430.schemesCurvesDef_28 T.toSchemesCurvesNs430.schemesCurvesDef_28) :
    SchemesCurvesNs566 φ (S'.schemesCurvesDef_40 T' hinv).schemesCurvesDef_138.toSchemesCurvesNs174
      (S.schemesCurvesDef_40 T hinv).schemesCurvesDef_138.toSchemesCurvesNs174 := by
  have C : SchemesCurvesNs654 φ (S'.toSchemesCurvesNs430.schemesCurvesDef_40 T'.toSchemesCurvesNs430).schemesCurvesDef_28
      (S.toSchemesCurvesNs430.schemesCurvesDef_40 T.toSchemesCurvesNs430).schemesCurvesDef_28 :=
    SchemesCurvesNs654.schemesCurvesDef_40 S.toSchemesCurvesNs430 T.toSchemesCurvesNs430 S'.toSchemesCurvesNs430 T'.toSchemesCurvesNs430 c e
  have h1 : (S.schemesCurvesDef_40 T hinv).schemesCurvesDef_138.toSchemesCurvesNs174 =
      (S.toSchemesCurvesNs430.schemesCurvesDef_40 T.toSchemesCurvesNs430).schemesCurvesDef_28 :=
    SchemesCurvesDataNs.schemes_curves_eq_lem_406 (S.schemesCurvesDef_40 T hinv)
  have h2 : (S'.schemesCurvesDef_40 T' hinv).schemesCurvesDef_138.toSchemesCurvesNs174 =
      (S'.toSchemesCurvesNs430.schemesCurvesDef_40 T'.toSchemesCurvesNs430).schemesCurvesDef_28 :=
    SchemesCurvesDataNs.schemes_curves_eq_lem_406 (S'.schemesCurvesDef_40 T' hinv)
  rw [h1, h2]
  exact C.schemes_curves_prop_lem_64

theorem schemes_curves_prop_of_ideal_scheme_lem_300 {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}} (φ : X' ⟶ X)
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData}
    {p' : X' ⟶ Spec (CommRingCat.of k')} {I' : X'.IdealSheafData} {m' : ℕ}
    {E' : List X'.IdealSheafData}
    (S : SchemesCurvesDataNs p I m E)
    (T : SchemesCurvesDataNs (S.proj S.toSchemesCurvesNs430.length ≫ p) (S.ideal S.toSchemesCurvesNs430.length) m
      (S.boundary S.toSchemesCurvesNs430.length))
    (S' : SchemesCurvesDataNs p' I' m' E')
    (T' : SchemesCurvesDataNs (S'.proj S'.toSchemesCurvesNs430.length ≫ p') (S'.ideal S'.toSchemesCurvesNs430.length)
      m' (S'.boundary S'.toSchemesCurvesNs430.length))
    (hinv : IdealSchemeStruct56.{u})
    (c : SchemesCurvesNs654 φ S'.toSchemesCurvesNs430.schemesCurvesDef_28 S.toSchemesCurvesNs430.schemesCurvesDef_28)
    (e : SchemesCurvesNs654 c.schemesCurvesDef_12 T'.toSchemesCurvesNs430.schemesCurvesDef_28 T.toSchemesCurvesNs430.schemesCurvesDef_28) :
    SchemesCurvesNs566 φ (S'.schemesCurvesDef_40 T' hinv).schemesCurvesDef_138.toSchemesCurvesNs174
      (S.schemesCurvesDef_40 T hinv).schemesCurvesDef_138.toSchemesCurvesNs174 := by
  have C : SchemesCurvesNs654 φ (S'.toSchemesCurvesNs430.schemesCurvesDef_40 T'.toSchemesCurvesNs430).schemesCurvesDef_28
      (S.toSchemesCurvesNs430.schemesCurvesDef_40 T.toSchemesCurvesNs430).schemesCurvesDef_28 :=
    SchemesCurvesNs654.schemesCurvesDef_40 S.toSchemesCurvesNs430 T.toSchemesCurvesNs430 S'.toSchemesCurvesNs430 T'.toSchemesCurvesNs430 c e
  have h1 : (S.schemesCurvesDef_40 T hinv).schemesCurvesDef_138.toSchemesCurvesNs174 =
      (S.toSchemesCurvesNs430.schemesCurvesDef_40 T.toSchemesCurvesNs430).schemesCurvesDef_28 :=
    SchemesCurvesDataNs.schemes_curves_eq_lem_406 (S.schemesCurvesDef_40 T hinv)
  have h2 : (S'.schemesCurvesDef_40 T' hinv).schemesCurvesDef_138.toSchemesCurvesNs174 =
      (S'.toSchemesCurvesNs430.schemesCurvesDef_40 T'.toSchemesCurvesNs430).schemesCurvesDef_28 :=
    SchemesCurvesDataNs.schemes_curves_eq_lem_406 (S'.schemesCurvesDef_40 T' hinv)
  rw [h1, h2]
  exact C.schemes_curves_prop_lem_64

end SchemesCurvesNs936

end
