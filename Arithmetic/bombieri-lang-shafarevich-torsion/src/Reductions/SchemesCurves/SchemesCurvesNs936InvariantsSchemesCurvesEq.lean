import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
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

private theorem schemes_curves_eq_of_ideal_scheme_lem_822 {X : Scheme.{u}} (h : X = X) (J : X.IdealSheafData) :
    J.comap (eqToHom h) = J := by
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_692 {X Y Z : Scheme.{u}} (h1 : X = Y) (h2 : Y = Z)
    (J : Z.IdealSheafData) :
    (J.comap (eqToHom h2)).comap (eqToHom h1) = J.comap (eqToHom (h1.trans h2)) := by
  subst h1
  subst h2
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_142 {X : Scheme.{u}} (h : X = X) (L : List X.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ih, schemes_curves_eq_of_ideal_scheme_lem_822]

private theorem schemes_curves_eq_of_ideal_scheme_lem_1092 {X Y Z : Scheme.{u}} (h1 : X = Y) (h2 : Y = Z)
    (L : List Z.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h1)) (List.map (fun D => D.comap (eqToHom h2)) L)
      = List.map (fun D => D.comap (eqToHom (h1.trans h2))) L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, ih, schemes_curves_eq_of_ideal_scheme_lem_692]

private theorem schemes_curves_eq_of_scheme_lem_432 {A B C : Scheme.{u}} (f : A ⟶ C) (g : B ⟶ C) (h : A = B)
    (hg : g = eqToHom h.symm ≫ f) : f = eqToHom h ≫ g := by
  subst h
  simp only [eqToHom_refl, Category.id_comp] at hg ⊢
  exact hg.symm

private theorem schemes_curves_eq_of_scheme_lem_310 {X : Scheme.{u}} {d d' : SchemesCurvesNs430 X} (hd : d = d')
    (i : ℕ) (hobj : d.obj i = d'.obj i) :
    d.center i = (d'.center i).comap (eqToHom hobj) := by
  subst hd
  exact (schemes_curves_eq_of_ideal_scheme_lem_822 hobj _).symm

private theorem schemes_curves_eq_of_scheme_lem_680 {X : Scheme.{u}} {d d' : SchemesCurvesNs430 X} (hd : d = d')
    (i : ℕ) (h0 : d.obj i = d'.obj i) (h1 : d.obj (i + 1) = d'.obj (i + 1)) :
    d.map i ≫ eqToHom h0 = eqToHom h1 ≫ d'.map i := by
  subst hd
  simp

private theorem schemes_curves_eq_of_scheme_lem_960 {A B A' B' A'' B'' : Scheme.{u}}
    (f : A ⟶ B) (M : A'' ⟶ B'') (N : A' ⟶ B')
    (c0 : B'' = B') (c1 : A'' = A') (a : A' = A) (b : B = B')
    (matrix_linear_eq_zero_lem_1390 : B = B'') (hi1 : A = A'')
    (deriv_eq_lem_426 : M ≫ eqToHom c0 = eqToHom c1 ≫ N)
    (L : N = eqToHom a ≫ f ≫ eqToHom b) :
    f ≫ eqToHom matrix_linear_eq_zero_lem_1390 = eqToHom hi1 ≫ M := by
  subst b
  subst c0
  subst a
  subst c1
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at deriv_eq_lem_426 L ⊢
  exact L.symm.trans deriv_eq_lem_426.symm

namespace SchemesCurvesDataNs

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

structure SchemesCurvesInvariantsNs (s t : SchemesCurvesDataNs p I m E) : Prop where
  length_le : s.length ≤ t.length
  obj_eq : ∀ i ≤ s.length, s.obj i = t.obj i
  proj_eq : ∀ (i : ℕ) (hi : i ≤ s.length), s.proj i = eqToHom (obj_eq i hi) ≫ t.proj i
  ideal_eq : ∀ (i : ℕ) (hi : i ≤ s.length),
    s.ideal i = (t.ideal i).comap (eqToHom (obj_eq i hi))
  mvpoly_poly_eq_lem_306 : ∀ (i : ℕ) (hi : i ≤ s.length),
    s.boundary i = List.map (fun D => D.comap (eqToHom (obj_eq i hi))) (t.boundary i)
  center_eq : ∀ (i : ℕ) (hi : i < s.length),
    s.center i = (t.center i).comap (eqToHom (obj_eq i (Nat.le_of_lt hi)))
  map_eq : ∀ (i : ℕ) (hi : i < s.length),
    s.map i ≫ eqToHom (obj_eq i (Nat.le_of_lt hi)) =
      eqToHom (obj_eq (i + 1) (Nat.succ_le_of_lt hi)) ≫ t.map i

theorem SchemesCurvesInvariantsNs.core_arithmetic_eq_lem_114 (s : SchemesCurvesDataNs p I m E) : s.SchemesCurvesInvariantsNs s := by
  refine ⟨le_rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp
  · intro i hi
    exact (schemes_curves_eq_of_ideal_scheme_lem_822 _ _).symm
  · intro i hi
    exact (schemes_curves_eq_of_ideal_scheme_lem_142 _ _).symm
  · intro i hi
    exact (schemes_curves_eq_of_ideal_scheme_lem_822 _ _).symm
  · intro i hi
    simp

theorem SchemesCurvesInvariantsNs.trans {s t r : SchemesCurvesDataNs p I m E} (h : s.SchemesCurvesInvariantsNs t)
    (h' : t.SchemesCurvesInvariantsNs r) : s.SchemesCurvesInvariantsNs r := by
  have hlen : s.length ≤ t.length := h.length_le
  have hobj : ∀ i ≤ s.length, s.obj i = r.obj i := fun i hi =>
    (h.obj_eq i hi).trans (h'.obj_eq i (hi.trans hlen))
  refine ⟨hlen.trans h'.length_le, hobj, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [h.proj_eq i hi, h'.proj_eq i (hi.trans hlen), ← Category.assoc, eqToHom_trans]
  · intro i hi
    rw [h.ideal_eq i hi, h'.ideal_eq i (hi.trans hlen), schemes_curves_eq_of_ideal_scheme_lem_692]
  · intro i hi
    rw [h.mvpoly_poly_eq_lem_306 i hi, h'.mvpoly_poly_eq_lem_306 i (hi.trans hlen), schemes_curves_eq_of_ideal_scheme_lem_1092]
  · intro i hi
    rw [h.center_eq i hi, h'.center_eq i (lt_of_lt_of_le hi hlen), schemes_curves_eq_of_ideal_scheme_lem_692]
  · intro i hi
    have hi' : i < t.length := lt_of_lt_of_le hi hlen
    rw [← eqToHom_trans (h.obj_eq i (Nat.le_of_lt hi)) (h'.obj_eq i (Nat.le_of_lt hi')),
      ← eqToHom_trans (h.obj_eq (i + 1) (Nat.succ_le_of_lt hi))
        (h'.obj_eq (i + 1) (Nat.succ_le_of_lt hi')),
      ← Category.assoc, h.map_eq i hi, Category.assoc, h'.map_eq i hi', ← Category.assoc]

theorem schemes_curves_prop_lem_1130 (s : SchemesCurvesDataNs p I m E)
    (t : SchemesCurvesDataNs (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IdealSchemeStruct56.{u}) : s.SchemesCurvesInvariantsNs (s.schemesCurvesDef_40 t hinv) := by
  have hobj : ∀ i ≤ s.length, s.obj i = (s.schemesCurvesDef_40 t hinv).obj i := fun i hi =>
    (s.schemes_curves_lt_lem_2 t hinv hi).symm
  have supp_coeff_le_of_mvpoly_poly_lem_80 : (s.schemesCurvesDef_40 t hinv).toSchemesCurvesNs430 = s.schemesCurvesDef_854 t := s.schemes_curves_eq_lem_806 t hinv
  refine ⟨?_, hobj, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SchemesCurvesDataNs.schemes_curves_le_lem_390]
    exact Nat.le_add_right _ _
  · intro i hi
    have key : (s.schemesCurvesDef_40 t hinv).proj i = eqToHom (hobj i hi).symm ≫ s.proj i := by
      rw [s.schemes_curves_eq_lem_1532 t hinv i]
      exact s.schemes_curves_eq_lem_306 t hi
    exact schemes_curves_eq_of_scheme_lem_432 (s.proj i) ((s.schemesCurvesDef_40 t hinv).proj i) (hobj i hi) key
  · intro i hi
    have key : (s.schemesCurvesDef_40 t hinv).ideal i = (s.ideal i).comap (eqToHom (hobj i hi).symm) := by
      rw [s.schemes_curves_eq_lem_3920 t hinv i]
      exact s.schemes_curves_eq_lem_1996 t hi
    rw [key, schemes_curves_eq_of_ideal_scheme_lem_692, schemes_curves_eq_of_ideal_scheme_lem_822]
  · intro i hi
    have key : (s.schemesCurvesDef_40 t hinv).boundary i =
        List.map (fun D => D.comap (eqToHom (hobj i hi).symm)) (s.boundary i) := by
      rw [s.schemes_curves_eq_lem_90 t hinv i]
      exact s.schemes_curves_eq_lem_1628 t hi
    rw [key, schemes_curves_eq_of_ideal_scheme_lem_1092, schemes_curves_eq_of_ideal_scheme_lem_142]
  · intro i hi
    rw [schemes_curves_eq_of_scheme_lem_310 supp_coeff_le_of_mvpoly_poly_lem_80 i (congrArg (fun d => SchemesCurvesNs430.obj d i) supp_coeff_le_of_mvpoly_poly_lem_80),
      s.schemes_curves_eq_lem_1248 t hi, schemes_curves_eq_of_ideal_scheme_lem_692, schemes_curves_eq_of_ideal_scheme_lem_692, schemes_curves_eq_of_ideal_scheme_lem_822]
  · intro i hi
    have c0 : (s.schemesCurvesDef_40 t hinv).obj i = (s.schemesCurvesDef_854 t).obj i :=
      congrArg (fun d => SchemesCurvesNs430.obj d i) supp_coeff_le_of_mvpoly_poly_lem_80
    have c1 : (s.schemesCurvesDef_40 t hinv).obj (i + 1) = (s.schemesCurvesDef_854 t).obj (i + 1) :=
      congrArg (fun d => SchemesCurvesNs430.obj d (i + 1)) supp_coeff_le_of_mvpoly_poly_lem_80
    exact schemes_curves_eq_of_scheme_lem_960 (s.map i) ((s.schemesCurvesDef_40 t hinv).map i) ((s.schemesCurvesDef_854 t).map i)
      c0 c1 _ _ _ _ (schemes_curves_eq_of_scheme_lem_680 supp_coeff_le_of_mvpoly_poly_lem_80 i c0 c1) (s.schemes_curves_eq_lem_84 t hi)

end SchemesCurvesDataNs

section Invariants

def idealDef_228 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (s.obj s.length).IdealSheafData :=
  IsIdealIdealExistsPred6 (s.boundary s.length) (s.ideal s.length)

def schemesCurvesDef_534 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) : ℕ :=
  IsIdealAbsIdealExistsPred4 (idealDef_228 T s)

def IsSchemesCurvesPropPred76 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) : Prop :=
  T.mult ≤ schemesCurvesDef_534 T s ∧
    (IsIdealAbsIdealIffPred2 (idealDef_228 T s) (schemesCurvesDef_534 T s)).Nonempty

theorem schemes_curves_iff_lem_40 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    IsSchemesCurvesPropPred76 T s ↔
      T.mult ≤ schemesCurvesDef_534 T s ∧
        (IsIdealAbsIdealIffPred2 (idealDef_228 T s) (schemesCurvesDef_534 T s)).Nonempty :=
  Iff.rfl

def schemesCurvesDef_656 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) : ℕ :=
  IsIdealAbsSchemeExistsPred (idealDef_228 T s) (IsIdealAbsIdealIffPred2 (s.ideal s.length) T.mult)

def IsSchemesCurvesPropPred40 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) : Prop :=
  1 ≤ schemesCurvesDef_656 T s

theorem schemes_curves_iff_lem_36 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    IsSchemesCurvesPropPred40 T s ↔ 1 ≤ schemesCurvesDef_656 T s :=
  Iff.rfl

def idealDef_144 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (s.obj s.length).IdealSheafData :=
  idealDef_228 T s ^ T.mult ⊔ s.ideal s.length ^ schemesCurvesDef_656 T s

theorem schemes_curves_eq_of_ideal_lem_144 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    (idealDef_128 T s J μ).dim = schemeSchemeDef_8 (s.obj s.length) :=
  rfl

end Invariants

section Call

def idealDef_20 (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → S.ArtinGaloisNs56)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (idealDef_128 T s J μ).dim ≤ T.dim) :
    SchemesCurvesNs590 (s.proj s.length ≫ T.schemesCurvesDef_52) J μ (s.boundary s.length) :=
  rc (idealDef_128 T s J μ) hd

theorem schemes_curves_eq_of_ideal_lem_410 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → S.ArtinGaloisNs56)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (idealDef_128 T s J μ).dim ≤ T.dim) :
    idealDef_188 hinv T rc s J μ = idealDef_28 hinv s J μ (idealDef_20 T rc s J μ hd) := by
  unfold idealDef_188 idealDef_20
  rw [dif_pos hd]

theorem schemes_curves_eq_of_ideal_lem_54 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → S.ArtinGaloisNs56)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : ¬ (idealDef_128 T s J μ).dim ≤ T.dim) :
    idealDef_188 hinv T rc s J μ = s := by
  unfold idealDef_188
  rw [dif_neg hd]

theorem schemes_curves_prop_lem_126 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → S.ArtinGaloisNs56)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (idealDef_128 T s J μ).dim ≤ T.dim)
    (hm : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (idealDef_20 T rc s J μ hd)).toSchemesCurvesNs430.SchemesCurvesNs808
      (s.proj s.length ≫ T.schemesCurvesDef_52) (s.ideal s.length) T.mult (s.boundary s.length)) :
    idealDef_188 hinv T rc s J μ =
      s.schemesCurvesDef_40
        ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (idealDef_20 T rc s J μ hd)).toSchemesCurvesNs430.idealSchemeDef_92
          (s.proj s.length ≫ T.schemesCurvesDef_52) (s.ideal s.length) T.mult (s.boundary s.length) hm)
        hinv := by
  have hr : idealDef_44 s J μ (idealDef_20 T rc s J μ hd) =
      some ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (idealDef_20 T rc s J μ hd)).toSchemesCurvesNs430.idealSchemeDef_92
        (s.proj s.length ≫ T.schemesCurvesDef_52) (s.ideal s.length) T.mult (s.boundary s.length) hm) := by
    unfold idealDef_44
    exact dif_pos hm
  rw [schemes_curves_eq_of_ideal_lem_410 hinv T rc s J μ hd]
  unfold idealDef_28
  rw [hr]

end Call

section CoreArithmeticNs2042

variable (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
  (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → S.ArtinGaloisNs56)

def schemesCurvesDef_774 (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary :=
  idealDef_188 hinv T rc s (idealDef_228 T s) (schemesCurvesDef_534 T s)

def schemesCurvesDef_204 (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary :=
  idealDef_188 hinv T rc s (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s)

theorem schemes_curves_eq_lem_1038 :
    IsAbsLePred172 hinv T rc 0 = idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary :=
  rfl

theorem schemes_curves_eq_lem_2330 (f : ℕ) (h : IsSchemesCurvesPropPred76 T (IsAbsLePred172 hinv T rc f)) :
    IsAbsLePred172 hinv T rc (f + 1) = schemesCurvesDef_774 hinv T rc (IsAbsLePred172 hinv T rc f) := by
  rw [IsAbsLePred172]
  exact if_pos h

theorem schemes_curves_eq_lem_346 (f : ℕ) (h : ¬ IsSchemesCurvesPropPred76 T (IsAbsLePred172 hinv T rc f)) :
    IsAbsLePred172 hinv T rc (f + 1) = IsAbsLePred172 hinv T rc f := by
  rw [IsAbsLePred172]
  exact if_neg h

theorem schemes_curves_le_lem_196 (f : ℕ) (h : ¬ IsSchemesCurvesPropPred76 T (IsAbsLePred172 hinv T rc f)) :
    ∀ g, f ≤ g → IsAbsLePred172 hinv T rc g = IsAbsLePred172 hinv T rc f := by
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hn' : ¬ IsSchemesCurvesPropPred76 T (IsAbsLePred172 hinv T rc n) := by
      rw [ih]
      exact h
    rw [schemes_curves_eq_lem_346 hinv T rc n hn']
    exact ih

theorem schemes_curves_le_lem_32 (F : ℕ)
    (h : ∃ f ≤ F, ¬ IsSchemesCurvesPropPred76 T (IsAbsLePred172 hinv T rc f)) :
    ∀ g, F ≤ g → IsAbsLePred172 hinv T rc g = IsAbsLePred172 hinv T rc F := by
  obtain ⟨f, h_mem_hyp_1680, hf⟩ := h
  intro g hg
  have key := schemes_curves_le_lem_196 hinv T rc f hf
  rw [key g (h_mem_hyp_1680.trans hg), key F h_mem_hyp_1680]

theorem schemes_curves_eq_lem_1006 :
    schemesCurvesDef_298 hinv T rc =
      IsAbsLePred172 hinv T rc (IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T.boundary T.ideal) + 1) :=
  rfl

theorem schemes_curves_eq_lem_2750 (s₀ : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    IsAbsLePred198 hinv T rc s₀ 0 = s₀ :=
  rfl

theorem schemes_curves_eq_lem_2248 (s₀ : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (f : ℕ) (h : IsSchemesCurvesPropPred40 T (IsAbsLePred198 hinv T rc s₀ f)) :
    IsAbsLePred198 hinv T rc s₀ (f + 1) =
      schemesCurvesDef_204 hinv T rc (IsAbsLePred198 hinv T rc s₀ f) := by
  rw [IsAbsLePred198]
  exact if_pos h

theorem schemes_curves_eq_lem_2428
    (s₀ : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (f : ℕ) (h : ¬ IsSchemesCurvesPropPred40 T (IsAbsLePred198 hinv T rc s₀ f)) :
    IsAbsLePred198 hinv T rc s₀ (f + 1) = IsAbsLePred198 hinv T rc s₀ f := by
  rw [IsAbsLePred198]
  exact if_neg h

theorem schemes_curves_le_lem_112
    (s₀ : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (f : ℕ) (h : ¬ IsSchemesCurvesPropPred40 T (IsAbsLePred198 hinv T rc s₀ f)) :
    ∀ g, f ≤ g → IsAbsLePred198 hinv T rc s₀ g = IsAbsLePred198 hinv T rc s₀ f := by
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hn' : ¬ IsSchemesCurvesPropPred40 T (IsAbsLePred198 hinv T rc s₀ n) := by
      rw [ih]
      exact h
    rw [schemes_curves_eq_lem_2428 hinv T rc s₀ n hn']
    exact ih

theorem schemes_curves_le_lem_146
    (s₀ : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (F : ℕ)
    (h : ∃ f ≤ F, ¬ IsSchemesCurvesPropPred40 T (IsAbsLePred198 hinv T rc s₀ f)) :
    ∀ g, F ≤ g → IsAbsLePred198 hinv T rc s₀ g = IsAbsLePred198 hinv T rc s₀ F := by
  obtain ⟨f, h_mem_hyp_1680, hf⟩ := h
  intro g hg
  have key := schemes_curves_le_lem_112 hinv T rc s₀ f hf
  rw [key g (h_mem_hyp_1680.trans hg), key F h_mem_hyp_1680]

theorem schemes_curves_eq_lem_3908 :
    schemesCurvesDef_706 hinv T rc =
      IsAbsLePred198 hinv T rc (schemesCurvesDef_298 hinv T rc)
        (schemesCurvesDef_656 T (schemesCurvesDef_298 hinv T rc) + 1) :=
  rfl

theorem schemes_curves_eq_lem_2534 :
    schemesCurvesDef_438 hinv T rc =
      (schemesCurvesDef_706 hinv T rc).schemesCurvesDef_40
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
          (schemesCurvesDef_546 hinv
            (idealDef_128 T (schemesCurvesDef_706 hinv T rc)
              ((schemesCurvesDef_706 hinv T rc).ideal (schemesCurvesDef_706 hinv T rc).length) T.mult)))
        hinv :=
  rfl

theorem schemes_curves_eq_lem_1552 (h : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty) :
    schemesCurvesDef_516 hinv T rc = (schemesCurvesDef_438 hinv T rc).schemesCurvesDef_138 := by
  unfold schemesCurvesDef_516
  rw [if_neg h.ne_empty]

end CoreArithmeticNs2042

end SchemesCurvesNs936

end
