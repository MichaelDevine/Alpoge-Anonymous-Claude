import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart62
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart32
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

theorem SchemesCurvesNs714.schemes_curves_le_of_ideal_scheme_lem_40 {Y : Scheme.{u}}
    {F B B' : Y.IdealSheafData} (hF : SchemesCurvesNs714 F) (n : ℕ)
    (h : F ^ n * B ≤ F ^ n * B') : B ≤ B' :=
  (hF.pow n).schemes_curves_le_of_ideal_lem_114 h

theorem schemes_curves_eq_of_ideal_scheme_lem_702 {X Y : Scheme.{u}} (π : Y ⟶ X) (f : ℕ → X.IdealSheafData) (m : ℕ) :
    (((List.range m).map f).prod).comap π =
      ((List.range m).map (fun j => (f j).comap π)).prod := by
  induction m with
  | zero =>
    simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_append, List.prod_append,
      AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, ih]
    simp

private theorem schemes_curves_le_of_ideal_scheme_lem_58 {X : Scheme.{u}} (f g : ℕ → X.IdealSheafData) :
    ∀ m : ℕ, (∀ j, j < m → f j ≤ g j) →
      ((List.range m).map f).prod ≤ ((List.range m).map g).prod := fun _ h =>
  List.prod_le_prod' fun j hj => h j (List.mem_range.mp hj)

private theorem schemes_curves_lt_of_ideal_scheme_lem_4 {X : Scheme.{u}} (f g : ℕ → X.IdealSheafData) :
    ∀ m : ℕ, (∀ j, j < m → f j = g j) →
      ((List.range m).map f).prod = ((List.range m).map g).prod := fun _ h =>
  congrArg List.prod (List.map_congr_left fun j hj => h j (List.mem_range.mp hj))

private theorem sum_mem_of_ideal_scheme_lem {X : Scheme.{u}} (F : X.IdealSheafData)
    (G : ℕ → X.IdealSheafData) (w c : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map (fun j => (F ^ (w j) * G j) ^ (c j))).prod =
      F ^ (∑ j ∈ Finset.range n, w j * c j) *
        ((List.range n).map (fun j => G j ^ (c j))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_append, List.prod_append,
      ih, Finset.sum_range_succ, pow_add]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_pow,
      ← pow_mul]
    rw [mul_mul_mul_comm]

theorem schemes_curves_prop_of_ideal_scheme_lem_426 (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] [IsLocallyNoetherian P₁]
    (π : P₁ ⟶ P) [LocallyOfFiniteType (π ≫ p)] (p₁ : P₁ ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p₁] (hp₁ : p₁ = π ≫ p)
    (Z : P.IdealSheafData) (E : List P.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E)
    (hπ : SchemesCurvesNs742 π Z) (A : P.IdealSheafData) (m : ℕ) (hA : A ≤ Z ^ m) (u : ℕ) :
    (idealIdealSchemeDef_10 k p A m u).comap π ≤
      idealIdealSchemeDef_24 π Z ^ u *
        idealIdealSchemeDef_10 k p₁ (idealIdealDef_22 π Z A m hπ hA) m u := by
  subst hp₁
  refine le_trans (Scheme.IdealSheafData.schemes_curves_eq_of_ideal_scheme_lem_128 π
    (fun c : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
      ((List.range m).map (fun j => idealAbsDef_28 k p j A ^ (c.1 j))).prod)).le
    (iSup_le ?_)
  rintro ⟨c, hc⟩
  refine le_trans (le_of_eq (schemes_curves_eq_of_ideal_scheme_lem_702 π
    (fun j => idealAbsDef_28 k p j A ^ c j) m)) ?_
  refine le_trans (schemes_curves_le_of_ideal_scheme_lem_58 _
    (fun j => (idealIdealSchemeDef_24 π Z ^ (m - j) *
      idealAbsDef_28 k (π ≫ p) j (idealIdealDef_22 π Z A m hπ hA)) ^ c j) m ?_) ?_
  · intro j hj
    refine le_trans (le_of_eq (AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36
      (idealAbsDef_28 k p j A) π (c j))) ?_
    exact pow_le_pow_left'
      (schemes_curves_prop_of_ideal_scheme_lem_556 k p π Z E IsConvexMeasureExistsPred82 hπ A m hA j
        (Nat.le_of_lt hj)) (c j)
  · refine le_trans (le_of_eq (sum_mem_of_ideal_scheme_lem (idealIdealSchemeDef_24 π Z)
      (fun j => idealAbsDef_28 k (π ≫ p) j (idealIdealDef_22 π Z A m hπ hA))
      (fun j => m - j) c m)) ?_
    refine mul_le_mul' (pow_le_pow_right_of_le_one' le_top hc) ?_
    exact le_iSup (fun d : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
      ((List.range m).map (fun j => idealAbsDef_28 k (π ≫ p) j
        (idealIdealDef_22 π Z A m hπ hA) ^ (d.1 j))).prod) ⟨c, hc⟩

theorem schemes_curves_eq_of_ideal_scheme_lem_730 (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k]
    {P Y : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (h : Y ⟶ P) [AlgebraicGeometry.Smooth h]
    (q : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q] (hq : q = h ≫ p)
    (A : P.IdealSheafData) (m u : ℕ) :
    (idealIdealSchemeDef_10 k p A m u).comap h = idealIdealSchemeDef_10 k q (A.comap h) m u := by
  subst hq
  refine le_antisymm ?_ ?_
  · refine le_trans (Scheme.IdealSheafData.schemes_curves_eq_of_ideal_scheme_lem_128 h
      (fun c : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
        ((List.range m).map (fun j => idealAbsDef_28 k p j A ^ (c.1 j))).prod)).le
      (iSup_le ?_)
    rintro ⟨c, hc⟩
    refine le_trans (le_of_eq (schemes_curves_eq_of_ideal_scheme_lem_702 h
      (fun j => idealAbsDef_28 k p j A ^ c j) m)) ?_
    refine le_trans (schemes_curves_le_of_ideal_scheme_lem_58 _
      (fun j => idealAbsDef_28 k (h ≫ p) j (A.comap h) ^ c j) m ?_) ?_
    · intro j _
      refine le_of_eq ?_
      show (idealAbsDef_28 k p j A ^ c j).comap h
          = idealAbsDef_28 k (h ≫ p) j (A.comap h) ^ c j
      rw [AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36,
        schemes_curves_eq_of_ideal_scheme_lem_64 k p h j A]
    · exact le_iSup (fun d : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
        ((List.range m).map (fun j =>
          idealAbsDef_28 k (h ≫ p) j (A.comap h) ^ (d.1 j))).prod) ⟨c, hc⟩
  · refine le_trans (le_of_eq (sum_le_of_ideal_scheme_lem k (h ≫ p) (A.comap h) m u)) (iSup_le ?_)
    rintro ⟨c, hc⟩
    refine le_trans (le_of_eq ?_) (AlgebraicGeometry.Scheme.IdealSheafData.comap_mono h
      (le_iSup (fun d : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
        ((List.range m).map (fun j => idealAbsDef_28 k p j A ^ (d.1 j))).prod) ⟨c, hc⟩))
    refine Eq.trans (schemes_curves_lt_of_ideal_scheme_lem_4 _
      (fun j => (idealAbsDef_28 k p j A ^ c j).comap h) m ?_)
      (schemes_curves_eq_of_ideal_scheme_lem_702 h (fun j => idealAbsDef_28 k p j A ^ c j) m).symm
    intro j _
    show idealAbsDef_28 k (h ≫ p) j (A.comap h) ^ c j
        = (idealAbsDef_28 k p j A ^ c j).comap h
    rw [AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36, schemes_curves_eq_of_ideal_scheme_lem_64 k p h j A]

end SchemesCurvesNs936
