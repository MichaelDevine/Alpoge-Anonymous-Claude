import Mathlib
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq8
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafMvpolyEq5
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

theorem AuxNs5008.le_of_scheme_sheaf_lem_26 {Y : Scheme.{u}}
    {F B B' : Y.IdealSheafData} (hF : AuxNs5008 F) (n : ℕ)
    (h : F ^ n * B ≤ F ^ n * B') : B ≤ B' :=
  (hF.pow n).le_of_sheaf_lem_25 h

theorem list_comap_of_scheme_lem_10 {X Y : Scheme.{u}} (π : Y ⟶ X) (f : ℕ → X.IdealSheafData) (m : ℕ) :
    (((List.range m).map f).prod).comap π =
      ((List.range m).map (fun j => (f j).comap π)).prod := by
  induction m with
  | zero =>
    simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_append, List.prod_append,
      AlgebraicGeometry.Scheme.IdealSheafData.aux_sym_10190, ih]
    simp

private theorem list_prod_le_of_scheme_lem_4 {X : Scheme.{u}} (f g : ℕ → X.IdealSheafData) :
    ∀ m : ℕ, (∀ j, j < m → f j ≤ g j) →
      ((List.range m).map f).prod ≤ ((List.range m).map g).prod := fun _ h =>
  List.prod_le_prod' fun j hj => h j (List.mem_range.mp hj)

private theorem list_prod_lt_of_scheme_lem {X : Scheme.{u}} (f g : ℕ → X.IdealSheafData) :
    ∀ m : ℕ, (∀ j, j < m → f j = g j) →
      ((List.range m).map f).prod = ((List.range m).map g).prod := fun _ h =>
  congrArg List.prod (List.map_congr_left fun j hj => h j (List.mem_range.mp hj))

private theorem finset_list_mem_of_scheme_lem {X : Scheme.{u}} (F : X.IdealSheafData)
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

theorem comap_le_of_scheme_sheaf_lem_11 (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] [IsLocallyNoetherian P₁]
    (π : P₁ ⟶ P) [LocallyOfFiniteType (π ≫ p)] (p₁ : P₁ ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p₁] (hp₁ : p₁ = π ≫ p)
    (Z : P.IdealSheafData) (E : List P.IdealSheafData) (aux_sym_5944 : AuxNs3933 p Z E)
    (hπ : AuxNs5124 π Z) (A : P.IdealSheafData) (m : ℕ) (hA : A ≤ Z ^ m) (u : ℕ) :
    (schemeSheafFinsetDef_3 k p A m u).comap π ≤
      schemeSheafComapDef_21 π Z ^ u *
        schemeSheafFinsetDef_3 k p₁ (sheafComapDef_6 π Z A m hπ hA) m u := by
  subst hp₁
  refine le_trans (Scheme.IdealSheafData.comap_i_sup_eq_of_scheme_lem π
    (fun c : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
      ((List.range m).map (fun j => schemeSheafDef_58 k p j A ^ (c.1 j))).prod)).le
    (iSup_le ?_)
  rintro ⟨c, hc⟩
  refine le_trans (le_of_eq (list_comap_of_scheme_lem_10 π
    (fun j => schemeSheafDef_58 k p j A ^ c j) m)) ?_
  refine le_trans (list_prod_le_of_scheme_lem_4 _
    (fun j => (schemeSheafComapDef_21 π Z ^ (m - j) *
      schemeSheafDef_58 k (π ≫ p) j (sheafComapDef_6 π Z A m hπ hA)) ^ c j) m ?_) ?_
  · intro j hj
    refine le_trans (le_of_eq (AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2
      (schemeSheafDef_58 k p j A) π (c j))) ?_
    exact pow_le_pow_left'
      (of_scheme_sheaf_lem_293 k p π Z E aux_sym_5944 hπ A m hA j
        (Nat.le_of_lt hj)) (c j)
  · refine le_trans (le_of_eq (finset_list_mem_of_scheme_lem (schemeSheafComapDef_21 π Z)
      (fun j => schemeSheafDef_58 k (π ≫ p) j (sheafComapDef_6 π Z A m hπ hA))
      (fun j => m - j) c m)) ?_
    refine mul_le_mul' (pow_le_pow_right_of_le_one' le_top hc) ?_
    exact le_iSup (fun d : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
      ((List.range m).map (fun j => schemeSheafDef_58 k (π ≫ p) j
        (sheafComapDef_6 π Z A m hπ hA) ^ (d.1 j))).prod) ⟨c, hc⟩

theorem comap_eq_of_scheme_sheaf_lem_144 (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k]
    {P Y : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (h : Y ⟶ P) [AlgebraicGeometry.Smooth h]
    (q : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q] (hq : q = h ≫ p)
    (A : P.IdealSheafData) (m u : ℕ) :
    (schemeSheafFinsetDef_3 k p A m u).comap h = schemeSheafFinsetDef_3 k q (A.comap h) m u := by
  subst hq
  refine le_antisymm ?_ ?_
  · refine le_trans (Scheme.IdealSheafData.comap_i_sup_eq_of_scheme_lem h
      (fun c : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
        ((List.range m).map (fun j => schemeSheafDef_58 k p j A ^ (c.1 j))).prod)).le
      (iSup_le ?_)
    rintro ⟨c, hc⟩
    refine le_trans (le_of_eq (list_comap_of_scheme_lem_10 h
      (fun j => schemeSheafDef_58 k p j A ^ c j) m)) ?_
    refine le_trans (list_prod_le_of_scheme_lem_4 _
      (fun j => schemeSheafDef_58 k (h ≫ p) j (A.comap h) ^ c j) m ?_) ?_
    · intro j _
      refine le_of_eq ?_
      show (schemeSheafDef_58 k p j A ^ c j).comap h
          = schemeSheafDef_58 k (h ≫ p) j (A.comap h) ^ c j
      rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2,
        comap_eq_of_scheme_sheaf_lem_13 k p h j A]
    · exact le_iSup (fun d : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
        ((List.range m).map (fun j =>
          schemeSheafDef_58 k (h ≫ p) j (A.comap h) ^ (d.1 j))).prod) ⟨c, hc⟩
  · refine le_trans (le_of_eq (finset_list_le_of_scheme_lem k (h ≫ p) (A.comap h) m u)) (iSup_le ?_)
    rintro ⟨c, hc⟩
    refine le_trans (le_of_eq ?_) (AlgebraicGeometry.Scheme.IdealSheafData.comap_mono h
      (le_iSup (fun d : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
        ((List.range m).map (fun j => schemeSheafDef_58 k p j A ^ (d.1 j))).prod) ⟨c, hc⟩))
    refine Eq.trans (list_prod_lt_of_scheme_lem _
      (fun j => (schemeSheafDef_58 k p j A ^ c j).comap h) m ?_)
      (list_comap_of_scheme_lem_10 h (fun j => schemeSheafDef_58 k p j A ^ c j) m).symm
    intro j _
    show schemeSheafDef_58 k (h ≫ p) j (A.comap h) ^ c j
        = (schemeSheafDef_58 k p j A ^ c j).comap h
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2, comap_eq_of_scheme_sheaf_lem_13 k p h j A]

end AuxNs6572
