import Mathlib
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs982

def AuxNs6090 {X : Scheme.{u}} (E : List X.IdealSheafData) (M : X.IdealSheafData) : Prop :=
  ∀ x : ↥X, ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι =
      (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤

structure AuxStruct283 (T : AuxNs6492.{u}) : Prop where
  valid : T.AuxNs91
  monomial : AuxNs6090 T.boundary T.ideal

def listDef_79 {n : ℕ} (J : Finset (Fin n)) : List ℕ :=
  (J.sort (· ≤ ·)).map Fin.val

theorem le_of_finset_lem_105 {n : ℕ} (J : Finset (Fin n)) :
    listDef_79 J = (J.sort (· ≤ ·)).map Fin.val := rfl

theorem iff_of_finset_lem_64 {n : ℕ} (J : Finset (Fin n)) (a : ℕ) :
    a ∈ listDef_79 J ↔ ∃ j ∈ J, (j : ℕ) = a := by
  simp [listDef_79, List.mem_map, Finset.mem_sort]

structure AuxNs411 (n : ℕ) : Type where
  positions : Finset (Fin n)
  rank : ℕ
  value : ℕ∞

def AuxNs411.listDef_79 {n : ℕ} (K : AuxNs411 n) : List ℕ :=
  _root_.AuxNs6572.AuxNs982.listDef_79 K.positions

def AuxNs411.AuxStruct24 {n n' : ℕ} (K : AuxNs411 n) (K' : AuxNs411 n') : Prop :=
  K.rank < K'.rank ∨
    (K.rank = K'.rank ∧
      (K'.value < K.value ∨
        (K.value = K'.value ∧
          List.Lex (· < ·) K.listDef_79 K'.listDef_79)))

def AuxNs411.Le {n n' : ℕ} (K : AuxNs411 n) (K' : AuxNs411 n') : Prop :=
  K.AuxStruct24 K' ∨
    (K.rank = K'.rank ∧ K.value = K'.value ∧ K.listDef_79 = K'.listDef_79)

def AuxNs411.aux_sym_383 {n : ℕ} (K : AuxNs411 n) : AuxNs411 (n + 1) where
  positions := K.positions.image Fin.castSucc
  rank := K.rank
  value := K.value

def aux_sym_110 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) :
    AuxNs411 L.length where
  positions := sheafFinsetListDef_2 I m L
  rank := sheafFinsetListDef_4 I m L
  value := auxDef_4097 I m L

@[simp] theorem eq_of_scheme_sheaf_lem_158 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (aux_sym_110 I m L).positions = sheafFinsetListDef_2 I m L := rfl

@[simp] theorem eq_of_scheme_sheaf_lem_38 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (aux_sym_110 I m L).rank = sheafFinsetListDef_4 I m L := rfl

@[simp] theorem eq_of_scheme_sheaf_lem_328 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (aux_sym_110 I m L).value = auxDef_4097 I m L := rfl

@[simp] theorem eq_of_scheme_sheaf_lem_94 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    (aux_sym_110 I m L).listDef_79 = listDef_79 (sheafFinsetListDef_2 I m L) := rfl

def schemeComapDef_8 : Prop :=
  ∀ (T : AuxNs6492.{u}), AuxStruct283 T →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
      AuxStruct283 (T.aux_sym_1880 Y q h) →
      ((sheafFinsetListDef_4 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0 ∨
          (aux_sym_110 T.ideal T.mult T.boundary).Le
            (aux_sym_110 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h))) ∧
        (((aux_sym_110 T.ideal T.mult T.boundary).rank =
              (aux_sym_110 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).rank ∧
            (aux_sym_110 T.ideal T.mult T.boundary).value =
              (aux_sym_110 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).value ∧
            (aux_sym_110 T.ideal T.mult T.boundary).listDef_79 =
              (aux_sym_110 (T.ideal.comap h) T.mult
                (T.boundary.map fun D => D.comap h)).listDef_79) →
          sheafListDef_13 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) =
            (sheafListDef_13 T.ideal T.mult T.boundary).comap h) ∧
        ((sheafListDef_13 T.ideal T.mult T.boundary).comap h = ⊤ →
          (aux_sym_110 T.ideal T.mult T.boundary).AuxStruct24
              (aux_sym_110 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)) ∨
            sheafFinsetListDef_4 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0))

def finsetCardListDef : Prop :=
  ∀ (n n' : ℕ) (f : Fin n → Fin n'), StrictMono f →
    ∀ J J' : Finset (Fin n), J.card = J'.card →
      (List.Lex (· < ·) (listDef_79 J) (listDef_79 J') ↔
        List.Lex (· < ·) (listDef_79 (J.image f)) (listDef_79 (J'.image f)))

end AuxNs982

end AuxNs6572

end
