module

public import Proofs.Measure.MeasureMatrixTendsto10
public import Proofs.Matrix.MatrixEnnrealEqZero2
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq9

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxNs1952
open AuxStruct26 AuxStruct26.Sub
variable {R : Type} [CommRing R] {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

open Classical in
def aux_sym_2441 (μ : Type) (t : Matrix κ ι R) : Matrix (κ × μ) (ι × μ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix μ μ R)

omit [Fintype κ] in
theorem eq_of_matrix_lem_499 {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} [Fintype μ]
    (t : Matrix κ ι R) (x : ι × μ → W) (k : κ) (m : μ) :
    aux_sym_47 W (aux_sym_2441 μ t) x (k, m) = aux_sym_47 W t (fun i => x (i, m)) k := by
  classical
  simp [aux_sym_9294, aux_sym_2441, Matrix.one_apply, Fintype.sum_prod_type, ite_smul]

section aux_sym_788
variable {M N : AuxStruct26.{u} R}
def aux_sym_7739 (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  (Sub.aux_decl_151 Y).aux_sym_254 (aux_sym_10991 R fun p : ι × J => (p.1, (), p.2))

theorem aux_iff_lem_1243 {Y : J → M.Sub ι} {x} :
    x ∈ (aux_sym_7739 Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  Sub.aux_iff_lem_777.trans Sub.aux_sym_46

private theorem aux_eq_lem_7082 (Y : J → M.Sub ι) :
    aux_sym_7739 Y = (Sub.aux_decl_151 Y).map (aux_sym_10991 R fun q : ι × Unit × J => (q.1, q.2.2)) := by
  classical
  exact (Sub.eq_of_matrix_lem_882 ((aux_eq_lem_16193 _ _).trans aux_eq_lem_6557) ((aux_eq_lem_16193 _ _).trans aux_eq_lem_6557) _).symm

theorem aux_le_lem_9841 {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : aux_sym_7739 Y ≤ aux_sym_7739 Z :=
  Sub.aux_lem_427 _ (Sub.aux_le_lem_84 h)

theorem aux_eq_lem_5223 (Y Z : J → M.Sub ι) : aux_sym_7739 (fun j => Y j ⊓ Z j) = aux_sym_7739 Y ⊓ aux_sym_7739 Z := by
  simp only [aux_sym_7739, Sub.aux_eq_lem_2226, Sub.eq_of_matrix_lem_9]

theorem aux_eq_lem_7472 (Y Z : J → M.Sub ι) : aux_sym_7739 (fun j => Y j ⊔ Z j) = aux_sym_7739 Y ⊔ aux_sym_7739 Z := by
  simp only [aux_eq_lem_7082, Sub.aux_eq_lem_14642, Sub.of_matrix_lem_4]

theorem aux_eq_lem_14673 (U : J → M.Sub Unit) : (Sub.aux_decl_151 U).aux_sym_6674 ι = aux_sym_7739 fun j => (U j).pow ι := by
  ext x
  simp only [Sub.aux_iff_lem_1206, Sub.aux_sym_46, aux_iff_lem_1243, Sub.aux_lem_614]
  exact forall_comm

theorem of_matrix_lem_12 (t : Matrix κ ι R) (Y : J → M.Sub κ) : aux_sym_7739 (fun j => (Y j).aux_sym_254 t) =
    (aux_sym_7739 Y).aux_sym_254 (aux_sym_2441 (Unit × J) t) := by
  ext x
  simp only [aux_iff_lem_1243, Sub.iff_of_matrix_lem, eq_of_matrix_lem_499]

theorem of_matrix_lem_213 (t : Matrix κ ι R) (Y : J → M.Sub ι) : aux_sym_7739 (fun j => (Y j).map t) =
    (aux_sym_7739 Y).map (aux_sym_2441 (Unit × J) t) := by
  ext y
  simp only [aux_iff_lem_1243, Sub.aux_sym_206]
  refine ⟨fun hy => ?_, ?_⟩
  · choose x hx hxy using hy
    exact ⟨fun q => x q.2.2 q.1, hx,
      funext fun ⟨k, _, j⟩ => (eq_of_matrix_lem_499 t _ k _).trans (congrFun (hxy j) k)⟩
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, funext fun k => (eq_of_matrix_lem_499 t x k ((), j)).symm⟩

theorem aux_eq_lem_2969 (φ : M.Hom N) (Y : J → M.Sub ι) :
    φ.app _ (aux_sym_7739 Y) = aux_sym_7739 fun j => φ.app ι (Y j) := by
  simp only [aux_sym_7739, φ.matrix_fld_24, Hom.aux_eq_lem_11568]

def aux_decl_44 (X : M.Sub (ι × Unit)) : M.Sub ι := X.aux_sym_254 (aux_sym_10991 R Prod.fst)

theorem aux_iff_lem_370 {X : M.Sub (ι × Unit)} {x} :
    x ∈ (aux_decl_44 X).1 ↔ (fun p : ι × Unit => x p.1) ∈ X.1 := Sub.aux_iff_lem_777

private theorem aux_eq_lem_2202 (X : M.Sub (ι × Unit)) :
    aux_decl_44 X = X.map (aux_sym_10991 R fun i : ι => (i, ())) := by
  classical
  exact (Sub.eq_of_matrix_lem_882 ((aux_eq_lem_16193 _ _).trans aux_eq_lem_6557) ((aux_eq_lem_16193 _ _).trans aux_eq_lem_6557) _).symm

theorem aux_le_lem_1276 {X Y : M.Sub (ι × Unit)} (h : X ≤ Y) : aux_decl_44 X ≤ aux_decl_44 Y := Sub.aux_lem_427 _ h

theorem aux_eq_lem_215 (X Y : M.Sub (ι × Unit)) : aux_decl_44 (X ⊓ Y) = aux_decl_44 X ⊓ aux_decl_44 Y := Sub.eq_of_matrix_lem_9 _ _ _

theorem aux_eq_lem_281 (X Y : M.Sub (ι × Unit)) : aux_decl_44 (X ⊔ Y) = aux_decl_44 X ⊔ aux_decl_44 Y := by
  simp only [aux_eq_lem_2202, Sub.of_matrix_lem_4]

theorem aux_eq_lem_12965 (U : M.Sub Unit) : aux_decl_44 (U.aux_sym_6674 ι) = U.pow ι := by
  ext x
  simp only [aux_iff_lem_370, Sub.aux_iff_lem_1206, Sub.aux_lem_614]

theorem aux_eq_lem_13304 (S : M.Sub ι) : aux_decl_44 (S.aux_sym_254 (aux_sym_10991 R fun i => (i, ()))) = S := by
  ext
  exact aux_iff_lem_370.trans Sub.aux_iff_lem_777

private theorem eq_of_matrix_lem_910 {W : Type u} [AddCommGroup W] [Module R W] (t : Matrix κ ι R)
    (x : ι → W) : aux_sym_47 W (aux_sym_2441 Unit t) (fun p : ι × Unit => x p.1) = fun p => aux_sym_47 W t x p.1 :=
  funext fun p => eq_of_matrix_lem_499 t _ p.1 p.2

theorem eq_of_matrix_lem_883 (t : Matrix κ ι R) (X : M.Sub (κ × Unit)) :
    aux_decl_44 (X.aux_sym_254 (aux_sym_2441 Unit t)) = (aux_decl_44 X).aux_sym_254 t := by
  ext x
  simp only [aux_iff_lem_370, Sub.iff_of_matrix_lem, eq_of_matrix_lem_910]

theorem eq_of_matrix_lem_3 (t : Matrix κ ι R) (X : M.Sub (ι × Unit)) :
    aux_decl_44 (X.map (aux_sym_2441 Unit t)) = (aux_decl_44 X).map t := by
  ext y
  simp only [aux_iff_lem_370, Sub.aux_sym_206]
  refine ⟨fun ⟨x, hx, hxy⟩ => ?_, ?_⟩
  · exact ⟨fun i => x (i, ()), hx,
      funext fun k => (eq_of_matrix_lem_499 t x k ()).symm.trans (congrFun hxy (k, ()))⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, eq_of_matrix_lem_910 t z⟩
end aux_sym_788

section h_step_37960
open aux_sym_3844
variable {M : aux_sym_3844.{u} R}

theorem sum_eq_lem_324 (Y : J → M.Sub ι) : aux_sym_6360 (M := M) (aux_sym_7739 Y) = ∑ j, aux_sym_6360 (Y j) :=
  (aux_eq_lem_7229 (M := M) ((Equiv.refl ι).prodCongr (Equiv.punitProd J)).symm _).trans (sum_eq_lem_443 Y)

theorem aux_lem_17050 (X : M.Sub (ι × Unit)) : aux_sym_6360 (M := M) (aux_decl_44 X) = aux_sym_6360 X :=
  aux_eq_lem_7229 (M := M) (Equiv.prodPUnit ι) X

variable {A B : M.Sub κ} {hBA : B ≤ A} {h : M.rel A B ≠ ∞}
theorem aux_le_lem_6062 (S : (M.toAuxStruct328.aux_sym_273 A B hBA h).Sub ι) : B.aux_sym_6674 ι ≤ AuxStruct328.lift S :=
  AuxStruct328.aux_eq_lem_192.ge.trans (AuxStruct328.aux_lem_239.2 bot_le)

theorem aux_le_lem_5438 (S : (M.toAuxStruct328.aux_sym_273 A B hBA h).Sub ι) : AuxStruct328.lift S ≤ A.aux_sym_6674 ι :=
  (AuxStruct328.aux_lem_239.2 le_top).trans AuxStruct328.aux_lem_232.le

theorem aux_lem_116 (t : Matrix J ι R) (S : (M.toAuxStruct328.aux_sym_273 A B hBA h).Sub ι) :
    AuxStruct328.lift (S.map t : (M.toAuxStruct328.aux_sym_273 A B hBA h).Sub J) =
      (AuxStruct328.lift S).map (aux_sym_2441 κ t) ⊔ B.aux_sym_6674 J :=
  AuxStruct328.aux_lem_116 t S

theorem of_matrix_lem_263 (t : Matrix J ι R) (S : (M.toAuxStruct328.aux_sym_273 A B hBA h).Sub J) :
    AuxStruct328.lift (S.aux_sym_254 t : (M.toAuxStruct328.aux_sym_273 A B hBA h).Sub ι) =
      (AuxStruct328.lift S).aux_sym_254 (aux_sym_2441 κ t) ⊓ A.aux_sym_6674 ι :=
  AuxStruct328.of_matrix_lem_263 t S

theorem aux_eq_lem_8880 (S : (M.toAuxStruct328.aux_sym_273 A B hBA h).Sub ι) :
    aux_sym_6360 S = aux_sym_6360 (M := M) (AuxStruct328.lift S) - aux_sym_6360 (M := M) (B.aux_sym_6674 ι) := by
  rw [AuxStruct328.aux_eq_lem_4686, aux_eq_lem_7888 (aux_le_lem_6062 S)]
end h_step_37960
end AuxNs1952

end aux_sym_4249
