module

public import Proofs.Measure.MeasureMatrixTendsto2
public import Proofs.Matrix.MatrixEnnrealEqZero
public import Proofs.Matrix.MatrixEnnrealNnrealEq2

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
theorem eq_of_matrix_lem_499 {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} [Fintype μ] (t : Matrix κ ι R)
    (x : ι × μ → W) (k : κ) (m : μ) : aux_sym_47 W (aux_sym_2441 μ t) x (k, m) = aux_sym_47 W t (fun i => x (i, m)) k := by
  classical
  simp [aux_sym_2441, aux_sym_9294, Fintype.sum_prod_type, Matrix.one_apply]

section aux_sym_788
variable {M N : AuxStruct26.{u} R}
def aux_sym_7739 (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.aux_decl_151 Y).aux_sym_254 (aux_sym_10991 R fun p : ι × J => (p.1, (), p.2))

theorem aux_iff_lem_1243 {Y : J → M.Sub ι} {x} : x ∈ (aux_sym_7739 Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  aux_iff_lem_777.trans aux_sym_46

theorem aux_le_lem_9841 {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : aux_sym_7739 Y ≤ aux_sym_7739 Z := aux_lem_427 _ (aux_le_lem_84 h)

theorem aux_eq_lem_5223 (Y Z : J → M.Sub ι) : aux_sym_7739 (fun j => Y j ⊓ Z j) = aux_sym_7739 Y ⊓ aux_sym_7739 Z := by
  rw [aux_sym_7739, aux_eq_lem_2226, Sub.eq_of_matrix_lem_9, aux_sym_7739, aux_sym_7739]

theorem aux_eq_lem_7472 (Y Z : J → M.Sub ι) : aux_sym_7739 (fun j => Y j ⊔ Z j) = aux_sym_7739 Y ⊔ aux_sym_7739 Z := by
  refine le_antisymm (fun x hx => ?_) (sup_le (aux_le_lem_9841 fun _ => le_sup_left) (aux_le_lem_9841 fun _ => le_sup_right))
  choose a ha b hb e using fun j => aux_iff_lem_4.1 (aux_iff_lem_1243.1 hx j)
  exact aux_iff_lem_4.2 ⟨fun p => a p.2.2 p.1, aux_iff_lem_1243.2 ha, fun p => b p.2.2 p.1, aux_iff_lem_1243.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem aux_eq_lem_14673 (U : J → M.Sub Unit) : (Sub.aux_decl_151 U).aux_sym_6674 ι = aux_sym_7739 fun j => (U j).pow ι :=
  aux_eq_lem_16641 fun x => by
    simp only [aux_iff_lem_1206, aux_iff_lem_1243, aux_lem_614]
    exact (forall_congr' fun _ => Sub.aux_sym_46).trans forall_comm

theorem of_matrix_lem_12 (t : Matrix κ ι R) (Y : J → M.Sub κ) : aux_sym_7739 (fun j => (Y j).aux_sym_254 t) =
    (aux_sym_7739 Y).aux_sym_254 (aux_sym_2441 (Unit × J) t) :=
  aux_eq_lem_16641 fun x => by simp only [aux_iff_lem_1243, Sub.iff_of_matrix_lem, eq_of_matrix_lem_499]

theorem of_matrix_lem_213 (t : Matrix κ ι R) (Y : J → M.Sub ι) : aux_sym_7739 (fun j => (Y j).map t) =
    (aux_sym_7739 Y).map (aux_sym_2441 (Unit × J) t) := by
  refine aux_eq_lem_16641 fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx e using fun j => Sub.aux_sym_206.1 (aux_iff_lem_1243.1 hy j)
    refine ⟨fun p => x p.2.2 p.1, aux_iff_lem_1243.2 hx, funext fun p => ?_⟩
    exact (eq_of_matrix_lem_499 t (fun p : ι × Unit × J => x p.2.2 p.1) p.1 p.2).trans (congrFun (e p.2.2) p.1)
  · rintro ⟨x, hx, rfl⟩
    exact aux_iff_lem_1243.2 fun j => ⟨_, aux_iff_lem_1243.1 hx j, funext fun k => (eq_of_matrix_lem_499 t x k ((), j)).symm⟩

theorem aux_eq_lem_2969 (φ : M.Hom N) (Y : J → M.Sub ι) : φ.app _ (aux_sym_7739 Y) = aux_sym_7739 fun j => φ.app ι (Y j) := by
  rw [aux_sym_7739, φ.matrix_fld_24, φ.aux_eq_lem_11568, aux_sym_7739]

def aux_decl_44 (X : M.Sub (ι × Unit)) : M.Sub ι := X.aux_sym_254 (aux_sym_10991 R Prod.fst)

theorem aux_iff_lem_370 {X : M.Sub (ι × Unit)} {x} : x ∈ (aux_decl_44 X).1 ↔ (fun p : ι × Unit => x p.1) ∈ X.1 := aux_iff_lem_777

theorem aux_le_lem_1276 {X Y : M.Sub (ι × Unit)} (h : X ≤ Y) : aux_decl_44 X ≤ aux_decl_44 Y := aux_lem_427 _ h

theorem aux_eq_lem_215 (X Y : M.Sub (ι × Unit)) : aux_decl_44 (X ⊓ Y) = aux_decl_44 X ⊓ aux_decl_44 Y := Sub.eq_of_matrix_lem_9 _ X Y

theorem aux_eq_lem_281 (X Y : M.Sub (ι × Unit)) : aux_decl_44 (X ⊔ Y) = aux_decl_44 X ⊔ aux_decl_44 Y := by
  refine le_antisymm (fun x hx => ?_) (sup_le (aux_le_lem_1276 le_sup_left) (aux_le_lem_1276 le_sup_right))
  obtain ⟨a, ha, b, hb, e⟩ := aux_iff_lem_4.1 (aux_iff_lem_370.1 hx)
  exact aux_iff_lem_4.2 ⟨fun i => a (i, ()), aux_iff_lem_370.2 ha, fun i => b (i, ()), aux_iff_lem_370.2 hb,
    funext fun i => congrFun e (i, ())⟩

theorem aux_eq_lem_12965 (U : M.Sub Unit) : aux_decl_44 (U.aux_sym_6674 ι) = U.pow ι :=
  aux_eq_lem_16641 fun x => by simp only [aux_iff_lem_370, aux_iff_lem_1206, aux_lem_614]

theorem aux_eq_lem_13304 (S : M.Sub ι) : aux_decl_44 (S.aux_sym_254 (aux_sym_10991 R fun i => (i, ()))) = S :=
  aux_eq_lem_16641 fun _ => aux_iff_lem_370.trans aux_iff_lem_777

theorem eq_of_matrix_lem_883 (t : Matrix κ ι R) (X : M.Sub (κ × Unit)) :
    aux_decl_44 (X.aux_sym_254 (aux_sym_2441 Unit t)) = (aux_decl_44 X).aux_sym_254 t :=
  aux_eq_lem_16641 fun x => by
    rw [aux_iff_lem_370, Sub.iff_of_matrix_lem, Sub.iff_of_matrix_lem, aux_iff_lem_370]
    exact iff_of_eq (congrArg (· ∈ X.1) (funext fun p => eq_of_matrix_lem_499 t _ p.1 p.2))

theorem eq_of_matrix_lem_3 (t : Matrix κ ι R) (X : M.Sub (ι × Unit)) :
    aux_decl_44 (X.map (aux_sym_2441 Unit t)) = (aux_decl_44 X).map t := by
  refine aux_eq_lem_16641 fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := Sub.aux_sym_206.1 (aux_iff_lem_370.1 hy)
    exact ⟨fun i => x (i, ()), aux_iff_lem_370.2 hx, funext fun k => (eq_of_matrix_lem_499 t x k ()).symm.trans (congrFun e (k, ()))⟩
  · rintro ⟨x, hx, rfl⟩
    exact aux_iff_lem_370.2 ⟨_, aux_iff_lem_370.1 hx, funext fun p => eq_of_matrix_lem_499 t _ p.1 p.2⟩
end aux_sym_788

section h_step_37960
open aux_sym_3844
variable {M : aux_sym_3844.{u} R}

theorem sum_eq_lem_324 (Y : J → M.Sub ι) : aux_sym_6360 (M := M) (aux_sym_7739 Y) = ∑ j, aux_sym_6360 (Y j) :=
  (aux_eq_lem_7229 ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) _).trans (sum_eq_lem_443 Y)

theorem aux_lem_17050 (X : M.Sub (ι × Unit)) : aux_sym_6360 (M := M) (aux_decl_44 X) = aux_sym_6360 X := aux_eq_lem_7229 (Equiv.prodPUnit ι) X

variable {A B : M.Sub κ} {hBA : B ≤ A} {h : M.rel A B ≠ ∞}
theorem aux_le_lem_6062 (S : (M.toAuxStruct328.aux_sym_273 A B hBA h).Sub ι) : B.aux_sym_6674 ι ≤ AuxStruct328.lift S :=
  AuxStruct328.aux_eq_lem_192.symm.trans_le (AuxStruct328.aux_lem_239.2 bot_le)

theorem aux_le_lem_5438 (S : (M.toAuxStruct328.aux_sym_273 A B hBA h).Sub ι) : AuxStruct328.lift S ≤ A.aux_sym_6674 ι :=
  (AuxStruct328.aux_lem_239.2 le_top).trans_eq AuxStruct328.aux_lem_232

theorem aux_lem_116 (t : Matrix J ι R) (S : (M.toAuxStruct328.aux_sym_273 A B hBA h).Sub ι) :
    AuxStruct328.lift (S.map t : (M.toAuxStruct328.aux_sym_273 A B hBA h).Sub J) = (AuxStruct328.lift S).map (aux_sym_2441 κ t) ⊔ B.aux_sym_6674 J := AuxStruct328.aux_lem_116 t S

theorem of_matrix_lem_263 (t : Matrix J ι R) (S : (M.toAuxStruct328.aux_sym_273 A B hBA h).Sub J) :
    AuxStruct328.lift (S.aux_sym_254 t : (M.toAuxStruct328.aux_sym_273 A B hBA h).Sub ι) = (AuxStruct328.lift S).aux_sym_254 (aux_sym_2441 κ t) ⊓ A.aux_sym_6674 ι :=
  AuxStruct328.of_matrix_lem_263 t S

theorem aux_eq_lem_8880 (S : (M.toAuxStruct328.aux_sym_273 A B hBA h).Sub ι) :
    aux_sym_6360 S = aux_sym_6360 (M := M) (AuxStruct328.lift S) - aux_sym_6360 (M := M) (B.aux_sym_6674 ι) :=
  (AuxStruct328.aux_eq_lem_4686 S).trans (aux_eq_lem_7888 (aux_le_lem_6062 S))
end h_step_37960
end AuxNs1952

end aux_sym_4249
