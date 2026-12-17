module

public import Proofs.Matrix.MatrixSubmoduleEnnrealEq13
public import Proofs.Measure.MeasureIntegrableIntegralEq80
public import Proofs.Convex.ConvexMatrixTendstoMem2
public import Proofs.General.EnnrealEq2
public import Proofs.Matrix.MatrixSubmoduleRingHom6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_1256

theorem matrix_eq_lem_229 (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] :
    aux_sym_9362 K (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols (1 : Matrix ι ι K) (1 : Matrix ι ι K) := by
  ext i j
  rcases j with j | j <;> simp [aux_sym_9362, Matrix.one_apply] <;> split_ifs <;> simp

theorem aux_eq_lem_9554 (A : aux_sym_279) (P : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] (S S' : A.M.Sub ι) :
    aux_sym_3844.aux_sym_6360 (M := (A.res P).M) (A.red P S ⊔ A.red P S') = (A.pl P).T.aux_sym_332 (A.aux_sym_2528 P S ⊔ A.aux_sym_2528 P S') := by
  have h := eq_of_matrix_lem_392 P (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) (S.aux_sym_6126 S')
  rw [A.aux_sym_1430, A.fld_2377, matrix_eq_lem_229, AuxStruct26.Sub.matrix_eq_lem_72, AuxStruct26.Sub.matrix_eq_lem_72,
    AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_78] at h
  exact h

theorem aux_lem_16743 (A : aux_sym_279) : auxDef_10404 A := by
  classical
  intro P ι _ S S'
  have hX := A.fld_288 P S
  have hY := A.fld_288 P S'
  have h_step_51372 : A.aux_sym_2528 P S ≤ (A.pl P).T.o.pow ι := hX.1.2.1
  have h_step_21084 : A.aux_sym_2528 P S' ≤ (A.pl P).T.o.pow ι := hY.1.2.1
  have aux_sym_6232 := AuxNs227.aux_ne_lem_109 h_step_51372 zero_le_one
  have aux_sym_4598 := AuxNs227.aux_ne_lem_109 h_step_21084 zero_le_one
  have h_step_41807 := AuxNs227.aux_ne_lem_109 (sup_le h_step_51372 h_step_21084) zero_le_one
  have hm := (A.pl P).T.aux_eq_lem_11512 (A := (A.pl P).T.aux_sym_3054 1 (A.aux_sym_2528 P S))
    (a := (A.pl P).T.aux_sym_9569 1 ((A.pl P).T.o.pow ι)) (B := (A.pl P).T.aux_sym_3054 1 (A.aux_sym_2528 P S'))
    (b := (A.pl P).T.aux_sym_9569 1 ((A.pl P).T.o.pow ι)) le_sup_right le_sup_right
  have hj : (A.pl P).T.aux_sym_3054 1 (A.aux_sym_2528 P S) ⊔ (A.pl P).T.aux_sym_3054 1 (A.aux_sym_2528 P S') =
      (A.aux_sym_2528 P S ⊔ A.aux_sym_2528 P S') ⊔ (A.pl P).T.aux_sym_9569 1 ((A.pl P).T.o.pow ι) := by
    simp only [aux_sym_223.aux_sym_3054]
    rw [sup_sup_sup_comm, sup_idem]
  rw [sup_idem, inf_idem, hj] at hm
  simp only [aux_sym_223.aux_sym_3054, AuxStruct318.aux_eq_lem_15046] at hm
  have aux_sym_6060 : (A.pl P).T.rel ((A.pl P).T.aux_sym_3054 1 (A.aux_sym_2528 P S) ⊓ (A.pl P).T.aux_sym_3054 1 (A.aux_sym_2528 P S'))
      ((A.pl P).T.aux_sym_9569 1 ((A.pl P).T.o.pow ι)) ≠ ⊤ := by
    intro htop
    simp only [aux_sym_223.aux_sym_3054] at htop
    rw [htop, add_top] at hm
    exact ENNReal.add_ne_top.2 ⟨aux_sym_6232, aux_sym_4598⟩ hm
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add aux_sym_6232 aux_sym_4598, ENNReal.toReal_add h_step_41807 (by simpa only [aux_sym_223.aux_sym_3054] using aux_sym_6060)] at hr
  have hl := aux_sym_3844.aux_eq_lem_14465 (M := (A.res P).M) (A.red P S) (A.red P S')
  rw [aux_eq_lem_9554 A P S S', A.aux_sym_9838, A.aux_sym_9838] at hl
  simp only [aux_sym_223.aux_sym_332, aux_sym_223.aux_sym_3054] at hX hY hl ⊢
  linarith [hX.2, hY.2]

theorem aux_lem_28721 (A : aux_sym_279) : AuxNs943 A :=
  aux_lem_21230 (aux_lem_16743 A)

end aux_sym_9833
