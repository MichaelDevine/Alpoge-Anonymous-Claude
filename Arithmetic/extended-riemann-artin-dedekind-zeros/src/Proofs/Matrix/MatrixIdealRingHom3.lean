module
public import Proofs.Matrix.MatrixIdealRingHomDefs
public import Proofs.Matrix.MatrixIdealEnnrealEq
public import Proofs.Convex.ConvexMatrixTendstoMem2
public import Proofs.General.EnnrealEq2
public import Proofs.Matrix.MatrixSubmoduleRingHom6

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs281
open aux_sym_4249
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}

theorem matrix_of_ring_hom_lem_4 {O K : Type} [CommRing O] [CommRing K] (f : O →+* K) (κ : Type) [DecidableEq κ] :
    (toAuxStruct4 (Matrix.fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ)) : Matrix κ (κ ⊕ κ) O).map f =
      Matrix.fromCols (1 : Matrix κ κ K) (1 : Matrix κ κ K) := by
  ext i j
  rcases j with j | j <;> simp [Matrix.one_apply]

theorem aux_eq_lem_9554 (Z : aux_sym_5890 B ι R) {κ : Type} [Fintype κ] [DecidableEq κ] (S S' : M.Sub κ) :
    aux_sym_3844.aux_sym_6360 (M := R) (Z.red S ⊔ Z.red S') = B.T.aux_sym_332 (B.aux_sym_2528 S ⊔ B.aux_sym_2528 S') := by
  have h := Z.matrix_fld_26 (toAuxStruct4 (Matrix.fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ))) (S.aux_sym_6126 S')
  rw [Z.aux_sym_1430, B.fld_2377, B.eq_of_matrix_lem_361, matrix_of_ring_hom_lem_4, AuxStruct26.Sub.matrix_eq_lem_72, AuxStruct26.Sub.matrix_eq_lem_72,
    AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_78] at h
  exact h

theorem aux_lem_16743 (Z : aux_sym_5890 B ι R) {κ : Type} [Fintype κ] (S S' : M.Sub κ) :
    B.T.aux_sym_332 (B.T.aux_sym_3054 1 (B.aux_sym_2528 S) ⊓ B.T.aux_sym_3054 1 (B.aux_sym_2528 S')) = aux_sym_3844.aux_sym_6360 (M := R) (Z.red S ⊓ Z.red S') := by
  classical
  have hX := B.fld_288 S
  have hY := B.fld_288 S'
  have h_step_51372 : B.aux_sym_2528 S ≤ B.T.o.pow κ := hX.1.2.1
  have h_step_21084 : B.aux_sym_2528 S' ≤ B.T.o.pow κ := hY.1.2.1
  have aux_sym_6232 := AuxNs227.aux_ne_lem_109 h_step_51372 zero_le_one
  have aux_sym_4598 := AuxNs227.aux_ne_lem_109 h_step_21084 zero_le_one
  have h_step_41807 := AuxNs227.aux_ne_lem_109 (sup_le h_step_51372 h_step_21084) zero_le_one
  have hm := B.T.aux_eq_lem_11512 (A := B.T.aux_sym_3054 1 (B.aux_sym_2528 S)) (a := B.T.aux_sym_9569 1 (B.T.o.pow κ))
    (B := B.T.aux_sym_3054 1 (B.aux_sym_2528 S')) (b := B.T.aux_sym_9569 1 (B.T.o.pow κ)) le_sup_right le_sup_right
  have hj : B.T.aux_sym_3054 1 (B.aux_sym_2528 S) ⊔ B.T.aux_sym_3054 1 (B.aux_sym_2528 S') =
      (B.aux_sym_2528 S ⊔ B.aux_sym_2528 S') ⊔ B.T.aux_sym_9569 1 (B.T.o.pow κ) := by
    simp only [aux_sym_223.aux_sym_3054]
    rw [sup_sup_sup_comm, sup_idem]
  rw [sup_idem, inf_idem, hj] at hm
  simp only [aux_sym_223.aux_sym_3054, AuxStruct318.aux_eq_lem_15046] at hm
  have aux_sym_6060 : B.T.rel (B.T.aux_sym_3054 1 (B.aux_sym_2528 S) ⊓ B.T.aux_sym_3054 1 (B.aux_sym_2528 S')) (B.T.aux_sym_9569 1 (B.T.o.pow κ)) ≠ ⊤ := by
    intro htop
    simp only [aux_sym_223.aux_sym_3054] at htop
    rw [htop, add_top] at hm
    exact ENNReal.add_ne_top.2 ⟨aux_sym_6232, aux_sym_4598⟩ hm
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add aux_sym_6232 aux_sym_4598, ENNReal.toReal_add h_step_41807 (by simpa only [aux_sym_223.aux_sym_3054] using aux_sym_6060)] at hr
  have hl := aux_sym_3844.aux_eq_lem_14465 (M := R) (Z.red S) (Z.red S')
  rw [aux_eq_lem_9554 Z S S', Z.aux_sym_9838, Z.aux_sym_9838] at hl
  simp only [aux_sym_223.aux_sym_332, aux_sym_223.aux_sym_3054] at hX hY hl ⊢
  linarith [hX.2, hY.2]

end aux_sym_9833.Field.AuxNs281
