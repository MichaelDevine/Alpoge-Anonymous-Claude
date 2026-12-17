module
public import Proofs.Matrix.MatrixIdealEnnreal2
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3
public import Proofs.Convex.ConvexMatrixTendstoMem2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem le_of_matrix_lem_151 (t : Matrix κ' κ O) (c : O) (N : ℕ) :
    matrixDef_296 T ω t (matrixDef_268 T ω c (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 N (T.o.pow (κ × D))) ≤
      matrixDef_268 T ω c (T.o.pow (κ' × D)) ⊔ T.aux_sym_9569 N (T.o.pow (κ' × D)) := by
  classical
  have h_step_10594 : T.o.pow (κ × D) ∈ T.C (κ × D) := aux_sym_223.aux_mem_lem_2553
  have h_step_622 : T.o.pow (κ' × D) ∈ T.C (κ' × D) := aux_sym_223.aux_mem_lem_2553
  have hmo : (T.o.pow (κ × D)).map (aux_decl_305 ω t) ≤ T.o.pow (κ' × D) := AuxNs227.le_of_matrix_lem_27 _ le_rfl
  simp only [matrixDef_268, matrixDef_296]
  rw [AuxStruct26.Sub.of_matrix_lem_4]
  refine sup_le_sup ?_ ?_
  · have e : aux_decl_305 ω t * aux_decl_305 ω (c • (1 : Matrix κ κ O)) = aux_decl_305 ω (c • (1 : Matrix κ' κ' O)) * aux_decl_305 ω t := by
      rw [← aux_lem_30819, ← aux_lem_30819, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
    rw [AuxStruct26.Sub.aux_eq_lem_195, e, ← AuxStruct26.Sub.aux_eq_lem_195]
    exact AuxStruct26.Sub.aux_lem_91 _ hmo
  · rw [← aux_sym_223.aux_sym_10593 _ _ h_step_10594]
    exact (aux_sym_223.aux_sym_4375 _ (T.matrix_fld_28 _ _ h_step_10594) h_step_622).2 hmo

theorem le_of_matrix_lem_106 {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u) (t : Matrix κ' κ O) :
    matrixDef_296 T ω t (u κ) ≤ u κ' := by
  have h_step_38457 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine aux_sym_223.aux_le_lem_7928 (T.matrix_fld_28 _ _ h_step_38457) (hu κ').1 fun n => ?_
  simp only [aux_sym_223.aux_sym_3054]
  rw [(hu κ').2 n]
  calc matrixDef_296 T ω t (u κ) ≤ matrixDef_296 T ω t (u κ ⊔ T.aux_sym_9569 n (T.o.pow (κ × D))) :=
        AuxStruct26.Sub.aux_lem_91 _ le_sup_left
    _ = matrixDef_296 T ω t (matrixDef_268 T ω (ε n) (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 n (T.o.pow (κ × D))) := by
        rw [(hu κ).2 n]
    _ ≤ _ := le_of_matrix_lem_151 T ω t (ε n) n

theorem aux_eq_lem_11694 {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u) {Γ : Type} [Group Γ]
    (a : T.AuxStruct247 Γ) (g : Γ) : a.app g (u κ) = u κ := by
  have h_step_10594 : T.o.pow (κ × D) ∈ T.C (κ × D) := aux_sym_223.aux_mem_lem_2553
  have h_step_38457 : u κ ∈ T.C (κ × D) := (hu κ).1
  have h_step_32002 : a.app g (u κ) ∈ T.C (κ × D) := a.mem g _ h_step_38457
  have h_step_3053 : ∀ n : ℕ, T.aux_sym_3054 n (a.app g (u κ)) = T.aux_sym_3054 n (u κ) := by
    intro n
    have h_step_20161 : T.aux_sym_9569 n (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.aux_sym_7336 _ _ h_step_10594
    have hsC : matrixDef_268 T ω (ε n) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.matrix_fld_28 _ _ h_step_10594
    simp only [aux_sym_223.aux_sym_3054]
    calc a.app g (u κ) ⊔ T.aux_sym_9569 n (T.o.pow (κ × D)) = a.app g (u κ ⊔ T.aux_sym_9569 n (T.o.pow (κ × D))) := by
          rw [a.sup g _ h_step_38457 _ h_step_20161, a.aux_eq_lem_2090]
      _ = a.app g (matrixDef_268 T ω (ε n) (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 n (T.o.pow (κ × D))) := by
          rw [(hu κ).2 n]
      _ = matrixDef_268 T ω (ε n) (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 n (T.o.pow (κ × D)) := by
          rw [a.sup g _ hsC _ h_step_20161, a.aux_eq_lem_2090]
          congr 1
          simp only [matrixDef_268, matrixDef_296]
          rw [a.map g _ _ h_step_10594, a.o g]
      _ = u κ ⊔ T.aux_sym_9569 n (T.o.pow (κ × D)) := ((hu κ).2 n).symm
  exact le_antisymm (aux_sym_223.aux_le_lem_7928 h_step_32002 h_step_38457 fun n => (h_step_3053 n).symm ▸ le_sup_left)
    (aux_sym_223.aux_le_lem_7928 h_step_38457 h_step_32002 fun n => (h_step_3053 n) ▸ le_sup_left)

end aux_sym_9833.Field
