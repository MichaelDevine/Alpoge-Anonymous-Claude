module
public import Proofs.Matrix.MatrixIdealRingHomDefs
public import Proofs.Matrix.MatrixSubmoduleIdealEq2
public import Proofs.Measure.MeasureMatrixTendstoMem3

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs281
open aux_sym_4249
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem le_of_matrix_lem_137 {c : O} (hc : c ≠ 0) {t t' : Matrix κ ι O} (h : ∀ k i, c ∣ t k i - t' k i)
    {Y : B.T.Sub ι} (hY : Y ∈ B.T.C ι) (h_step_21084 : Y ≤ B.T.o.pow ι) :
    B.aux_decl_385 t Y ≤ B.aux_decl_385 t' Y ⊔ B.T.aux_sym_9569 (B.val c) (B.T.o.pow κ) := by
  classical
  choose r hr using h
  have ht : t = t' + (c • (1 : Matrix κ κ O)) * Matrix.of r := by
    ext k i
    have := hr k i
    simp only [Matrix.add_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    linear_combination this
  have h_step_27499 : B.aux_decl_385 (Matrix.of r) Y ∈ B.T.C κ := B.matrix_fld_21 (Matrix.of r) Y hY
  have hro : B.aux_decl_385 (Matrix.of r) Y ≤ B.T.o.pow κ :=
    ((B.of_matrix_lem_375 (Matrix.of r)).monotone_l h_step_21084).trans (B.matrix_fld_23 (Matrix.of r))
  have h_step_38512 : B.aux_decl_385 ((c • (1 : Matrix κ κ O)) * Matrix.of r) Y =
      B.T.aux_sym_9569 (B.val c) (B.aux_decl_385 (Matrix.of r) Y) := by
    rw [← B.eq_of_matrix_lem_531]
    exact B.scalar c hc _ h_step_27499
  rw [ht]
  refine (B.le_of_matrix_lem_13 _ _ Y).trans (sup_le_sup_left ?_ _)
  rw [h_step_38512]
  exact (aux_sym_4249.aux_sym_223.aux_sym_4375 (T := B.T) _ h_step_27499 aux_sym_4249.aux_sym_223.aux_mem_lem_2553).2 hro

end aux_sym_9833.Field.AuxNs281
