import Proofs.NumberField.NumberFieldPlaceMatrix6

open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module

variable {A : aux_sym_279} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : AuxNs4244 A F}
namespace AuxNs4244

private theorem le_of_matrix_lem_63 (B : AuxNs4244 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) {S S' : (B.pl ℓ).T.toAuxStruct26.Sub ι} (h : S ≤ S') : B.op ℓ t S ≤ B.op ℓ t S' := by
  have := B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private theorem matrix_eq_lem_186 (B : AuxNs4244 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : (B.pl ℓ).T.toAuxStruct26.Sub ι) : B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥ := by
  have h := B.matrix_fld_17 ℓ (0 : Matrix κ ι ℤ) S
  rw [AuxStruct26.Sub.matrix_eq_lem_244] at h
  simpa [aux_sym_9362] using h

private theorem sum_le_of_matrix_finset_lem_3 (B : AuxNs4244 A F) (ℓ : Nat.Primes) {ι κ α : Type} [Fintype ι] [Fintype κ]
    (s : Finset α) (f : α → Matrix κ ι (𝓞 F)) (S : (B.pl ℓ).T.toAuxStruct26.Sub ι) :
    B.op ℓ (∑ x ∈ s, f x) S ≤ s.sup fun x => B.op ℓ (f x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrix_eq_lem_186]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (B.op_add ℓ _ _ S).trans (sup_le_sup_left ih _)

omit [NumberField F] in
private theorem matrix_eq_lem_154 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : κ) (i : ι) (a : 𝓞 F) :
    Matrix.single k i a = aux_sym_9362 (𝓞 F) (matrixDef_26 ℤ fun _ : Unit => k).transpose *
      ((Matrix.of fun _ _ : Unit => a) * aux_sym_9362 (𝓞 F) (matrixDef_26 ℤ fun _ : Unit => i)) := by
  ext k' i'
  by_cases hk : k' = k <;> by_cases hi : i' = i <;>
    simp [Matrix.mul_apply, matrixDef_26, aux_sym_9362, hk, hi, @eq_comm _ k k', @eq_comm _ i i']

theorem le_of_matrix_lem_71 (B : AuxNs4244 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    (n : B.X ℓ) (hn : B.aux_decl_355 ℓ n) : B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ := by
  classical
  rw [Matrix.matrix_eq_sum_single t]
  refine (sum_le_of_matrix_finset_lem_3 B ℓ _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (sum_le_of_matrix_finset_lem_3 B ℓ _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [matrix_eq_lem_154, B.op_mul, B.op_mul, B.matrix_fld_17, B.matrix_fld_17]
  have aux_sym_10077 : (n.pt.1.pow ι).map (matrixDef_26 ℤ fun _ : Unit => i) ≤ n.pt.1 := by
    simpa [AuxStruct26.Sub.aux_eq_lem_16223] using AuxStruct26.Sub.le_of_matrix_lem_94 (matrixDef_26 ℤ fun _ : Unit => i) n.pt.1
  have aux_sym_9897 := (le_of_matrix_lem_63 B ℓ _ aux_sym_10077).trans (hn (t k i))
  refine (AuxStruct26.Sub.aux_lem_91 _ aux_sym_9897).trans ?_
  simpa [AuxStruct26.Sub.aux_eq_lem_16223] using AuxStruct26.Sub.le_of_matrix_lem_94 (matrixDef_26 ℤ fun _ : Unit => k).transpose (n.pt.1.pow Unit)

end AuxNs4244

end aux_sym_5167.aux_sym_10058
