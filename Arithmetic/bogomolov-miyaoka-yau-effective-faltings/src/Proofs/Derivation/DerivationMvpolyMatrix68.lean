import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



namespace AuxNs6289

open MvPolynomial

variable {A : Type} [CommRing A] {n : ℕ}

def aux_sym_56 (f : Fin n → MvPolynomial (Fin (n + 1)) A) (j : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) A :=
  (-1) ^ (j : ℕ) * ((Matrix.of fun i k => pderiv k (Fin.cons (α := fun _ => _) 0 f i)).submatrix
    Fin.succ j.succAbove).det

def aux_sym_1508 (f : Fin n → MvPolynomial (Fin (n + 1)) A) :
    Derivation A (MvPolynomial (Fin (n + 1)) A) (MvPolynomial (Fin (n + 1)) A) :=
  ∑ j, aux_sym_56 f j • pderiv j

theorem sum_eq_lem_15 {ι : Type} (s : Finset ι)
    (D : ι → Derivation A (MvPolynomial (Fin (n + 1)) A) (MvPolynomial (Fin (n + 1)) A))
    (p : MvPolynomial (Fin (n + 1)) A) : (∑ i ∈ s, D i) p = ∑ i ∈ s, D i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem eq_of_mvpoly_lem_211 (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) :
    aux_sym_1508 f p = jacobianWith_2 f p := by
  rw [jacobianWith_2, Matrix.det_succ_row_zero]
  simp only [aux_sym_1508, sum_eq_lem_15, Derivation.smul_apply, smul_eq_mul,
    aux_sym_56, Matrix.of_apply, Fin.cons_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (Matrix.of fun i k => pderiv k (Fin.cons (α := fun _ => _) 0 f i)).submatrix
      Fin.succ j.succAbove =
      (Matrix.of fun i k => pderiv k (Fin.cons (α := fun _ => _) p f i)).submatrix
      Fin.succ j.succAbove := by
    ext i k
    simp [Fin.cons_succ]
  rw [this]
  ring

end AuxNs6289

theorem AuxNs6289 : auxDef_7011 := by
  intro _ A B _ _ _ n P
  classical
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := A) P.val) :=
    fun b => ⟨P.σ b, P.aeval_val_σ b⟩
  have hK : ∀ y ∈ Ideal.span (Set.range P.relation), MvPolynomial.aeval P.val y = 0 := by
    intro y hy
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val] at hy
    exact hy
  have h_step_26873 : ∀ x ∈ Ideal.span (Set.range P.relation),
      MvPolynomial.aeval P.val (AuxNs6289.aux_sym_1508 P.relation x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [AuxNs6289.eq_of_mvpoly_lem_211, jacobianWith_2,
        Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm]
      · simp
      · ext k
        simp
    | zero => simp
    | add y z _ _ ihy ihz => rw [map_add, map_add, ihy, ihz, add_zero]
    | smul a y hy ihy =>
      rw [smul_eq_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        ihy, hK y hy]
      simp
  have aux_sym_5181 : ∀ x, MvPolynomial.aeval P.val x = 0 →
      MvPolynomial.aeval P.val (AuxNs6289.aux_sym_1508 P.relation x) = 0 := by
    intro x hx
    refine h_step_26873 x ?_
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
    exact hx
  exact ⟨Derivation.liftOfSurjective hsurj aux_sym_5181, fun p => by
    rw [Derivation.liftOfSurjective_apply, AuxNs6289.eq_of_mvpoly_lem_211]⟩

end aux_sym_5167.AuxNs2369.AuxNs409
