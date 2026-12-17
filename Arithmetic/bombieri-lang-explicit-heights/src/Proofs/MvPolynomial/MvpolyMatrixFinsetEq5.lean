import Proofs.NumberField.NumberFieldMvpolyMatrix101

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs952

open MvPolynomial AuxNs3151.AuxNs963

private theorem aeval_eval_eq_lem_6 {F : Type} [CommRing F] {κ : Type} {q : ℕ} (t : Fin q → F)
    (f : κ → MvPolynomial (Fin q) F) (p : MvPolynomial κ F) :
    eval t (aeval f p) = aeval (fun v => eval t (f v)) p := by
  induction p using MvPolynomial.induction_on <;> simp_all

private theorem eval_lem_30 {F : Type} [CommRing F] {q : ℕ} (t : Fin q → F) (G : Matrix (Fin q) (Fin q) F)
    (p : MvPolynomial (Fin q) F) : eval t (subst G p) = eval (fun i => ∑ j, G i j * t j) p := by
  rw [subst, aeval_eval_eq_lem_6, ← coe_aeval_eq_eval]
  exact congrArg (fun f => aeval f p) (funext fun i => by simp)

open Classical in
private theorem eval_sum_eq_lem_16 {F τ : Type} [Field F] {Λ : Set τ} (s : AuxNs134 F Λ) (z : τ → F) {q : ℕ}
    (w : Fin q → τ → F) (b : τ) (a : Fin s.N) (t : Fin q → F) :
    eval t (aux_sym_6468 s z w b a) = s.aux_sym_42 a b z fun l => ∑ j, w j l * t j := by
  rw [aux_sym_6468, aeval_eval_eq_lem_6, AuxNs134.aux_sym_42]
  refine congrArg (fun f => aeval f (s.σ (a, b))) (funext fun v => ?_)
  rcases v with l | l
  · simp
  · by_cases hl : l ∈ Λ <;> simp [hl, div_eq_inv_mul, mul_comm]

private theorem eval_sum_eq_lem_3 {F : Type} [CommRing F] {κ : Type} {q : ℕ} (z : κ → F) (w : Fin q → κ → F)
    (p : κ × κ) (t : Fin q → F) :
    eval t (aux_sym_4174 z w p) = z p.1 * ∑ j, w j p.2 * t j - z p.2 * ∑ j, w j p.1 * t j := by
  simp [aux_sym_4174]

private theorem sum_lem_167 {F ι τ : Type} [Field F] [Fintype τ] {ρ : ι → MvPolynomial τ F} {z : τ → F} {q : ℕ}
    {y : Fin q → τ → F} (hy : ∀ j, AuxNs410 ρ z (y j)) (w : Fin q → F) :
    AuxNs410 ρ z fun l => ∑ k, y k l * w k := by
  intro i
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  calc ∑ l, y k l * w k * aeval z (pderiv l (ρ i)) = w k * ∑ l, y k l * aeval z (pderiv l (ρ i)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [hy k i, mul_zero]

private theorem matrix_sum_lem_4 {F : Type} [CommRing F] {κ : Type} {q : ℕ} (z : κ → F) (y : Fin q → κ → F)
    (G : Matrix (Fin q) (Fin q) F) (c t : Fin q → F) (l : κ) :
    ∑ j, (∑ k, G j k • y k + c j • z) l * t j =
      ∑ k, y k l * ∑ j, G.transpose k j * t j + (∑ j, c j * t j) * z l := by
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, Matrix.transpose_apply]
  rw [Finset.sum_comm (f := fun j k => G j k * y k l * t j)]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

theorem aux_lem_12749 : mvpolyMatrixSumDef_13 := by
  intro F ι τ _ _ _ Λ ρ s z q y G c b hs hy
  have : Infinite F := CharZero.infinite F
  refine ⟨fun a => MvPolynomial.funext fun t => ?_, fun p => MvPolynomial.funext fun t => ?_⟩
  · rw [eval_lem_30, eval_sum_eq_lem_16, eval_sum_eq_lem_16]
    have h_step_55675 : (fun l => ∑ j, (∑ k, G j k • y k + c j • z) l * t j) =
        (fun l => ∑ k, y k l * ∑ j, G.transpose k j * t j) + (∑ j, c j * t j) • z := by
      funext l
      rw [matrix_sum_lem_4]
      simp
    rw [h_step_55675]
    exact hs.aux_sym_931 _ (sum_lem_167 hy _) a b _
  · rw [eval_lem_30, eval_sum_eq_lem_3, eval_sum_eq_lem_3, matrix_sum_lem_4, matrix_sum_lem_4]
    ring

end aux_sym_5167.AuxNs409.AuxNs952
