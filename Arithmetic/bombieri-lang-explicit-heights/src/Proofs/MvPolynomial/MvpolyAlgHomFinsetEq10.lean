import Proofs.NumberField.NumberFieldMvpolyMatrix101

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs952

open MvPolynomial

namespace AuxNs1910

variable {F τ : Type} [Field F]

theorem eval_sum_eq_lem_16 {Λ : Set τ} (s : AuxNs134 F Λ) (z : τ → F) {q : ℕ} (y : Fin q → τ → F) (b : τ)
    (a : Fin s.N) (t : Fin q → F) :
    eval t (aux_sym_6468 s z y b a) = s.aux_sym_42 a b z (fun l => ∑ j, t j * y j l) := by
  classical
  unfold aux_sym_6468 AuxNs134.aux_sym_42
  rw [← coe_aeval_eq_eval]
  change aeval t (aeval _ _) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f (s.σ (a, b))) (funext fun i => ?_)
  cases i with
  | inl l => simp
  | inr l =>
    by_cases h : l ∈ Λ
    · simp [h, div_eq_mul_inv, mul_comm]
    · simp [h, mul_comm]

theorem sum_lem_167 {ι : Type} [Fintype τ] (ρ : ι → MvPolynomial τ F) (z : τ → F) {q : ℕ} (y : Fin q → τ → F)
    (hy : ∀ j, AuxNs410 ρ z (y j)) (t : Fin q → F) : AuxNs410 ρ z (fun l => ∑ j, t j * y j l) := by
  intro i
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum, hy j i, mul_zero]

end AuxNs1910

open AuxNs1910 in
theorem aux_lem_16646 : AuxNs1910 := by
  intro F ι τ _ _ _ Λ ρ s z q y hs hy b b' a
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  apply MvPolynomial.funext
  intro t
  simp only [map_mul, map_pow, eval_C, eval_sum_eq_lem_16]
  exact hs.glue _ (sum_lem_167 ρ z y hy t) a b b'

end aux_sym_5167.AuxNs409.AuxNs952
