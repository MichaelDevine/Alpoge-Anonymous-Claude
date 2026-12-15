import Proofs.AbelianHeights.MatrixLinearNs320Sum378

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320

open MvPolynomial

namespace PolynomialRingsNs604

variable {F τ : Type} [Field F]

theorem sum_eq_lem_2032 {Λ : Set τ} (s : WittSubspaceNs30 F Λ) (z : τ → F) {q : ℕ} (y : Fin q → τ → F) (b : τ)
    (a : Fin s.N) (t : Fin q → F) :
    eval t (sumDef_378 s z y b a) = s.value_2 a b z (fun l => ∑ j, t j * y j l) := by
  classical
  unfold sumDef_378 WittSubspaceNs30.value_2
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

theorem sum_prop_lem_80 {ι : Type} [Fintype τ] (ρ : ι → MvPolynomial τ F) (z : τ → F) {q : ℕ} (y : Fin q → τ → F)
    (hy : ∀ j, ConvexMeasureConeNs6 ρ z (y j)) (t : Fin q → F) : ConvexMeasureConeNs6 ρ z (fun l => ∑ j, t j * y j l) := by
  intro i
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum, hy j i, mul_zero]

end PolynomialRingsNs604

open PolynomialRingsNs604 in
theorem polynomial_rings_eq_lem_3718 : PolynomialRingsNs604 := by
  intro F ι τ _ _ _ Λ ρ s z q y hs hy b b' a
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  apply MvPolynomial.funext
  intro t
  simp only [map_mul, map_pow, eval_C, sum_eq_lem_2032]
  exact hs.glue _ (sum_prop_lem_80 ρ z y hy t) a b b'

end Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320
