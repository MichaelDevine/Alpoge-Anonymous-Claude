import Proofs.WittSubspace.RelativeFormCoreArithmeticModel

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField Module Arithmetic2.One

namespace WittSubspaceNs416

variable {k : Type} [Field k] {d s : ℕ}


theorem sum_eq_of_matrix_lem_122 (t : k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s) :
    t • (C * v) b = fun l => ∑ b', t * C b b' * v b' l := by
  funext l
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

theorem sum_eq_of_matrix_lem_84 {ι : Type} (C : Matrix (Fin s) (Fin s) k) (V : Matrix (Fin s) ι k) (x : ι → k) (b : Fin s)
    (l : ι) : (C * V) b l / x l = ∑ b', C b b' * (V b' l / x l) := by
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc]

variable [NumberField k] {F : Type} [Field F] [NumberField F] [Algebra k F]

theorem sum_eq_of_mvpoly_poly_lem_42 (t : Fin d → k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s)
    (f : MvPolynomial (Fin d) ℚ) :
    polynomialRingsDef_630 t ((C * v) b) f = ∑ b', C b b' * polynomialRingsDef_630 t (v b') f := by
  simp only [polynomialRingsDef_630, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem witt_subspace_prop_of_fin_place_lem {L : Type} [Field L] [NumberField L] [Algebra k L] (hB : ArtinGaloisNs406) (ψ : F →ₐ[k] L)
    (W : FinitePlace L) (w : FinitePlace k) (P : FinitePlace F) (m : ℕ) (hW : CoreArithmeticModelNs2 (algebraMap k L) W w)
    (hψ : ∀ z, W (ψ z) = P z ^ m) : LiesOver2 P w := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h0 := hψ 0
      simp [h] at h0
    · exact h
  obtain ⟨w', m', hm', hw'⟩ := (hB k F (algebraMap k F)).1 P
  have hU : CoreArithmeticModelNs2 (algebraMap k L) W w' := ⟨m' * m, Nat.mul_pos hm' hm, fun z => by
    rw [← AlgHom.commutes ψ z, hψ, hw', pow_mul]⟩
  rw [(hB k L (algebraMap k L)).2.1 W w w' hW hU]
  exact ⟨m', hm', hw'⟩

end WittSubspaceNs416

open WittSubspaceNs416 in
theorem witt_subspace_eq_lem_3294 : WittSubspaceNs416 := by
  intro h_step_hyp_27950 hB k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ IsLogPrimeEqPred W w P m C hG h_step_hyp_24002 hW hψ h_step_hyp_31524
  obtain ⟨-, -, -, -, h_step_hyp_40584, h_step_hyp_22306⟩ := hG
  have hentry : ∀ b a, P a (MatrixLinearNs108 x₀ ((C * v) b)) ≤ Real.exp (IsLogPrimeEqPred (P a)) * min (P a x₀) (P a (1 - x₀)) := by
    intro b a
    obtain ⟨c, hc, polynomial_rings_eq_lem_148⟩ := h_step_hyp_31524 b
    refine h_step_hyp_24002 (P a) w ((C * v) b) c e (witt_subspace_prop_of_fin_place_lem hB (ψ a) W w (P a) (m a) hW (hψ a)) (fun t => ?_) hc ?_
    · obtain ⟨γ, hγ⟩ := h_step_hyp_40584 fun b' => t * C b b'
      exact ⟨γ, by rwa [sum_eq_of_matrix_lem_122]⟩
    · intro f hf core_arithmetic_eq_zero_lem_46
      obtain ⟨l, hxl, hVl⟩ := h_step_hyp_22306 f hf core_arithmetic_eq_zero_lem_46
      have h1 : (C * V) b l / x l = polynomialRingsDef_630 (coeffDef_90 k d x₀) ((C * v) b) f := by
        rw [sum_eq_of_matrix_lem_84, sum_eq_of_mvpoly_poly_lem_42]
        simp only [hVl]
      have h2 := polynomial_rings_eq_lem_148 l
      rwa [h1, hxl] at h2
  have hna : IsNonarchimedean W.val := fun y z => W.add_le y z
  refine h_step_hyp_27950 L W.val s (Matrix.of fun b a => ψ a (MatrixLinearNs108 x₀ ((C * v) b)))
    (fun a => (Real.exp (IsLogPrimeEqPred (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) hna fun b a => ?_
  change W (ψ a (MatrixLinearNs108 x₀ ((C * v) b))) ≤ _
  rw [hψ]
  exact pow_le_pow_left₀ (apply_nonneg _ _) (hentry b a) (m a)

end Arithmetic2.RelativeForm
