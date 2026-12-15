import Proofs.CoreArithmetic.CoreArithmeticNs2430WittSubspaceNs796

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

private theorem core_arithmetic_eq_of_prime_inj_lem_2 {p : ℕ} [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) {k : ℕ}
    {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N) (a b : W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    primeDef_4 p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have matrix_linear_le_lem_662 : N 0 ≠ N 1 := hN.ne (by simp)
  unfold primeDef_4
  refine (MatrixLinearNs370.convex_measure_eq_lem_1262 p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro w hw hw'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hw'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (MatrixLinearNs370.inj_eq_lem_210 p _ s matrix_linear_le_lem_662).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

private theorem sum_le_of_inj_zmod_lem {p : ℕ} [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) {k : ℕ}
    {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N) (z z' : Fin k → W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (primeDef_4 p N z s) (primeDef_4 p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold primeDef_4
  refine (MatrixLinearNs370.sum_eq_zero_lem_60 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem inj_zmod_eq_lem_6 : IsPrimeInjSumLePred := by
  intro p _ _ W k N u s hN
  have hK : Function.Injective (fun v => zmodZmodDef_250 (N v : ZMod p)) := fun v w h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have h_step_hyp_18170 := core_arithmetic_eq_of_prime_inj_lem_2 W hK (u 0) (u 1) (coeffDef_52 s)
  calc dist (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) u (coeffDef_52 s)) (u 0 ⊞₂ u 1)
      = dist (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) u (coeffDef_52 s))
          (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) u' (coeffDef_52 s)) := by rw [h_step_hyp_18170]
    _ ≤ ∑ v, dist (u v) (u' v) := sum_le_of_inj_zmod_lem W hK u u' _
    _ = ∑ v : Fin k, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
