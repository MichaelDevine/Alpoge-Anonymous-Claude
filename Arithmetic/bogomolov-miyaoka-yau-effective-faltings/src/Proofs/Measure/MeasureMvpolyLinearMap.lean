import Proofs.Measure.MeasureMvpolyIdeal3
import Proofs.Measure.MeasureMvpolyComplexNeZero6

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs4272

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {U : aux_sym_2191 X n} {W : Fin r → X → ℂ}

private theorem of_complex_lem_679 (hW : ∀ i, U.AuxNs3221 (W i)) (l : Module.Dual ℂ (Fin r → ℂ)) :
    U.AuxNs3221 fun x => l fun i => W i x := by
  refine aux_lem_3531 (sum_of_complex_lem_22 (s := Finset.univ) fun i _ =>
    aux_lem_8303 (hW i) (of_complex_lem_250 (l (Pi.single i 1)))) fun x _ => ?_
  rw [LinearMap.pi_apply_eq_sum_univ l]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

private theorem norm_le_of_complex_lem_62 (l : Module.Dual ℂ (Fin r → ℂ)) :
    ∃ K ≥ (0 : ℝ), ∀ v, ‖l v‖ ≤ K * √(aux_sym_1914 v) := by
  refine ⟨‖LinearMap.toContinuousLinearMap l‖, norm_nonneg _, fun v => ?_⟩
  refine ((LinearMap.toContinuousLinearMap l).le_opNorm v).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (norm_le_lem_319 v)) (norm_nonneg _)

private theorem mvpoly_complex_ne_zero_lem_36 (sh : mvpolyComplexDerivDef_4) (li : Liouville) (hU : U.mvpolyEvalDef_9)
    (hW : ∀ i, U.AuxNs3221 (W i)) (h : ∀ x ∈ U.Ω, 0 < aux_sym_273 W x) {ξ : AuxStruct22 n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ) (C : ℝ), MvPolynomial.eval ξ Q ≠ 0 ∧
      ∀ x ∈ U.Ω, aux_sym_177 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * √(aux_sym_273 W x) := by
  have : Finite (U.aux_sym_124 ξ) := hU.2.2.2 ξ
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ)
    (fun (x : U.aux_sym_124 ξ) (i : Fin r) => W i x) fun x hx =>
      (h x x.2.1).ne' ((iff_of_complex_lem_47 _).2 hx)
  obtain ⟨Q, a, C, hC, hQ, hle⟩ := mvpoly_complex_ne_zero_lem_10 sh li hU (of_complex_lem_679 hW l)
  obtain ⟨K, -, hK⟩ := norm_le_of_complex_lem_62 l
  refine ⟨Q, a, C * K, hQ ξ hξ fun x hx => hl ⟨x, hx⟩, fun x hx => (hle x hx).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK _) hC.le

end AuxNs4272

open AuxNs4272 in
theorem aux_lem_21319 : auxDef_1340 := by
  intro sh li _ n X _ U r W hU hW h
  obtain ⟨a, C, hC⟩ := le_of_mvpoly_complex_lem_3 U (g := fun x => √(aux_sym_273 W x))
    fun ξ hξ => mvpoly_complex_ne_zero_lem_36 sh li hU hW h hξ
  refine ⟨2 * a, C ^ 2, fun x hx => ?_⟩
  have h₁ : aux_sym_177 U.Δ (U.p x) ^ (2 * a) * 1 ≤ C ^ 2 * aux_sym_273 W x := by
    have := pow_le_pow_left₀ (pow_nonneg (aux_le_lem_6781 _ _) a) (hC x hx) 2
    rwa [mul_pow, Real.sq_sqrt (h x hx).le, ← pow_mul, mul_comm a 2, ← mul_one (_ ^ (2 * a))] at this
  have h₂ := (mvpoly_norm_iff_lem _ _ _ _ _).1 h₁
  rw [mul_one] at h₂
  exact h₂.trans_eq (by ring)

end aux_sym_5167.aux_sym_7962.AuxNs362
