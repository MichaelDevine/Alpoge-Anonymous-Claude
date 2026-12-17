import Proofs.Convex.ConvexMeasureMvpolyEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace MeasureMvpolyNs19

variable {X ι : Type} [TopologicalSpace X] [Fintype ι] {n : ℕ} {U : aux_sym_2191 X n} {f : ι → X → ℂ}

theorem mvpoly_complex_eq_zero_lem_17 {Δ : MvPolynomial (Fin n) ℂ} {ξ : AuxStruct22 n} (hξ : MvPolynomial.eval ξ Δ ≠ 0) (v : AuxStruct22 n) :
    {s : ℂ | MvPolynomial.eval (ξ + s • v) Δ = 0}.Finite := by
  let P : Polynomial ℂ := MvPolynomial.aeval (fun i => Polynomial.C (ξ i) + Polynomial.C (v i) * Polynomial.X) Δ
  have hP : ∀ s : ℂ, P.eval s = MvPolynomial.eval (ξ + s • v) Δ := fun s => by
    simp only [P]
    clear hξ P
    induction Δ using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, mul_comm s]
  have h0 : P ≠ 0 := fun h => hξ (by simpa [h] using (hP 0).symm)
  simpa only [Polynomial.IsRoot, hP] using Polynomial.finite_setOfPred_isRoot h0

theorem complex_analytic_eq_of_mvpoly_lem_4 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) (hf : ∀ i, U.aux_sym_8435 (f i)) (ξ v : AuxStruct22 n) {s : ℂ}
    (hs : MvPolynomial.eval (ξ + s • v) U.Δ ≠ 0) : ∃ (k : ℕ) (g : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (g i) s) ∧
      ∀ᶠ z in 𝓝 s, ∑ᶠ x ∈ U.aux_sym_124 (ξ + z • v), aux_sym_273 f x = aux_sym_273 g z := by
  obtain ⟨r, hr, σ, -, h1, h2⟩ := mvpoly_dist_ne_zero_lem_2 sh hU hs
  have hl : Differentiable ℂ fun z : ℂ => ξ + z • v := by fun_prop
  have ho : IsOpen ((fun z : ℂ => ξ + z • v) ⁻¹' ball (ξ + s • v) r) := isOpen_ball.preimage hl.continuous
  have hm := ho.mem_nhds (show s ∈ _ from mem_ball_self hr)
  let e := Fintype.equivFin (Fin U.aux_sym_377 × ι)
  refine ⟨_, fun j z => f (e.symm j).2 (σ (e.symm j).1 (ξ + z • v)), fun j => ?_, ?_⟩
  · exact ((hf _ _ _ (h1 _)).comp hl.differentiableOn fun _ hz => hz).analyticAt hm
  · filter_upwards [hm] with z hz
    rw [sum_eq_lem_547 (h2 _ hz)]
    simp only [aux_sym_273, AuxNs5459.aux_sym_1914]
    rw [e.symm.sum_comp fun j => ‖f j.2 (σ j.1 (ξ + z • v))‖ ^ 2, Fintype.sum_prod_type]

theorem complex_norm_le_lem_148 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) {m : ℕ} (hf : ∀ i, f i ∈ U.aux_decl_379 ((m : ℝ) • U.α))
    (ξ v : AuxStruct22 n) : ∃ C : ℝ, ∀ s : ℂ, ∑ᶠ x ∈ U.aux_sym_124 (ξ + s • v), aux_sym_273 f x ≤ C * (1 + ‖s‖ ^ 2) ^ m := by
  choose C hC using fun i => (hf i).2.2
  have hK : ∀ s : ℂ, 1 + aux_sym_1914 (ξ + s • v) ≤ (1 + 2 * aux_sym_1914 ξ + 2 * aux_sym_1914 v) * (1 + ‖s‖ ^ 2) := fun s => by
    have h := aux_le_lem_8518 ξ (s • v)
    rw [aux_eq_lem_2454] at h
    nlinarith [aux_sym_6697 v, mul_nonneg (aux_sym_6697 ξ) (sq_nonneg ‖s‖), sq_nonneg ‖s‖]
  have hK₀ : 0 ≤ 1 + 2 * aux_sym_1914 ξ + 2 * aux_sym_1914 v := by linarith [aux_sym_6697 ξ, aux_sym_6697 v]
  refine ⟨U.aux_sym_377 * ((∑ i, |C i|) * (1 + 2 * aux_sym_1914 ξ + 2 * aux_sym_1914 v) ^ m), fun s => ?_⟩
  by_cases hs : MvPolynomial.eval (ξ + s • v) U.Δ = 0
  · rw [eq_of_mvpoly_eval_lem_2 hU hs, finsum_mem_empty]
    positivity
  obtain ⟨r, hr, σ, -, h1, h2⟩ := mvpoly_dist_ne_zero_lem_2 sh hU hs
  have hm := mem_ball_self (x := ξ + s • v) hr
  rw [sum_eq_lem_547 (h2 _ hm), mul_assoc, mul_assoc, ← mul_pow, Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ (∑ i, |C i| * ((1 + 2 * aux_sym_1914 ξ + 2 * aux_sym_1914 v) * (1 + ‖s‖ ^ 2)) ^ m)
    fun j _ => Finset.sum_le_sum fun i _ => ?_).trans_eq (by simp)
  have h := hC i _ ((h1 j).2.2 _ hm).1
  rw [Pi.smul_apply, smul_eq_mul, exp_eq_lem_40, ((h1 j).2.2 _ hm).2] at h
  have h0 := lt_of_complex_lem_25 (ξ + s • v)
  exact h.trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ h0.le (hK s) m) (by positivity) (abs_nonneg _))

end MeasureMvpolyNs19

end aux_sym_5167.aux_sym_7962.AuxNs362
