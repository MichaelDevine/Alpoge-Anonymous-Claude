import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open MeasureTheory Set Filter Topology

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
open Hyperbolic (Space2)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def CoreArithmeticNs114 (U : MatrixLinearNs626 X (n + 1)) (Λ : X → ℝ) (μ : ℕ) {r : ℕ} (ξ : Fin r → Space2 (n + 1)) : Prop :=
  ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧ ∃ σ ∈ U.core_arithmetic_eq_lem_244 ((k : ℝ) • Λ),
    (∀ x ∈ U.abs_le_lem_6 (ξ i), σ x ≠ 0) ∧ ∀ j < i, U.IsMvpolyPolyNeZeroPred8 σ (ξ j) (k * μ)

omit [TopologicalSpace X] in
private lemma polynomial_rings_eq_zero_lem_440 {U : MatrixLinearNs626 X (n + 1)} {σ : X → ℂ} {ξ : Space2 (n + 1)} {m : ℕ}
    (h : U.IsMvpolyPolyNeZeroPred8 σ ξ m) (hm : 0 < m) : ∀ x ∈ U.abs_le_lem_6 ξ, σ x = 0 := by
  obtain ⟨C, hC⟩ := h
  intro x hx
  have := hC.self_of_nhds x hx
  rw [sub_self, norm_zero, zero_pow hm.ne', mul_zero] at this
  exact norm_le_zero_iff.mp this

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_926 {U : MatrixLinearNs626 X (n + 1)} {Λ : X → ℝ} {μ r : ℕ} {ξ : Fin r → Space2 (n + 1)}
    (hξ : CoreArithmeticNs114 U Λ μ ξ) {η : Space2 (n + 1)} (hη : MvPolynomial.eval η U.Δ ≠ 0) {k : ℕ} (hk : 0 < k)
    {σ : X → ℂ} (hσ : σ ∈ U.core_arithmetic_eq_lem_244 ((k : ℝ) • Λ)) (coeff_ne_zero_of_val_lem : ∀ x ∈ U.abs_le_lem_6 η, σ x ≠ 0)
    (h_mem_hyp_1406 : ∀ j, U.IsMvpolyPolyNeZeroPred8 σ (ξ j) (k * μ)) :
    CoreArithmeticNs114 U Λ μ (Fin.snoc ξ η : Fin (r + 1) → Space2 (n + 1)) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    refine ⟨hη, k, hk, σ, hσ, coeff_ne_zero_of_val_lem, fun j hj => ?_⟩
    induction j using Fin.lastCases with
    | last => exact absurd hj (lt_irrefl _)
    | cast j => simpa only [Fin.snoc_castSucc] using h_mem_hyp_1406 j
  | cast i =>
    obtain ⟨hi, k', hk', σ', hσ', hne', h_eq_hyp_8878⟩ := hξ i
    simp only [Fin.snoc_castSucc]
    refine ⟨hi, k', hk', σ', hσ', hne', fun j hj => ?_⟩
    induction j using Fin.lastCases with
    | last => exact absurd hj (not_lt.mpr (Fin.castSucc_lt_last i).le)
    | cast j => simpa only [Fin.snoc_castSucc] using h_eq_hyp_8878 j (Fin.castSucc_lt_castSucc_iff.mp hj)

theorem convex_measure_eq_lem_7392 : IsMatrixLinearEqPred1890 := by
  intro l _ h_le_hyp_15198 n μ X _ U Λ hU hΛ hμ
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have h_exists_hyp_148 := l.deriv_sum_eq_of_analytic_lem (n + 1) X U hU.1
  have h_mvpoly_poly_hyp_82 : MvPolynomial.eval (U.p x₀) U.Δ ≠ 0 := hU.1.2.1 x₀ hx₀
  have IsPolyCoeffNatDegLePred6 : 0 < U.deg_ne_lem := by
    rw [← h_exists_hyp_148.2.1 _ h_mvpoly_poly_hyp_82]
    exact (Set.ncard_pos (hU.1.2.2.2 _)).mpr ⟨x₀, hx₀, rfl⟩
  have h_step_hyp_26934 : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.abs_le_lem_6 ξ).Nonempty := fun ξ hξ =>
    Set.nonempty_of_ncard_ne_zero (by rw [h_exists_hyp_148.2.1 ξ hξ]; exact IsPolyCoeffNatDegLePred6.ne')
  have h_step_hyp_61588 : ∀ r (ξ : Fin r → Space2 (n + 1)), CoreArithmeticNs114 U Λ μ ξ →
      r ≤ ⌈U.convex_measure_eq_lem_7024 (Λ + (μ : ℝ) • U.α)⌉₊ := by
    intro r ξ h
    have h1 := h_le_hyp_15198 n μ r X U Λ ξ hU hΛ h
    have hpos : (1 : ℝ) ≤ U.deg_ne_lem * μ ^ (n + 1) := by
      have : 1 ≤ U.deg_ne_lem * μ ^ (n + 1) :=
        Nat.one_le_iff_ne_zero.mpr (mul_ne_zero IsPolyCoeffNatDegLePred6.ne' (pow_ne_zero _ hμ.ne'))
      exact_mod_cast this
    have : (r : ℝ) ≤ ⌈U.convex_measure_eq_lem_7024 (Λ + (μ : ℝ) • U.α)⌉₊ :=
      calc (r : ℝ) = r * 1 := (mul_one _).symm
        _ ≤ r * (U.deg_ne_lem * μ ^ (n + 1)) := by gcongr
        _ = r * U.deg_ne_lem * μ ^ (n + 1) := by ring
        _ ≤ U.convex_measure_eq_lem_7024 (Λ + (μ : ℝ) • U.α) := h1
        _ ≤ ⌈U.convex_measure_eq_lem_7024 (Λ + (μ : ℝ) • U.α)⌉₊ := Nat.le_ceil _
    exact_mod_cast this
  let S := {r : ℕ | ∃ ξ : Fin r → Space2 (n + 1), CoreArithmeticNs114 U Λ μ ξ}
  have hS0 : 0 ∈ S := ⟨Fin.elim0, fun i => i.elim0⟩
  have h_nat_deg_hyp_62 : BddAbove S := ⟨_, fun r ⟨ξ, h⟩ => h_step_hyp_61588 r ξ h⟩
  obtain ⟨ξ, hξ⟩ := Nat.sSup_mem ⟨0, hS0⟩ h_nat_deg_hyp_62
  refine ⟨sSup S, ξ, ?_, fun i => (hξ i).1, h_le_hyp_15198 n μ _ X U Λ ξ hU hΛ hξ, ?_⟩
  · have key : ∀ i j, i < j → ξ i ≠ ξ j := by
      intro i j h hij
      obtain ⟨hΔ, k, hk, σ, -, hσ, core_arithmetic_eq_lem_15176⟩ := hξ j
      obtain ⟨x, hx⟩ := h_step_hyp_26934 _ hΔ
      exact hσ x hx (polynomial_rings_eq_zero_lem_440 (core_arithmetic_eq_lem_15176 i h) (Nat.mul_pos hk hμ) x (hij ▸ hx))
    intro i j hij
    by_contra coeff_ne_zero_of_val_lem
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · intro k hk σ hσ h_mem_hyp_1406
    by_contra h_le_hyp_11494
    have hsupp : ∃ x ∈ U.Ω, σ x ≠ 0 := by
      by_contra core_arithmetic_eq_lem_7230
      push Not at core_arithmetic_eq_lem_7230
      apply h_le_hyp_11494
      funext x
      by_cases hx : x ∈ U.Ω
      · exact core_arithmetic_eq_lem_7230 x hx
      · exact hσ.2.1 x hx
    have h_step_hyp_34084 := (h_exists_hyp_148.2.2.2.2.2.2.1 hU.2.isPreconnected σ hσ.1 hsupp).2
    have hO : IsOpen {η : Space2 (n + 1) | MvPolynomial.eval η U.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
    have h_eq_hyp_6594 := (hO.measure_pos volume ⟨U.p x₀, h_mvpoly_poly_hyp_82⟩).ne'
    obtain ⟨η, h_mem_hyp_1348, h_mem_hyp_58⟩ : ({η : Space2 (n + 1) | MvPolynomial.eval η U.Δ ≠ 0} \
        U.p '' {x ∈ U.Ω | σ x = 0}).Nonempty :=
      nonempty_of_measure_ne_zero (by rwa [measure_sdiff_null h_step_hyp_34084])
    have schemes_curves_eq_lem_3492 := polynomial_rings_prop_of_mvpoly_poly_lem_926 hξ h_mem_hyp_1348 hk hσ (fun x hx h0 => h_mem_hyp_58 ⟨x, ⟨hx.1, h0⟩, hx.2⟩) h_mem_hyp_1406
    have := le_csSup h_nat_deg_hyp_62 ⟨_, schemes_curves_eq_lem_3492⟩
    omega

end Arithmetic2.MilnorWood.CoreArithmeticNs56
