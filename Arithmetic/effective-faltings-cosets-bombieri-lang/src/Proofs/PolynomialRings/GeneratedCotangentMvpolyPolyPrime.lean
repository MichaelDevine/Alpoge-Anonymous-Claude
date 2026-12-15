module
public import Proofs.CoreArithmetic.MatrixLinearNs2526CoreArithmeticEq

@[expose] public section

noncomputable section

namespace Corollaries.GeneratedCotangent

open MvPolynomial

theorem mvpoly_poly_prime_exists_lem_12 {K : Type} [Field K] [CharZero K]
    (A : Subalgebra ℚ K) (hA : A.FG) (hK : ∀ x : K, ∃ p ∈ A, ∃ q ∈ A, x = p / q) {ρ : K}
    (hρ : ¬ IsIntegral A ρ) :
    ∃ (s : ℕ) (T : Fin s → K) (q : MvPolynomial (Fin s) (⊥ : IntermediateField ℚ K))
      (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K) (e : Finset K),
      IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T ∧ Prime q ∧ 1 < v ρ ∧
      v (aeval T q) < 1 ∧
      (∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin s) (⊥ : IntermediateField ℚ K),
        ¬ q ∣ b ∧ x * aeval T b = aeval T a) ∧
      (∀ x, x ∈ B ↔ IsIntegral R x) ∧ (∀ x, x ∈ B ↔ x ∈ Submodule.span R (e : Set K)) ∧
      (∀ b ∈ B, v b ≤ 1) ∧ (∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) ∧
      ∀ a ∈ A, a ∈ B := by
  classical
  obtain ⟨S, hS⟩ := hA
  set κ : IntermediateField ℚ K := ⊥
  have h_step_hyp_146 : A ≤ (Algebra.adjoin κ (S : Set K)).restrictScalars ℚ := by
    rw [← hS, Algebra.adjoin_le_iff]
    intro x hx
    exact (Subalgebra.mem_restrictScalars _).mpr (Algebra.subset_adjoin hx)
  have htop : IntermediateField.adjoin κ (S : Set K) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨p, hp, r, hr, rfl⟩ := hK x
    exact div_mem (IntermediateField.algebra_adjoin_le_adjoin κ (S : Set K) (h_step_hyp_146 hp))
      (IntermediateField.algebra_adjoin_le_adjoin κ (S : Set K) (h_step_hyp_146 hr))
  have hfg : (⊤ : IntermediateField κ K).FG := ⟨S, htop⟩
  let h_matrix_hyp_72 : Subalgebra κ K :=
    { carrier := A
      mul_mem' := A.mul_mem
      add_mem' := A.add_mem
      algebraMap_mem' := fun r => by
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp r.2
        change (r : K) ∈ A
        rw [← hc]
        exact A.algebraMap_mem c }
  have h_mem_hyp_4014 : h_matrix_hyp_72.FG := by
    refine ⟨S, le_antisymm ?_ fun x hx => h_step_hyp_146 hx⟩
    rw [Algebra.adjoin_le_iff]
    intro x hx
    change x ∈ A
    rw [← hS]
    exact Algebra.subset_adjoin hx
  have h_not_hyp_104 : ¬ IsIntegral h_matrix_hyp_72 ρ := fun h =>
    hρ (Arithmetic2.V.MatrixLinearNs2526.matrix_linear_prop_lem_2582 (fun x hx => hx) h)
  obtain ⟨s, T, hT, h_le_hyp_1160, h_le_hyp_4874⟩ := Arithmetic2.V.MatrixLinearNs2526.matrix_linear_eq_lem_6808 K κ hfg h_matrix_hyp_72 h_mem_hyp_4014 ρ h_not_hyp_104
  obtain ⟨q, v, R, B, e, hq, h_val_lt_hyp_10, h_le_hyp_120, hR, hB, hBe, h_step_hyp_54058, hunit⟩ :=
    Arithmetic2.V.MatrixLinearNs2526.mvpoly_poly_inj_eq_lem_32 K κ hfg s T hT ρ h_le_hyp_4874
  refine ⟨s, T, q, v, R, B, e, hT, hq, h_val_lt_hyp_10, h_le_hyp_120, hR, hB, hBe, h_step_hyp_54058, hunit, fun a ha => ?_⟩
  have hsub : ∀ x ∈ Algebra.adjoin κ (Set.range T), x ∈ R := by
    intro x hx
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨p, rfl⟩ := hx
    refine (hR _).mpr ⟨p, 1, fun h => hq.not_isUnit (isUnit_of_dvd_one h), ?_⟩
    rw [map_one, mul_one]
    rfl
  exact (hB a).mpr (Arithmetic2.V.MatrixLinearNs2526.matrix_linear_prop_lem_2582 hsub (h_le_hyp_1160 a ha))

end Corollaries.GeneratedCotangent
