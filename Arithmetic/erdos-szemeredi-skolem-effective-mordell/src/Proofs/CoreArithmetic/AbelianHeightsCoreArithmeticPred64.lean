module
public import Proofs.LinearRecurrence.AbelianHeightsLinearRecurrenceEqPart3

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

variable {g M : ℕ}

def IsCoreArithmeticPropPred64 (P : PolynomialRingsNs1208 g M) (σ₀ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M)
    (n₂ : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ) : Prop :=
  IsCombinatoricsGraphEqPred32 σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ) ∧ (IsProdIffPred4 M σ₀).1 ≠ 0 ∧
    sumDef_478 M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
      (x₁ : WittSubspaceStruct322 g) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ₀).1 →
      (x₂ : WittSubspaceStruct322 g) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)

def IsCoreArithmeticExistsPred158 (g M : ℕ) : Prop := 2 ≤ g ∧ 0 < M ∧ 4 ∣ M ∧ IsSubmoduleExistsPred54 g M ∧ IsCardLePred74 g M ∧
  IsSumExistsPred138 g M ∧ LinIndepStruct8 g M ∧ IsIdealMatrixExistsPred g M ∧
    ∀ P : PolynomialRingsNs1208 g M, ∃ σ₀ n₂, IsCoreArithmeticPropPred64 P σ₀ n₂

def computableDef_18 (g : ℕ) : ℕ := 4 * (combinatoricsGraphDef_658 g + 1)

theorem computable_le_lem_20 : Computable computableDef_18 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 4)
    (Primrec.nat_add.to_comp.comp computable_le_lem_18 (Computable.const 1))).of_eq fun g =>
      (computableDef_18.eq_1 g).symm

theorem core_arithmetic_prop_lem_2392 {g M : ℕ} (hg : 2 ≤ g) (hM : 0 < M) (h4 : 4 ∣ M) (hle : combinatoricsGraphDef_658 g ≤ M) :
    IsCoreArithmeticExistsPred158 g M := by
  have hL := linear_recurrence_prop_lem_56 hM h4 hle
  have hF : ∀ g' ≤ g, IsMatrixLinearEqPred200 g' M := fun g' hg' => core_arithmetic_eq_lem_8096 (hL.mono hg')
  obtain ⟨hfin, matrix_linear_mem_lem_1702, hgr, -, log_height_finrank_le_lem_62⟩ := hF g le_rfl
  have h_integral_hyp_2 := combinatorics_graph_prop_lem_790 hL hF
  refine ⟨hg, hM, h4, hfin, matrix_linear_mem_lem_1702, hgr, log_height_finrank_le_lem_62, h_integral_hyp_2, fun P => ?_⟩
  obtain ⟨σ₀, n₂, h⟩ := P.matrix_linear_prop_of_ideal_prime_lem_10 PolynomialRingsNs28.core_arithmetic_eq_lem_10800 h_integral_hyp_2
    (PolynomialRingsNs1208.ideal_prime_le_lem_2 PolynomialRingsNs28.core_arithmetic_eq_lem_21122 hg hL hF P)
  exact ⟨σ₀, n₂, h⟩

theorem core_arithmetic_le_lem_2592 :
    ∀ g, 2 ≤ g → 0 < computableDef_18 g ∧ ∀ M, 0 < M → computableDef_18 g ∣ M → IsCoreArithmeticExistsPred158 g M := by
  intro g hg
  refine ⟨by unfold computableDef_18; omega, fun M hM hdvd => ?_⟩
  have h4 : 4 ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hle : combinatoricsGraphDef_658 g ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    unfold computableDef_18 at this
    omega
  exact core_arithmetic_prop_lem_2392 hg hM h4 hle

end Arithmetic2.AbelianHeights
