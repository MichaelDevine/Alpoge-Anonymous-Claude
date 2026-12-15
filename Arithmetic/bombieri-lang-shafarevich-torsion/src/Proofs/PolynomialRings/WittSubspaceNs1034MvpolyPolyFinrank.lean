module
public import Proofs.WittSubspace.WittSubspaceNs1034MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Arithmetic2.V (abelianHeightsDef_36)

def IsMvpolyPolyFinrankExistsPred2 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (k d a E : ℕ)
  (μ : Type) [Fintype μ] [DecidableEq μ] (mon : μ → σ →₀ ℕ) (r : ℝ), 0 < r → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : ℤ), 0 < ρ → ρ ≤ 1 →
  PolynomialRingsNs2298 den num k ρ J c z τ M →
  (∀ b : μ → 𝓞 F, (∀ i, logHeightFinrankDef_2 (b i) ≤ r * J) → ∑ i, b i * (mon i).prod (fun j m => z (.inl (e j)) ^ m) = 0 → b = 0) →
  ∃ (x : MvpolyPolyAbsStruct α β μ → 𝓞 F) (w : ℕ), (∀ l, x (.inl l) = z l) ∧
    (∀ q, eval x (mvpolyPolyAbsDef_8 (specialize c den) (fun l => specialize c (num l)) e u a E mon q) = 0) ∧
    x (.inr (.inl 1)) = x (.inr (.inl 0)) * abelianHeightsDef_36 c (z ∘ .inl) den ∧
    x (.inr (.inl 2)) = z (.inl u) ^ a * x (.inr (.inl 1)) ^ E ∧ x (.inr (.inl 3)) = w ∧ 0 < w ∧
    x (.inr (.inl 0)) ≠ 0 ∧ (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det ≠ 0 ∧
    (∀ l, logHeightFinrankDef_2 (x l) ≤ C * J) ∧ Real.log w ≤ (r + C) * J ∧
    (∀ b j, logHeightFinrankDef_2 (x (.inr (.inr (.inr (b, j, true))))) ≤ Real.log w - r * J / 2 + C * discrLogAbsDef_6 F) ∧
    d * logHeightFinrankDef_2 (x (.inr (.inl 1))) ≤ artinGaloisDef (Algebra.norm ℤ (x (.inr (.inl 1)))) + C * discrLogAbsDef_6 F ∧
    logHeightFinrankDef_2 (x (.inr (.inl 1)) * abelianHeightsDef_36 c (z ∘ .inl) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det) ≤ C * J ∧
    ∀ q, ((mvpolyPolyAbsDef_8 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree : ℝ) ≤ C ∧
      ∀ m, logHeightFinrankDef_2 ((mvpolyPolyAbsDef_8 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).coeff m) ≤ C * ρ * J

def IsPolynomialRingsEqPred818 : Prop :=
  InfPlaceFinrankLogStruct4 → IsFinrankMatrixDetExistsPred2 → MvpolyPolyCoeffStruct58 → ExpStruct26 → IsMvpolyPolyEqPred4 → IsMvpolyPolyFinrankExistsPred2

def IsCoeffEqPred8 : Prop := InfPlaceFinrankLogStruct4 → IsMvpolyPolyFinrankExistsPred32 → IsWittMvpolyPolyExistsPred36 → MvpolyPolyCoeffStruct58 →
  IsMvpolyPolyFinrankExistsPred2 → PolynomialRingsNs2130 → WittSubspaceNs260 → WittPrimeCoeffStruct → IsMvpolyPolyEqPred4 → WittSubspaceNs1034

theorem polynomial_rings_prop_of_coeff_lem_18 (form : PolynomialRingsNs2130) (coeff : WittPrimeCoeffStruct) (h_step_hyp_21934 : IsMvpolyPolyEqPred62)
    (sum_le_lem_524 : IsWittSubspaceEqPred862) (h_step_hyp_8120 : IsMvpolyPolyEqPred4) (coeffDef_64 : WittSubspaceNs260)
    (zmodDef_14 : IsWittSubspaceEqPred1274) (point : IsPolynomialRingsEqPred818) (parts : IsCoeffEqPred8) : IsWittSubspaceEqPred1032 :=
  fun witt_subspace_eq_of_mvpoly_poly_lem_350 wide algebra short bound finrank_lt_lem_48 =>
    parts witt_subspace_eq_of_mvpoly_poly_lem_350 wide (zmodDef_14 algebra coeff h_step_hyp_21934 h_step_hyp_8120) bound
      (point witt_subspace_eq_of_mvpoly_poly_lem_350 short bound (sum_le_lem_524 witt_subspace_eq_of_mvpoly_poly_lem_350 finrank_lt_lem_48) h_step_hyp_8120) form coeffDef_64 coeff h_step_hyp_8120

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
