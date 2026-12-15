import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart2
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def submodulePrimeDef_14 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type} (d m k : ℕ)
    (r : ArtinGaloisNs1088 p (κ × Fin d) (CoreArithmeticNs16 K fun _ : ι × Fin d => m + 1)) (norm_lt_of_prime_lem : ℕ → ι) (τ : ι → ℝ) (γ : ℕ →
        ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (CoreArithmeticNs16 K fun _ : ι × Fin d => m + 1) :=
  null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p K (m + 1) k r (fun x => τ x.1) γ
    (fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p _ K (X (norm_lt_of_prime_lem j, i))) ^ g j)

def IsAbsPropPred36 (d κ : ℕ) (G : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * κ
  | j + 2 => IsAbsPropPred36 d κ G (j + 1) + κ + (d - 1) * G (j + 2)

def IsMvpolyPolyPrimeEqPred6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (d m k IsCoreArithmeticLePred110 inf_place_fld_8 kY : ℕ)
    (r : ArtinGaloisNs1088 p (κ × Fin d) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι × Fin d => m + 1)) (norm_lt_of_prime_lem : ℕ → ι) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (g G : ℕ → ℕ) (a cc s₀ t₀ : ι) (M₀ : ℤ) (Y : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι × Fin d
        => m + 1)
    (h_step_hyp_26144 : ℝ) (h : Fin d → MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) (δ : Fin d → ℕ),
    1 ≤ d → a ≠ cc → ¬ (p : ℤ) ∣ M₀ → (∀ x, 0 ≤ τ x) →
    (∀ j, 1 ≤ j → j ≤ d → norm_lt_of_prime_lem j = cc ∧ g j = G (j + 1) ∧
      h_step_hyp_26144 + max (τ a) (τ cc) * IsAbsPropPred36 d inf_place_fld_8 G (j + 1) ≤ γ j) →
    kY + 4 * (IsAbsPropPred36 d inf_place_fld_8 G (d + 1) + G (d + 1) + inf_place_fld_8 + 2) ≤ IsCoreArithmeticLePred110 → 2 * IsCoreArithmeticLePred110 ≤ k →
    (∀ i, IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C (M₀ :
        MatrixLinearNs370.AlgClosureLoc6 p)) ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) k r) →
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ inf_place_fld_8) →
    Y ∈ IsSubmoduleAbsLePred p (fun _ : ι × Fin d => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 kY →
    Y ∈ IsSubmoduleAbsLePred p (fun _ : ι × Fin d => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (fun x => τ x.1) h_step_hyp_26144 →
    Y * IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (submodulePrimeDef_14 p (MatrixLinearNs370.AlgClosureLoc6 p) d m k r norm_lt_of_prime_lem τ γ g 1 ⊔ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) k r) *
        IsSubmoduleAbsLePred p (fun _ : ι × Fin d => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 IsCoreArithmeticLePred110 →
    ∃ e : Fin d → ℕ, Y * IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (∏ i, X (cc, i) ^ e i) ∈
      submodulePrimeDef_14 p (MatrixLinearNs370.AlgClosureLoc6 p) d m k r norm_lt_of_prime_lem τ γ g (d + 1)

end ExplicitBounds.WittSubspaceNs696
