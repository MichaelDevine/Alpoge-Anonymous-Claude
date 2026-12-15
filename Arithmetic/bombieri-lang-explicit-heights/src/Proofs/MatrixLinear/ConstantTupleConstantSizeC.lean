import Proofs.CoreArithmetic.Arithmetic2Mono

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

def constantSizeC (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)

def absDef_420 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, M => 2 * M + absDef_420 l (8 * (2 * M + 1) ^ 2)

def mvpolyPolyDef_666 (d n M : ℕ) : ℕ := absDef_420 (n * d) M

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

def IsMvpolyPolyPropPred182 (s k Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ l, artinGaloisDef (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) ∧
  (∀ i, ArtinGaloisNs60 k Q J (ρ i) ∧ eval z (ρ i) = 0) ∧
  (∀ j < s, (∀ f, ArtinGaloisNs60 k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        artinGaloisDef (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (artinGaloisDef (eval z (u j f)) / J))

def IsMvpolyPolyPropPred30 (n s k p : ℕ) [Fact p.Prime] (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ F ∈ null p (MatrixLinearNs370.AlgClosureLoc6 p) n k (fun i => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ i)) τ γ
        (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) F = 0
end

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)

def submoduleAbsSubmoduleDef_2 : CoreArithmeticNs2806 ι V → Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N)
  | .t z T θ => (submoduleDef_36 dep _ (wittDef_82 p _ (y z)) (wittSubspaceDef_564 T) (θ * N)).comap (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype
  | .c ω γ => (IsSubmoduleAbsLtPred2 p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype

def submoduleAbsDef_12 : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V) → Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N)
  | .atom a => submoduleAbsSubmoduleDef_2 p dep N y a
  | .sup x x' => submoduleAbsDef_12 x ⊓ submoduleAbsDef_12 x'
  | .inf x x' => submoduleAbsDef_12 x ⊔ submoduleAbsDef_12 x'
end

end Arithmetic2.ConstantTuple
