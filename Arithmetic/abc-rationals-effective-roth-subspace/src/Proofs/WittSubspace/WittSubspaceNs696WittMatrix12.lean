import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart2
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def wittMatrixDef_12 (m N : ℕ) (MatrixLinearNs730 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    ArtinGaloisNs1088 p (Fin N) (CoreArithmeticNs16 K fun _ : Fin N => m + 1) :=
  fun i => ∑ j, WittVector.map (C : K →+* CoreArithmeticNs16 K fun _ : Fin N => m + 1) (MatrixLinearNs730 i j) * threeSiteGhzOrWittVar p (fun _ :
      Fin N => m + 1) K j

def submoduleDef_178 (m N : ℕ) (e : Fin N → ℕ) : ArtinGaloisNs1088 p (Fin N) (CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1) :=
  fun i => threeSiteGhzOrWittVar p (fun _ : Fin (N + 1) => m + 1) K 0 ^ e i * threeSiteGhzOrWittVar p (fun _ : Fin (N + 1) => m +
      1) K i.succ

def IsSubmoduleAbsLePred8 (m N : ℕ) (s : ℝ) : Submodule K (CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1) :=
  restrictSupport K {a | s ≤ (a ⟨(0, 0), Nat.succ_pos m⟩ : ℝ) / (p : ℝ) ^ m}
end

def IsWittMatrixPrimeExistsPred8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q r₁ b c' l m T : ℕ)
    (MatrixLinearNs730 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)),
    1 ≤ N → r₁ < p → 8 * (q + 1) * N ≤ 2 ^ b → 8 * (q + 1) * N * 2 ^ N * 2 ^ ((b + 1) *
        N) ≤ 2 ^ c' →
    m = 4 ^ ((l + 3 + b + 1) / 2) - 1 → (m + 1) * (m + 2) ≤ T →
    ∃ (P₀ : CoreArithmeticNs16 K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧ P₀ ∈ submoduleAbsDef_16 p (fun _ : Fin N => m +
        1) K 1 γ ∧
      γ ≤ N * (l + 3 + (b + 1 + 2 * c')) * T ∧
      (∀ f i, ev K (fun _ : Fin N => m + 1) (wittMatrixDef_12 p K m N (MatrixLinearNs730 f)) P₀ ∈
        IsSubmoduleAbsLePred4 p (fun _ : Fin N => m + 1) K (wittSubspaceDef_564 {i}) ((l + 3) * T)) ∧
      ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ i, e i ≤ r₁) →
        ev K (fun _ : Fin N => m + 1) (submoduleDef_178 p K m N e) (ev K (fun _ : Fin N => m + 1) (wittMatrixDef_12
            p K m N (MatrixLinearNs730 f)) P₀) ∈
          IsSubmoduleAbsLePred8 p K m N ((((l + 1) * (∑ i, e i : ℕ) : ℝ) - l - 3 - (b + 1 + 2 * c')) * T)

def IsWittMatrixDetNeZeroPred18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N r₁ m c : ℕ) (MatrixLinearNs730 : Matrix (Fin N)
      (Fin N) (WittVector p K))
    (e : Fin N → ℕ) (P : CoreArithmeticNs16 K fun _ : Fin N => m + 1) (σ : ℝ), MatrixLinearNs730.det.coeff 0 ≠ 0 → (∀ i, e i ≤ r₁) →
    ev K (fun _ : Fin N => m + 1) (submoduleDef_178 p K m N e) (ev K (fun _ : Fin N => m + 1) (wittMatrixDef_12 p K
        m N MatrixLinearNs730) P) ∈
      IsSubmoduleAbsLePred8 p K m N σ →
    ∀ I : CombinatoricsGraphNs4 fun _ : Fin N => m + 1, deg_ne_lem p 1 I ≤ c →
      ev K (fun _ : Fin N => m + 1) (submoduleDef_178 p K m N e)
          (ev K (fun _ : Fin N => m + 1) (wittMatrixDef_12 p K m N MatrixLinearNs730) (D p K I P)) ∈
        IsSubmoduleAbsLePred8 p K m N (σ - (m + 1) * (r₁ + 1) * c)

def IsWittMatrixDetNeZeroPred10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N m : ℕ) (MatrixLinearNs730 : Matrix (Fin N) (Fin N)
      (WittVector p K))
    (P : CoreArithmeticNs16 K fun _ : Fin N => m + 1) (δ c : ℝ), MatrixLinearNs730.det.coeff 0 ≠ 0 →
    (∀ j, ev K (fun _ : Fin N => m + 1) (wittMatrixDef_12 p K m N MatrixLinearNs730) P ∈ IsSubmoduleAbsLePred4 p (fun _ : Fin N => m + 1) K
        (wittSubspaceDef_564 {j}) δ) →
    ∀ I : CombinatoricsGraphNs4 fun _ : Fin N => m + 1, deg_ne_lem p 1 I ≤ c → ∀ j,
      ev K (fun _ : Fin N => m + 1) (wittMatrixDef_12 p K m N MatrixLinearNs730) (D p K I P) ∈
        IsSubmoduleAbsLePred4 p (fun _ : Fin N => m + 1) K (wittSubspaceDef_564 {j}) (δ - c)

end ExplicitBounds.WittSubspaceNs696
