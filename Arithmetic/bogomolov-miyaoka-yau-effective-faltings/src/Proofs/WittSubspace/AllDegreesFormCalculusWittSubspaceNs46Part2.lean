import Proofs.PolynomialRings.EAuxiliaryConstant
import Proofs.AbelianHeights.AllDegreesFormSumStruct134
import Proofs.AbelianHeights.AllDegreesFormDiscrFinrankLog

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

abbrev WittSubspaceNs46 (p : ℕ) [Fact p.Prime] : Type := WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)

def logNorm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := artinGaloisDef (Algebra.norm ℤ x) / Module.finrank ℚ F

def IsMvpolyPolySubmoduleLePred6 {F : Type} [Field F] [NumberField F] {ι : Type} (k Q : ℕ) (J : ℝ) (ρ : MvPolynomial ι (𝓞 F)) : Prop :=
  ρ.totalDegree ≤ k ∧ ∀ a, Q * logHeightFinrankDef_2 (ρ.coeff a) ≤ J

def submoduleMvpolyPolyDef_8 (p : ℕ) [Fact p.Prime] {ι κ : Type} (n k : ℕ) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) : ℕ → Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) :=
  null (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k
    (fun i => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ i)) τ γ
    fun j _ => IsPolynomialRingsExistsPred102 p _ _ (X (u j)) ^ g j

def IsMvpolyPolyPropPred136 (p : ℕ) [Fact p.Prime] {ι κ : Type} (n s k : ℕ) (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ submoduleMvpolyPolyDef_8 p n k ρ u g τ γ s, ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) z G = 0

section Calculus
variable (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k Q : ℕ) (J : ℝ)

def IsMvpolyPolyPrimeExistsPred84 (ok : 𝓞 F → Prop) : Prop :=
  ∀ (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F),
    (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) → (∀ i, IsMvpolyPolySubmoduleLePred6 k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ ok (z (u j)) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) →
    M ≠ 0 → logNorm M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittSubspaceNs46 p), IsUnit (σ M) ∧ k < p ∧
      IsMvpolyPolyPropPred136 p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ

def IsWittSubspaceNeZeroPred20 : Prop := IsMvpolyPolyPrimeExistsPred84 F ι κ n s k Q J fun u => u ≠ 0

def IsNormLePred18 : Prop := IsMvpolyPolyPrimeExistsPred84 F ι κ n s k Q J fun u => ∀ φ : F →+* ℂ, house (u : F) ≤ 3 * ‖φ u‖

def IsMvpolyPolyLogExistsPred4 : Prop :=
  ∀ (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm (w j) ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (w j) / J)) →
    M ≠ 0 → logNorm M ≤ k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (logHeightFinrankDef_2 (y l) - e l * Real.log q) ≤ J) →
      (∀ i, IsMvpolyPolySubmoduleLePred6 k Q J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
      (∀ j < s, y (pl j) = w j) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittSubspaceNs46 p), p ≠ q ∧ IsUnit (σ M) ∧ k < p ∧
        ∀ z : ι → WittSubspaceNs46 p, (∀ l, (q : WittSubspaceNs46 p) ^ e l * z l = σ (y l)) →
          IsMvpolyPolyPropPred136 p n s k z (fun i => MvPolynomial.map σ (ρ i)) pl g τ γ
end Calculus

def IsWittSubspacePropPred42 (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ → ℕ → ℕ → ℕ → ℝ → Prop)
    (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (J : ℝ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k → artinGaloisDef_10 (B k) F ≤ J → P F ι κ n s k (B k) J

def IsWittSubspaceEqPred1580 (B : ℕ → ℕ) : Prop := IsWittSubspacePropPred42 (fun F _ _ ι κ _ _ => IsWittSubspaceNeZeroPred20 F ι κ) B
def IsWittSubspaceEqPred500 (B : ℕ → ℕ) : Prop := IsWittSubspacePropPred42 (fun F _ _ ι κ _ _ => IsNormLePred18 F ι κ) B
def IsSubmodulePrimeAbsEqPred (B : ℕ → ℕ) : Prop := IsWittSubspacePropPred42 (fun F _ _ ι κ _ _ => IsMvpolyPolyLogExistsPred4 F ι κ) B

section Mirror
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → WittSubspaceNs46 p)
def submoduleAbsDef_4 : CoreArithmeticNs2806 ι V → Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (SubmoduleStruct50 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N)
  | .t z T θ => poly_deriv_ne_zero_of_inf_place_finrank_lem p dep _ N (submoduleDef_36 dep _ (y z) (wittSubspaceDef_564 T) (θ * N))
  | .c ω γ => poly_deriv_ne_zero_of_inf_place_finrank_lem p dep _ N (IsSubmoduleAbsLtPred2 p dep _ (fun l => (ω l : ℝ)) (γ * N))
def finrankDef_26 (x x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) : ℝ :=
  finrankSubmoduleDef_6 (x.eval (submoduleAbsDef_4 p dep N y)) (x'.eval (submoduleAbsDef_4 p dep N y)) /
    Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (SubmoduleStruct50 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N)
end Mirror

section Machine
variable {F : Type} [Field F] [NumberField F] (T : WittSubspaceNs848)

structure LogStruct30 (Q : ℕ) (J : ℝ) (q : ℕ) (M : 𝓞 F) (y : T.V → T.ι → 𝓞 F) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (logHeightFinrankDef_2 (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  norm_lt_of_prime_lem : ∀ r ∈ T.rules, ∀ f ∈ r.pl, y r.z f.ϖ ∣ M ∧ 2 * logNorm (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J
  flat : idealFinrankLogDef_2 T.n F ≤ J ∧ (∀ l, idealFinrankLogDef_2 T.n F ≤ T.τ l * J) ∧ (∀ v l, SumStruct134 T.n (y v l)) ∧
    ∀ v ∈ T.small, ∀ l, ∃ c : ℤ, y v l = c

variable (F) in
def IsWittPrimeExistsPred6 (Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → logNorm M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, LogStruct30 T Q J q M y e → ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittSubspaceNs46 p) (N : ℝ),
      p ≠ q ∧ IsUnit (σ M) ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y' : T.V → T.ι → WittSubspaceNs46 p,
        (∀ v l, (q : WittSubspaceNs46 p) ^ e v l * y' v l = (WittVector.frobenius)^[T.n - T.dep l] (σ (y v l))) →
        E.IsPolynomialRingsLePred6 T (finrankDef_26 p T.dep N y') (fun v l => logNorm (y v l) / J) (1 / T.k)
end Machine

def IsWittSubspaceLePred48 (T : WittSubspaceNs848) : Prop := ∀ r ∈ T.rules, r.pl.length ≤ 1

def WittSubspaceStruct128 (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : WittSubspaceNs848) (J : ℝ), T.MatrixLinearNs126 → IsWittSubspaceLePred48 T → (∀ l, T.τ l ≤ 1) →
    artinGaloisDef_10 (B T.k) F ≤ J → IsWittPrimeExistsPred6 F T (B T.k) J

def IsWittSubspaceEqPred942 : Prop := ∀ B : ℕ → ℕ, WittSubspaceStruct128 B → IsSubmodulePrimeAbsEqPred (E.constantC B)
def IsWittSubspaceEqPred1538 : Prop := ∀ B : ℕ → ℕ, IsSubmodulePrimeAbsEqPred B → IsWittSubspaceEqPred500 (E.constantH B)
end Arithmetic2.AllDegreesForm

namespace Arithmetic2.AllDegreesForm
def wittSubspaceDef_166 (B : ℕ → ℕ) (k : ℕ) : ℕ := 100 * k ^ 2 * (B (8 * k ^ 2) + 1)
def IsWittSubspaceEqPred360 : Prop := ∀ B : ℕ → ℕ, IsWittSubspaceEqPred500 B → IsWittSubspaceEqPred1580 (wittSubspaceDef_166 B)

theorem witt_subspace_prop_lem_922 {B : ℕ → ℕ} (hM : WittSubspaceStruct128 B) (h₁ : IsWittSubspaceEqPred942) (h₂ : IsWittSubspaceEqPred1538) (h₃ : IsWittSubspaceEqPred360) :
    IsWittSubspaceEqPred1580 (wittSubspaceDef_166 (E.constantH (E.constantC B))) := h₃ _ (h₂ _ (h₁ _ hM))
end Arithmetic2.AllDegreesForm
