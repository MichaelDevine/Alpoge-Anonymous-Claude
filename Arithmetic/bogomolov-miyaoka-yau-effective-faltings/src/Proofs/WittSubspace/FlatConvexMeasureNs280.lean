import Proofs.PolynomialRings.FlatMvpolyPolyPrime

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain

section ConvexMeasureNs280
variable (p : ℕ) [Fact p.Prime] (n : ℕ) {ι κ Ψ : Type}
abbrev ConvexMeasureNs280 (ι : Type) : Type := CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n
def symbol (f : MvPolynomial ι ℤ) : WittVector p (ConvexMeasureNs280 p n ι) :=
  eval₂ (Int.castRingHom _) (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) f
def mvpolyPolySubmoduleDef_26 (f : MvPolynomial ι ℤ) : ConvexMeasureNs280 p n ι := IsPolynomialRingsExistsPred102 p _ _ (map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) f)
def submodulePrimeDef_6 (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (ConvexMeasureNs280 p n ι) :=
  submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (fun i => symbol p n (ρ i)) * IsSubmoduleAbsLePred p _ _ 1 k
def ArtinGaloisNs134 (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (w : ι → ℕ) (Λ : MvPolynomial ι ℤ) (μ : Ψ → MvPolynomial ι ℤ) (m : Ψ → ℕ)
    (use : Finset Ψ) (E : ℕ) (P : ConvexMeasureNs280 p n ι) : Prop :=
  mvpolyPolySubmoduleDef_26 p n Λ * P ∈ (⨆ ψ ∈ use, Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {mvpolyPolySubmoduleDef_26 p n (μ ψ)} *
    (IsSubmoduleAbsLePred p _ _ 1 k ⊓ IsSubmoduleAbsLePred p _ _ (fun l => (w l : ℝ)) ((E : ℝ) - m ψ))) ⊔ submodulePrimeDef_6 p n k ρ
end ConvexMeasureNs280

def nat_deg_exists_lem {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) : ℕ :=
  multiplicity v.asIdeal (Ideal.span {x})
def mass_2 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : ℝ := Real.log (Ideal.absNorm v.asIdeal)
def IsForm {ι : Type} (k : ℕ) (w : ι → ℕ) (f : MvPolynomial ι ℤ) (D : ℕ) : Prop :=
  f.totalDegree ≤ k ∧ (∀ a, |f.coeff a| ≤ 2 ^ k) ∧ f.IsWeightedHomogeneous w D ∧ D ≤ k ^ 2

structure CombinatoricsGraphNs30 (F : Type) [Field F] [NumberField F] (n k : ℕ) (ι κ Φ Ψ : Type) where
  θ : ℝ
  w : ι → ℕ
  z : ι → 𝓞 F
  ρ : κ → MvPolynomial ι ℤ
  Λ : Φ → MvPolynomial ι ℤ
  lam : Φ → ℕ
  μ : Φ → Ψ → MvPolynomial ι ℤ
  mu : Φ → Ψ → ℕ
  use : Φ → Finset Ψ
  S : Finset (HeightOneSpectrum (𝓞 F))
  fin : HeightOneSpectrum (𝓞 F) → Φ
  up : HeightOneSpectrum (𝓞 F) → ℕ
  inf : InfinitePlace F → Φ
  V : InfinitePlace F → ℝ
  E : ℕ
  size : idealFinrankLogDef_2 n F ≤ θ ∧ E ≤ k ∧ ∀ l, 0 < w l ∧ w l ≤ k ∧ SumStruct134 n (z l) ∧ logHeightFinrankDef_2 (z l) ≤ w l * θ
  rel : ∀ i, (∃ D, IsForm k w (ρ i) D) ∧ aeval z (ρ i) = 0
  lead : ∀ f, IsForm k w (Λ f) (lam f) ∧ aeval z (Λ f) ≠ 0 ∧ logHeightFinrankDef_2 (aeval z (Λ f)) ≤ lam f * θ
  term : ∀ f, ∀ ψ ∈ use f, IsForm k w (μ f ψ) (mu f ψ) ∧ logHeightFinrankDef_2 (aeval z (μ f ψ)) ≤ mu f ψ * θ
  finite : ∀ v ∈ S, ∀ ψ ∈ use (fin v), aeval z (μ (fin v) ψ) ∈ v.asIdeal ^ up v
  infinite : ∀ v : InfinitePlace F, ∀ ψ ∈ use (inf v),
    v ((aeval z (μ (inf v) ψ) : 𝓞 F) : F) * Real.exp (V v + lam (inf v) * θ) ≤
      v ((aeval z (Λ (inf v)) : 𝓞 F) : F) * Real.exp (mu (inf v) ψ * θ)
  bounded : ∑ v ∈ S, up v * mass_2 v + ∑ v : InfinitePlace F, v.mult * |V v| ≤ finrank ℚ F * (k ^ 3 * θ)
  abelian_heights_eq_lem_3072 : finrank ℚ F * ((E + 4) * θ) ≤
    ∑ v ∈ S, ((up v : ℝ) - nat_deg_exists_lem v (aeval z (Λ (fin v)))) * mass_2 v + ∑ v : InfinitePlace F, v.mult * V v

def CombinatoricsGraphNs30.IsArtinGaloisMemPred54 {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} (c : CombinatoricsGraphNs30 F n k ι κ Φ Ψ) (p : ℕ)
    [Fact p.Prime] (P : ConvexMeasureNs280 p n ι) : Prop :=
  P ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ ∀ f, ArtinGaloisNs134 p n k c.ρ c.w (c.Λ f) (c.μ f) (c.mu f) (c.use f) (c.E + c.lam f) P

def wittSubspaceDef_548 (k : ℕ) : ℕ := 1000 * k ^ 4
def wittSubspaceDef_1022 (B : ℕ → ℕ) (k : ℕ) : ℕ := (100 * wittSubspaceDef_548 k * (B (wittSubspaceDef_548 k) + 1)) ^ 2

def FinrankLogPrimeStruct (E n a : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype ι] [Fintype κ] [Fintype Φ] [Fintype Ψ] (k : ℕ)
    (c : CombinatoricsGraphNs30 F n k ι κ Φ Ψ) (M : 𝓞 F), Fintype.card ι ≤ a → Fintype.card κ ≤ a → Fintype.card Φ ≤ a →
    Fintype.card Ψ ≤ a → a ≤ k → M ≠ 0 → logNorm M ≤ k * c.θ → C k * (1 + Real.log (finrank ℚ F)) ^ E ≤ c.θ →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittSubspaceNs46 p) (u : WittSubspaceNs46 p), IsUnit u ∧ IsUnit (σ M) ∧ k < p ∧
      ∀ P, c.IsArtinGaloisMemPred54 p P → ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (fun l => u ^ c.w l * σ (c.z l)) P = 0

def IsMvpolyPolyIdealLtPred2 : Prop := ∀ (E n a : ℕ) (B : ℕ → ℕ), 0 < n → 3 ≤ a → FinrankLogCardStruct2 E n (5 * a ^ 2) B →
  FinrankLogPrimeStruct E n a (wittSubspaceDef_1022 B)

end Arithmetic2.Flat
