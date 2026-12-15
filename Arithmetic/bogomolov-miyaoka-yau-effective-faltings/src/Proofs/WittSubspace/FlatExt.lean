import Proofs.WittSubspace.FlatConvexMeasureNs280

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain

abbrev Ext (ι Φ Ψ : Type) : Type := ι ⊕ Fin 4 ⊕ Φ × Bool ⊕ Φ × Ψ × Bool
open Classical in
def mvpolyPolyAbsDef_66 {ι κ Φ Ψ : Type} [Fintype Φ] (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) : κ ⊕ Unit ⊕ Φ × Ψ × Bool → MvPolynomial (Ext ι Φ Ψ) ℤ
  | .inl i => rename .inl (ρ i)
  | .inr (.inl _) => X (.inr (.inl 1)) * ∑ f, X (.inr (.inr (.inl (f, false)))) * rename .inl (Λ f) -
      X (.inr (.inl 3)) * X (.inr (.inl 0)) - ∑ f, X (.inr (.inr (.inl (f, true)))) * rename .inl (Λ f)
  | .inr (.inr (f, ψ, false)) => if ψ ∈ use f then (1 + X (.inr (.inl 2)) * X (.inr (.inl 0))) *
      X (.inr (.inr (.inr (f, ψ, false)))) - X (.inr (.inr (.inl (f, false)))) * rename .inl (μ f ψ) else 0
  | .inr (.inr (f, ψ, true)) => if ψ ∈ use f then X (.inr (.inr (.inl (f, true)))) * rename .inl (μ f ψ) -
      X (.inr (.inr (.inr (f, ψ, true)))) * X (.inr (.inl 0)) else 0
def extend_2 (p : ℕ) [Fact p.Prime] (n : ℕ) {ι Φ Ψ : Type} : ConvexMeasureNs280 p n ι →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] ConvexMeasureNs280 p n (Ext ι Φ Ψ) :=
  ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) fun l => threeSiteGhzOrWittVar p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl l)

def LogStruct38 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → ∃ Δ : 𝓞 F, Δ ≠ 0 ∧
  (∀ x, SumStruct134 n (Δ * x)) ∧ 4 * (logHeightFinrankDef_2 Δ + Real.log (3 * finrankExpDef_4 F)) ≤ idealFinrankLogDef_2 n F ∧ 40 ≤ idealFinrankLogDef_2 n F
def InfPlaceFinrankLogStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : CombinatoricsGraphNs30 F n k ι κ Φ Ψ) (Δ : 𝓞 F), Fintype.card Φ ≤ k → Δ ≠ 0 → 4 * (logHeightFinrankDef_2 Δ + Real.log (3 * finrankExpDef_4 F)) ≤ c.θ →
  40 ≤ c.θ → ∃ y : Φ → 𝓞 F, (∀ f, Δ * ∏ g, aeval c.z (c.Λ g) ∣ y f) ∧
    (∀ f, ∀ ψ ∈ c.use f, logHeightFinrankDef_2 (y f * aeval c.z (c.μ f ψ)) ≤ (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ) ∧
    (∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * (12 * k ^ 3 * c.θ)) ∧
    ∑ f, y f * aeval c.z (c.Λ f) ≠ 0 ∧ logNorm (∑ f, y f * aeval c.z (c.Λ f)) ≤ 12 * k ^ 3 * c.θ ∧
    finrank ℚ F * ((10 * k ^ 3 - c.E) * c.θ - 2) + ∑ v : InfinitePlace F, v.mult * c.V v ≤
      finrank ℚ F * logNorm (∑ f, y f * aeval c.z (c.Λ f))
def InfPlaceFinrankLogStruct10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : CombinatoricsGraphNs30 F n k ι κ Φ Ψ) (Δ Θ : 𝓞 F), Δ ≠ 0 → Θ ≠ 0 → 4 * (logHeightFinrankDef_2 Δ + Real.log (3 * finrankExpDef_4 F)) ≤ c.θ →
  ∏ g, aeval c.z (c.Λ g) ∣ Θ → ∃ U M : 𝓞 F, U ≠ 0 ∧ M ≠ 0 ∧ Δ ∣ U ∧ Δ ∣ M ∧ logHeightFinrankDef_2 M ≤ c.θ ∧
    (∀ v : InfinitePlace F, house (U : F) ≤ 3 * v U) ∧ logHeightFinrankDef_2 U ≤ logNorm Θ + (k ^ 3 + 1) * c.θ ∧
    finrank ℚ F * logNorm Θ + ∑ v ∈ c.S, ((c.up v : ℝ) - nat_deg_exists_lem v (aeval c.z (c.Λ (c.fin v)))) * mass_2 v ≤
      finrank ℚ F * logNorm U ∧
    ∀ x : 𝓞 F, ∃ (A₀ : 𝓞 F) (B : Φ → 𝓞 F), M * Θ * x = A₀ * U + ∑ f, B f * aeval c.z (c.Λ f) ∧ Δ ∣ A₀ ∧
      ∀ f, Δ ∣ B f ∧ logHeightFinrankDef_2 (B f) ≤ logHeightFinrankDef_2 U + c.θ ∧ ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ)
def WittSubspaceNs370 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (y : Φ → 𝓞 F) (u : 𝓞 F)
  (N : ℤ) (b : ℝ), u ≠ 0 → (∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * b) →
  ∃ m : 𝓞 F, logHeightFinrankDef_2 ((N : 𝓞 F) + m * u) ≤ logHeightFinrankDef_2 u + Fintype.card Φ * b + Real.log (3 * finrankExpDef_4 F) ∧
    ∀ f, logHeightFinrankDef_2 (((N : 𝓞 F) + m * u) * y f) ≤ logHeightFinrankDef_2 u + Fintype.card Φ * b + Real.log (3 * finrankExpDef_4 F)
structure LogSumStruct {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} [Fintype Φ] (c : CombinatoricsGraphNs30 F n k ι κ Φ Ψ) where
  Δ : 𝓞 F
  y : Φ → 𝓞 F
  U : 𝓞 F
  M : 𝓞 F
  ne : Δ ≠ 0 ∧ U ≠ 0 ∧ M ≠ 0 ∧ ∑ f, y f * aeval c.z (c.Λ f) ≠ 0
  flat : (∀ x, SumStruct134 n (Δ * x)) ∧ Δ ∣ U ∧ Δ ∣ M ∧ ∀ f, Δ ∣ y f
  small : 4 * (logHeightFinrankDef_2 Δ + Real.log (3 * finrankExpDef_4 F)) ≤ idealFinrankLogDef_2 n F ∧ 40 ≤ c.θ ∧ logHeightFinrankDef_2 M ≤ c.θ ∧ logHeightFinrankDef_2 U ≤ 14 * k ^ 3 * c.θ ∧
    logNorm (∑ f, y f * aeval c.z (c.Λ f)) ≤ 12 * k ^ 3 * c.θ
  term : ∀ f, ∀ ψ ∈ c.use f, logHeightFinrankDef_2 (y f * aeval c.z (c.μ f ψ)) ≤ (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ
  mean : ∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * (12 * k ^ 3 * c.θ)
  place : (∀ v : InfinitePlace F, house (U : F) ≤ 3 * v U) ∧ (10 * k ^ 3 + 3) * c.θ ≤ logNorm U
  solve : ∀ x : 𝓞 F, ∃ (A₀ : 𝓞 F) (B : Φ → 𝓞 F), M * (∑ f, y f * aeval c.z (c.Λ f)) * x =
    A₀ * U + ∑ f, B f * aeval c.z (c.Λ f) ∧ Δ ∣ A₀ ∧
      ∀ f, Δ ∣ B f ∧ logHeightFinrankDef_2 (B f) ≤ logHeightFinrankDef_2 U + c.θ ∧ ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ)
def CardStruct46 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : CombinatoricsGraphNs30 F n k ι κ Φ Ψ), 0 < n → Fintype.card Φ ≤ k → Nonempty (LogSumStruct c)
def LogCardStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : CombinatoricsGraphNs30 F n k ι κ Φ Ψ) (H : LogSumStruct c) (q i : ℕ), 3 ≤ k → Fintype.card Φ ≤ k → 2 ≤ q → i * Real.log q ≤ c.θ →
  c.θ ≤ (i + 1) * Real.log q → 0 < i → ∃ (Y : Ext ι Φ Ψ → 𝓞 F) (e : Ext ι Φ Ψ → ℕ),
    (∀ l, Y (.inl l) = c.z l ∧ e (.inl l) = c.w l * i) ∧ Y (.inr (.inl 0)) = H.U ∧ Y (.inr (.inl 1)) = H.M ∧
    e (.inr (.inl 1)) = i ∧ (∀ f ψ, e (.inr (.inr (.inr (f, ψ, false)))) = (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i ∧
      (ψ ∈ c.use f → Y (.inr (.inr (.inr (f, ψ, false)))) = H.y f * aeval c.z (c.μ f ψ))) ∧
    (∀ l, SumStruct134 n (Y l) ∧ e l * Real.log q ≤ 200 * k ^ 4 * c.θ ∧ logHeightFinrankDef_2 (Y l) - e l * Real.log q ≤ 20 * k ^ 3 * Real.log q) ∧
    ∀ j, aeval (fun l => (Y l : F) / (q : F) ^ e l) (mvpolyPolyAbsDef_66 c.ρ c.Λ c.μ c.use j) = 0
def ArtinGaloisNs2400 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k k' G E : ℕ) (ι κ Φ Ψ : Type) [Fintype Φ] (w : ι → ℕ)
  (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ) (lam : Φ → ℕ) (μ : Φ → Ψ → MvPolynomial ι ℤ) (mu : Φ → Ψ → ℕ)
  (use : Φ → Finset Ψ) (τ : Ext ι Φ Ψ → ℝ) (t : ℝ) (P : ConvexMeasureNs280 p n ι), 0 < n → k + 3 ≤ k' → 0 ≤ t → (∀ l, τ (.inl l) = w l * t) →
  τ (.inr (.inl 1)) = t → (∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤ ((G : ℝ) - E - lam f + mu f ψ) * t) →
  P ∈ IsSubmoduleAbsLePred p _ _ 1 k → (∀ f, ArtinGaloisNs134 p n k ρ w (Λ f) (μ f) (mu f) (use f) (E + lam f) P) →
  ∃ R : Φ → Ψ → ConvexMeasureNs280 p n ι,
    mvpolyPolySubmoduleDef_26 p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ use f, mvpolyPolySubmoduleDef_26 p n (X (.inr (.inr (.inr (f, ψ, false))))) * extend_2 p n (R f ψ) ∈
      submoduleMvpolyPolyDef_8 p n k' (fun i => map (Int.castRingHom (WittSubspaceNs46 p)) (mvpolyPolyAbsDef_66 ρ Λ μ use i)) (fun _ => .inr (.inl 0))
        (fun _ => 1) τ (fun _ => (G + 1) * t) 1 ∧
    ∀ f, mvpolyPolySubmoduleDef_26 p n (Λ f) * P - ∑ ψ ∈ use f, mvpolyPolySubmoduleDef_26 p n (μ f ψ) * R f ψ ∈ submodulePrimeDef_6 p n k ρ
def ArtinGaloisNs432 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (ι κ : Type) (ρ : κ → MvPolynomial ι ℤ) (z : ι → WittSubspaceNs46 p), 0 < n →
  (∀ f, ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) z (mvpolyPolySubmoduleDef_26 p n f) = (aeval z f).coeff 0 ^ p ^ (n - 1)) ∧
  (∀ f j, j < n → ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) z ((symbol p n f).coeff j) = (aeval z f).coeff j) ∧
  ((∀ i, aeval z (ρ i) = 0) → ∀ P ∈ submodulePrimeDef_6 p n k ρ, ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) z P = 0) ∧
  ∀ (Φ Ψ : Type) (z' : Ext ι Φ Ψ → WittSubspaceNs46 p) (P : ConvexMeasureNs280 p n ι), ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ => n) z' (extend_2 p n P) =
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (fun l => z' (.inl l)) P

def IsWittSubspaceEqPred210 : Prop := IdealStruct28 → InfPlaceIdealNormIdealStruct18 → LogStruct38
def WittSubspaceNs96 : Prop := InfPlaceIdealNormIdealStruct10 → InfPlaceFinrankLogStruct
def AbelianHeightsNs172 : Prop := InfPlaceIdealNormIdealStruct18 → InfPlaceStruct2 → InfPlaceFinrankLogStruct10
def IsWittSubspaceEqPred778 : Prop := InfPlaceIdealNormIdealStruct10 → WittSubspaceNs370
def IsWittSubspaceEqPred158 : Prop := LogStruct38 → InfPlaceFinrankLogStruct → InfPlaceFinrankLogStruct10 → CardStruct46
def WittSubspaceNs1026 : Prop := AbelianHeightsStruct108 → WittSubspaceNs370 → LogCardStruct
def WittSubspaceNs890 : Prop := CardStruct46 → LogCardStruct → ArtinGaloisNs2400 → ArtinGaloisNs432 → IsMvpolyPolyIdealLtPred2

end Arithmetic2.Flat
