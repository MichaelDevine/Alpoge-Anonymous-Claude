import Proofs.WittVector.WittNumberFieldPlace11

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain

abbrev Ext (ι Φ Ψ : Type) : Type := ι ⊕ Fin 4 ⊕ Φ × Bool ⊕ Φ × Ψ × Bool
open Classical in
def mvpolyFinsetSumDef_13 {ι κ Φ Ψ : Type} [Fintype Φ] (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) : κ ⊕ Unit ⊕ Φ × Ψ × Bool → MvPolynomial (Ext ι Φ Ψ) ℤ
  | .inl i => rename .inl (ρ i)
  | .inr (.inl _) => X (.inr (.inl 1)) * ∑ f, X (.inr (.inr (.inl (f, false)))) * rename .inl (Λ f) -
      X (.inr (.inl 3)) * X (.inr (.inl 0)) - ∑ f, X (.inr (.inr (.inl (f, true)))) * rename .inl (Λ f)
  | .inr (.inr (f, ψ, false)) => if ψ ∈ use f then (1 + X (.inr (.inl 2)) * X (.inr (.inl 0))) *
      X (.inr (.inr (.inr (f, ψ, false)))) - X (.inr (.inr (.inl (f, false)))) * rename .inl (μ f ψ) else 0
  | .inr (.inr (f, ψ, true)) => if ψ ∈ use f then X (.inr (.inr (.inl (f, true)))) * rename .inl (μ f ψ) -
      X (.inr (.inr (.inr (f, ψ, true)))) * X (.inr (.inl 0)) else 0
def aux_sym_383 (p : ℕ) [Fact p.Prime] (n : ℕ) {ι Φ Ψ : Type} : AuxNs1114 p n ι →ₐ[aux_sym_1256.aux_sym_7932 p] AuxNs1114 p n (Ext ι Φ Ψ) :=
  ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) fun l => aux_sym_3790 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) (.inl l)

def numberFieldLogDef_26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → ∃ Δ : 𝓞 F, Δ ≠ 0 ∧
  (∀ x, auxDef_11231 n (Δ * x)) ∧ 4 * (aux_sym_2211 Δ + Real.log (3 * finrankExpDef F)) ≤ numberFieldFinrankLogDef_47 n F ∧ 40 ≤ numberFieldFinrankLogDef_47 n F
def numberFieldPlaceFinrankDef_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : aux_sym_280 F n k ι κ Φ Ψ) (Δ : 𝓞 F), Fintype.card Φ ≤ k → Δ ≠ 0 → 4 * (aux_sym_2211 Δ + Real.log (3 * finrankExpDef F)) ≤ c.θ →
  40 ≤ c.θ → ∃ y : Φ → 𝓞 F, (∀ f, Δ * ∏ g, aeval c.z (c.Λ g) ∣ y f) ∧
    (∀ f, ∀ ψ ∈ c.use f, aux_sym_2211 (y f * aeval c.z (c.μ f ψ)) ≤ (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ) ∧
    (∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * (12 * k ^ 3 * c.θ)) ∧
    ∑ f, y f * aeval c.z (c.Λ f) ≠ 0 ∧ aux_sym_4393 (∑ f, y f * aeval c.z (c.Λ f)) ≤ 12 * k ^ 3 * c.θ ∧
    finrank ℚ F * ((10 * k ^ 3 - c.E) * c.θ - 2) + ∑ v : InfinitePlace F, v.mult * c.V v ≤
      finrank ℚ F * aux_sym_4393 (∑ f, y f * aeval c.z (c.Λ f))
def numberFieldPlaceFinrankDef_89 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : aux_sym_280 F n k ι κ Φ Ψ) (Δ Θ : 𝓞 F), Δ ≠ 0 → Θ ≠ 0 → 4 * (aux_sym_2211 Δ + Real.log (3 * finrankExpDef F)) ≤ c.θ →
  ∏ g, aeval c.z (c.Λ g) ∣ Θ → ∃ U M : 𝓞 F, U ≠ 0 ∧ M ≠ 0 ∧ Δ ∣ U ∧ Δ ∣ M ∧ aux_sym_2211 M ≤ c.θ ∧
    (∀ v : InfinitePlace F, house (U : F) ≤ 3 * v U) ∧ aux_sym_2211 U ≤ aux_sym_4393 Θ + (k ^ 3 + 1) * c.θ ∧
    finrank ℚ F * aux_sym_4393 Θ + ∑ v ∈ c.S, ((c.up v : ℝ) - aux_sym_61 v (aeval c.z (c.Λ (c.fin v)))) * aux_sym_127 v ≤
      finrank ℚ F * aux_sym_4393 U ∧
    ∀ x : 𝓞 F, ∃ (A₀ : 𝓞 F) (B : Φ → 𝓞 F), M * Θ * x = A₀ * U + ∑ f, B f * aeval c.z (c.Λ f) ∧ Δ ∣ A₀ ∧
      ∀ f, Δ ∣ B f ∧ aux_sym_2211 (B f) ≤ aux_sym_2211 U + c.θ ∧ ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ)
def AuxNs2269 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (y : Φ → 𝓞 F) (u : 𝓞 F)
  (N : ℤ) (b : ℝ), u ≠ 0 → (∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * b) →
  ∃ m : 𝓞 F, aux_sym_2211 ((N : 𝓞 F) + m * u) ≤ aux_sym_2211 u + Fintype.card Φ * b + Real.log (3 * finrankExpDef F) ∧
    ∀ f, aux_sym_2211 (((N : 𝓞 F) + m * u) * y f) ≤ aux_sym_2211 u + Fintype.card Φ * b + Real.log (3 * finrankExpDef F)
structure NumberFieldPlaceFinrankStruct {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} [Fintype Φ] (c : aux_sym_280 F n k ι κ Φ Ψ) where
  Δ : 𝓞 F
  y : Φ → 𝓞 F
  U : 𝓞 F
  M : 𝓞 F
  ne : Δ ≠ 0 ∧ U ≠ 0 ∧ M ≠ 0 ∧ ∑ f, y f * aeval c.z (c.Λ f) ≠ 0
  flat : (∀ x, auxDef_11231 n (Δ * x)) ∧ Δ ∣ U ∧ Δ ∣ M ∧ ∀ f, Δ ∣ y f
  small : 4 * (aux_sym_2211 Δ + Real.log (3 * finrankExpDef F)) ≤ numberFieldFinrankLogDef_47 n F ∧ 40 ≤ c.θ ∧ aux_sym_2211 M ≤ c.θ ∧ aux_sym_2211 U ≤ 14 * k ^ 3 * c.θ ∧
    aux_sym_4393 (∑ f, y f * aeval c.z (c.Λ f)) ≤ 12 * k ^ 3 * c.θ
  term : ∀ f, ∀ ψ ∈ c.use f, aux_sym_2211 (y f * aeval c.z (c.μ f ψ)) ≤ (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ
  mean : ∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * (12 * k ^ 3 * c.θ)
  place : (∀ v : InfinitePlace F, house (U : F) ≤ 3 * v U) ∧ (10 * k ^ 3 + 3) * c.θ ≤ aux_sym_4393 U
  solve : ∀ x : 𝓞 F, ∃ (A₀ : 𝓞 F) (B : Φ → 𝓞 F), M * (∑ f, y f * aeval c.z (c.Λ f)) * x =
    A₀ * U + ∑ f, B f * aeval c.z (c.Λ f) ∧ Δ ∣ A₀ ∧
      ∀ f, Δ ∣ B f ∧ aux_sym_2211 (B f) ≤ aux_sym_2211 U + c.θ ∧ ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ)
def numberFieldCardDef_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : aux_sym_280 F n k ι κ Φ Ψ), 0 < n → Fintype.card Φ ≤ k → Nonempty (NumberFieldPlaceFinrankStruct c)
def numberFieldLogCardDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : aux_sym_280 F n k ι κ Φ Ψ) (H : NumberFieldPlaceFinrankStruct c) (q i : ℕ), 3 ≤ k → Fintype.card Φ ≤ k → 2 ≤ q → i * Real.log q ≤ c.θ →
  c.θ ≤ (i + 1) * Real.log q → 0 < i → ∃ (Y : Ext ι Φ Ψ → 𝓞 F) (e : Ext ι Φ Ψ → ℕ),
    (∀ l, Y (.inl l) = c.z l ∧ e (.inl l) = c.w l * i) ∧ Y (.inr (.inl 0)) = H.U ∧ Y (.inr (.inl 1)) = H.M ∧
    e (.inr (.inl 1)) = i ∧ (∀ f ψ, e (.inr (.inr (.inr (f, ψ, false)))) = (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i ∧
      (ψ ∈ c.use f → Y (.inr (.inr (.inr (f, ψ, false)))) = H.y f * aeval c.z (c.μ f ψ))) ∧
    (∀ l, auxDef_11231 n (Y l) ∧ e l * Real.log q ≤ 200 * k ^ 4 * c.θ ∧ aux_sym_2211 (Y l) - e l * Real.log q ≤ 20 * k ^ 3 * Real.log q) ∧
    ∀ j, aeval (fun l => (Y l : F) / (q : F) ^ e l) (mvpolyFinsetSumDef_13 c.ρ c.Λ c.μ c.use j) = 0
def AuxNs5262 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k k' G E : ℕ) (ι κ Φ Ψ : Type) [Fintype Φ] (w : ι → ℕ)
  (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ) (lam : Φ → ℕ) (μ : Φ → Ψ → MvPolynomial ι ℤ) (mu : Φ → Ψ → ℕ)
  (use : Φ → Finset Ψ) (τ : Ext ι Φ Ψ → ℝ) (t : ℝ) (P : AuxNs1114 p n ι), 0 < n → k + 3 ≤ k' → 0 ≤ t → (∀ l, τ (.inl l) = w l * t) →
  τ (.inr (.inl 1)) = t → (∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤ ((G : ℝ) - E - lam f + mu f ψ) * t) →
  P ∈ submoduleDef_45 p _ _ 1 k → (∀ f, AuxNs562 p n k ρ w (Λ f) (μ f) (mu f) (use f) (E + lam f) P) →
  ∃ R : Φ → Ψ → AuxNs1114 p n ι,
    aux_sym_9980 p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ use f, aux_sym_9980 p n (X (.inr (.inr (.inr (f, ψ, false))))) * aux_sym_383 p n (R f ψ) ∈
      wittMvpolySubmoduleDef_24 p n k' (fun i => map (Int.castRingHom (AuxNs265 p)) (mvpolyFinsetSumDef_13 ρ Λ μ use i)) (fun _ => .inr (.inl 0))
        (fun _ => 1) τ (fun _ => (G + 1) * t) 1 ∧
    ∀ f, aux_sym_9980 p n (Λ f) * P - ∑ ψ ∈ use f, aux_sym_9980 p n (μ f ψ) * R f ψ ∈ submoduleDef_112 p n k ρ
def AuxNs1159 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (ι κ : Type) (ρ : κ → MvPolynomial ι ℤ) (z : ι → AuxNs265 p), 0 < n →
  (∀ f, ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) z (aux_sym_9980 p n f) = (aeval z f).coeff 0 ^ p ^ (n - 1)) ∧
  (∀ f j, j < n → ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) z ((symbol p n f).coeff j) = (aeval z f).coeff j) ∧
  ((∀ i, aeval z (ρ i) = 0) → ∀ P ∈ submoduleDef_112 p n k ρ, ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) z P = 0) ∧
  ∀ (Φ Ψ : Type) (z' : Ext ι Φ Ψ → AuxNs265 p) (P : AuxNs1114 p n ι), ev (aux_sym_1256.aux_sym_7932 p) (fun _ => n) z' (aux_sym_383 p n P) =
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (fun l => z' (.inl l)) P

def auxDef_2018 : Prop := numberFieldDef_59 → numberFieldPlaceProdDef_3 → numberFieldLogDef_26
def AuxNs571 : Prop := numberFieldPlaceProdDef_2 → numberFieldPlaceFinrankDef_4
def AuxNs1980 : Prop := numberFieldPlaceProdDef_3 → numberFieldPlaceDef_8 → numberFieldPlaceFinrankDef_89
def auxDef_6701 : Prop := numberFieldPlaceProdDef_2 → AuxNs2269
def auxDef_1530 : Prop := numberFieldLogDef_26 → numberFieldPlaceFinrankDef_4 → numberFieldPlaceFinrankDef_89 → numberFieldCardDef_6
def AuxNs5823 : Prop := auxDef_5163 → AuxNs2269 → numberFieldLogCardDef_2
def AuxNs5151 : Prop := numberFieldCardDef_6 → numberFieldLogCardDef_2 → AuxNs5262 → AuxNs1159 → auxDef_239

end aux_sym_5167.Flat
