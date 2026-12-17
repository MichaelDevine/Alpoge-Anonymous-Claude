import Proofs.NumberField.NumberFieldMvpolyFinrank81

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain

section AuxNs1114
variable (p : ℕ) [Fact p.Prime] (n : ℕ) {ι κ Ψ : Type}
abbrev AuxNs1114 (ι : Type) : Type := AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n
def symbol (f : MvPolynomial ι ℤ) : WittVector p (AuxNs1114 p n ι) :=
  eval₂ (Int.castRingHom _) (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) f
def aux_sym_9980 (f : MvPolynomial ι ℤ) : AuxNs1114 p n ι := aux_sym_2528 p _ _ (map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) f)
def submoduleDef_112 (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) : Submodule (aux_sym_1256.aux_sym_7932 p) (AuxNs1114 p n ι) :=
  aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (fun i => symbol p n (ρ i)) * submoduleDef_45 p _ _ 1 k
def AuxNs562 (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (w : ι → ℕ) (Λ : MvPolynomial ι ℤ) (μ : Ψ → MvPolynomial ι ℤ) (m : Ψ → ℕ)
    (use : Finset Ψ) (E : ℕ) (P : AuxNs1114 p n ι) : Prop :=
  aux_sym_9980 p n Λ * P ∈ (⨆ ψ ∈ use, Submodule.span (aux_sym_1256.aux_sym_7932 p) {aux_sym_9980 p n (μ ψ)} *
    (submoduleDef_45 p _ _ 1 k ⊓ submoduleDef_45 p _ _ (fun l => (w l : ℝ)) ((E : ℝ) - m ψ))) ⊔ submoduleDef_112 p n k ρ
end AuxNs1114

def aux_sym_61 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) : ℕ :=
  multiplicity v.asIdeal (Ideal.span {x})
def aux_sym_127 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : ℝ := Real.log (Ideal.absNorm v.asIdeal)
def AuxNs2025 {ι : Type} (k : ℕ) (w : ι → ℕ) (f : MvPolynomial ι ℤ) (D : ℕ) : Prop :=
  f.totalDegree ≤ k ∧ (∀ a, |f.coeff a| ≤ 2 ^ k) ∧ f.IsWeightedHomogeneous w D ∧ D ≤ k ^ 2

structure aux_sym_280 (F : Type) [Field F] [NumberField F] (n k : ℕ) (ι κ Φ Ψ : Type) where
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
  size : numberFieldFinrankLogDef_47 n F ≤ θ ∧ E ≤ k ∧ ∀ l, 0 < w l ∧ w l ≤ k ∧ auxDef_11231 n (z l) ∧ aux_sym_2211 (z l) ≤ w l * θ
  rel : ∀ i, (∃ D, AuxNs2025 k w (ρ i) D) ∧ aeval z (ρ i) = 0
  lead : ∀ f, AuxNs2025 k w (Λ f) (lam f) ∧ aeval z (Λ f) ≠ 0 ∧ aux_sym_2211 (aeval z (Λ f)) ≤ lam f * θ
  term : ∀ f, ∀ ψ ∈ use f, AuxNs2025 k w (μ f ψ) (mu f ψ) ∧ aux_sym_2211 (aeval z (μ f ψ)) ≤ mu f ψ * θ
  finite : ∀ v ∈ S, ∀ ψ ∈ use (fin v), aeval z (μ (fin v) ψ) ∈ v.asIdeal ^ up v
  infinite : ∀ v : InfinitePlace F, ∀ ψ ∈ use (inf v),
    v ((aeval z (μ (inf v) ψ) : 𝓞 F) : F) * Real.exp (V v + lam (inf v) * θ) ≤
      v ((aeval z (Λ (inf v)) : 𝓞 F) : F) * Real.exp (mu (inf v) ψ * θ)
  bounded : ∑ v ∈ S, up v * aux_sym_127 v + ∑ v : InfinitePlace F, v.mult * |V v| ≤ finrank ℚ F * (k ^ 3 * θ)
  aux_sym_10411 : finrank ℚ F * ((E + 4) * θ) ≤
    ∑ v ∈ S, ((up v : ℝ) - aux_sym_61 v (aeval z (Λ (fin v)))) * aux_sym_127 v + ∑ v : InfinitePlace F, v.mult * V v

def aux_sym_280.auxDef_11207 {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} (c : aux_sym_280 F n k ι κ Φ Ψ) (p : ℕ)
    [Fact p.Prime] (P : AuxNs1114 p n ι) : Prop :=
  P ∈ submoduleDef_45 p _ _ 1 k ∧ ∀ f, AuxNs562 p n k c.ρ c.w (c.Λ f) (c.μ f) (c.mu f) (c.use f) (c.E + c.lam f) P

def aux_sym_5667 (k : ℕ) : ℕ := 1000 * k ^ 4
def auxDef_13794 (B : ℕ → ℕ) (k : ℕ) : ℕ := (100 * aux_sym_5667 k * (B (aux_sym_5667 k) + 1)) ^ 2

def numberFieldFinrankRingHomDef_27 (E n a : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype ι] [Fintype κ] [Fintype Φ] [Fintype Ψ] (k : ℕ)
    (c : aux_sym_280 F n k ι κ Φ Ψ) (M : 𝓞 F), Fintype.card ι ≤ a → Fintype.card κ ≤ a → Fintype.card Φ ≤ a →
    Fintype.card Ψ ≤ a → a ≤ k → M ≠ 0 → aux_sym_4393 M ≤ k * c.θ → C k * (1 + Real.log (finrank ℚ F)) ^ E ≤ c.θ →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* AuxNs265 p) (u : AuxNs265 p), IsUnit u ∧ IsUnit (σ M) ∧ k < p ∧
      ∀ P, c.auxDef_11207 p P → ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (fun l => u ^ c.w l * σ (c.z l)) P = 0

def auxDef_239 : Prop := ∀ (E n a : ℕ) (B : ℕ → ℕ), 0 < n → 3 ≤ a → numberFieldFinrankLogDef_99 E n (5 * a ^ 2) B →
  numberFieldFinrankRingHomDef_27 E n a (auxDef_13794 B)

end aux_sym_5167.Flat
