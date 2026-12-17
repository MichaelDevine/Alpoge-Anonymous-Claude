module
public import Proofs.WittVector.WittNumberFieldMvpoly12

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField

def numberFieldPolyFinrankDef_28 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)), NumberFieldPolyFinrankStruct2 F d θ f Δ co

def numberFieldMvpolyPolyDef_16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    NumberFieldPolyFinrankStruct2 F d θ f Δ co → ∃ Nf : MvPolynomial (Fin d) ℤ, Nf.totalDegree ≤ d ∧
      (∀ a, aux_sym_17 (Nf.coeff a) ≤ aux_decl_541 d * numberFieldLogDef_31 F) ∧
      ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))

def numberFieldMvpolyPolyDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d k : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    NumberFieldPolyFinrankStruct2 F d θ f Δ co → ∀ (ι κ : Type) (ρ : κ → MvPolynomial ι (𝓞 F)) (B : ℝ),
    (∀ i, (ρ i).totalDegree ≤ k) → (∀ i a, Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ B) →
    ∃ ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ, (∀ q, (ρ' q).totalDegree ≤ k) ∧
      (∀ q a, aux_sym_17 ((ρ' q).coeff a) ≤ B + auxDef_4974 d k * numberFieldLogDef_31 F) ∧
      ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (aux_sym_5556 (Δ : 𝓞 F) (k + 1) (ρ i))

def wittNumberFieldPolyDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    NumberFieldPolyFinrankStruct2 F d θ f Δ co → ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ Δ →
    ∃ σ : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p)),
      ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p))

def numberFieldMvpolyPolyDef_15 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k J₀ Q : ℕ)
    (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    NumberFieldPolyFinrankStruct2 F d θ f Δ co → Fintype.card ι ≤ k → Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k →
    Nf.totalDegree ≤ d → (∀ a, aux_sym_17 (Nf.coeff a) ≤ aux_decl_541 d * numberFieldLogDef_31 F) →
    (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ q, (ρ' q).totalDegree ≤ k) →
    (∀ q a, aux_sym_17 ((ρ' q).coeff a) ≤ J / (((Q + 1) * aux_sym_10515 k : ℕ) : ℝ) + auxDef_4974 d k * numberFieldLogDef_31 F) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (aux_sym_5556 (Δ : 𝓞 F) (k + 1) (ρ i))) →
    AuxStruct12 (ι × Fin d) (κ × Fin d) Unit n s (aux_sym_10515 k) J₀ Q →
    J₀ ≤ J → (((Q + 1) * aux_sym_10515 k : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧
      (∀ a, (((Q + 1) * aux_sym_10515 k : ℕ) : ℝ) * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ aux_sym_17 (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (aux_sym_17 (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → aux_sym_17 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M * Δ ∧ aux_sym_10515 k < p ∧
      mvpolyPrimeAevalDef_3 p n s (aux_sym_10515 k) ρ' (fun q => τ q.1 + auxDef_4297 k) (fun j => γ j + auxDef_4297 k * k) (numberFieldMvpolyEvalDef_11 co Nf z u) g
        (fun q => co (z q.1) q.2)

def wittNumberFieldMvpolyDef_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k : ℕ)
    (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (p : ℕ) [Fact p.Prime]
    (σ : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p))),
    NumberFieldPolyFinrankStruct2 F d θ f Δ co → d ≤ k → 0 < n →
    (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ i, (ρ i).totalDegree ≤ k) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (aux_sym_5556 (Δ : 𝓞 F) (k + 1) (ρ i))) →
    ¬ (p : ℤ) ∣ Δ → (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p))) →
    mvpolyPrimeAevalDef_3 p n s (aux_sym_10515 k) ρ' (fun q => τ q.1 + auxDef_4297 k) (fun j => γ j + auxDef_4297 k * k) (numberFieldMvpolyEvalDef_11 co Nf z u) g
        (fun q => co (z q.1) q.2) →
    wittNumberFieldMvpolyDef_15 p n s k σ z ρ u g τ γ

end aux_sym_5167
