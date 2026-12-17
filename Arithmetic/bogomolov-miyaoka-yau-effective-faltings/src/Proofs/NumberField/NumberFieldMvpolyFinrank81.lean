import Proofs.WittVector.WittNumberFieldMvpoly35

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module

def numberFieldMvpolyRingHomDef_19 (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k Q : ℕ) (J : ℝ) : Prop :=
  ∀ (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 4 * numberFieldFinrankLogDef_47 n F ≤ J →
    (∀ l, numberFieldFinrankLogDef_47 n F ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ aux_sym_4393 (w j) ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (aux_sym_4393 (w j) / J)) →
    M ≠ 0 → aux_sym_4393 M ≤ k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, auxDef_11231 n (y l) ∧ e l * Real.log q ≤ τ l * J ∧ Q * (aux_sym_2211 (y l) - e l * Real.log q) ≤ J) →
      (∀ i, AuxNs296 k Q J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
      (∀ j < s, y (pl j) = w j) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* AuxNs265 p), p ≠ q ∧ IsUnit (σ M) ∧ k < p ∧
        ∀ z : ι → AuxNs265 p, (∀ l, (q : AuxNs265 p) ^ e l * z l = σ (y l)) →
          mvpolyPrimeDef_17 p n s k z (fun i => MvPolynomial.map (Int.castRingHom (AuxNs265 p)) (ρ i)) pl g τ γ

def numberFieldFinrankLogDef_99 (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ), Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → B k * (1 + Real.log (finrank ℚ F)) ^ E ≤ J → numberFieldMvpolyRingHomDef_19 F ι κ n s k (B k) J

end aux_sym_5167.Flat
