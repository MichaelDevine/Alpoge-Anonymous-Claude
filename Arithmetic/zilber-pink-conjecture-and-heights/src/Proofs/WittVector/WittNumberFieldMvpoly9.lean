import Proofs.WittVector.WittNumberFieldMvpoly

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_10514
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)
open aux_sym_349

def auxDef_4213 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : AuxStruct7 ι Unit s k),
  auxDef_2936 (listDef_82 ι κ Unit n s k x)

def AuxNs4549 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ)
    (ρ : MvPolynomial ι (𝓞 F)) (x : ι → ℕ), Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → numberFieldMvpolyCoeffDef_7 k Q J ρ →
  aux_sym_2211 (eval (fun m => (x m : 𝓞 F)) ρ) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def AuxNs2163 : Prop := AuxNs4549 → logDef_131 → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : AuxStruct7 ι Unit s k),
    (((Q + 1) * aux_sym_5464 k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ aux_sym_4393 (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * aux_sym_5464 k : ℕ) : ℝ) * (aux_sym_2211 (y l) - e l * Real.log q) ≤ J) →
    (∀ i, numberFieldMvpolyCoeffDef_7 k ((Q + 1) * aux_sym_5464 k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → auxDef_4726 x (fun j _ => g j) τ γ →
    LogStruct6 (listDef_82 ι κ Unit n s k x) Q J q M (mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl)
      (auxDef_2857 (s := s) (k := k) n e pl)

def AuxNs3585 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
    (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* AuxNs265 p) (q : ℕ) (pl : ℕ → ι) (y : ι → 𝓞 F) (e : ι → ℕ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (z : ι → AuxNs265 p),
  q.Prime → p ≠ q → (∀ i, aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
  (∀ l, (q : AuxNs265 p) ^ e l * z l = σ (y l)) →
  (∀ v l, (q : AuxNs265 p) ^ auxDef_2857 (s := s) (k := k) n e pl v l *
      mvpolyDef_76 (s := s) (k := k) n z (fun c => MvPolynomial.map σ (ρ c)) pl v l =
      (⇑(WittVector.frobenius (p := p) (R := aux_sym_1256.aux_sym_7932 p)))^[n - aux_sym_2524 ι κ Unit n s l]
        (σ (mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl v l))) ∧
  ∀ c, eval z (MvPolynomial.map σ (ρ c)) = 0

end aux_sym_5167.aux_sym_10058.AuxStruct12
