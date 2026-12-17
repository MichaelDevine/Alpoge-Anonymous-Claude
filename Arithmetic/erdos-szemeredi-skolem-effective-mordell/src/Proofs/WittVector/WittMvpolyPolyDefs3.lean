module
public import Proofs.WittVector.WittMvpolyPoly42

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)

structure AuxNs347 (ι κ : Type) [Fintype ι] [Fintype κ] (c N : ℕ) where
  ρ : κ → MvPolynomial ι ℤ
  Δ : MvPolynomial ι ℤ
  η : ι → MvPolynomial (ι ⊕ Option κ) ℤ
  mvpoly_fld_4 : ∀ i, (ρ i).totalDegree ≤ c
  mvpoly_fld_9 : Δ.totalDegree ≤ c
  support : ∀ l, ∀ m ∈ (η l).support, 1 ≤ ∑ i, m (.inr (some i)) ∧ m (.inr none) ≤ 2 * ∑ i, m (.inr (some i)) ∧
    ∑ l', m (.inl l') ≤ c * ∑ i, m (.inr (some i))
  aeval_fld : ∀ i, aeval (fun l => X (.inl l) + η l) (ρ i) - (rename .inl (ρ i) - X (.inr (some i))) ∈
    Ideal.span (Set.range fun i : κ => (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ)) ^ N ⊔
      Ideal.span {X (.inr none) * rename .inl Δ - 1}

namespace AuxNs347
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : AuxNs347 ι κ c p) (K : Type) [Field K]

def shift : AuxNs536 K 2 ι →ₐ[K] AuxNs536 K 2 (ι ⊕ Option κ) := ev K _ fun l =>
  aux_sym_3790 p (fun _ : ι ⊕ Option κ => 2) K (.inl l) + WittVector.teichmuller p ((wittMvpolyAevalDef_2 p K (S.η l)).coeff 0)

def wittPolyCoeffDef_2 : aux_sym_3628 p (ι ⊕ Option κ) (Polynomial (Polynomial (AuxNs536 K 2 ι)))
  | .inl l => WittVector.map (Polynomial.C.comp Polynomial.C) (aux_sym_3790 p (fun _ : ι => 2) K l)
  | .inr none => WittVector.teichmuller p (Polynomial.C Polynomial.X)
  | .inr (some i) => WittVector.teichmuller p
      (Polynomial.X * Polynomial.C (Polynomial.C ((wittMvpolyAevalDef_2 p K (S.ρ i)).coeff 0)))

def aux_decl_93 (A : AuxNs536 K 2 ι) : AuxNs536 K 2 ι :=
  ∑ j ∈ Finset.range p, Polynomial.eval ((wittMvpolyAevalDef_2 p K S.Δ).coeff 0)
    (Polynomial.reflect (2 * p) ((ev K _ (S.wittPolyCoeffDef_2 K) (S.shift K A)).coeff j))

def idealCoeffOptionDef : Ideal (AuxNs536 K 2 (ι ⊕ Option κ)) :=
  Ideal.span (Set.range fun i : κ => (wittMvpolyAevalDef_2 p K (X (.inr (some i)))).coeff 0) ^ p ⊔
    Ideal.span {(wittMvpolyAevalDef_2 p K (X (.inr none) * rename .inl S.Δ - 1)).coeff 0}
end AuxNs347

def auxDef_8277 (P : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (c p : ℕ) [Fact p.Prime] (_ : AuxNs347 ι κ c p) (K : Type)
    [Field K], Prop) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (c p : ℕ) [Fact p.Prime] (S : AuxNs347 ι κ c p)
  (K : Type) [Field K] [CharP K p], P ι κ c p S K

def auxDef_5860 : Prop := auxDef_8277 fun ι _ _ _ c p _ S K _ => ∀ (τ : ι → ℝ) (t₀ s γ : ℝ), 0 ≤ t₀ → 0 ≤ s →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ submoduleDef_45 p _ K τ γ,
    S.shift K A ∈ submoduleDef_45 p _ K (Sum.elim τ fun e => e.elim s fun _ => -(2 * s + c * t₀)) γ

def auxDef_7689 : Prop := auxDef_8277 fun ι _ _ _ c p _ S K _ => ∀ (τ : ι → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ submoduleDef_45 p _ K τ γ, S.aux_decl_93 K A ∈ submoduleDef_45 p _ K τ (γ + 4 * c * t₀)

def auxDef_13002 : Prop := auxDef_8277 fun _ _ _ _ _ p _ S K _ => IsLinearMap K (S.aux_decl_93 K) ∧
  ∀ h A, S.aux_decl_93 K (aux_sym_9980 p K h * A) = aux_sym_9980 p K h * S.aux_decl_93 K A

def coeffAevalDef : Prop := auxDef_8277 fun ι _ _ _ _ p _ S K _ => ∀ x : aux_sym_3628 p ι K,
  wittMvpolyPrimeDef_5 (Set.range S.ρ) S.Δ x → ∀ A,
    ev K _ x (S.aux_decl_93 K A) = (aeval x S.Δ).coeff 0 ^ (2 * p) * ev K _ x A

def wittCoeffOptionDef_3 : Prop := auxDef_8277 fun ι κ _ _ _ p _ S K _ => ∀ i, ∀ j < 2,
  S.shift K ((wittMvpolyAevalDef_2 p K (S.ρ i)).coeff j) - (wittMvpolyAevalDef_2 (ι := ι ⊕ Option κ) p K (rename .inl (S.ρ i)) +
    WittVector.teichmuller p (-(wittMvpolyAevalDef_2 (ι := ι ⊕ Option κ) p K (X (.inr (some i)))).coeff 0)).coeff j ∈
      S.idealCoeffOptionDef K

def coeffDef_14 : Prop := auxDef_8277 fun _ _ _ _ c p _ S K _ => p ≠ 2 → (wittMvpolyAevalDef_2 p K S.Δ).coeff 0 ≠ 0 →
  ∀ b, ∀ A ∈ mvpolySubmoduleCoeffDef_2 p K S.ρ b, S.aux_decl_93 K A ∈ submoduleDef_32 p K S.ρ (b + (9 * c + 2))

def auxDef_11064 : Prop := mvpolyPrimeCoeffDef_20 → auxDef_5860 → auxDef_7689
def auxDef_13344 : Prop := mvpolyPrimeCoeffDef_20 → auxDef_5860 → coeffAevalDef
def auxDef_6715 : Prop := mvpolyPrimeCoeffDef_20 → auxDef_5860 → wittCoeffOptionDef_3 → auxDef_13002 → auxDef_7689 →
  coeffDef_14

theorem aux_lem_22967 (weight : auxDef_5860) (aux_sym_6286 : auxDef_13002) (relations : wittCoeffOptionDef_3)
    (degree : auxDef_11064) (value : auxDef_13344) (aux_sym_1057 : auxDef_6715) : auxDef_1873 := by
  intro facts ι κ _ _ ρ Δ c hs h₁ h₂ p _ K _ _ hp h₀
  obtain ⟨η, h₃, h₄⟩ := hs p
  let S : AuxNs347 ι κ c p := ⟨ρ, Δ, η, h₁, h₂, h₃, h₄⟩
  refine ⟨(aux_sym_6286 ι κ c p S K).1.mk' _, fun τ t₀ γ ht hτ A hA => ?_, (aux_sym_6286 ι κ c p S K).2,
    value facts weight ι κ c p S K, aux_sym_1057 facts weight relations aux_sym_6286 (degree facts weight) ι κ c p S K hp h₀⟩
  refine aux_sym_6919.2 fun a ha => (aux_sym_6919.1 (degree facts weight ι κ c p S K τ t₀ γ ht hτ A hA) a ha).trans ?_
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c) ht]

end aux_sym_5167.aux_sym_3096.aux_sym_7037
