module
public import Proofs.WittSubspace.EffectiveFormDefsWittMvpolyPoly

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction.EffectiveForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)

structure WittSubspaceNs56 (ι κ : Type) [Fintype ι] [Fintype κ] (c N : ℕ) where
  ρ : κ → MvPolynomial ι ℤ
  Δ : MvPolynomial ι ℤ
  η : ι → MvPolynomial (ι ⊕ Option κ) ℤ
  tot_deg_le_fld_2 : ∀ i, (ρ i).totalDegree ≤ c
  tot_deg_le_fld_10 : Δ.totalDegree ≤ c
  support : ∀ l, ∀ m ∈ (η l).support, 1 ≤ ∑ i, m (.inr (some i)) ∧ m (.inr none) ≤ 2 * ∑ i, m (.inr (some i)) ∧
    ∑ l', m (.inl l') ≤ c * ∑ i, m (.inr (some i))
  prop_fld_300 : ∀ i, aeval (fun l => X (.inl l) + η l) (ρ i) - (rename .inl (ρ i) - X (.inr (some i))) ∈
    Ideal.span (Set.range fun i : κ => (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ)) ^ N ⊔
      Ideal.span {X (.inr none) * rename .inl Δ - 1}

namespace WittSubspaceNs56
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : WittSubspaceNs56 ι κ c p) (K : Type) [Field K]

def shift : MatrixLinearNs166 K 2 ι →ₐ[K] MatrixLinearNs166 K 2 (ι ⊕ Option κ) := ev K _ fun l =>
  threeSiteGhzOrWittVar p (fun _ : ι ⊕ Option κ => 2) K (.inl l) + WittVector.teichmuller p ((wittMvpolyPolyDef_30 p K (S.η l)).coeff 0)

def wittTeichmullerDef : ArtinGaloisNs1088 p (ι ⊕ Option κ) (Polynomial (Polynomial (MatrixLinearNs166 K 2 ι)))
  | .inl l => WittVector.map (Polynomial.C.comp Polynomial.C) (threeSiteGhzOrWittVar p (fun _ : ι => 2) K l)
  | .inr none => WittVector.teichmuller p (Polynomial.C Polynomial.X)
  | .inr (some i) => WittVector.teichmuller p
      (Polynomial.X * Polynomial.C (Polynomial.C ((wittMvpolyPolyDef_30 p K (S.ρ i)).coeff 0)))

def norm_le_of_sum_lem (A : MatrixLinearNs166 K 2 ι) : MatrixLinearNs166 K 2 ι :=
  ∑ j ∈ Finset.range p, Polynomial.eval ((wittMvpolyPolyDef_30 p K S.Δ).coeff 0)
    (Polynomial.reflect (2 * p) ((ev K _ (S.wittTeichmullerDef K) (S.shift K A)).coeff j))

def IsIdealPrimeCoeffEqPred : Ideal (MatrixLinearNs166 K 2 (ι ⊕ Option κ)) :=
  Ideal.span (Set.range fun i : κ => (wittMvpolyPolyDef_30 p K (X (.inr (some i)))).coeff 0) ^ p ⊔
    Ideal.span {(wittMvpolyPolyDef_30 p K (X (.inr none) * rename .inl S.Δ - 1)).coeff 0}
end WittSubspaceNs56

def IsPrimePropPred18 (P : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (c p : ℕ) [Fact p.Prime] (_ : WittSubspaceNs56 ι κ c p) (K : Type)
    [Field K], Prop) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (c p : ℕ) [Fact p.Prime] (S : WittSubspaceNs56 ι κ c p)
  (K : Type) [Field K] [CharP K p], P ι κ c p S K

def IsWittSubspaceLePred98 : Prop := IsPrimePropPred18 fun ι _ _ _ c p _ S K _ => ∀ (τ : ι → ℝ) (t₀ s γ : ℝ), 0 ≤ t₀ → 0 ≤ s →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ IsSubmoduleAbsLePred p _ K τ γ,
    S.shift K A ∈ IsSubmoduleAbsLePred p _ K (Sum.elim τ fun e => e.elim s fun _ => -(2 * s + c * t₀)) γ

def IsWittMvpolyPolyLePred36 : Prop := IsPrimePropPred18 fun ι _ _ _ c p _ S K _ => ∀ (τ : ι → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ IsSubmoduleAbsLePred p _ K τ γ, S.norm_le_of_sum_lem K A ∈ IsSubmoduleAbsLePred p _ K τ (γ + 4 * c * t₀)

def IsWittSubspaceEqPred1460 : Prop := IsPrimePropPred18 fun _ _ _ _ _ p _ S K _ => IsLinearMap K (S.norm_le_of_sum_lem K) ∧
  ∀ h A, S.norm_le_of_sum_lem K (mvpolyPolySubmoduleDef_26 p K h * A) = mvpolyPolySubmoduleDef_26 p K h * S.norm_le_of_sum_lem K A

def IsCoeffEqPred : Prop := IsPrimePropPred18 fun ι _ _ _ _ p _ S K _ => ∀ x : ArtinGaloisNs1088 p ι K,
  IsWittMvpolyPropPred (Set.range S.ρ) S.Δ x → ∀ A,
    ev K _ x (S.norm_le_of_sum_lem K A) = (aeval x S.Δ).coeff 0 ^ (2 * p) * ev K _ x A

def IsCoeffLtPred12 : Prop := IsPrimePropPred18 fun ι κ _ _ _ p _ S K _ => ∀ i, ∀ j < 2,
  S.shift K ((wittMvpolyPolyDef_30 p K (S.ρ i)).coeff j) - (wittMvpolyPolyDef_30 (ι := ι ⊕ Option κ) p K (rename .inl (S.ρ i)) +
    WittVector.teichmuller p (-(wittMvpolyPolyDef_30 (ι := ι ⊕ Option κ) p K (X (.inr (some i)))).coeff 0)).coeff j ∈
      S.IsIdealPrimeCoeffEqPred K

def IsCoeffNeZeroPred6 : Prop := IsPrimePropPred18 fun _ _ _ _ c p _ S K _ => p ≠ 2 → (wittMvpolyPolyDef_30 p K S.Δ).coeff 0 ≠ 0 →
  ∀ b, ∀ A ∈ IsMvpolyPolySubmoduleExistsPred6 p K S.ρ b, S.norm_le_of_sum_lem K A ∈ submoduleDef_74 p K S.ρ (b + (9 * c + 2))

def IsWittSubspaceEqPred1240 : Prop := IsMvpolyPolyPrimeLePred46 → IsWittSubspaceLePred98 → IsWittMvpolyPolyLePred36
def IsWittSubspaceEqPred1502 : Prop := IsMvpolyPolyPrimeLePred46 → IsWittSubspaceLePred98 → IsCoeffEqPred
def IsDegEqPred : Prop := IsMvpolyPolyPrimeLePred46 → IsWittSubspaceLePred98 → IsCoeffLtPred12 → IsWittSubspaceEqPred1460 → IsWittMvpolyPolyLePred36 →
  IsCoeffNeZeroPred6

theorem witt_subspace_prop_of_deg_lem_2 (weight : IsWittSubspaceLePred98) (primePrimeDef_18 : IsWittSubspaceEqPred1460) (relations : IsCoeffLtPred12)
    (degree : IsWittSubspaceEqPred1240) (value : IsWittSubspaceEqPred1502) (val_fld_412 : IsDegEqPred) : IsWittSubspaceEqPred196 := by
  intro facts ι κ _ _ ρ Δ c hs h₁ h₂ p _ K _ _ hp h₀
  obtain ⟨η, h₃, h₄⟩ := hs p
  let S : WittSubspaceNs56 ι κ c p := ⟨ρ, Δ, η, h₁, h₂, h₃, h₄⟩
  refine ⟨(primePrimeDef_18 ι κ c p S K).1.mk' _, fun τ t₀ γ ht hτ A hA => ?_, (primePrimeDef_18 ι κ c p S K).2,
    value facts weight ι κ c p S K, val_fld_412 facts weight relations primePrimeDef_18 (degree facts weight) ι κ c p S K hp h₀⟩
  refine supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 (degree facts weight ι κ c p S K τ t₀ γ ht hτ A hA) a ha).trans ?_
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c) ht]

end Arithmetic2.CurveReduction.EffectiveForm
