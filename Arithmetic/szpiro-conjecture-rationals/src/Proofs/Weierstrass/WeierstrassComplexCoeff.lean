module
public import Proofs.Weierstrass.WeierstrassMvpolyLinIndep

@[expose] public section

namespace AuxNs3019

def weierstrassComplexCoeffDef_2 : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 → ∃ (M : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2) (w : ℤ),
    1 ≤ M ∧ (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = ((W.LFunction n : ℤ) : ℂ)) ∧
      (w = 1 ∨ w = -1) ∧ ∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
        f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ

def weierstrassComplexCoeffDef : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ∃ (M : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2) (w : ℤ),
    1 ≤ M ∧ M ∣ 1728 * ∏ p ∈ W.Δ.natAbs.primeFactors, (if (p : ℤ) ∣ W.c₄ then p ^ 2 else p) ∧
      (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = (((W.baseChange ℚ).LFunction n : ℤ) : ℂ)) ∧
      (w = 1 ∨ w = -1) ∧ ∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
        f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ

theorem aux_lem_12793 (h : weierstrassComplexCoeffDef_2) : weierstrassDef_50 := by
  intro W hW
  obtain ⟨M, f, w, hM, hq, hw, hf⟩ := h W hW
  refine ⟨M, f, hM, hq, ?_⟩
  rcases hw with rfl | rfl
  · exact ⟨1, by simpa using hf⟩
  · exact ⟨-1, by simpa using hf⟩

def auxDef_9194 : Prop :=
  weierstrassComplexDef_31 → AuxNs1978 → weierstrassDef_51 → weierstrassDef_37 → weierstrassLinIndepComplexDef →
    weierstrassDef_16 → weierstrassLinIndepComplexDef_5 → weierstrassComplexCoeffDef → weierstrassDef_45 ∧ weierstrassLinIndepComplexDef_4

end AuxNs3019
