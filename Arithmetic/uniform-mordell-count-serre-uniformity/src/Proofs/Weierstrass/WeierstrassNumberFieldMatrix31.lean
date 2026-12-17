module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix36
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix34

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def weierstrassNumberFieldMatrixDef_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (e : (Fin 2 → ZMod p) →+ auxDef_4766 W)
    (f : (Fin 3 → ZMod p) → AlgebraicClosure F) (ζ : AlgebraicClosure F)
    (H : Subgroup SL(2, ZMod p)) (x : Fin 3 → ZMod p),
    W.Δ ≠ 0 → auxDef_5059 ≤ p → auxDef_9115 p n s k → complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ →
    auxDef_8123 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → weierstrassZmodDef_3 W p e →
    (∀ x, ι (f x) = μ ^ k * aux_sym_4133 κ s τ x) → ι ζ = ZMod.stdAddChar (1 : ZMod p) →
    (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)), σ ζ = ζ ^ t.val ∧
      (∀ a, aux_sym_5431 W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
      ∀ x, ι (σ (f x)) = aux_sym_9481 ρ g (fun y => ι (f y)) x) →
    (∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p)),
      (∀ a, aux_sym_5431 W σ (e a) = e (a ᵥ* g.1)) → g ∈ H) →
    matrixSubgroupZmodDef_5 ρ H (aux_sym_5297 κ τ) x ≠ 0 → weierstrassNumberFieldRingHomDef_6 W p k

def auxDef_3875 : Prop :=
  matrixZmodPrimeDef_13 → auxDef_1951 → submoduleRingHomComplexDef → auxDef_10491 → weierstrassNumberFieldMatrixDef_10

def auxDef_7312 : Prop := weierstrassNumberFieldMatrixDef_16 → weierstrassNumberFieldMatrixDef_10 → weierstrassNumberFieldMatrixDef_12

end AuxNs3019
