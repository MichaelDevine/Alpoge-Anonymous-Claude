module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix35

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open aux_sym_4157 AuxNs3019 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def matrixZmodPrimeDef_4 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ S, aux_sym_9481 ρ g φ

def weierstrassMatrixRingHomDef_2 {F : Type} [Field F] (W : WeierstrassCurve F) (p s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    {L : Type} [Field L] [Algebra F L] (z : (Fin 3 → ZMod p) → L) : Prop :=
  ∃ (ι : L →+* ℂ) (τ : ℍ) (μ : ℂ), auxDef_8123 (ι (algebraMap F L W.c₄)) (ι (algebraMap F L W.c₆)) τ μ ∧
    ∀ x, ι (z x) = μ ^ k * matrixZmodPrimeDef_4 ρ S (aux_sym_4133 κ s τ) x

def AuxNs1669 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (ι : AlgebraicClosure F →+* ℂ) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
    (ζ : AlgebraicClosure F), matrixZmodComplexDef_7 ρ → ι ζ = ZMod.stdAddChar (1 : ZMod p) →
    (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ζ = ζ → ∃ g ∈ H, ∀ x,
      ι (σ (f x)) = aux_sym_9481 ρ g (fun y => ι (f y)) x) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (h_step_39398 : L →+* ℂ)
        (z : (Fin 3 → ZMod p) → L), IsCyclotomicExtension {p} F L ∧
        (∀ a : F, h_step_39398 (algebraMap F L a) = ι (algebraMap F _ a)) ∧
        ∀ x, h_step_39398 (z x) = matrixZmodPrimeDef_4 ρ (Finset.univ.filter (· ∈ H)) (fun y => ι (f y)) x

def matrixZmodPrimeDef_24 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (x : Fin 3 → ZMod p), 20 ≤ p → auxDef_9115 p n s k → complexExpSumDef_7 n κ →
    matrixZmodComplexDef_7 ρ → ∃ g : ModularForm (Gamma p) ((12 * 3 : ℕ) : ℤ),
      (∀ τ, g τ = (p : ℂ) ^ 144 * matrixZmodPrimeDef_4 ρ S (aux_sym_5297 κ τ) x ^ 24) ∧
      ∀ (γ : SL(2, ℤ)) (i : ℕ), (qExpansion p ((g : ℍ → ℂ) ∣[((12 * 3 : ℕ) : ℤ)] γ)).coeff i ∈ aux_sym_540 p

def auxDef_14282 : Prop := matrixZmodPrimeDef_13 → AuxNs6855 → matrixZmodPrimeDef_24

def weierstrassNumberFieldMatrixDef_15 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 → 20 ≤ p →
    auxDef_9115 p n s k → complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ → IsCyclotomicExtension {p} F L →
    weierstrassMatrixRingHomDef_2 W p s k κ ρ S z → ∀ (w : HeightOneSpectrum (𝓞 L)) (x : Fin 3 → ZMod p),
      3 * min 0 (aux_sym_7900 w (algebraMap F L (aux_sym_4971 W))) - 144 * aux_sym_7900 w (p : L) ≤
        aux_sym_7900 w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))

def auxDef_1118 : Prop := auxDef_1951 → matrixZmodPrimeDef_24 → weierstrassNumberFieldMatrixDef_15

def weierstrassNumberFieldMatrixDef_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 →
    auxDef_5059 ≤ p → auxDef_9115 p n s k → complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ → weierstrassMatrixRingHomDef_2 W p s k κ ρ S z →
      ∀ (σ : L →+* ℂ) (x : Fin 3 → ZMod p), ‖σ (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))‖ ≤
        (p : ℝ) ^ 300 * max 1 ‖σ (algebraMap F L (aux_sym_4971 W))‖ ^ 3

def AuxNs6040 : Prop :=
  matrixZmodPrimeDef_13 → submoduleRingHomComplexDef → auxDef_10491 → AuxNs6855 → ringHomComplexDef_2 → AuxNs2663 →
    zmodPrimeNormDef_3 → normDef_37 → weierstrassNumberFieldMatrixDef_9

def weierstrassNumberFieldMatrixDef_8 : Prop :=
  matrixZmodPrimeDef_13 → auxDef_1951 → submoduleRingHomComplexDef → auxDef_10491 →
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (H : Subgroup SL(2, ZMod p))
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
    (ζ : AlgebraicClosure F), W.Δ ≠ 0 → auxDef_5059 ≤ p → auxDef_9115 p n s k → complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ →
    auxDef_8123 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
    (∀ x, ι (f x) = μ ^ k * aux_sym_4133 κ s τ x) → ι ζ = ZMod.stdAddChar (1 : ZMod p) →
    (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ζ = ζ → ∃ g ∈ H, ∀ x,
      ι (σ (f x)) = aux_sym_9481 ρ g (fun y => ι (f y)) x) →
    matrixZmodPrimeDef_4 ρ (Finset.univ.filter (· ∈ H)) (aux_sym_5297 κ τ) ≠ 0 → weierstrassNumberFieldRingHomDef_6 W p k

def AuxNs5157 : Prop :=
  AuxNs1669 → auxDef_14282 → auxDef_1118 → AuxNs6040 → auxDef_3147 →
    ringHomComplexDef_2 → AuxNs2663 → zmodPrimeNormDef_3 → normDef_37 → weierstrassNumberFieldMatrixDef_8

end aux_sym_5167.AuxNs105.aux_sym_66
