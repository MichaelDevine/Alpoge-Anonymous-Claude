module
public import Proofs.Matrix.MatrixRingHomZmod5

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open aux_sym_4157 AuxNs3019 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def weierstrassMatrixRingHomDef_3 {F : Type} [Field F] (W : WeierstrassCurve F) (p s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    {L : Type} [Field L] [Algebra F L] (z : (Fin 3 → ZMod p) → L) : Prop :=
  ∃ (ι : L →+* ℂ) (τ : ℍ) (μ : ℂ), auxDef_8123 (ι (algebraMap F L W.c₄)) (ι (algebraMap F L W.c₆)) τ μ ∧
    ∀ x, ι (z x) = μ ^ k * matrixZmodComplexDef_8 ρ J (aux_sym_4133 κ s τ) x

def AuxNs4496 : Prop :=
  numberFieldMatrixRingHomDef_3 → weierstrassNumberFieldFinrankDef_6 → matrixZmodPrimeDef_6 → auxDef_10491 → matrixZmodPrimeDef_13 →
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), W.Δ ≠ 0 → auxDef_5059 ≤ p →
    2 * finrank ℚ F + 1 < p → weierstrassDef_14 W p → auxDef_9115 p n s k → complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ →
      ht (aux_sym_4971 W) ≤ log p ^ 21 ∨ ∃ (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), τ ∈ ModularGroup.fd ∧
        auxDef_8123 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ ∧
        ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), AuxNs6298 J → matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ τ) ≠ 0

def AuxNs3184 : Prop :=
  weierstrassNumberFieldMatrixDef_14 → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → auxDef_9115 p n s k → complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ →
    auxDef_8123 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → weierstrassDef_14 W p →
      ∃ (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
        (h_step_39398 : L →+* ℂ) (z : (Fin 3 → ZMod p) → L), IsCyclotomicExtension {p} F L ∧ AuxNs6298 J ∧
        (∀ a : F, h_step_39398 (algebraMap F L a) = ι (algebraMap F _ a)) ∧
        ∀ x, h_step_39398 (z x) = μ ^ k * matrixZmodComplexDef_8 ρ J (aux_sym_4133 κ s τ) x

def matrixZmodPrimeDef_8 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (x : Fin 3 → ZMod p), 20 ≤ p → auxDef_9115 p n s k →
    complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ → ∃ g : ModularForm (Gamma p) ((12 * 3 : ℕ) : ℤ),
      (∀ τ, g τ = (p : ℂ) ^ 144 * matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ τ) x ^ 24) ∧
      ∀ (γ : SL(2, ℤ)) (i : ℕ), (qExpansion p ((g : ℍ → ℂ) ∣[((12 * 3 : ℕ) : ℤ)] γ)).coeff i ∈ aux_sym_540 p

def AuxNs1577 : Prop := matrixZmodPrimeDef_13 → AuxNs6855 → matrixZmodPrimeDef_8

def weierstrassNumberFieldMatrixDef_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 → 20 ≤ p →
    auxDef_9115 p n s k → complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ → IsCyclotomicExtension {p} F L →
    weierstrassMatrixRingHomDef_3 W p s k κ ρ J z → ∀ (w : HeightOneSpectrum (𝓞 L)) (x : Fin 3 → ZMod p),
      3 * min 0 (aux_sym_7900 w (algebraMap F L (aux_sym_4971 W))) - 144 * aux_sym_7900 w (p : L) ≤
        aux_sym_7900 w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))

def auxDef_6331 : Prop := auxDef_1951 → matrixZmodPrimeDef_8 → weierstrassNumberFieldMatrixDef_2

def AuxNs2663 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), matrixZmodComplexDef_7 ρ →
    ∀ (σ : ℂ ≃+* ℂ) (g : SL(2, ZMod p)) (x y : ZMod p), ‖σ (ρ g x y)‖ ≤ 1

def zmodPrimeNormDef_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ), (∀ v, κ v ^ 2 ≤ 1) → τ ∈ ModularGroup.fd →
    ‖ModularForm.eta τ‖ ≤ 2 ∧ ∀ x : Fin 3 → ZMod p, ‖aux_sym_5297 κ τ x‖ ≤ 1000 * (p : ℝ) ^ 2

def normDef_37 : Prop :=
  ∀ τ : ℍ, τ ∈ ModularGroup.fd → 1 / 1000 ≤ max ‖ModularForm.discriminant τ‖ (‖ModularForm.E₄ τ‖ ^ 3)

def weierstrassNumberFieldMatrixDef_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 →
    auxDef_5059 ≤ p → auxDef_9115 p n s k → complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ → weierstrassMatrixRingHomDef_3 W p s k κ ρ J z →
      ∀ (σ : L →+* ℂ) (x : Fin 3 → ZMod p), ‖σ (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))‖ ≤
        (p : ℝ) ^ 300 * max 1 ‖σ (algebraMap F L (aux_sym_4971 W))‖ ^ 3

def AuxNs5042 : Prop :=
  matrixZmodPrimeDef_13 → submoduleRingHomComplexDef → auxDef_10491 → AuxNs6855 → ringHomComplexDef_2 → AuxNs2663 →
    zmodPrimeNormDef_3 → normDef_37 → weierstrassNumberFieldMatrixDef_11

def AuxNs2524 : Prop :=
  AuxNs4496 → AuxNs3184 → auxDef_6331 → AuxNs5042 → AuxNs1577 →
    auxDef_3147 → ringHomComplexDef_2 → AuxNs2663 → zmodPrimeNormDef_3 → normDef_37 →
      auxDef_3505

end aux_sym_5167.AuxNs105.aux_sym_66
