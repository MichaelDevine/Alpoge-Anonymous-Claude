module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def AuxNs3409 : Prop := ∀ n : ℕ, n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → ∃ κ, complexExpSumDef_7 n κ

def AuxNs6167 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∃ ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ, matrixZmodComplexDef_7 ρ

def matrixZmodPrimeDef_13 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ),
    20 ≤ p → auxDef_9115 p n s k → complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ →
      (∀ (γ : SL(2, ℤ)) (τ : ℍ) (x : Fin 3 → ZMod p), ((fun τ => aux_sym_4133 κ s τ x) ∣[(k : ℤ)] γ) τ =
        aux_sym_9481 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (aux_sym_4133 κ s τ) x) ∧
      ∀ x : Fin 3 → ZMod p, ∃ (a b : ℕ → ℤ), (∀ τ : ℍ,
        HasSum (fun m => (a m : ℂ) * Function.Periodic.qParam p τ ^ m) (aux_sym_4133 κ s τ x) ∧
        HasSum (fun m => (b m : ℂ) * Function.Periodic.qParam p τ ^ m)
          (aux_sym_5297 κ τ x / Function.Periodic.qParam (24 * p) τ ^ n)) ∧
        b 0 = ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def subringComplexFinsetDef_2 : Prop :=
  ∀ (A : Subring ℂ) (m a : ℕ) (g : ModularForm 𝒮ℒ (12 * m : ℕ)), (∀ i, (qExpansion 1 g).coeff i ∈ A) →
    (∀ i < a, (qExpansion 1 g).coeff i = 0) → ∃ c : ℕ → ℂ, (∀ i, c i ∈ A) ∧ (∀ i < a, c i = 0) ∧
      c a = (qExpansion 1 g).coeff a ∧ (∀ i, m < i → c i = 0) ∧ ∀ τ, g τ =
        ∑ i ∈ Finset.range (m + 1), c i * ModularForm.discriminant τ ^ i * ModularForm.E₄ τ ^ (3 * (m - i))

def auxDef_1951 : Prop :=
  ∀ (N m : ℕ) (g : ModularForm (Gamma N) (12 * m : ℕ)) (L : Subfield ℂ) (v : AbsoluteValue L ℝ) (τ : ℍ)
    (μ : ℂ) (c D : L), 1 ≤ N → IsNonarchimedean v → μ ≠ 0 → (c : ℂ) = μ ^ 12 * ModularForm.E₄ τ ^ 3 →
    (D : ℂ) = μ ^ 12 * ModularForm.discriminant τ →
    (∀ (γ : SL(2, ℤ)) (i : ℕ), ∃ a : L,
      (qExpansion N ((g : ℍ → ℂ) ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = a ∧ v a ≤ 1) →
      (∀ y : L, (y : ℂ) = μ ^ (12 * m) * g τ → v y ≤ max (v c) (v D) ^ m) ∧
      (v D < v c → (∀ γ : SL(2, ℤ), ∃ (r : ℕ) (a : L), v a = 1 ∧
        (qExpansion N ((g : ℍ → ℂ) ∣[((12 * m : ℕ) : ℤ)] γ)).coeff r = a ∧
        ∀ i < r, (qExpansion N ((g : ℍ → ℂ) ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = 0) → g τ ≠ 0)

def AuxNs1766 : Prop := subringComplexFinsetDef_2 → auxDef_1951

def submoduleRingHomComplexDef : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)) (σ : ℂ ≃+* ℂ)
    (u : Equiv.Perm ι), 1 ≤ N → (∀ i, k (u i) = k i) →
    (∀ i (γ : SL(2, ℤ)), (g i : ℍ → ℂ) ∣[(k i : ℤ)] γ ∈
      Submodule.span ℂ {f : ℍ → ℂ | ∃ j, k j = k i ∧ f = g j}) →
    (∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m) →
    ∀ (c₄ c₆ : ℂ) (τ τ' : ℍ) (μ μ' : ℂ), auxDef_8123 c₄ c₆ τ μ → auxDef_8123 (σ c₄) (σ c₆) τ' μ' →
      ∃ γ : SL(2, ℤ), ∀ i, σ (μ ^ k i * g i τ) = μ' ^ k i * ((g (u i) : ℍ → ℂ) ∣[(k i : ℤ)] γ) τ'

def ringHomZmodPrimeDef_2 : Prop :=
  ∀ (p k : ℕ) [Fact p.Prime], 3 ≤ k → ∃ g : (Fin 2 → ZMod p) → ModularForm (Gamma p) k,
    (∀ a τ, (2 * π * Complex.I) ^ k * g a τ = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0) ∧
    ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t → ∀ a m,
      σ ((qExpansion p (g a)).coeff m) = (qExpansion p (g ![a 0, t * a 1])).coeff m

def auxDef_10491 : Prop :=
  ∀ c₄ c₆ : ℂ, c₄ ^ 3 ≠ c₆ ^ 2 → ∃ τ μ, τ ∈ ModularGroup.fd ∧ auxDef_8123 c₄ c₆ τ μ ∧
    ‖μ‖ ^ 12 ≤ 10 ^ 10 * max (‖c₄‖ ^ 3) (‖c₆‖ ^ 2) ∧
    log (max 1 ‖1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2)‖) ≤ 7 * τ.im + 100

def weierstrassNumberFieldMatrixDef_14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → auxDef_9115 p n s k →
    complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ → auxDef_8123 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
      ∃ (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
        (ζ : AlgebraicClosure F), weierstrassZmodDef_3 W p e ∧ (∀ x, ι (f x) = μ ^ k * aux_sym_4133 κ s τ x) ∧
        ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ (∀ a, aux_sym_5431 W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
          ∀ x, ι (σ (f x)) = aux_sym_9481 ρ g (fun y => ι (f y)) x

def AuxNs3823 : Prop :=
  submoduleRingHomComplexDef → ringHomZmodPrimeDef_2 → matrixZmodPrimeDef_13 → weierstrassComplexDef_6 → weierstrassNumberFieldZmodDef → weierstrassNumberFieldMatrixDef_14

def AuxNs666 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K) (s : Finset (ZMod p × ZMod p))
    (c : ZMod p × ZMod p → K), ψ ≠ 1 → (s.card + 1) ^ 2 ^ s.card < p →
    (∀ t : ZMod p, ∑ z ∈ s, c z * ψ (z.1 * t ^ 2 + z.2 * t) = 0) → ∀ z ∈ s, c z = 0

def matrixZmodPrimeDef_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p))
    (ν : ZMod p) (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → auxDef_5059 ≤ p →
    AuxNs6298 J → s ⊆ matrixZmodFinsetDef_7 J → s.Nonempty → (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) →
    V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) → Z.card ≤ 200 →
    (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def auxDef_8213 : Prop := AuxNs666 → matrixZmodPrimeDef_5

def numberFieldMatrixRingHomDef_3 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F)
    (τ : ℍ) (w : HeightOneSpectrum (𝓞 F)), auxDef_5059 ≤ p → auxDef_9115 p n s k →
    complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ → AuxNs6298 J →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → 1 < w.valuation F j →
    w.valuation F (p : F) = 1 → matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ τ) ≠ 0

def auxDef_7230 : Prop := matrixZmodPrimeDef_5 → matrixZmodPrimeDef_13 → auxDef_1951 → numberFieldMatrixRingHomDef_3

def weierstrassNumberFieldFinrankDef_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (w : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p → 2 * finrank ℚ F + 1 < p →
    weierstrassDef_14 W p → w.valuation F (p : F) < 1 →
      -(p ^ 2 - 1) * aux_sym_7900 w (aux_sym_4971 W) ≤ 12 * aux_sym_7900 w (p : F)

def AuxNs5305 : Prop :=
  weierstrassMultisetDef_2 → weierstrassDef_73 → weierstrassNumberFieldZmodDef → weierstrassNumberFieldMatrixDef_14 → AuxNs3409 → AuxNs6167 →
    auxDef_10491 → weierstrassNumberFieldFinrankDef_6

def zmodPrimeLogDef_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p)) (A B : ℕ) (s : ℤˣ),
    Q.Anisotropic → 1 ≤ A → A ≤ B → 4 * B < p →
      (((((Finset.Icc (-A : ℤ) A ×ˢ Finset.Icc (-B : ℤ) B) ×ˢ (Finset.Icc (-A : ℤ) A ×ˢ
        Finset.Icc (-B : ℤ) B)).filter fun z => Q ![z.1.1, z.1.2] = (s : ℤ) * Q ![z.2.1, z.2.2]).card : ℕ) : ℝ)
        ≤ 10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + log A) ^ 2

noncomputable def zmodComplexExpDef {p : ℕ} (c : ZMod 48) (τ : ℍ) (x : ZMod p) : ℂ :=
  ∑' m : ℤ, if (m : ZMod 48) = c ∧ (m : ZMod p) = x then
    Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0

noncomputable def zmodPrimeComplexDef_3 {p : ℕ} [Fact p.Prime] (φ : ZMod p → ℂ) (a b : ZMod p) : ℂ :=
  ∑ x, φ (x + a) * (starRingEnd ℂ) (φ x) * zmodComplexDef_9 (-(2 * x + a) * b)

def matrixZmodPrimeDef_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), 5 ≤ p → matrixZmodComplexDef_7 ρ →
    ∀ (g : SL(2, ZMod p)) (φ φ' : ZMod p → ℂ), p * ‖star φ' ⬝ᵥ (ρ g *ᵥ φ)‖ ^ 2 ≤ ∑ v : Fin 2 → ZMod p,
      ‖zmodPrimeComplexDef_3 φ (v 1) (v 0)‖ * ‖zmodPrimeComplexDef_3 φ' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖

def zmodPrimeNormDef_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), auxDef_5059 ≤ p → τ ∈ ModularGroup.fd →
    (∑ x : ZMod p, ‖zmodComplexExpDef c τ x‖) ^ 2 ≤
      100 * (1 + √(p / τ.im)) * ∑ x : ZMod p, ‖zmodComplexExpDef c τ x‖ ^ 2 ∧
    (τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ) → ∀ a b : ZMod p,
      ‖zmodPrimeComplexDef_3 (zmodComplexExpDef c τ) a b‖ ≤ (∑ x : ZMod p, ‖zmodComplexExpDef c τ x‖ ^ 2) / (p : ℝ) ^ 9 ∨
        ∃ a' b' : ℤ, a = 48 * a' ∧ 2 * b = b' ∧ |(a' : ℝ)| ≤ log p * √(p / τ.im) ∧
          |(b' : ℝ)| ≤ 100 * log p * √(p * τ.im))

def matrixZmodPrimeDef_6 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ), auxDef_5059 ≤ p →
    n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ → ρ (-1) * ρ (-1) = 1 →
    aux_sym_9481 ρ (-1) (aux_sym_5297 κ τ) = aux_sym_5297 κ τ → AuxNs6298 J → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im → matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ τ) ≠ 0

def AuxNs2795 : Prop := zmodPrimeLogDef_2 → matrixZmodPrimeDef_9 → zmodPrimeNormDef_2 → matrixZmodPrimeDef_6

def weierstrassNumberFieldRingHomDef_6 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p k : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (y : L),
    IsCyclotomicExtension {p} F L ∧ y ≠ 0 ∧
    (∀ w : HeightOneSpectrum (𝓞 L), 3 * min 0 (aux_sym_7900 w (algebraMap F L (aux_sym_4971 W))) -
      144 * aux_sym_7900 w (p : L) ≤ aux_sym_7900 w (y ^ 24 / algebraMap F L W.Δ ^ (2 * k))) ∧
    ∀ σ : L →+* ℂ, ‖σ (y ^ 24 / algebraMap F L W.Δ ^ (2 * k))‖ ≤
      (p : ℝ) ^ 300 * max 1 ‖σ (algebraMap F L (aux_sym_4971 W))‖ ^ 3

def weierstrassNumberFieldFinrankDef_72 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    auxDef_5059 ≤ p → 2 * finrank ℚ F + 1 < p → weierstrassDef_14 W p →
      ht (aux_sym_4971 W) ≤ log p ^ 21 ∨ weierstrassNumberFieldRingHomDef_6 W p (if p % 3 = 2 then 2 else 10)

def auxDef_3505 : Prop :=
  AuxNs3409 → AuxNs6167 → matrixZmodPrimeDef_13 → auxDef_1951 → submoduleRingHomComplexDef → auxDef_10491 →
    weierstrassNumberFieldMatrixDef_14 → numberFieldMatrixRingHomDef_3 → weierstrassNumberFieldFinrankDef_6 → matrixZmodPrimeDef_6 → weierstrassNumberFieldFinrankDef_72

def weierstrassNumberFieldPrimeDef_15 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    weierstrassDef_14 W p → finrankIdealLogDef_4 (aux_sym_4971 W) ≤ 1 / p * ht (aux_sym_4971 W) + log p ∧
      (p % 3 = 1 → ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (6 * p : F) = 1 →
        0 ≤ aux_sym_7900 w (aux_sym_4971 W) → 3 ∣ aux_sym_7900 w W.Δ)

def auxDef_4981 : Prop :=
  weierstrassNumberFieldPrimeDef_20 → weierstrassNumberFieldZmodDef → weierstrassDef_73 → weierstrassNumberFieldMatrixDef_14 → AuxNs3409 → AuxNs6167 →
    auxDef_10491 → weierstrassNumberFieldPrimeDef_15

def auxDef_9897 : Prop := weierstrassNumberFieldFinrankDef_72 → weierstrassNumberFieldPrimeDef_15 → weierstrassNumberFieldFinrankDef_31

def AuxNs6203 : Prop := weierstrassNumberFieldFinrankDef_31 → weierstrassNumberFieldFinrankDef_40 ∧ weierstrassNumberFieldFinrankDef_12

end AuxNs3019
