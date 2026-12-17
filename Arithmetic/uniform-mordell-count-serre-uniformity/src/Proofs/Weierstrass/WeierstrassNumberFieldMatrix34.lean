module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def matrixDetTraceDef_9 {p : ℕ} (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  J.trace = 0 ∧ J.det ≠ 0 ∧ ∃ a : ZMod p, a ^ 2 + J.det = 0

noncomputable def primeDef_122 (p : ℕ) [Fact p.Prime] : {x : ℝ // 0 < x} :=
  ⟨p, Nat.cast_pos.mpr (Fact.out : p.Prime).pos⟩

noncomputable def primeDef_104 (p : ℕ) [Fact p.Prime] : {x : ℝ // 0 < x} :=
  ⟨(p : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)⟩

noncomputable def zmodComplexDef_5 {p : ℕ} [Fact p.Prime] (τ : ℍ) (a : Fin 2 → ZMod p) : ℂ :=
  if a 0 = 0 then
    ModularForm.discriminant τ / ((p : ℂ) ^ 12 * ModularForm.discriminant (primeDef_122 p • τ))
  else
    ModularForm.discriminant τ /
      ModularForm.discriminant (primeDef_104 p • ((((a 1 / a 0).val : ℕ) : ℝ) +ᵥ τ))

def weierstrassNumberFieldDef_8 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → auxDef_4766 W) : Prop :=
  (∀ i, addOrderOf (T i) = p) ∧ T 1 ∉ AddSubgroup.zmultiples (T 0) ∧
    ∀ σ i, ∃ j, aux_sym_5431 W σ (T i) ∈ AddSubgroup.zmultiples (T j)

def weierstrassNumberFieldAlgHomDef_9 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → auxDef_4766 W) (x y : F) : Prop :=
  algebraMap F (AlgebraicClosure F) x = weierstrassFinsetProdDef _ p (T 0) + weierstrassFinsetProdDef _ p (T 1) ∧
    algebraMap F (AlgebraicClosure F) y = weierstrassFinsetProdDef _ p (T 0) * weierstrassFinsetProdDef _ p (T 1)

def weierstrassNumberFieldPrimeDef_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → auxDef_4766 W), W.Δ ≠ 0 → p.Prime → 5 ≤ p → weierstrassNumberFieldDef_8 W p T →
      ∃ x y : F, weierstrassNumberFieldAlgHomDef_9 W p T x y

def weierstrassNumberFieldMatrixDef_16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → auxDef_9115 p n s k →
    complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ → auxDef_8123 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
      ∃ (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
        (ζ : AlgebraicClosure F), weierstrassZmodDef_3 W p e ∧ (∀ x, ι (f x) = μ ^ k * aux_sym_4133 κ s τ x) ∧
        ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ (∀ a, aux_sym_5431 W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
          ∀ x, ι (σ (f x)) = aux_sym_9481 ρ g (fun y => ι (f y)) x) ∧
        ∀ a, a ≠ 0 → ι (weierstrassFinsetProdDef _ p (e a)) = zmodComplexDef_5 τ a

def auxDef_5905 : Prop :=
  submoduleRingHomComplexDef → ringHomZmodPrimeDef_2 → matrixZmodPrimeDef_13 → weierstrassComplexDef_6 → weierstrassNumberFieldZmodDef → complexFinsetCardDef_4 →
    weierstrassNumberFieldMatrixDef_16

def weierstrassNumberFieldMatrixDef_12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (T : Fin 2 → auxDef_4766 W), W.Δ ≠ 0 → auxDef_5059 ≤ p → auxDef_9115 p n s k →
    complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ → weierstrassNumberFieldDef_8 W p T →
      weierstrassNumberFieldRingHomDef_6 W p k ∨ ∀ (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ),
        auxDef_8123 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
        ∃ (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p),
          c ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ᵥ* J = c • a ∧ b ᵥ* J = -c • b ∧
          ι (weierstrassFinsetProdDef _ p (T 0)) = zmodComplexDef_5 τ a ∧ ι (weierstrassFinsetProdDef _ p (T 1)) = zmodComplexDef_5 τ b ∧
          matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ τ) = 0

def auxDef_12456 : Prop :=
  matrixZmodPrimeDef_13 → auxDef_1951 → submoduleRingHomComplexDef → auxDef_10491 → weierstrassNumberFieldMatrixDef_16 → weierstrassNumberFieldMatrixDef_12

def matrixZmodPrimeDef_17 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p))
    (ν : ZMod p) (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → auxDef_5059 ≤ p →
    matrixDetTraceDef_9 J → J 1 0 ≠ 0 → s ⊆ matrixZmodFinsetDef_7 J → s.Nonempty →
    (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) → V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) →
    Z.card ≤ 200 → (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def auxDef_6776 : Prop := AuxNs666 → matrixZmodPrimeDef_17

def weierstrassNumberFieldMatrixDef_5 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p) (F : Type) [Field F]
    [NumberField F] (W : WeierstrassCurve F) (φ : F →+* ℂ) (τ : ℍ) (μ : ℂ) (x y : F)
    (w : HeightOneSpectrum (𝓞 F)), auxDef_5059 ≤ p → auxDef_9115 p n s k → complexExpSumDef_7 n κ →
    matrixZmodComplexDef_7 ρ → W.Δ ≠ 0 → c ≠ 0 → a ≠ 0 → b ≠ 0 → a ᵥ* J = c • a → b ᵥ* J = -c • b →
    auxDef_8123 (φ W.c₄) (φ W.c₆) τ μ → φ x = zmodComplexDef_5 τ a + zmodComplexDef_5 τ b →
    φ y = zmodComplexDef_5 τ a * zmodComplexDef_5 τ b → 1 < w.valuation F (aux_sym_4971 W) → w.valuation F (p : F) = 1 →
    w.valuation F x < 1 → w.valuation F y < 1 → matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ τ) ≠ 0

def auxDef_12989 : Prop :=
  matrixZmodPrimeDef_17 → matrixZmodPrimeDef_13 → auxDef_1951 → weierstrassComplexDef_6 → complexFinsetCardDef_4 → weierstrassPrimeDef_54 →
    weierstrassNumberFieldMatrixDef_5

def weierstrassNumberFieldFinrankDef_35 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : Fin 2 → auxDef_4766 W)
    (x y : F) (w : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p → 2 * finrank ℚ F + 1 < p →
    weierstrassNumberFieldDef_8 W p T → weierstrassNumberFieldAlgHomDef_9 W p T x y → 1 < w.valuation F (aux_sym_4971 W) →
    w.valuation F (p : F) < 1 → -((p : ℤ) ^ 2 - 1) * aux_sym_7900 w (aux_sym_4971 W) ≤ 12 * aux_sym_7900 w (p : F) ∨
      ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1)

def zmodPrimeLogDef_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p)) (A B : ℕ) (s : ℤˣ),
    (∀ v, (∀ u, QuadraticMap.polar Q v u = 0) → v = 0) → Q ![0, 1] ≠ 0 → 1 ≤ A → A ≤ B →
    4 * B < p →
      (((((Finset.Icc (-A : ℤ) A ×ˢ Finset.Icc (-B : ℤ) B) ×ˢ (Finset.Icc (-A : ℤ) A ×ˢ
        Finset.Icc (-B : ℤ) B)).filter fun z => Q ![z.1.1, z.1.2] = (s : ℤ) * Q ![z.2.1, z.2.2]).card : ℕ) : ℝ)
        ≤ 10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + log A) ^ 2

def matrixZmodPrimeDef_20 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p) (τ : ℍ),
    auxDef_5059 ≤ p → n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ →
    ρ (-1) * ρ (-1) = 1 → aux_sym_9481 ρ (-1) (aux_sym_5297 κ τ) = aux_sym_5297 κ τ → c ≠ 0 → a ≠ 0 →
    b ≠ 0 → a ᵥ* J = c • a → b ᵥ* J = -c • b → a 0 ≠ 0 → b 0 ≠ 0 → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im → matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ τ) ≠ 0

def auxDef_4451 : Prop :=
  zmodPrimeLogDef_3 → matrixZmodPrimeDef_9 → zmodPrimeNormDef_2 → matrixZmodPrimeDef_20

def zmodPrimeComplexDef_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (c₄ c₆ μ : ℂ), 5 ≤ p → τ ∈ ModularGroup.fd → auxDef_8123 c₄ c₆ τ μ →
    c₄ ^ 3 ≠ c₆ ^ 2 → ((p : ℝ) - 1) * (log (max 1 ‖1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2)‖) - 10) ≤
      log ‖zmodComplexDef_5 τ (![0, 1] : Fin 2 → ZMod p)‖ + 20 * log p

def zmodPrimeComplexDef_10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (c₄ c₆ μ : ℂ) (a : Fin 2 → ZMod p), 5 ≤ p →
    τ ∈ ModularGroup.fd → auxDef_8123 c₄ c₆ τ μ → c₄ ^ 3 ≠ c₆ ^ 2 → a ≠ 0 →
      -log (max 1 ‖1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2)‖) - 24 * log p - 1000 ≤ log ‖zmodComplexDef_5 τ a‖

def numberFieldLogDef_17 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : Fin 2 → auxDef_4766 W)
    (x y : F), W.Δ ≠ 0 → p.Prime → auxDef_5059 ≤ p → weierstrassNumberFieldDef_8 W p T →
    weierstrassNumberFieldAlgHomDef_9 W p T x y →
    (∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (aux_sym_4971 W) → w.valuation F (p : F) = 1 →
      ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1)) →
    (∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (aux_sym_4971 W) → w.valuation F (p : F) < 1 →
      -((p : ℤ) ^ 2 - 1) * aux_sym_7900 w (aux_sym_4971 W) ≤ 12 * aux_sym_7900 w (p : F) ∨
        ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1)) →
    (∀ (φ : F →+* ℂ) (r : ℂ), r ^ 2 - φ x * r + φ y = 0 →
      -log (max 1 ‖φ (aux_sym_4971 W)‖) - 24 * log p - 1000 ≤ log ‖r‖) →
    (∀ φ : F →+* ℂ, log (max 1 ‖φ (aux_sym_4971 W)‖) ≤ 8 * log p ^ 20 ∨ ∃ r : ℂ, r ^ 2 - φ x * r + φ y = 0 ∧
      ((p : ℝ) - 1) * (log (max 1 ‖φ (aux_sym_4971 W)‖) - 10) ≤ log ‖r‖ + 20 * log p) →
      ht (aux_sym_4971 W) ≤ log p ^ 21

def auxDef_11530 : Prop := weierstrassNumberFieldPrimeDef_20 → numberFieldLogDef_17

def auxDef_3023 : Prop :=
  AuxNs3409 → AuxNs6167 → matrixZmodPrimeDef_13 → auxDef_10491 → weierstrassNumberFieldPrimeDef_11 → weierstrassNumberFieldMatrixDef_12 →
    weierstrassNumberFieldMatrixDef_5 → weierstrassNumberFieldFinrankDef_35 → matrixZmodPrimeDef_20 → zmodPrimeComplexDef_5 →
    zmodPrimeComplexDef_10 → numberFieldLogDef_17 → weierstrassNumberFieldFinrankDef_28

end AuxNs3019
