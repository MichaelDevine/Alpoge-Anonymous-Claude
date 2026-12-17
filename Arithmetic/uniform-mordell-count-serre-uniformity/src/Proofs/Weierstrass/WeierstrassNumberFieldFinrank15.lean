module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix27
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix34

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def aux_sym_10399 {K : Type} [Field K] (j : K) : WeierstrassCurve K :=
  ⟨1, 0, 0, -36 / (j - 1728), -1 / (j - 1728)⟩

def numberFieldIdealAlgHomDef {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) : Prop :=
  IsNonarchimedean v ∧ (1 : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ∈ D ∧
    (∀ x : F, x ≠ 0 → v (algebraMap F _ x) = (Ideal.absNorm w.asIdeal : ℝ) ^ (-aux_sym_7900 w x)) ∧
    (∀ σ ∈ D, ∀ x, v (σ x) = v x) ∧
    ∀ x : AlgebraicClosure F, ∃ (s : Finset (AlgebraicClosure F)) (c : F),
      (∀ y, y ∈ s ↔ ∃ σ ∈ D, σ x = y) ∧ v (∏ y ∈ s, y) = v (algebraMap F _ c)

def numberFieldDef_105 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    ∃ v D, numberFieldIdealAlgHomDef w v D

def numberFieldFinrankAlgHomDef_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (ζ : AlgebraicClosure F),
    p.Prime → numberFieldIdealAlgHomDef w v D → w.valuation F (p : F) < 1 → IsPrimitiveRoot ζ p →
      p - 1 ≤ finrank ℚ F * {y | ∃ σ ∈ D, σ ζ = y}.ncard

def weierstrassNumberFieldDef_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → aux_sym_4971 W ≠ 0 →
    aux_sym_4971 W ≠ 1728 → (aux_sym_10399 (aux_sym_4971 W)).Δ ≠ 0 ∧ aux_sym_4971 (aux_sym_10399 (aux_sym_4971 W)) = aux_sym_4971 W ∧
      ∃ φ : auxDef_4766 W ≃+ auxDef_4766 (aux_sym_10399 (aux_sym_4971 W)),
        (∀ σ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
          ∀ P, φ (aux_sym_5431 W σ P) = s • aux_sym_5431 (aux_sym_10399 (aux_sym_4971 W)) σ (φ P)) ∧
        ∀ (p : ℕ) (T : auxDef_4766 W), addOrderOf T = p →
          weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p T =
          weierstrassFinsetProdDef ((aux_sym_10399 (aux_sym_4971 W)).baseChange (AlgebraicClosure F)) p (φ T)

def weierstrassZmodPrimeDef_2 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point), IsNonarchimedean v → weierstrassDef_52 v W → 3 ≤ p →
    Function.Injective e → (∀ a, aux_sym_9238 v W (e a) = 1) ∨
      ∃ u : Fin 2 → ZMod p, u ≠ 0 ∧ (∀ c : ZMod p, aux_sym_9238 v W (e (c • u)) = 1) ∧
        ∀ a b, aux_sym_9238 v W (e a) = aux_sym_9238 v W (e b) →
        (∃ c : ZMod p, a - b = c • u) ∨ ∃ c : ZMod p, a + b = c • u

def auxDef_1270 : Prop := weierstrassMultisetDef_2 → weierstrassZmodPrimeDef_2

def weierstrassPrimeDef_28 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point), IsNonarchimedean v → weierstrassDef_52 v W → p.Prime → 5 ≤ p →
    v (p : K) < 1 → addOrderOf T = p → (∀ k : ℕ, aux_sym_9238 v W (k • T) = 1) →
      1 ≤ v (weierstrassFinsetProdDef W p T) * v W.b₈ ^ (p - 1)

def weierstrassNumberFieldFinrankDef_14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)) (e : (Fin 2 → ZMod p) →+ auxDef_4766 W), W.Δ ≠ 0 →
    5 ≤ p → w.valuation F (p : F) < 1 → weierstrassZmodDef_3 W p e →
    12 * aux_sym_7900 w (p : F) < -((p : ℤ) ^ 2 - 1) * aux_sym_7900 w (aux_sym_4971 W) →
      ∃ (v : AbsoluteValue (AlgebraicClosure F) ℝ)
        (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (u : Fin 2 → ZMod p),
        numberFieldIdealAlgHomDef w v D ∧ u ≠ 0 ∧
        v (algebraMap F _ (aux_sym_4971 W)) ^ (p - 1) ≤
          v (weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p (e u)) ∧
        (∀ σ ∈ D, ∃ s : ZMod p, (s = 1 ∨ s = -1) ∧
          ∀ a, ∃ c : ZMod p, aux_sym_5431 W σ (e a) = e (s • a + c • u)) ∧
        ∀ ζ : AlgebraicClosure F, IsPrimitiveRoot ζ p →
          p - 1 ≤ finrank ℚ F * {y | ∃ σ ∈ D, σ ζ = y}.ncard

def auxDef_11695 : Prop :=
  numberFieldDef_105 → numberFieldFinrankAlgHomDef_11 → weierstrassNumberFieldDef_3 → weierstrassZmodPrimeDef_2 → weierstrassPrimeDef_28 →
    weierstrassNumberFieldZmodDef → weierstrassNumberFieldFinrankDef_14

def weierstrassNumberFieldFinrankDef_46 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)) (e : (Fin 2 → ZMod p) →+ auxDef_4766 W), W.Δ ≠ 0 →
    20 ≤ p → w.valuation F (p : F) < 1 → weierstrassZmodDef_3 W p e →
    12 * aux_sym_7900 w (p : F) < -((p : ℤ) ^ 2 - 1) * aux_sym_7900 w (aux_sym_4971 W) →
    ∀ S : Finset (ZMod p), finrank ℚ F * S.card < p - 1 →
      ∃ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (u : Fin 2 → ZMod p) (t s : ZMod p),
        u ≠ 0 ∧ t ∉ S ∧ (s = 1 ∨ s = -1) ∧ aux_sym_5431 W σ (e u) = e ((t * s) • u) ∧
        (∀ a, ∃ c : ZMod p, aux_sym_5431 W σ (e a) = e (s • a + c • u)) ∧
        ∀ x y : F, w.valuation F x < 1 → w.valuation F y < 1 →
          weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p (e u) ^ 2 -
            algebraMap F _ x * weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p (e u) +
              algebraMap F _ y ≠ 0

def auxDef_12920 : Prop :=
  weierstrassNumberFieldFinrankDef_14 → weierstrassNumberFieldMatrixDef_14 → AuxNs3409 → AuxNs6167 → auxDef_10491 →
    weierstrassNumberFieldFinrankDef_46

def auxDef_12417 : Prop := weierstrassNumberFieldFinrankDef_46 → weierstrassNumberFieldFinrankDef_8

def auxDef_5212 : Prop := weierstrassNumberFieldFinrankDef_46 → weierstrassNumberFieldZmodDef → weierstrassNumberFieldFinrankDef_35

end AuxNs3019
