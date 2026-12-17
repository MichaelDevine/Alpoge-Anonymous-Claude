module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField21
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank15

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Module WeierstrassCurve
open scoped Classical

noncomputable def weierstrassDef_48 {L : Type} [Field L] (W : WeierstrassCurve L) (δ : L)
    (P : W.toAffine.Point) : L :=
  (36 * P.xRep 0 + 3 * W.b₂) / δ ^ 2

def AuxNs743 {F : Type} [Field F] (K : IntermediateField F (AlgebraicClosure F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Prop :=
  σ ∈ K.fixingSubgroup ∧ ∀ x, v x ≤ 1 → v (σ x - x) < 1

def weierstrassPrimeFinsetDef_2 : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (W : WeierstrassCurve L) (δ : L) (p : ℕ)
    (T : W.toAffine.Point), IsNonarchimedean v → W.Δ ≠ 0 → p.Prime → 5 ≤ p → v (p : L) < 1 →
    v W.c₄ ^ 3 ≤ v W.Δ → δ ^ 12 = W.Δ → addOrderOf T = p →
      v (weierstrassFinsetProdDef W p T) =
        ∏ k ∈ Finset.Ico 1 p, max 1 (v (weierstrassDef_48 W δ (k • T))) ^ 6

def weierstrassGaloisIntermediateFieldDef_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (K : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (e : (Fin 2 → ZMod p) →+ auxDef_4766 W), W.Δ ≠ 0 → 5 ≤ p → FiniteDimensional F K →
    w.valuation F (p : F) < 1 → numberFieldIdealAlgHomDef w v D → weierstrassZmodDef_3 W p e →
    (p : AlgebraicClosure F) ^ (12 * (p - 1)) *
      ∏ a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), weierstrassFinsetProdDef _ p (e a) = 1 →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : auxDef_4766 W, p • T = 0 →
      aux_sym_5431 W σ T ∈ AddSubgroup.zmultiples T) →
    (∀ T : auxDef_4766 W, addOrderOf T = p →
      1 ≤ v (weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p T)) →
    12 * finrank F K * finrank ℚ F < p →
      ∃ T : auxDef_4766 W, addOrderOf T = p ∧
        v (weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p T) ≤ 1

def weierstrassPrimeFinsetDef : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (W : WeierstrassCurve L) (δ : L) (p : ℕ)
    (T : W.toAffine.Point), IsNonarchimedean v → W.Δ ≠ 0 → p.Prime → 5 ≤ p → v (p : L) < 1 →
    v W.c₄ ^ 3 ≤ v W.Δ → δ ^ 12 = W.Δ → addOrderOf T = p →
    (∀ k ∈ Finset.Ico 1 p, v (weierstrassDef_48 W δ (k • T)) ≤ 1) →
    ∀ a b : ℤ, a • T ≠ 0 → b • T ≠ 0 →
      v (weierstrassDef_48 W δ (a • T) - weierstrassDef_48 W δ (b • T)) < 1 →
        a • T = b • T ∨ a • T = -(b • T)

def weierstrassNumberFieldAlgHomDef_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ) (δ : AlgebraicClosure F) (p : ℕ)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : auxDef_4766 W) (c : ℤ),
    IsNonarchimedean v → W.Δ ≠ 0 → p.Prime → 5 ≤ p → v (p : AlgebraicClosure F) < 1 →
    δ ^ 12 = (W.baseChange (AlgebraicClosure F)).Δ → (∀ x, v x ≤ 1 → v (σ x - x) < 1) →
    aux_sym_5431 W σ P = c • P → v (weierstrassDef_48 (W.baseChange (AlgebraicClosure F)) δ P) ≤ 1 →
      v (weierstrassDef_48 (W.baseChange (AlgebraicClosure F)) δ ((c ^ 6) • P) -
        weierstrassDef_48 (W.baseChange (AlgebraicClosure F)) δ P) < 1

def weierstrassGaloisIntermediateFieldDef_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (T : auxDef_4766 W),
    W.Δ ≠ 0 → p.Prime → 20 ≤ p → FiniteDimensional F K → w.valuation F (p : F) < 1 →
    numberFieldIdealAlgHomDef w v D →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : auxDef_4766 W, p • T = 0 →
      aux_sym_5431 W σ T ∈ AddSubgroup.zmultiples T) → addOrderOf T = p →
    (∀ σ, AuxNs743 K v σ → ∃ c : ℤ, aux_sym_5431 W σ T = c • T ∧ (c : ZMod p) ^ 12 = 1) →
      p - 1 ≤ 6 * finrank F K * finrank ℚ F

def auxDef_1011 : Prop :=
  weierstrassPrimeFinsetDef_2 → weierstrassGaloisIntermediateFieldDef_2 → weierstrassPrimeFinsetDef → weierstrassNumberFieldAlgHomDef_11 →
    weierstrassGaloisIntermediateFieldDef_8 → numberFieldDef_105 → weierstrassNumberFieldZmodDef → weierstrassGaloisIntermediateFieldDef_3

def intermediateFieldNumberFieldFinrankDef_52 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (K : IntermediateField F (AlgebraicClosure F))
    (w : HeightOneSpectrum (𝓞 F)) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (p : ℕ) (ζ : AlgebraicClosure F),
    p.Prime → FiniteDimensional F K → w.valuation F (p : F) < 1 → numberFieldIdealAlgHomDef w v D →
    IsPrimitiveRoot ζ p →
      p - 1 ≤ finrank F K * finrank ℚ F * {y | ∃ σ, AuxNs743 K v σ ∧ σ ζ = y}.ncard

def auxDef_1125 : Prop :=
  weierstrassNumberFieldMatrixDef_14 → AuxNs3409 → AuxNs6167 → auxDef_10491 → intermediateFieldNumberFieldFinrankDef_52 →
    weierstrassGaloisIntermediateFieldDef_8

def intermediateFieldNumberFieldFinrankDef_31 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (K : IntermediateField F (AlgebraicClosure F))
    (w : HeightOneSpectrum (𝓞 F)) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)), FiniteDimensional F K →
    numberFieldIdealAlgHomDef w v D → ∀ x : AlgebraicClosure F,
      ∃ (s : Finset (AlgebraicClosure F)) (c : F) (e : ℕ),
        (∀ y, y ∈ s ↔ ∃ σ, AuxNs743 K v σ ∧ σ x = y) ∧ 1 ≤ e ∧ e ≤ finrank F K ∧
          v (∏ y ∈ s, y) ^ e = v (algebraMap F _ c)

def auxDef_12114 : Prop := intermediateFieldNumberFieldFinrankDef_31 → intermediateFieldNumberFieldFinrankDef_52

end AuxNs3019
