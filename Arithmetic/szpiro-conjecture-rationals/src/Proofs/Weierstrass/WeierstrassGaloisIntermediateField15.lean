module

public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHom
public import Proofs.Weierstrass.WeierstrassPrimeComplex

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def algHomDef_50 : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [IsAlgClosed E] [CharZero E] (S : Set E),
    S.Finite → (∀ f : E →ₐ[K] E, ∀ x ∈ S, f x ∈ S) → ∀ x ∈ S, IsAlgebraic K x

def weierstrassAlgHomComplexDef : Prop :=
  ∀ (F : Type) [Field F] [Algebra F ℂ] (ι : AlgebraicClosure F →ₐ[F] ℂ) (W : WeierstrassCurve F)
    (n : ℕ), {T : (W.baseChange ℂ).toAffine.Point | n • T = 0}.Finite →
    ∀ T : (W.baseChange ℂ).toAffine.Point, n • T = 0 → T ∈ (Affine.Point.map (W' := W) ι).range

def auxDef_10412 : Prop := algHomDef_50 → weierstrassAlgHomComplexDef

def zmodPrimeCardDef_4 : Prop :=
  ∀ (A : Type) [AddCommGroup A] (p : ℕ) [Fact p.Prime], Nat.card {T : A // p • T = 0} = p ^ 2 →
    ∃ e : (Fin 2 → ZMod p) →+ A, Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range

def auxDef_13541 : Prop :=
  weierstrassAlgHomDef_7 → weierstrassAlgHomComplexDef → zmodPrimeCardDef_4 → weierstrassPrimeComplexDef_8 → weierstrassNumberFieldZmodDef

def AuxNs788 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (Function.support fun v : HeightOneSpectrum (𝓞 F) => aux_sym_7900 v x).Finite ∧
    (x ≠ 0 → ∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_7900 v x : ℝ) * log (Ideal.absNorm v.asIdeal) =
      ∑ σ : F →+* ℂ, log ‖σ x‖) ∧
    Height.logHeight₁ x =
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), max (-(aux_sym_7900 v x : ℝ)) 0 * log (Ideal.absNorm v.asIdeal) +
        ∑ σ : F →+* ℂ, log (max 1 ‖σ x‖)

def weierstrassPrimeDef_41 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (p : ℕ) (T T' : W.toAffine.Point), p.Prime →
    addOrderOf T = p → addOrderOf T' = p → T' ∈ AddSubgroup.zmultiples T →
      weierstrassFinsetProdDef W p T' = weierstrassFinsetProdDef W p T

def weierstrassNumberFieldAlgHomDef_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : auxDef_4766 W),
    p.Prime → addOrderOf T = p → (∀ σ, aux_sym_5431 W σ T ∈ AddSubgroup.zmultiples T) →
      ∃ ρ : F, algebraMap F (AlgebraicClosure F) ρ =
        weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p T

def auxDef_5691 : Prop := weierstrassAlgHomDef_7 → weierstrassPrimeDef_41 → weierstrassNumberFieldAlgHomDef_10

def weierstrassNumberFieldRingHomDef_4 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : auxDef_4766 W) (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p T →
      ∀ σ : F →+* ℂ, 1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖σ (aux_sym_4971 W)‖ * ‖σ ρ‖

def auxDef_9196 : Prop := weierstrassAlgHomDef_7 → weierstrassPrimeComplexDef_4 → weierstrassNumberFieldRingHomDef_4

def numberFieldRingHomPrimeDef_4 : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j ρ : F), p.Prime → 3 ≤ p →
    ρ ≠ 0 → (∀ w, numberFieldDef_10 p j ρ w) →
    (∀ σ : F →+* ℂ, 1 ≤ B * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) →
      finrankIdealLogDef_4 j ≤ 2 / (p + 1) * ht j + C

def auxDef_14179 : Prop := AuxNs788 → numberFieldRingHomPrimeDef_4

def galoisNumberFieldFinrankDef_16 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)), ∃ (w : HeightOneSpectrum (𝓞 L)) (e : ℕ), 0 < e ∧
      (∀ x : F, aux_sym_7900 w (algebraMap F L x) = e * aux_sym_7900 v x) ∧ (IsGalois F L → e ∣ finrank F L)

def weierstrassGaloisIntermediateFieldDef_7 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (L : IntermediateField F (AlgebraicClosure F)) (T : auxDef_4766 W),
    (∀ σ ∈ L.fixingSubgroup, aux_sym_5431 W σ T = T) → T ∈ (Affine.Point.map (W' := W) L.val).range

def weierstrassGaloisIntermediateFieldDef_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : auxDef_4766 W, p • T = 0 → aux_sym_5431 W σ T = T) →
      ∀ v : HeightOneSpectrum (𝓞 F), aux_sym_7900 v (aux_sym_4971 W) < 0 → (p : ℤ) ∣ aux_sym_7900 v (aux_sym_4971 W) ∨
        -((p : ℤ) ^ 2 - 1) * aux_sym_7900 v (aux_sym_4971 W) ≤ 12 * aux_sym_7900 v (p : F)

def auxDef_10370 : Prop :=
  weierstrassAlgHomDef_7 → galoisNumberFieldFinrankDef_16 → weierstrassGaloisIntermediateFieldDef_7 → weierstrassNumberFieldPrimeDef_20 → weierstrassNumberFieldZmodDef → weierstrassGaloisIntermediateFieldDef_10

def auxDef_2773 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j : F), p.Prime →
    (∀ v : HeightOneSpectrum (𝓞 F), aux_sym_7900 v j < 0 → (p : ℤ) ∣ aux_sym_7900 v j ∨
      -((p : ℤ) ^ 2 - 1) * aux_sym_7900 v j ≤ 12 * aux_sym_7900 v (p : F)) →
      finrankIdealLogDef_4 j ≤ 1 / p * ht j + C

def auxDef_7369 : Prop := AuxNs788 → auxDef_2773

def weierstrassNumberFieldMatrixDef_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ auxDef_4766 W), weierstrassZmodDef_3 W p e →
      ∃ r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p), ∀ σ v,
        aux_sym_5431 W σ (e v) = e ((r σ : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def finrankAlgHomDef_8 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (G : Type) [Group G]
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* G) (S : Set (AlgebraicClosure F)),
    S.Finite → (∀ σ, r σ = 1 ↔ ∀ x ∈ S, σ x = x) →
      ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧ IsGalois F L ∧
        finrank F L = Nat.card r.range ∧ L.fixingSubgroup = r.ker

def auxDef_8107 : Prop := weierstrassNumberFieldMatrixDef_6 → finrankAlgHomDef_8 → auxDef_5303

def logDef_32 : Prop :=
  ∀ a b : ℤ, b ≠ 0 → IsCoprime a b → log (aux_sym_9553 b.natAbs) ≤ finrankIdealLogDef_4 ((a : ℚ) / b) ∧
    ht ((a : ℚ) / b) ≤ log ((max |a| |b| : ℤ) : ℝ)

def auxDef_12863 : Prop := logDef_32 → auxDef_966

end AuxNs3019
