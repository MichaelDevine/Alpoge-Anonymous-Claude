module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField6

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs791

open aux_sym_4157 Module Matrix
open scoped Classical

def weierstrassComplexDef_27 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), weierstrassComplexDef_10 W L →
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, ∃ h, φ z = .some (L.weierstrassP z - W.b₂ / 12)
        ((L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2) h

def auxDef_13195 : Prop := weierstrassComplexDef_6 → weierstrassComplexDef_27

def AuxNs6743 : Prop :=
  ∀ (L : PeriodPair) (u : ℂ), u ≠ 0 → ∃ Λ : PeriodPair, Λ.ω₁ = u * L.ω₁ ∧ Λ.ω₂ = u * L.ω₂ ∧
    (∀ z, z ∈ Λ.lattice ↔ u⁻¹ * z ∈ L.lattice) ∧
    (∀ z, Λ.weierstrassP z = u⁻¹ ^ 2 * L.weierstrassP (u⁻¹ * z)) ∧
    (∀ z, Λ.derivWeierstrassP z = u⁻¹ ^ 3 * L.derivWeierstrassP (u⁻¹ * z)) ∧
    Λ.g₂ = u⁻¹ ^ 4 * L.g₂ ∧ Λ.g₃ = u⁻¹ ^ 6 * L.g₃

def weierstrassDef_70 : Prop :=
  ∀ L : PeriodPair, ∃ Λ : PeriodPair, AuxStruct253 Λ ∧ Λ.lattice = L.lattice ∧
    (∀ z, Λ.weierstrassP z = L.weierstrassP z) ∧ (∀ z, Λ.derivWeierstrassP z = L.derivWeierstrassP z) ∧
    Λ.g₂ = L.g₂ ∧ Λ.g₃ = L.g₃

def weierstrassAlgHomDef_5 {W : WeierstrassCurve aux_sym_335} (σ : aux_sym_335 ≃ₐ[ℚ] aux_sym_335)
    (P Q : W.toAffine.Point) : Prop :=
  (P = 0 ∧ Q = 0) ∨ ∃ x y h h', P = .some x y h ∧ Q = .some (σ x) (σ y) h'

def AuxNs4658 : Prop :=
  ∀ (W : WeierstrassCurve aux_sym_335) (σ : aux_sym_335 ≃ₐ[ℚ] aux_sym_335), W.map (σ : aux_sym_335 →+* aux_sym_335) = W →
    ∀ P Q P' Q' : W.toAffine.Point, weierstrassAlgHomDef_5 σ P P' → weierstrassAlgHomDef_5 σ Q Q' → weierstrassAlgHomDef_5 σ (P + Q) (P' + Q')

def weierstrassAlgHomPrimeDef : Prop :=
  ∀ (W : WeierstrassCurve aux_sym_335) (p : ℕ) (x y : ℂ) (h), W.Δ ≠ 0 → p.Prime →
    p • (.some x y h : (W.map (algebraMap aux_sym_335 ℂ)).toAffine.Point) = 0 →
      (∃ x' : aux_sym_335, (x' : ℂ) = x) ∧ ∃ y' : aux_sym_335, (y' : ℂ) = y

def AuxNs5825 : Prop := weierstrassComplexDef_31 → weierstrassComplexDef_6 → weierstrassNumberFieldZmodDef → weierstrassAlgHomPrimeDef

def weierstrassMatrixRingHomDef : Prop :=
  ∀ (W : WeierstrassCurve aux_sym_335) (Λ : PeriodPair) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → 3 ≤ p →
    weierstrassComplexDef_10 (W.map (algebraMap aux_sym_335 ℂ)) Λ →
    ∃ (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → aux_sym_335),
      Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      (∀ h a, (x h a : ℂ) = Λ.weierstrassP (aux_sym_8280 Λ h a) ∧
        (y h a : ℂ) = Λ.derivWeierstrassP (aux_sym_8280 Λ h a)) ∧
      ∀ (σ : aux_sym_335 ≃ₐ[ℚ] aux_sym_335) (g : Matrix (Fin 2) (Fin 2) (ZMod p)),
        W.map (σ : aux_sym_335 →+* aux_sym_335) = W →
        (∀ (u v : aux_sym_335) (hT), 2 • (.some u v hT : W.toAffine.Point) = 0 → σ u = u ∧ σ v = v) →
        (∀ a, weierstrassAlgHomDef_5 σ (e a) (e (a ᵥ* g))) →
          ∀ h a, σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g)

def AuxNs5288 : Prop :=
  weierstrassComplexDef_27 → weierstrassAlgHomPrimeDef → AuxNs4658 → weierstrassMatrixRingHomDef

def weierstrassGaloisIntermediateFieldDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : F →+* aux_sym_335) (W : WeierstrassCurve F) (p : ℕ)
    [Fact p.Prime] (e : (Fin 2 → ZMod p) →+ (W.map ι).toAffine.Point), 5 ≤ p → Function.Injective e →
    (∀ T, p • T = 0 → T ∈ e.range) → ¬ weierstrassMatrixZmodDef_4 W p →
      ∃ (K : IntermediateField ℚ aux_sym_335) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
        (∀ t, ι t ∈ K) ∧ FiniteDimensional ℚ K ∧ finrank ℚ K ≤ 60 * finrank ℚ F ∧ matrixZmodDef_34 A ∧
        ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, weierstrassAlgHomDef_5 σ (e a) (e (a ᵥ* g))

def auxDef_11556 : Prop := weierstrassGaloisIntermediateFieldDef_6 → weierstrassGaloisIntermediateFieldDef

def AuxNs4168 : Prop :=
  ∀ (K : IntermediateField ℚ aux_sym_335) (δ : aux_sym_335) (f : Polynomial aux_sym_335), FiniteDimensional ℚ K →
    δ ^ 12 ∈ K → f ≠ 0 → f.natDegree ≤ 3 → (∀ i, f.coeff i ∈ K) →
      ∃ L : IntermediateField ℚ aux_sym_335, K ≤ L ∧ FiniteDimensional ℚ L ∧
        finrank ℚ L ≤ 72 * finrank ℚ K ∧ δ ∈ L ∧ ∀ r, f.IsRoot r → r ∈ L

def auxDef_2237 : Prop :=
  weierstrassComplexDef_31 → AuxNs6743 → weierstrassDef_70 → weierstrassGaloisIntermediateFieldDef → AuxNs4168 →
    weierstrassMatrixRingHomDef → weierstrassIntermediateFieldNumberFieldDef_6

end AuxNs3019.AuxNs6114.AuxNs791
