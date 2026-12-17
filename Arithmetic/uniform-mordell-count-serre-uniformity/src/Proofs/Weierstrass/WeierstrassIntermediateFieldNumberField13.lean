module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField6

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs6575

open aux_sym_4157 Real Module NumberField
open scoped Classical

def weierstrassDef_71 {K : Type} [Field K] (c₄ c₆ : K) : WeierstrassCurve K := ⟨0, 0, 0, -27 * c₄, -54 * c₆⟩

def AuxNs4055 : Prop :=
  ∀ (L : IntermediateField ℚ aux_sym_335) [NumberField L] (x : L),
    Real.log (max 1 ‖((x : aux_sym_335) : ℂ)‖) ≤ finrank ℚ L * ht x

def numberFieldMvpolyFinrankDef_123 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (α : ι → K) (P : MvPolynomial ι ℤ),
    Height.logHeight₁ (MvPolynomial.aeval α P) ≤
      finrank ℚ K * Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|) +
        P.totalDegree * Height.logHeight (fun i : Option ι => i.elim 1 α)

def AuxNs1380 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (x : ι → K) (c : K) (N : ℕ) (C : ℝ),
    1 ≤ N → 1 ≤ C → (∀ (v : InfinitePlace K) (i : ι), v (x i) ≤ C * N ^ 3 * max 1 (v c) ^ 2) →
    (∀ (v : FinitePlace K) (i : ι), v (x i) ≤ (v (N : K))⁻¹ ^ 3 * max 1 (v c) ^ 2) →
      Height.logHeight (fun i : Option ι => i.elim 1 x) ≤
        finrank ℚ K * (Real.log C + 6 * Real.log N) + 2 * Height.logHeight₁ c

def auxDef_11284 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (c₄ c₆ x y : K) (m : ℕ) (h),
    IsNonarchimedean v → c₄ ^ 3 - c₆ ^ 2 = 1728 → 1 ≤ m →
    m • (.some x y h : (weierstrassDef_71 c₄ c₆).toAffine.Point) = 0 → v ((m : K) ^ 2 * x) ≤ max 1 (v c₄)

def AuxNs2173 : Prop := weierstrassDef_4 → auxDef_11284

def weierstrassComplexDef_30 : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ) (n : ℕ), Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 ≠ 0 → z ∉ Λ.lattice →
    (n : ℂ) * z ∈ Λ.lattice → ∃ h, n • (.some (Λ.weierstrassP z) (Λ.derivWeierstrassP z / 2) h :
      (weierstrassDef_71 (Λ.g₂ / 108) (Λ.g₃ / 216)).toAffine.Point) = 0

def auxDef_3756 : Prop := weierstrassComplexDef_6 → weierstrassComplexDef_30

def weierstrassIntermediateFieldNumberFieldDef_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ aux_sym_335) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 3 ≤ p → weierstrassGaloisIntermediateFieldDef_12 L j Λ A →
    ∃ (M : IntermediateField ℚ aux_sym_335) (_ : NumberField M) (c₄ c₆ : M), L ≤ M ∧
      ((c₄ : aux_sym_335) : ℂ) = Λ.g₂ / 108 ∧ ((c₆ : aux_sym_335) : ℂ) = Λ.g₃ / 216 ∧
      ∀ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p), aux_sym_8280 Λ h a ∉ Λ.lattice →
        ∃ (x y : M) (hP : (weierstrassDef_71 c₄ c₆).toAffine.Nonsingular x y),
          ((x : aux_sym_335) : ℂ) = Λ.weierstrassP (aux_sym_8280 Λ h a) ∧
          ((y : aux_sym_335) : ℂ) = Λ.derivWeierstrassP (aux_sym_8280 Λ h a) / 2 ∧
          (2 * p) • (.some x y hP : (weierstrassDef_71 c₄ c₆).toAffine.Point) = 0

def AuxNs6839 : Prop := weierstrassComplexDef_30 → weierstrassIntermediateFieldNumberFieldDef_2

def weierstrassIntermediateFieldNumberFieldDef_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ aux_sym_335) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 3 ≤ p → weierstrassGaloisIntermediateFieldDef_12 L j Λ A →
    ∃ (M : IntermediateField ℚ aux_sym_335) (_ : NumberField M) (c : M) (β : Finset M), L ≤ M ∧
      ((c : aux_sym_335) : ℂ) = Λ.g₂ / 108 ∧
      (∀ w : ℂ, (w = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
        w = Λ.weierstrassP (aux_sym_8280 Λ h a) ∨ w = Λ.derivWeierstrassP (aux_sym_8280 Λ h a)) →
          ∃ b ∈ β, ((b : aux_sym_335) : ℂ) = w) ∧
      (∀ b ∈ β, ∀ v : InfinitePlace M, v b ≤ 10 ^ 16 * (2 * p) ^ 3 * max 1 (v c) ^ 2) ∧
      ∀ b ∈ β, ∀ v : FinitePlace M, v b ≤ (v ((2 * p : ℕ) : M))⁻¹ ^ 3 * max 1 (v c) ^ 2

def AuxNs3326 : Prop :=
  weierstrassIntermediateFieldNumberFieldDef_2 → auxDef_11284 → weierstrassComplexNormDef_6 → weierstrassIntermediateFieldNumberFieldDef_4

def auxDef_9067 : Prop :=
  ∀ Λ : PeriodPair,
    (6 * Λ.weierstrassP (Λ.ω₁ / 2) ^ 2 - Λ.g₂ / 2) * (6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2) *
      (6 * Λ.weierstrassP ((Λ.ω₁ + Λ.ω₂) / 2) ^ 2 - Λ.g₂ / 2) = -(Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2) / 2

def AuxNs1815 : Prop := weierstrassComplexDef_6 → auxDef_9067

def AuxNs5335 : Prop :=
  ∀ Λ : PeriodPair, AuxStruct253 Λ → Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12 →
    ‖Λ.ω₂ / Λ.ω₁‖ ≤ 100 + 2 * Real.log (1 + ‖Λ.g₂‖) ∧ ‖Λ.ω₁‖⁻¹ ≤ 20 * (1 + ‖Λ.g₂‖) ^ (1 / 4 : ℝ)

def auxDef_6864 : Prop :=
  weierstrassComplexNormDef_2 → weierstrassNormExpDef → weierstrassComplexNormDef_6 → weierstrassComplexDef_30 → auxDef_9067 →
    AuxNs5335

def auxDef_6212 : Prop :=
  AuxNs4055 → numberFieldMvpolyFinrankDef_123 → AuxNs1380 → weierstrassIntermediateFieldNumberFieldDef_4 → AuxNs5335 →
    weierstrassIntermediateFieldNumberFieldDef_3

end AuxNs3019.AuxNs6114.AuxNs6575
