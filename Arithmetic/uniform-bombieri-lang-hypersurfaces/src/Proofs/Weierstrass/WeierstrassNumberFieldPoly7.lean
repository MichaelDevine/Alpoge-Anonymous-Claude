module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField15

@[expose] public section

namespace AuxNs3019.AuxNs4284

open aux_sym_4157 IsDedekindDomain NumberField Real Module WeierstrassCurve

def auxDef_289 (A : ℕ → ℕ → ℕ) : Prop := ∀ d n : ℕ, aux_sym_6738 d (1 / (n + 1)) (A d n)

def auxDef_7895 (K : ℕ → ℕ) : Prop := ∀ n : ℕ, NaturalInequalityAtInternal (1 / (n + 1)) (K n)

def auxDef_6670 : ℕ := 80

def auxDef_11648 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 43 * A d 3599 + 3800

def aux_decl_510 (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ := 85 * g + auxDef_11648 A d * (g + 1)

def aux_sym_11029 (d H : ℕ) : ℕ := (2 * 27 ^ (d * H)) ^ d

def aux_sym_6625 (d c : ℕ) : ℕ := d * (2 * c + 1) ^ (d + 1)

def auxDef_11212 (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ :=
  aux_sym_11029 d (aux_decl_510 A d g)

def auxDef_13347 (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ := aux_sym_6625 d (auxDef_11212 A d g)

def auxDef_11685 (k : ℕ) : ℕ := 2 ^ 1800 * k ^ 13

def auxDef_10333 (K : ℕ → ℕ) : ℕ := auxDef_11685 (K 82) + 1

def auxDef_4393 (A : ℕ → ℕ → ℕ) : ℕ := 3 ^ auxDef_11648 A 1

def weierstrassNumberFieldPrimeDef_4 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    3 ≤ p → ¬ weierstrassMatrixZmodDef_4 W p → finrankIdealLogDef_4 (aux_sym_4971 W) ≤ 2 / (p + 1) * ht (aux_sym_4971 W) + C

def weierstrassNumberFieldFinrankDef_37 (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    13 ≤ p → ¬ weierstrassMatrixZmodDef_4 W p →
      ht (aux_sym_4971 W) ≤ 85 * weierstrassFinrankIdealDef W + B (finrank ℚ F) * (1 + log |(discr F : ℝ)|)

def weierstrassNumberFieldPrimeDef_5 (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Set F :=
  {j : F | ∃ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 ∧ j = aux_sym_4971 W ∧
    (∀ v ∉ S, aux_sym_164 v W ≤ 1) ∧ p.Prime ∧ 13 ≤ p ∧ ¬ weierstrassMatrixZmodDef_4 W p}

def numberFieldIdealFinsetDef (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (g : ℕ) : Prop :=
  (discr F).natAbs ≤ 2 ^ g ∧ ∏ v ∈ S, Ideal.absNorm v.asIdeal ≤ 2 ^ g

def polyCoeffAevalDef {F : Type} [Field F] (d c : ℕ) (x : F) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ d ∧ (∀ i, (P.coeff i).natAbs ≤ c) ∧
    Polynomial.aeval x P = 0

def auxDef_9096 (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    numberFieldIdealFinsetDef F S g → ∀ j ∈ weierstrassNumberFieldPrimeDef_5 F S, ht j ≤ H (finrank ℚ F) g

def numberFieldFinrankFinsetDef_13 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    numberFieldIdealFinsetDef F S g → ∀ j ∈ weierstrassNumberFieldPrimeDef_5 F S,
      polyCoeffAevalDef (finrank ℚ F) (c (finrank ℚ F) g) j

def numberFieldFinrankFinsetDef_29 (m : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    numberFieldIdealFinsetDef F S g → (weierstrassNumberFieldPrimeDef_5 F S).encard ≤ m (finrank ℚ F) g

def weierstrassPrimeDef_24 (N₁ : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → N₁ ≤ aux_sym_5228 W →
    p.Prime → 13 ≤ p → weierstrassMatrixZmodDef_4 (W.baseChange ℚ) p

def weierstrassPrimeDef (M : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → p.Prime → 13 ≤ p →
    ¬ weierstrassMatrixZmodDef_4 (W.baseChange ℚ) p → W.c₄.natAbs ^ 3 ≤ M ∧ W.Δ.natAbs ≤ M

def auxDef_3197 : Prop := weierstrassNumberFieldPrimeDef_4 auxDef_6670

def auxDef_9318 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, auxDef_289 A → weierstrassNumberFieldFinrankDef_37 (auxDef_11648 A) ∧
    auxDef_9096 (aux_decl_510 A) ∧
    numberFieldFinrankFinsetDef_13 (auxDef_11212 A) ∧ numberFieldFinrankFinsetDef_29 (auxDef_13347 A)

def auxDef_13131 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, auxDef_289 A →
    weierstrassPrimeDef (auxDef_4393 A) ∧ weierstrassPrimeDef_24 (auxDef_4393 A + 1)

def auxDef_13787 : Prop :=
  ∀ K : ℕ → ℕ, auxDef_7895 K → weierstrassPrimeDef_24 (auxDef_10333 K)

def AuxNs6358 : Prop :=
  Computable auxDef_11685 ∧ ∀ A : ℕ → ℕ → ℕ, Computable₂ A → Computable (auxDef_11648 A) ∧
    Computable₂ (aux_decl_510 A) ∧ Computable₂ (auxDef_11212 A) ∧
    Computable₂ (auxDef_13347 A)

end AuxNs3019.AuxNs4284
