module
public import Proofs.NumberField.NumberFieldFinrankIdeal17
public import Proofs.NumberField.NumberFieldPlaceMvpoly45
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3
public import Proofs.NumberField.NumberFieldPlaceMvpoly28
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4

@[expose] public section

noncomputable section

namespace AuxNs3019

namespace AuxNs1947

open NumberField Height IsDedekindDomain Real Module MvPolynomial aux_sym_4157 AuxNs4048 aux_sym_5167.V.aux_sym_7037

def auxDef_1413 (E m : ℕ) : ℕ := (2 ^ (E + 1) + 1) ^ ((m + 1) ^ E)

def auxDef_965 (E m : ℕ) : ℕ := E * auxDef_1413 E m ^ (E + 1)

def mvpolyPolyAevalDef_7 {F σ : Type} [Field F] (E : ℕ) (y : σ → F) : Set F :=
  {c | ∃ q : Polynomial (MvPolynomial σ ℤ), AuxNs4315 E q ∧
    q.map (aeval y).toRingHom ≠ 0 ∧ (q.map (aeval y).toRingHom).eval c = 0}

def auxDef_12553 {F : Type} {k n : ℕ} (p : Fin k → Fin n → F) (j : Fin k) :
    {l : Fin k × Fin n // l.1 < j} → F :=
  fun l => p l.1.1 l.1.2

def auxDef_10526 (n d : ℕ) (H : ℝ) : ℝ :=
  ((d : ℝ) ^ 2 * (2 ^ (d + 2) * exp (d * H)) ^ (d + 1)) ^ n

def derivationListDef_2 {K : Type} [CommRing K] {r : ℕ} (d : Fin r → Derivation ℤ K K) (α : Fin r → ℕ)
    (y : K) : K :=
  (List.finRange r).foldr (fun a z => (⇑(d a))^[α a] z) y

def derivationListDef {K : Type} [Field K] {r : ℕ} (d : Fin r → Derivation ℤ K K) (y : K) :
    List (Fin r) → K
  | [] => y
  | s :: w => d s (derivationListDef d y w) / derivationListDef d y w

def auxDef_13056 (a : ℕ) : ℕ := a * a + a

def auxDef_505 (n b : ℕ) : ℕ := (n + 1).factorial * 2 ^ (n * b + n + 1)

def numberFieldFinrankFinsetDef_9 (G : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n κ : ℕ) (V : ℝ)
    (aux_sym_4990 : Finset (HeightOneSpectrum (𝓞 F))), 1 ≤ n → 1 ≤ V → aux_sym_739 aux_sym_4990 ≤ κ * V →
      sumDef_191 (finsetSumDef_127 (n := n) aux_sym_4990 V κ)
        (G (n + κ + finrank ℚ F + (discr F).natAbs))

def auxDef_4680 : Prop := ∀ G : ℕ → ℕ, numberFieldFinrankFinsetDef_9 G → numberFieldFinsetDef_10

def auxDef_13162 : Prop :=
  ∀ G G' : ℕ → ℕ, AuxNs156 4 G G' → numberFieldSumDef_15 G (auxDef_4561 G) → AuxNs32.AuxNs263 G → Field.AuxNs5184 →
    Field.AuxNs6622 → Field.auxDef_1953 → numberFieldFinrankFinsetDef_9 G'

def cardDef_96 : Prop :=
  ∀ (F σ : Type) [Field F] [Fintype σ] (E : ℕ) (y : σ → F),
    (mvpolyPolyAevalDef_7 E y).Finite ∧ (mvpolyPolyAevalDef_7 E y).ncard ≤ auxDef_965 E (Fintype.card σ)

def sumDef_216 : Prop :=
  ∀ (F : Type) [Field F] (n k E : ℕ) (T : Set (Fin n → F)), 1 ≤ n →
    ¬ sumDef_191 T (auxDef_965 E (k * n) ^ n) →
    ∃ p : Fin k → Fin n → F, (∀ j, p j ∈ T) ∧ ∀ (j : Fin k) (c : Fin n → F), c ≠ 0 →
      (∀ i, c i ∈ mvpolyPolyAevalDef_7 E (auxDef_12553 p j)) → ∑ i, c i * p j i ≠ 0

def auxDef_8713 : Prop := cardDef_96 → sumDef_216

def numberFieldFinrankDef_18 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (H : ℝ),
    {t : Fin n → F | numberFieldFinrankDef_90 t ≤ H}.Finite ∧
      (({t : Fin n → F | numberFieldFinrankDef_90 t ≤ H}.ncard : ℕ) : ℝ) ≤ auxDef_10526 n (finrank ℚ F) H

def derivationMatrixDetDef_23 : Prop :=
  ∀ (K : Type) [Field K] (r n : ℕ) (d : Fin r → Derivation ℤ K K),
    (∀ a b y, d a (d b y) = d b (d a y)) →
    ∀ u : Fin n → K, (∀ c : Fin n → K, (∀ i a, d a (c i) = 0) → ∑ i, c i * u i = 0 → c = 0) →
      ∃ α : Fin n → Fin r → ℕ, (∀ l, ∑ a, α l a ≤ (l : ℕ)) ∧
        (Matrix.of fun l i => derivationListDef_2 d (α l) (u i)).det ≠ 0

def derivationMvpolyListDef : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (d : Fin r → Derivation ℤ K K),
    (∀ a b y, d a (d b y) = d b (d a y)) → ∀ (α : Fin r → ℕ) (y : K),
      ∃ P : MvPolynomial (List (Fin r)) ℤ, aux_sym_388 (auxDef_13056 (∑ a, α a)) P ∧
        (∀ w ∈ P.vars, 1 ≤ w.length ∧ w.length ≤ ∑ a, α a) ∧
          derivationListDef_2 d α y = y * aeval (derivationListDef d y) P

def numberFieldFinrankFinsetDef_18 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (y : Fin N → F)
    (aux_sym_4990 : Finset (HeightOneSpectrum (𝓞 F))) (L : Finset (Fin N)), (∀ l, y l ≠ 0) →
    (∀ l ∉ L, AuxNs3809 aux_sym_4990 (y l)) →
      aux_decl_614 y ≤ aux_sym_739 aux_sym_4990 + 2 * ∑ l ∈ L, logHeight₁ (y l) / finrank ℚ F

def numberFieldMvpolyMatrixDef_18 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n b : ℕ) (κ : Type) [Fintype κ]
    (P : Fin n → Fin n → MvPolynomial κ ℤ), (∀ l i, aux_sym_388 b (P l i)) →
    ∀ (z : κ → F) (t : Fin n → F), (Matrix.of fun l i => aeval z (P l i)).det ≠ 0 →
      (∀ l, ∑ i, aeval z (P l i) * t i = if (l : ℕ) = 0 then 1 else 0) →
        numberFieldFinrankDef_90 t ≤ auxDef_505 n b * (∑ c, logHeight₁ (z c) / finrank ℚ F + 1)

end AuxNs1947

end AuxNs3019
