import Proofs.NumberField.NumberFieldPlaceMatrix59

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module

section AuxNs6858
variable (F : Type) [Field F] [NumberField F]
def aux_decl_193 : ℕ := Nat.clog 2 (finrank ℚ F) + 2
def logDef_110 : ℝ := Real.log (3 * finrankExpDef F) + numberFieldFinrankLogDef_102 F
end AuxNs6858

def aux_sym_42 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (c : Finset (Fin r) → ℤ) : R :=
  ∑ J, (c J : R) * auxDef_10582 s ∅ J

structure NumberFieldRingHomComplexStruct {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (Λ : ℝ) :
    Prop where
  lift : ∀ x : 𝓞 F, ∃ c, aux_sym_42 s c = x ∧ ∀ J, |(c J : ℝ)| ≤ Real.exp Λ * (1 + house (x : F))
  aux_sym_3679 : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ, ∑ J,
      (x J : ℂ) * auxDef_10582 (fun i => φ (s i)) ∅ J = 0) →
    ∃ c, aux_sym_42 s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ

def numberFieldExpDef_6 : Prop := ∀ (F : Type) [Field F] [NumberField F],
    ∃ (r : ℕ) (s : Fin r → 𝓞 F), r ≤ 7 * aux_decl_193 F ∧
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp (200 * aux_decl_193 F * logDef_110 F)) ∧
  NumberFieldRingHomComplexStruct s (10 ^ 5 * aux_decl_193 F ^ 2 * logDef_110 F)

def matrixFinsetSumDef_2 {R : Type} [CommRing R] {r m : ℕ} (s : Fin r → R)
    (g : Matrix (finsetCardDef_41 m r) (finsetCardDef_41 m r) R) (I : finsetCardDef_41 m r)
    (c : Finset (Fin r) → ℤ) : R := ∑ I', g I I' * ∑ J, (c J : R) * auxDef_10582 s I'.1 J

def AuxNs4017 {r : ℕ} (ℓ : ℝ) (c : Finset (Fin r) → ℤ) (B : ℝ) : Prop :=
  ∀ J, |(c J : ℝ)| * Real.exp (ℓ * J.card) ≤ B

structure NumberFieldMatrixDetStruct {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (m : ℕ)
    (ℓ H E : ℝ) where
  g : Matrix (finsetCardDef_41 m r) (finsetCardDef_41 m r) (𝓞 F)
  unit : IsUnit g.det
  adapted : ∀ I I', g I I' ≠ 0 → I'.1.card ≤ I.1.card
  rank : finsetCardDef_41 m r → ℕ
  rank_inj : Function.Injective rank
  step : finsetCardDef_41 m r → 𝓞 F
  aux_sym_6751 : ∀ I, step I ≠ 0 ∧ house ((step I : 𝓞 F) : F) ≤ Real.exp H
  wt : finsetCardDef_41 m r → ℝ
  aux_sym_6537 : ∀ I, |wt I| ≤ H
  shift : ∀ I (N : ℤ), ∃ c, aux_sym_42 s c = 0 ∧ matrixFinsetSumDef_2 s g I c = N * step I ∧
      (∀ I', rank I < rank I' → matrixFinsetSumDef_2 s g I' c = 0) ∧
    AuxNs4017 ℓ c (|(N : ℝ)| * Real.exp (wt I) + Real.exp H)
  total : ∑ I, ((m : ℝ) - I.1.card) * (wt I - ℓ * I.1.card) ≤ E

structure NumberFieldExpStruct (F : Type) [Field F] [NumberField F] (n K : ℕ) (H T : ℝ) where
  r : ℕ
  r_le : r ≤ 40 * n * aux_decl_193 F
  s : Fin r → 𝓞 F
  ℓ : ℝ
  aux_sym_7599 : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  weight : 0 ≤ ℓ ∧ ℓ * r ≤ H
  off : ∀ i (v : ℤ), |v| ≤ K → s i ≠ v
  lift : ∀ x : 𝓞 F, ∃ c, aux_sym_42 s c = x ∧ AuxNs4017 ℓ c (Real.exp T * house (x : F) + Real.exp H)
  flag : ∀ m, m ≤ n → NumberFieldMatrixDetStruct s m ℓ H (n ^ 5 * logDef_110 F + T)

def numberFieldLogDef_23 (F : Type) [Field F] [NumberField F] (n K : ℕ) : ℝ :=
  10 ^ 12 * n ^ 6 * aux_decl_193 F ^ 2 * (logDef_110 F + Real.log (K + 1))
def numberFieldDef_55 (F : Type) [Field F] [NumberField F] (n : ℕ) : ℝ := (100 * n * aux_decl_193 F) ^ (n + 3)

def numberFieldDef_203 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n K : ℕ), 0 < n →
  Nonempty (NumberFieldExpStruct F n K (numberFieldLogDef_23 F n K) (numberFieldDef_55 F n))

end aux_sym_5167.aux_sym_10058
