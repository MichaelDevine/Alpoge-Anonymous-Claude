import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section
namespace aux_sym_5167.aux_sym_6426
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial IntermediateField

section AuxStruct276
def aux_sym_9553 (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p
def mvpolyFinsetEvalDef_7 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ) (C : ℝ),
  G.IsHomogeneous e ∧ ¬ (∑ i, MvPolynomial.X i) ∣ G ∧
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) → MvPolynomial.eval a G ≠ 0 →
    ∀ i, |(a i : ℝ)| ≤ C * (aux_sym_9553 (∏ j, a j).natAbs : ℝ) ^ (1 + ε)
def aux_decl_911 (f : ℤ[X]) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * a ^ i * b ^ (f.natDegree - i)
def auxDef_917 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a b : ℤ, IsCoprime a b →
    b * aux_decl_911 f a b ≠ 0 →
      c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ (aux_sym_9553 (b * aux_decl_911 f a b).natAbs : ℝ)
end AuxStruct276

def auxDef_210 {R : Type} [AddCommGroup R] (s : Fin 4 → R) : Prop :=
  ∑ i, s i = 0 ∧ (∀ i, s i ≠ 0) ∧ ∀ i j, i ≠ j → s i + s j ≠ 0

def primeFinsetDef : Prop := {s : Fin 4 → ℤ | auxDef_210 s ∧ Finset.univ.gcd s = 1 ∧ (∀ i, Odd (s i)) ∧
  ∀ i (l : ℕ), l.Prime → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def primeSumDef_2 : Prop := {s : Fin 4 → ℤ | ∑ i, s i = 0 ∧ (∀ i j, i ≠ j → IsCoprime (s i) (s j)) ∧
  ∀ i (l : ℕ), l.Prime → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def auxDef_2810 : Prop := ∀ c : Fin 4 → ℤ, {s : Fin 4 → ℤ | auxDef_210 s ∧ ∃ (x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i ∧ s i = c i * x i ^ k i) ∧ Finset.univ.gcd x = 1 ∧
  ((∀ i j, k i = 8 → k j = 8 → i = j) ∨ ∀ i, Odd (s i))}.Finite

def Cone (T : Fin 4 → Set ℕ) : Prop := ∀ i, 0 ∈ T i ∧ ∀ n ∈ T i, (n = 0 ∨ 7 ≤ n) ∧ ∀ e, e * n ∈ T i
def AuxNs2627 (M : ℕ) (T : Fin 4 → Set ℕ) : Set (Fin 4 → ℤ) := {s | auxDef_210 s ∧ Finset.univ.gcd s = 1 ∧
  ∀ i (l : ℕ), l.Prime → ¬ l ∣ M → padicValInt l (s i) ∈ T i}
def aux_sym_9908 {L : Type} [Field L] [Algebra ℚ L] (u : Fin 4 → L) (S : Set (Fin 4 → ℤ)) : Prop :=
  auxDef_210 u ∧ u 0 = 1 ∧ {r : Fin 4 → ℚ | (∃ s ∈ S, r = fun i => (s i : ℚ) / s 0) ∧
    ∃ O ∈ aux_decl_252 ℚ L, ∀ i, O.valuation (u i - algebraMap ℚ L (r i)) < 1}.Infinite
def AuxNs381 {L : Type} [Field L] [Algebra ℚ L] (u : Fin 4 → L) (T : Fin 4 → Set ℕ) : Prop :=
  ∀ v : Valuation L Γ, aux_sym_9762 ℚ v → ∀ i, (aux_sym_61 v u i).toNat ∈ T i
def polyDef_132 (Q : ∀ {L : Type} [Field L] [Algebra ℚ L], (Fin 4 → L) → Prop) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L] (f : ℚ[X]) (t y : L) (u : Fin 4 → L), Squarefree f → f.natDegree = 3 →
    AuxNs284 f t y → Q u

def sumDef_179 : Prop := polyDef_132 fun u => ∀ k : Fin 4 → ℕ, (∀ i, 7 ≤ k i ∧ k i ≤ 14) →
  (∀ i j, k i = 8 → k j = 8 → i = j) → (1 : ℚ) / 2 ≤ ∑ i, 1 / (k i : ℚ) →
  AuxNs381 u (fun i => {n | k i ∣ n}) → ¬ aux_sym_9908 u Set.univ
def auxDef_13269 : Prop := polyDef_132 fun u => AuxNs381 u (fun _ => {n | n = 0 ∨ 7 ≤ n}) →
  ¬ aux_sym_9908 u {s | ∀ i, Odd (s i)}
def sumDef_143 : Prop := polyDef_132 fun u => ∀ k : Fin 4 → ℕ, (∀ i, 7 ≤ k i) → ∑ i, 1 / (k i : ℚ) < 1 / 2 →
  AuxNs381 u (fun i => {n | n = 0 ∨ k i ≤ n}) → ¬ aux_sym_9908 u Set.univ

def AuxNs1909 : Prop := ∀ (M : ℕ) (T : Fin 4 → Set ℕ) (S : Set (Fin 4 → ℤ)), M ≠ 0 → Cone T → S ⊆ AuxNs2627 M T →
  S.Infinite → ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (u : Fin 4 → L), AuxNs4235 ℚ L ∧ aux_sym_9908 u S
def auxDef_8665 : Prop := ∀ (M : ℕ) (T : Fin 4 → Set ℕ) (L : Type) [Field L] [Algebra ℚ L] (t : L) (u : Fin 4 → L),
  M ≠ 0 → Cone T → ℚ⟮t⟯ = ⊤ → ¬ aux_sym_9908 u (AuxNs2627 M T)
def AuxNs6470 : Prop := polyDef_132 fun u => ∀ (M : ℕ) (T : Fin 4 → Set ℕ), M ≠ 0 → Cone T → aux_sym_9908 u (AuxNs2627 M T) →
  AuxNs381 u T

def auxDef_5345 : Prop := mvpolyFinsetEvalDef_7 → numberFieldDef_31 → auxDef_860 → AuxNs1909
def auxDef_790 : Prop := auxDef_917 → auxDef_3405 → auxDef_8665
def auxDef_13066 : Prop := auxDef_917 → AuxNs6470
def auxDef_12383 : Prop := auxDef_9509 → auxDef_13489 → sumDef_179
def auxDef_2472 : Prop := auxDef_9509 → auxDef_9808 → auxDef_1294 → auxDef_13269
def auxDef_11260 : Prop := auxDef_9509 → sumDef_143
def auxDef_6938 : Prop := AuxNs1909 → auxDef_8665 → AuxNs6470 → auxDef_13269 → primeFinsetDef ∧ primeSumDef_2
def auxDef_8024 : Prop := AuxNs1909 → auxDef_8665 → AuxNs6470 → auxDef_13269 → sumDef_179 → sumDef_143 → auxDef_2810

end aux_sym_5167.aux_sym_6426
