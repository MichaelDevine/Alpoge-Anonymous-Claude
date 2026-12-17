module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22
public import Proofs.Polynomial.PolyPrimeCoprime

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 MvPolynomial

def finsetSumDef_128 {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, a i ≠ 0

def finsetSumProdDef_9 (n : ℕ) (κ C : ℝ) : Prop :=
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → finsetSumDef_128 a →
    ∀ i, |(a i : ℝ)| ≤ C * (aux_sym_9553 (∏ j, a j).natAbs : ℝ) ^ κ

def auxDef_12541 : Prop := ∀ n : ℕ, 3 ≤ n → ∃ κ C : ℝ, finsetSumProdDef_9 n κ C

def finsetSumDef_152 : Prop :=
  ∀ r s : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (x : Fin r → ℕ) (y : Fin s → ℕ),
    (∀ i, 0 < x i) → (∀ j, 0 < y j) → ∑ i, x i ^ N = ∑ j, y j ^ N →
      Finset.univ.val.map x = Finset.univ.val.map y

def mvpolyEvalDef_37 : Prop :=
  ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun p : ℚ × ℚ => eval ![p.1, p.2] f

def auxDef_8766 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N → Function.Injective fun p : ℚ × ℚ => p.1 ^ N + 3 * p.2 ^ N

def finsetDef_99 : Prop :=
  ∀ N : ℕ, 13 ≤ N → {v : Fin 4 → ℤ | v 0 ^ N + v 1 ^ N = v 2 ^ N + v 3 ^ N ∧
    Finset.univ.gcd v = 1 ∧ finsetSumDef_128 ![v 0 ^ N, v 1 ^ N, -v 2 ^ N, -v 3 ^ N]}.Finite

def mvpolyFinsetEvalDef_5 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ e : ℝ, 0 < e → ∃ (G : MvPolynomial (Fin n) ℤ) (k : ℕ),
    G.IsHomogeneous k ∧ ¬ (∑ i, X i) ∣ G ∧
    {u : Fin n → ℤ | ∑ i, u i = 0 ∧ Finset.univ.gcd u = 1 ∧ (∀ i, u i ≠ 0) ∧
      (∃ p : Fin n → ℕ, (∀ i, 1 ≤ p i) ∧ ∑ i, (1 : ℝ) / p i ≤ 1 - e ∧
        ∀ i, auxDef_3499 (p i) (u i).natAbs) ∧ eval u G ≠ 0}.Finite

def auxDef_10712 : Prop := ∃ κ C : ℝ, κ < 13 / 4 ∧ finsetSumProdDef_9 4 κ C

def auxDef_10766 : Prop := auxDef_7018 → auxDef_12541

def auxDef_466 : Prop := auxDef_12541 → finsetSumDef_152

def auxDef_10933 : Prop := auxDef_12541 → mvpolyEvalDef_37

def auxDef_11462 : Prop := auxDef_10712 → finsetDef_99

def auxDef_10437 : Prop := mvpolyFinsetEvalDef_7 → mvpolyFinsetEvalDef_5

def auxDef_7954 : Prop :=
  ∀ (n : ℕ) (κ κ' C : ℝ), κ ≤ κ' → 0 ≤ C → finsetSumProdDef_9 n κ C → finsetSumProdDef_9 n κ' C

def finsetProdDef_32 : Prop :=
  ∀ (n N : ℕ) (c x : Fin n → ℤ), (∀ i, c i ≠ 0) → Finset.univ.gcd x = 1 →
    Finset.univ.gcd (fun i => c i * x i ^ N) ∣ ∏ i, c i

def finsetSumProdDef_2 (n : ℕ) (κ C : ℝ) : Prop :=
  ∀ (c x : Fin n → ℤ) (N : ℕ), (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 →
    Finset.univ.gcd x = 1 → finsetSumDef_128 (fun i => c i * x i ^ N) →
    ∀ H : ℝ, (∀ j, |(x j : ℝ)| ≤ H) →
      ∀ i, |(x i : ℝ)| ^ N ≤ |((∏ j, c j : ℤ) : ℝ)| * C * (|((∏ j, c j : ℤ) : ℝ)| * H ^ n) ^ κ

def auxDef_7263 : Prop :=
  ∀ (n : ℕ) (κ C : ℝ), 0 ≤ κ → finsetProdDef_32 → finsetSumProdDef_9 n κ C → finsetSumProdDef_2 n κ C

def finsetSumDef_118 (n : ℕ) (κ : ℝ) : Prop :=
  ∀ c : Fin n → ℤ, (∀ i, c i ≠ 0) → ∀ N : ℕ, (n : ℝ) * κ < N →
    {x : Fin n → ℤ | ∑ i, c i * x i ^ N = 0 ∧ Finset.univ.gcd x = 1 ∧
      finsetSumDef_128 (fun i => c i * x i ^ N)}.Finite

def auxDef_1245 : Prop :=
  ∀ (n : ℕ) (κ C : ℝ), 0 ≤ κ → finsetSumProdDef_2 n κ C → finsetSumDef_118 n κ

def finsetIUnionSumDef : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℤ), (∀ i, a i ≠ 0) → ∑ i, a i = 0 →
    ∃ B : Finset (Finset (Fin n)), (B : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      B.biUnion id = Finset.univ ∧ ∀ b ∈ B, b.Nonempty ∧ ∑ i ∈ b, a i = 0 ∧
        ∀ s ⊆ b, s.Nonempty → s ≠ b → ∑ i ∈ s, a i ≠ 0

def sumDef_240 : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℤ), 0 < n → (∀ i, a i = 1 ∨ a i = -1) → ∑ i, a i = 0 →
    finsetSumDef_128 a → n = 2

def auxDef_5328 : Prop :=
  auxDef_7263 → finsetProdDef_32 → auxDef_7954 → finsetIUnionSumDef → sumDef_240 →
    auxDef_466

def auxDef_9671 : Prop :=
  auxDef_7263 → finsetProdDef_32 → auxDef_7954 → auxDef_1245 → auxDef_11462

def auxDef_862 : Prop := ∀ N : ℕ, 2 ≤ N → ∀ q : ℚ, q ^ N ≠ 3 ∧ q ^ N ≠ -3

def auxDef_6042 : Prop :=
  auxDef_7263 → finsetProdDef_32 → auxDef_7954 → finsetIUnionSumDef → auxDef_862 →
    auxDef_12541 → auxDef_8766

def auxDef_6499 : Prop := auxDef_8766 → mvpolyEvalDef_37

def auxDef_1241 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → auxDef_3499 k m → (aux_sym_9553 m : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / k)

def prodDef_11 : Prop :=
  ∀ (n : ℕ) (u : Fin n → ℤ), aux_sym_9553 (∏ i, u i).natAbs ≤ ∏ i, aux_sym_9553 (u i).natAbs

def auxDef_8826 : Prop :=
  auxDef_1241 → prodDef_11 → auxDef_10437

end AuxNs3019
