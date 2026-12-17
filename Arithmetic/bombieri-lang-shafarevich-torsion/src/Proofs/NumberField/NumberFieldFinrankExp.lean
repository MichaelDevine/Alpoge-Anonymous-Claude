import Proofs.NumberField.NumberFieldMatrixDist2

namespace aux_sym_5167.aux_sym_10058.AuxNs4887
def aux_decl_798 (m : ℕ) : ℕ := (200 * m ^ 3) ^ (6000 * m * E.aux_sym_5477 2000 m ^ 2)
end aux_sym_5167.aux_sym_10058.AuxNs4887

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 NumberField
open aux_sym_5167.E (AuxNs1460 aux_sym_25 aux_sym_6058 aux_sym_5687 aux_sym_5477)

structure aux_decl_199 (F : Type) [Field F] [NumberField F] (n Q U p j₀ : ℕ) (J t : ℝ) : Prop where
  fld_374 : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ Q ^ 100 ≤ U ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, (r : ℝ) ≤ 20 * n ^ 2 * (1 + Real.log (Module.finrank ℚ F)) → 30 * (r + 1) ^ n * (p + 1) ^ n ≤ U
  size : (U : ℝ) ^ 36 * (auxDef_5204 F n (U ^ 13) + t ^ 2) ≤ J ∧ aux_sym_9469 F ≤ auxDef_5204 F n (U ^ 13) ∧
    1 ≤ auxDef_5204 F n (U ^ 13) ∧ numberFieldFinrankLogDef_102 F ≤ J
  level : 10 ^ 6 * ((aux_sym_5687 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ aux_sym_5477 2000 n ≤ J ∧ Real.log J ≤ t
def auxDef_13657 (Q r : ℕ) (J t : ℝ) : ℝ := J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + 2 * t ^ 2 * r
open Classical in
def finsetIUnionDef_4 (Q p r : ℕ) (J t : ℝ) : Finset ℝ :=
  insert (t ^ 2 + 2 * t ^ 2 * r) ((Finset.range (Q ^ 13 + 2)).biUnion fun i : ℕ =>
    (aux_sym_1884.aux_sym_10276 (t ^ 2) p (auxDef_13657 Q r J t + i * (J / (Q : ℝ) ^ 13))).biUnion fun z =>
      (Finset.range (r + 1)).image fun c : ℕ => z + 2 * t ^ 2 * c)
variable {A : AuxStruct6} {n : ℕ}
structure Over (S₀ : AuxNs1460 A.d₀ n) (S : AuxNs218 A n) : Prop where
  mem : ∀ P ∈ S.W, P.1 ∈ S₀.W
  card : S₀.W.card - 3 * numberFieldFinrankLogDef_102 A.F ≤ S.card
  eq : S.c₀ = 2000 ∧ S.pmin = S₀.pmin ∧ S.aux_sym_8911 = S₀.aux_sym_8911 ∧ S.lam = S₀.lam ∧ S.κ = S₀.κ' ∧ S.aux_sym_4644 = S₀.aux_sym_4644 ∧ S.aux_sym_9049 = S₀.aux_sym_9049 ∧ S.η = S₀.η
  zeta : S.ζ = S₀.ζ'
def expDef_7 (S : AuxNs218 A n) (U r : ℕ) (J t : ℝ) : aux_sym_1884 A n :=
  ⟨S, J, U, Real.exp (-10 * t), t ^ 2, auxDef_5204 A.F n (U ^ 13), J ^ (11 / 2 : ℝ), 2 * 2 ^ r⟩
def auxDef_14240 (S : AuxNs218 A n) (Q U j₀ : ℕ) (J t : ℝ) (G : matrix_card_aux A.F n (U ^ 13) (auxDef_5204 A.F n (U ^ 13))) : aux_sym_190 A n where
  S := S
  r := G.r
  s := G.s
  x := t ^ 2
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  aux_sym_10236 := t ^ 2
  aux_sym_1296 := auxDef_13657 Q G.r J t
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (expDef_7 S U G.r J t).ρ
  ρ₁ := (expDef_7 S U G.r J t).ρ
  k := Q ^ 122
  j₀ := j₀
structure AuxStruct28 (S₀ : AuxNs1460 A.d₀ n) (S : AuxNs218 A n) (b C Q U p j₀ r : ℕ) (J t : ℝ) : Prop where
  par : aux_decl_199 A.F n Q U p j₀ J t
  num : aux_sym_25 S₀ b J t
  aux_sym_7269 : aux_sym_6058 n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = finsetIUnionDef_4 Q p r J t
  count : 30 * (r + 1) ^ n * (p + 1) ^ n ≤ U

def cardDef_36 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q U p j₀ r : ℕ) (J t : ℝ), aux_decl_199 F n Q U p j₀ J t →
  30 * (r + 1) ^ n * (p + 1) ^ n ≤ U → (∀ z ∈ finsetIUnionDef_4 Q p r J t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤ J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (finsetIUnionDef_4 Q p r J t).card ≤ t ^ 3
def auxDef_13802 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S₀ : AuxNs1460 A.d₀ n) (ξ : ∀ P : Nat.Primes, matrixZmodNnrealDef_2 (p := P) (A.A₀.res P) n),
  AuxNs263 A 2000 → 0 ≤ S₀.κ' → (∀ P ∈ S₀.W, AuxNs4129 (S₀.ζ' P) (ξ P) S₀.κ' S₀.lam) → ∃ S : AuxNs218 A n, Over S₀ S
def expDef_54 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S₀ : AuxNs1460 A.d₀ n) (S : AuxNs218 A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  AuxStruct28 S₀ S b C Q U p j₀ r J t → t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    r + 1 ≤ U ∧ S.aux_sym_9945 ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.aux_sym_5341 ∧ S.aux_sym_5341 ≤ 24 * J ^ 5 ∧ S.aux_sym_79 ≤ 1 / t ∧ J ^ 8 ≤ S.card ∧
    J ^ (1 / 5 : ℝ) ≤ S.aux_sym_4644 ∧ (S.aux_sym_4644 : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
def auxDef_10104 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S₀ : AuxNs1460 A.d₀ n) (S : AuxNs218 A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  AuxStruct28 S₀ S b C Q U p j₀ r J t → (expDef_7 S U r J t).AuxNs2514
def auxDef_8402 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S₀ : AuxNs1460 A.d₀ n) (S : AuxNs218 A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  AuxStruct28 S₀ S b C Q U p j₀ r J t → ∀ z ∈ finsetIUnionDef_4 Q p r J t, (expDef_7 S U r J t).Base z
def AuxNs3043 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S₀ : AuxNs1460 A.d₀ n) (S : AuxNs218 A n) (b C Q U p j₀ : ℕ) (J t : ℝ)
  (G : matrix_card_aux A.F n (U ^ 13) (auxDef_5204 A.F n (U ^ 13))), AuxStruct28 S₀ S b C Q U p j₀ G.r J t → (auxDef_14240 S Q U j₀ J t G).AuxNs2514
def auxDef_2254 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S₀ : AuxNs1460 A.d₀ n) (S : AuxNs218 A n) (b C Q U p j₀ : ℕ) (J t : ℝ)
  (G : matrix_card_aux A.F n (U ^ 13) (auxDef_5204 A.F n (U ^ 13))), AuxStruct28 S₀ S b C Q U p j₀ G.r J t →
  (auxDef_14240 S Q U j₀ J t G).auxDef_13466 ∧ (auxDef_14240 S Q U j₀ J t G).expDef_45

end aux_sym_5167.aux_sym_10058.AuxNs4887
