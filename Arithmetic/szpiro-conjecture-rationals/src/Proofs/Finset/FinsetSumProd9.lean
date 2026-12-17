module
public import Proofs.Measure.MeasureEnnrealFinset
public import Proofs.Computability.CoprimeComputableFinset2
public import Proofs.Weierstrass.WeierstrassPrimeProd

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509

noncomputable def finsetSumDef_74 (m : ℕ) (φ : ℤ → ℤ → ℝ) : ℝ :=
  (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, φ a b) / (m : ℝ) ^ 2

def auxDef_2930 (m : ℕ) (φ : ℤ → ℤ → ℝ) : Prop :=
  ∀ A B A' B' : ℤ, A ≡ A' [ZMOD m] → B ≡ B' [ZMOD m] → φ A B = φ A' B'

open Classical in
noncomputable def aux_sym_9688 (P : Prop) : ℝ := if P then 1 else 0

def aux_sym_5260 (p : ℕ) (A B : ℤ) : Prop := ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)

def auxDef_13015 (p : ℕ) (A B : ℤ) : ℕ := padicValInt p (aux_sym_2112 A B)

def auxDef_8062 (f : ℕ → ℤ → ℤ → ℕ) : Prop :=
  ∀ p : ℕ, (p = 2 ∨ p = 3) → ∀ A B A' B' : ℤ, aux_sym_2112 A B ≠ 0 →
    A ≡ A' [ZMOD (p : ℤ) ^ (6 * (auxDef_13015 p A B + 2))] →
    B ≡ B' [ZMOD (p : ℤ) ^ (6 * (auxDef_13015 p A B + 2))] → f p A B = f p A' B'

theorem aux_lem_23696 : auxDef_8062 fun _ _ _ => 0 :=
  fun _ _ _ _ _ _ _ _ _ => rfl

def auxDef_7081 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) : ℕ :=
  2 ^ f 2 A B * 3 ^ f 3 A B * aux_sym_9248 A B

noncomputable def auxDef_8354 (f : ℕ → ℤ → ℤ → ℕ) (p k : ℕ) : ℝ :=
  finsetSumDef_74 (p ^ (6 * (k + 2))) fun A B =>
    aux_sym_9688 (aux_sym_2112 A B ≠ 0 ∧ aux_sym_5260 p A B ∧ auxDef_13015 p A B = k) *
      ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6)

noncomputable def sumDef_121 (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ) : ℝ := ∑' k : ℕ, auxDef_8354 f p k

noncomputable def auxDef_4258 (x : ℝ) : ℝ :=
  1 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9 + 2 * x ^ 10 + 2 * x ^ 11 + 3 * x ^ 12 + 3 * x ^ 13 +
    3 * x ^ 14 + x ^ 15 + x ^ 16

noncomputable def auxDef_12957 (p : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ)) * auxDef_4258 ((p : ℝ) ^ (-(1 : ℝ) / 6))

noncomputable def auxDef_427 (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ) : ℝ :=
  if p < 5 then sumDef_121 f p else auxDef_12957 p

noncomputable def auxDef_3035 : ℝ := measureDef_10 1 + measureDef_10 (-1)

noncomputable def auxDef_3162 (f : ℕ → ℤ → ℤ → ℕ) : ℝ :=
  auxDef_3035 * ∏' p : Nat.Primes, auxDef_427 f p

noncomputable def auxDef_11689 : ℝ := auxDef_3162 aux_sym_10456

def auxDef_1166 (p : ℕ) (A B : ℤ) : ℕ :=
  if p < 5 then 0 else if (p : ℤ) ∣ aux_sym_2112 A B then if (p : ℤ) ∣ A then 2 else 1 else 0

def auxDef_9711 (p : ℕ) (A B : ℤ) : ℕ := auxDef_13015 p A B - auxDef_1166 p A B

def auxDef_5920 (A B : ℤ) : ℕ := (aux_sym_2112 A B).natAbs / aux_sym_9248 A B

def auxDef_9249 (p : ℕ) (A B : ℤ) : Prop :=
  p < 5 ∨ ((p : ℤ) ^ 2 ∣ aux_sym_2112 A B ∧ ((p : ℤ) ∣ A → (p : ℤ) ^ 2 ∣ B))

open Classical in
noncomputable def aux_sym_10987 (p e : ℕ) (A B : ℤ) : ℤ :=
  if e = 0 then 1
  else if e = 1 then if auxDef_9249 p A B then -1 else 0
  else if aux_sym_2112 A B ≠ 0 ∧ auxDef_9249 p A B ∧ aux_sym_5260 p A B ∧ auxDef_9711 p A B + 2 = e
    then 1 else 0

noncomputable def aux_sym_1667 (f : ℕ → ℤ → ℤ → ℕ) (p e : ℕ) (A B : ℤ) : ℝ :=
  if e < 2 then 1 else (p : ℝ) ^ (e - 2) / (p : ℝ) ^ (if p < 5 then f p A B else 0)

noncomputable def aux_sym_9229 (n : ℕ) (A B : ℤ) : ℤ :=
  n.factorization.prod fun p e => aux_sym_10987 p e A B

noncomputable def prodDef_65 (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (A B : ℤ) : ℝ :=
  n.factorization.prod fun p e => aux_sym_1667 f p e A B

noncomputable def auxDef_8328 (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) : ℝ :=
  finsetSumDef_74 (n ^ 6) fun A B => (aux_sym_9229 n A B : ℝ) * prodDef_65 f n A B ^ ((5 : ℝ) / 6)

noncomputable def auxDef_12064 (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ) (A B : ℤ) : ℝ :=
  (aux_sym_9229 n A B : ℝ) * aux_sym_9688 (((|aux_sym_2112 A B| : ℤ) : ℝ) ≤ prodDef_65 f n A B * X)

def auxDef_12102 (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ) (A B : ℤ) : Prop :=
  aux_sym_2112 A B ≠ 0 ∧ ∃ n : ℕ, Y < n ∧ aux_sym_9229 n A B ≠ 0 ∧
    ((|aux_sym_2112 A B| : ℤ) : ℝ) ≤ prodDef_65 f n A B * X

def auxDef_7820 (p n : ℕ) (A B : ℤ) : Prop := ¬ (p : ℤ) ∣ A ∧ (p : ℤ) ^ n ∣ aux_sym_2112 A B

def auxDef_14049 (p i j : ℕ) (A B : ℤ) : Prop := (p : ℤ) ^ i ∣ A ∧ (p : ℤ) ^ j ∣ B

def auxDef_8618 (p n : ℕ) (A B : ℤ) : Prop :=
  (p : ℤ) ^ 2 ∣ A ∧ ¬ (p : ℤ) ^ 3 ∣ A ∧ (p : ℤ) ^ 3 ∣ B ∧ (p : ℤ) ^ (n + 6) ∣ aux_sym_2112 A B

noncomputable def auxDef_9207 (p : ℕ) (A B : ℤ) : ℕ → ℝ
  | 1 => aux_sym_9688 (auxDef_14049 p 1 2 A B) - aux_sym_9688 (auxDef_14049 p 2 2 A B)
  | 2 => aux_sym_9688 (auxDef_14049 p 2 2 A B) - aux_sym_9688 (auxDef_14049 p 2 3 A B)
  | 4 => aux_sym_9688 (auxDef_14049 p 2 3 A B) - aux_sym_9688 (auxDef_8618 p 1 A B) -
      aux_sym_9688 (auxDef_14049 p 3 4 A B)
  | 6 => aux_sym_9688 (auxDef_14049 p 3 4 A B) - aux_sym_9688 (auxDef_14049 p 3 5 A B)
  | 7 => aux_sym_9688 (auxDef_14049 p 3 5 A B) - aux_sym_9688 (auxDef_14049 p 4 5 A B)
  | 8 => aux_sym_9688 (auxDef_14049 p 4 5 A B) - aux_sym_9688 (auxDef_14049 p 4 6 A B)
  | _ => 0

noncomputable def aux_sym_2327 (p k : ℕ) : ℝ :=
  if k = 0 then 0 else
    (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) +
    (if 5 ≤ k then (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) else 0) +
    (if k = 1 ∨ k = 2 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2)
      else if k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1) else 0)

def auxDef_1803 : ℕ := 6 ^ 17 * 3 ^ 240

def auxDef_7498 (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ := 2 * auxDef_1678 n + 8 * (C₁ n + C₂ n)

def auxDef_4026 (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ :=
  48 + 2 * auxDef_1803 + 9 * auxDef_12130 (3 * n + 2) ^ 2 * auxDef_7498 C₁ C₂ (3 * n + 2) +
    auxDef_1678 n + C₁ n

end AuxNs3019.AuxNs531
