module
public import Proofs.MvPolynomial.MvpolyPolyMatrix102

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def mvpolyPrimeCoeffDef_11 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ), (wittMvpolyPrimeDef_39 p Φ).coeff 0 = lo p (mvpolyDef_159 p Φ)

def mvpolyPrimeCoeffDef_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ),
  (wittMvpolyPrimeDef_39 p Φ).coeff 1 = lo p (pderiv 0 (mvpolyDef_159 p Φ)) ^ p * X (aux_sym_3836 0 1) + lo p (pderiv 1 (mvpolyDef_159 p Φ)) ^ p * X (aux_sym_3836 1 1) +
    lo p (mvpolyDef_50 p Φ)

def mvpolyPrimeCoeffDef_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ),
  IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) Ψ δ →
  aux_sym_240 p a b (mvpolyPolyDef_21 p b Ψ) = C (b : aux_sym_7328 p) * X (aux_sym_3836 1 0) ^ p * (wittMvpolyPrimeDef_39 p Ψ).coeff 1 -
          C (δ : aux_sym_7328 p) * (wittMvpolyPrimeDef_39 p Ψ).coeff 0 ^ p * X (aux_sym_3836 1 1) ∧
  aux_sym_240 p a b (mvpolyPolyDef_38 p a Ψ) = C (a : aux_sym_7328 p) * X (aux_sym_3836 0 0) ^ p * (wittMvpolyPrimeDef_39 p Ψ).coeff 1 -
          C (δ : aux_sym_7328 p) * (wittMvpolyPrimeDef_39 p Ψ).coeff 0 ^ p * X (aux_sym_3836 0 1)

def polyPrimeEvalDef_6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (x : Fin 2 → ℤ) (f : aux_sym_7579 p),
  aux_decl_613 p a b x (Polynomial.C f) = eval (fun i => (x i : aux_sym_7328 p)) f

def primeDef_175 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E : ℕ) (Q : aux_sym_1448 p), coeffDef_16 p a b E Q →
  aux_sym_240 p a b Q ∈ submoduleDef_45 p aux_decl_560 (aux_sym_7328 p) (auxDef_10857 a b) ((E : ℝ) / p)

def primeFinsetSumDef_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ω : Fin 2 → ℝ) (n : ℕ) (F : AuxStruct4 (aux_sym_7328 p) aux_decl_560) (G A : ℕ → AuxStruct4 (aux_sym_7328 p) aux_decl_560)
  (w : ℝ) (g : ℕ → ℝ), F ∈ submoduleDef_85 p aux_decl_560 (aux_sym_7328 p) ω w → (∀ j, G j ∈ submoduleDef_85 p aux_decl_560 (aux_sym_7328 p) ω (g j)) →
  F = ∑ j ∈ Finset.range (n + 1), G j * A j →
  ∃ A' : ℕ → AuxStruct4 (aux_sym_7328 p) aux_decl_560, (∀ j, A' j ∈ submoduleDef_45 p aux_decl_560 (aux_sym_7328 p) ω (w - g j)) ∧ F = ∑ j ∈ Finset.range (n + 1), G j * A' j

def mvpolyPolyZmodDef_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ),
  mvpolyPolySumDef_10 p b (mvpolyPolyDef_21 p b Ψ) = -Polynomial.C (C (b : aux_sym_7328 p) * X 1 ^ p * mvpolyDef_159 p Ψ ^ (p - 1) * pderiv 0 (mvpolyDef_159 p Ψ)) ∧
  (IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) Ψ δ → ∀ l m : ZMod p,
    ∃ g : aux_sym_7579 p, mvpolyPolySumDef_10 p b (mvpolyPolyAlgHomDef_35 p a b l m Ψ) = Polynomial.C (mvpolyDef_159 p Ψ ^ (p - 1) * g))

def AuxNs4136 : Prop := ∀ (p : ℕ) [Fact p.Prime] (b : ℕ) (f : aux_sym_1448 p),
  (mvpolyPolySumDef_10 p b)^[p] f = Polynomial.C (C (b : aux_sym_7328 p) * X 1 ^ p) * Polynomial.derivative f

def polyPrimeDef_10 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E : ℕ) (f g : aux_sym_1448 p),
  (coeffDef_16 p a b E f → coeffDef_16 p a b (E - a) (mvpolyPolySumDef_10 p b f)) ∧ (mvpolyPolySumDef_10 p b f).natDegree ≤ f.natDegree ∧
  mvpolyPolySumDef_10 p b (f * g) = mvpolyPolySumDef_10 p b f * g + f * mvpolyPolySumDef_10 p b g ∧ mvpolyPolySumDef_10 p b (f + g) = mvpolyPolySumDef_10 p b f + mvpolyPolySumDef_10 p b g

def primeDef_151 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (h : aux_sym_7579 p) (om Q : aux_sym_1448 p), polyDef_69 p a b h om → polyFinsetSumDef_2 p a b h om 0 Q

def primeDef_186 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r : ℕ) (h : aux_sym_7579 p) (om Q : aux_sym_1448 p),
  polyDef_69 p a b h om → polyFinsetSumDef_2 p a b h om r Q → polyFinsetSumDef_2 p a b h om (r - 1) (mvpolyPolySumDef_10 p b Q)

def polyPrimeDef_6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r k : ℕ) (h g : aux_sym_7579 p) (om Q : aux_sym_1448 p),
  polyFinsetSumDef_2 p a b h om r Q → polyFinsetSumDef_2 p a b h om (r + k) (Polynomial.C (h ^ k * g) * Q)

def mvpolyZmodPrimeDef_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ r : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (l m l' m' : ZMod p) (Q : aux_sym_1448 p),
  AuxStruct29 a b δ Φ → AuxNs712 p a b Φ → δ + 2 < p →
  IsRelPrime (AuxNs4987 p l m Φ) (mvpolyDef_159 p Φ) → (a = b ∨ l * m = 0) → IsRelPrime (AuxNs4987 p l' m' Φ) (mvpolyDef_159 p Φ) → (a = b ∨ l' * m' = 0) →
  polyFinsetSumDef_2 p a b (mvpolyDef_159 p Φ) (mvpolyPolyAlgHomDef_35 p a b l m Φ) r Q → polyFinsetSumDef_2 p a b (mvpolyDef_159 p Φ) (mvpolyPolyAlgHomDef_35 p a b l' m' Φ) r Q

def mvpolyZmodPrimeDef_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (l m : ZMod p),
  IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) Φ δ → IsRelPrime (AuxNs4987 p l m Φ) (mvpolyDef_159 p Φ) → (a = b ∨ l * m = 0) →
  polyDef_69 p a b (mvpolyDef_159 p Φ) (mvpolyPolyAlgHomDef_35 p a b l m Φ)

def primeCoprimeDef_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (x : Fin 2 → ℤ), 0 < a → 0 < b → Nat.Coprime a b → a * b < p →
  ¬ (p : ℤ) ∣ x 0 * x 1 → polyDef_69 p a b (mvpolyDef_159 p (aux_sym_7392 a b x)) (mvpolyPolyDef_21 p b (aux_sym_7392 a b x))

def mvpolyPrimeEvalDef_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ),
  AuxStruct29 a b δ Φ → AuxNs712 p a b Φ → δ < p → ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ → IsRelPrime (mvpolyDef_159 p (aux_sym_7392 a b x)) (mvpolyDef_159 p Φ)

def primeCoprimeDef_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E i : ℕ) (x : Fin 2 → ℤ) (Q : aux_sym_1448 p),
  0 < a → 0 < b → Nat.Coprime a b → a * b < p → ¬ (p : ℤ) ∣ x 0 * x 1 → coeffDef_16 p a b E Q → i + 1 < p →
  polyFinsetSumDef_2 p a b (mvpolyDef_159 p (aux_sym_7392 a b x)) (mvpolyPolyDef_21 p b (aux_sym_7392 a b x)) i Q →
  ¬ polyFinsetSumDef_2 p a b (mvpolyDef_159 p (aux_sym_7392 a b x)) (mvpolyPolyDef_21 p b (aux_sym_7392 a b x)) (i + 1) Q →
  aux_decl_613 p a b x ((mvpolyPolySumDef_10 p b)^[i] Q) ≠ 0


def polyDetPrimeDef_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (b T : ℕ) (Q : aux_sym_1448 p), 0 < b → b < p → Q ≠ 0 → Q.natDegree = T → T < p →
  (aux_decl_357 p b T Q).det ≠ 0

def polyDetPrimeDef_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b T r m : ℕ) (h : aux_sym_7579 p) (om Q : aux_sym_1448 p),
  polyDef_69 p a b h om → Q.natDegree ≤ T → polyFinsetSumDef_2 p a b h om r Q →
  m + T * (T + 1) / 2 ≤ ∑ j ∈ Finset.range (T + 1), (r - p * j) → h ^ m ∣ (aux_decl_357 p b T Q).det

def detPrimeFinsetDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T : ℕ) (Q : aux_sym_1448 p), coeffDef_16 p a b E Q →
  ∃ w : ℕ, (aux_decl_357 p b T Q).det.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) w ∧
    w ≤ ∑ j ∈ Finset.range (T + 1), (E - p * (a + b) * j)

def primeSumDef_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b w r : ℕ) (f : aux_sym_7579 p) (h : Fin r → aux_sym_7579 p) (δ m : Fin r → ℕ),
  0 < a → 0 < b → f ≠ 0 → f.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) w →
  (∀ s, (h s).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (δ s) ∧ h s ^ m s ∣ f) →
  Pairwise (fun s t => IsRelPrime (h s) (h t)) → ∑ s, δ s * m s ≤ w

def polyPrimeFinsetDef_6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T r : ℕ) (h : Fin r → aux_sym_7579 p) (om : Fin r → aux_sym_1448 p) (δ i : Fin r → ℕ)
  (Q : aux_sym_1448 p), 0 < a → 0 < b → b < p → Q ≠ 0 → Q.natDegree = T → T < p → coeffDef_16 p a b E Q →
  (∀ s, (h s).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (δ s) ∧ polyDef_69 p a b (h s) (om s) ∧ polyFinsetSumDef_2 p a b (h s) (om s) (i s) Q) →
  Pairwise (fun s t => IsRelPrime (h s) (h t)) →
  ∑ s, (δ s : ℤ) * (2 * ∑ j ∈ Finset.range (T + 1), ((i s - p * j : ℕ) : ℤ) - T * (T + 1)) ≤
    (T + 1) * (2 * E - p * (a + b) * T)

def coprimeDef_19 : Prop := ∀ a b w : ℕ, 0 < a → 0 < b → Nat.Coprime a b → w + 1 ≤ a * b * (aux_sym_3053 a b w + 1)

def mvpolyPolyZmodDef_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ E T n : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ),
  0 < a → 0 < b → Nat.Coprime a b → a * b ∣ δ → δ < p → IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) Φ δ → mvpolyDef_159 p Φ ≠ 0 →
  IsRelPrime (AuxNs4987 p l m Φ) (mvpolyDef_159 p Φ) → (a = b ∨ l * m = 0) →
  ∑ j ∈ Finset.range (T + 1), p * (n - j) * (δ / (a * b)) < ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then aux_sym_3053 a b (E - p * (a + b) * j) else 0) →
  ∃ Q : aux_sym_1448 p, Q ≠ 0 ∧ coeffDef_16 p a b E Q ∧ Q.natDegree ≤ T ∧ polyFinsetSumDef_2 p a b (mvpolyDef_159 p Φ) (mvpolyPolyAlgHomDef_35 p a b l m Φ) (p * n) Q

def aux_decl_199 : Prop := ∀ a b δ ν p : ℕ, 0 < a → a ≤ b → Nat.Coprime a b → a + b < δ → a * b ∣ δ → 1 ≤ ν →
  (δ + ν + 2) ^ 5 < p → ∃ T E : ℕ, 2 * δ * T ≤ (δ + ν + 2) ^ 3 ∧
  ∑ j ∈ Finset.range (T + 1), p * (ν - j) * (δ / (a * b)) < ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then aux_sym_3053 a b (E - p * (a + b) * j) else 0) ∧
  ∀ T' i : ℕ, T' ≤ T →
    (δ : ℤ) * (2 * ∑ j ∈ Finset.range (T' + 1), ((p * ν - p * j : ℕ) : ℤ) - T' * (T' + 1)) +
      (a * b : ℕ) * (2 * ∑ j ∈ Finset.range (T' + 1), ((i - p * j : ℕ) : ℤ) - T' * (T' + 1)) ≤
      (T' + 1) * (2 * E - p * (a + b) * T') →
    i + 1 < p ∧ ((E + i * (δ - a) : ℕ) : ℝ) ≤ p * (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1)

def mvpolyPolyZmodDef_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ ν : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ),
  AuxStruct29 a b δ Φ → AuxNs712 p a b Φ → 1 ≤ ν → (δ + ν + 2) ^ 5 < p →
  IsRelPrime (AuxNs4987 p l m Φ) (mvpolyDef_159 p Φ) → (a = b ∨ l * m = 0) → ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ →
  ∃ (Q : aux_sym_1448 p) (E T : ℕ), Q.natDegree ≤ T ∧ 2 * δ * T ≤ (δ + ν + 2) ^ 3 ∧ coeffDef_16 p a b E Q ∧
    (E : ℝ) ≤ p * (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1) ∧
    polyFinsetSumDef_2 p a b (mvpolyDef_159 p Φ) (mvpolyPolyAlgHomDef_35 p a b l m Φ) (p * ν) Q ∧ aux_decl_613 p a b x Q ≠ 0

def polyPrimeFinsetDef_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T aux_sym_4892 : ℕ) (u v : aux_sym_7579 p) (Q : aux_sym_1448 p), Q.natDegree ≤ T →
  ∃ c : ℕ → aux_sym_7579 p, Polynomial.C (u ^ T) * Q =
      ∑ j ∈ Finset.range (T + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j ∧
    (coeffDef_16 p a b E Q → u.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) aux_sym_4892 →
      v.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (aux_sym_4892 + p * (a + b)) →
      ∀ j, (c j).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (E + T * aux_sym_4892 - j * (aux_sym_4892 + p * (a + b))))

def polyPrimeFinsetDef_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r T : ℕ) (h u v : aux_sym_7579 p) (c : ℕ → aux_sym_7579 p) (Q : aux_sym_1448 p),
  IsRelPrime u h → polyFinsetSumDef_2 p a b h (Polynomial.C u * Polynomial.X + Polynomial.C v) r Q → Q.natDegree ≤ T →
  Polynomial.C (u ^ T) * Q =
    ∑ j ∈ Finset.range (T + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j →
  ∀ j ≤ T, h ^ (r - p * j) ∣ c j

def finsetSumDef_52 : Prop := ∀ (R : Type) [CommRing R] (A B β γ : R) (ν T : ℕ) (e : ℕ → R), ∃ A' : ℕ → R,
  ∑ j ∈ Finset.range (T + 1), A ^ (ν - j) * e j * (β * B + γ * A) ^ j =
    ∑ j ∈ Finset.range (ν + 1), A ^ (ν - j) * B ^ j * A' j

def auxDef_13564 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b wf aux_sym_9138 K : ℕ) (f g : aux_sym_7579 p) (i : Fin 2), 0 < a → 0 < b → Nat.Coprime a b →
  f.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) wf → g.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) aux_sym_9138 → IsRelPrime f g →
  wf + aux_sym_9138 < aux_sym_5167.AuxNs191.wt a b i * K + a + b → ∃ A B : aux_sym_7579 p, X i ^ K = A * f + B * g

def mvpolyZmodPrimeDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), AuxStruct29 a b δ Φ → AuxNs712 p a b Φ →
  δ + 2 < p → ∃ (l₁ m₁ l₂ m₂ : ZMod p) (w₁ w₂ : ℕ), w₁ < δ ∧ w₂ < δ ∧
    IsRelPrime (AuxNs4987 p l₁ m₁ Φ) (mvpolyDef_159 p Φ) ∧ (a = b ∨ l₁ * m₁ = 0) ∧ (AuxNs4987 p l₁ m₁ Φ).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) w₁ ∧
    IsRelPrime (AuxNs4987 p l₂ m₂ Φ) (mvpolyDef_159 p Φ) ∧ (a = b ∨ l₂ * m₂ = 0) ∧ (AuxNs4987 p l₂ m₂ Φ).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) w₂ ∧
    IsRelPrime (AuxNs4987 p l₁ m₁ Φ) (AuxNs4987 p l₂ m₂ Φ)

def mvpolyPolyZmodDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ ν E T : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (Q : aux_sym_1448 p),
  AuxStruct29 a b δ Φ → AuxNs712 p a b Φ → 1 ≤ ν → (δ + ν + 2) ^ 5 < p → Q.natDegree ≤ T → 2 * δ * T ≤ (δ + ν + 2) ^ 3 →
  coeffDef_16 p a b E Q →
  (∀ l m : ZMod p, IsRelPrime (AuxNs4987 p l m Φ) (mvpolyDef_159 p Φ) → (a = b ∨ l * m = 0) →
    polyFinsetSumDef_2 p a b (mvpolyDef_159 p Φ) (mvpolyPolyAlgHomDef_35 p a b l m Φ) (p * ν) Q) →
  ∀ i : Fin 2, ∃ (K : ℕ) (A : ℕ → AuxStruct4 (aux_sym_7328 p) aux_decl_560), K ≤ (δ + ν + 2) ^ 3 ∧
    (∀ j, A j ∈ submoduleDef_45 p aux_decl_560 (aux_sym_7328 p) (auxDef_10857 a b) ((E : ℝ) / p + auxDef_10857 a b i * K - δ * ν)) ∧
    aux_sym_2528 p aux_decl_560 (aux_sym_7328 p) (X i) ^ K * aux_sym_240 p a b Q = ∑ j ∈ Finset.range (ν + 1),
      (wittMvpolyPrimeDef_39 p Φ).coeff 0 ^ (p * (ν - j)) * (wittMvpolyPrimeDef_39 p Φ).coeff 1 ^ j * A j

def mvpolyPrimeLogDef_8 : Prop := ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), AuxStruct29 a b δ Φ →
  ∃ D : ℤ, D ≠ 0 ∧ aux_sym_17 D ≤ 8 * δ * (Real.log (max 1 (aux_sym_9593 Φ)) + δ) ∧
    ∀ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ D → δ < p → AuxNs712 p a b Φ


def mvpolyDef_132 : Prop := ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), AuxStruct29 a b δ Φ → a * b ∣ δ

def linearMapPrimeCoprimeDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ m w : ℕ) (h : aux_sym_7579 p), 0 < a → 0 < b → Nat.Coprime a b → a * b ∣ δ →
  h ≠ 0 → h.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) δ →
  ∃ L : aux_sym_7579 p →ₗ[aux_sym_7328 p] (Fin (m * (δ / (a * b))) → aux_sym_7328 p),
    ∀ f : aux_sym_7579 p, f.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) w → L f = 0 → h ^ m ∣ f

end aux_sym_5167.AuxNs191.aux_sym_9507
