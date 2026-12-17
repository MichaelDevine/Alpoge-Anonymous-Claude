module
public import Proofs.MvPolynomial.MvpolyPolyLog

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open MvPolynomial

def logSumDef_13 (r : ℕ) (m : ℤ) : ℝ :=
  ∑ l ∈ m.natAbs.primeFactors, ((min r (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l

def logFinsetSumDef_22 (S : Finset ℕ) (m : ℤ) : ℝ :=
  ∑ l ∈ m.natAbs.primeFactors \ S, (m.natAbs.factorization l : ℝ) * Real.log l

def aux_decl_1018 (S : Finset ℕ) : ℝ := ∑ l ∈ S, Real.log l

def sqrtDef_21 (n d : ℕ) (κ : ℝ) : Prop := auxDef_6605 n d κ ∨ (n = 2 ∧ Real.sqrt (2 * d) ≤ κ)

def mvpolyLogDef (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → aux_sym_2598 F x y ≠ 0 → C * (1 + Real.log (aux_sym_9593 F)) ≤ Real.log (auxDef_10087 x y) →
    ((d : ℝ) - κ - 2 * β) * Real.log (auxDef_10087 x y) < logSumDef_13 (n - 1) (aux_sym_2598 F x y)

def mvpolyDef_40 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, sqrtDef_21 n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → mvpolyLogDef n d κ β C F

def mvpolyDef_86 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, sqrtDef_21 n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → mvpolyLogDef n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def computableDef_174 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ mvpolyDef_86 fun n d t => C (n, d, t)

def mvpolyPrimeLogDef_4 (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ x y : ℤ, IsCoprime x y → aux_sym_2598 F x y ≠ 0 →
    C * (1 + Real.log (aux_sym_9593 F)) ≤ Real.log (auxDef_10087 x y) →
      ((d : ℝ) - κ - 2 * β) * Real.log (auxDef_10087 x y) < logFinsetSumDef_22 S (aux_sym_2598 F x y) + ((n - 1 : ℕ) : ℝ) * aux_decl_1018 S

def mvpolyDef_346 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, sqrtDef_21 n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → mvpolyPrimeLogDef_4 n d κ β C F

def mvpolyDef_65 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, sqrtDef_21 n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → mvpolyPrimeLogDef_4 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def computableDef_180 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ mvpolyDef_65 fun n d t => C (n, d, t)

def mvpolyPrimeLogDef_7 (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ x y : ℤ, IsCoprime x y → aux_sym_2598 F x y ≠ 0 →
    (∀ l : ℕ, l.Prime → l ∣ (aux_sym_2598 F x y).natAbs → l ∈ S) →
      Real.log (auxDef_10087 x y) < C * (1 + Real.log (aux_sym_9593 F)) ∨
        ((d : ℝ) - κ - 2 * β) * Real.log (auxDef_10087 x y) < ((n - 1 : ℕ) : ℝ) * aux_decl_1018 S

def mvpolyDef_353 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, sqrtDef_21 n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → mvpolyPrimeLogDef_7 n d κ β C F

def mvpolyDef_38 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, sqrtDef_21 n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → mvpolyPrimeLogDef_7 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def computableDef_94 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ mvpolyDef_38 fun n d t => C (n, d, t)

def RidoutBoundInternal (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) →
      ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y → C * (1 + Real.log (AuxNs382 f) + aux_decl_1018 S) ≤ Real.log y →
        (y : ℝ) ^ (-2 - ε) < |α - x / y| * ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

def auxDef_10240 : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, RidoutBoundInternal d ε C

def RidoutWithInternal (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → RidoutBoundInternal d (1 / ((t : ℝ) + 1)) (C d t)

def computableDef_137 : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ RidoutWithInternal fun d t => C (d, t)

def coprimeLogSqrtDef (ε C : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c → C ≤ Real.log c →
    (c : ℝ) < ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 / (3 - Real.sqrt 6) + ε)

def auxDef_630 : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, coprimeLogSqrtDef ε C

def auxDef_11247 (C : ℕ → ℕ) : Prop := ∀ t : ℕ, coprimeLogSqrtDef (1 / ((t : ℝ) + 1)) (C t)


theorem aux_le_lem_9730 : sqrtDef_21 2 3 (5 / 2) ∧ 2 * (1 / ((19 : ℕ) + 1 : ℝ)) ≤ (3 : ℕ) - (5 / 2 : ℝ) := by
  refine ⟨Or.inr ⟨rfl, ?_⟩, by norm_num⟩
  rw [show (5 / 2 : ℝ) = Real.sqrt ((5 / 2) ^ 2) by rw [Real.sqrt_sq]; norm_num]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem mvpoly_eq_lem_152 :
    (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      IsCoprime (1 : ℤ) 2 ∧ aux_sym_2598 (X 0 * X 1 * (X 0 + X 1)) 1 2 = 6 := by
  refine ⟨((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).mul
    ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)), isCoprime_one_left, ?_⟩
  norm_num [aux_sym_2598]

end aux_sym_5167.AuxNs191
