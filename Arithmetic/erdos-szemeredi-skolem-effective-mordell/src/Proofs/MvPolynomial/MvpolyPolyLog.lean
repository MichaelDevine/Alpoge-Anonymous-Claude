module
public import Proofs.MvPolynomial.MvpolyPolyCoprime

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open MvPolynomial

def finsetSumDef_6 (n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ((2 * n - 1).choose (n + i) : ℝ) * s ^ (n + i) * (1 - s) ^ (n - 1 - i)

def auxDef_6605 (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * finsetSumDef_6 n (1 / κ) ≤ 1

def auxDef_10087 (x y : ℤ) : ℝ := max |(x : ℝ)| |(y : ℝ)|

def AuxNs477 (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  F.IsHomogeneous d ∧ Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)

def auxDef_2045 (d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → aux_sym_2598 F x y ≠ 0 → C * (1 + Real.log (aux_sym_9593 F)) ≤ Real.log (auxDef_10087 x y) →
    ((d : ℝ) - κ - β) * Real.log (auxDef_10087 x y) < Real.log |(aux_sym_2598 F x y : ℝ)|

def mvpolyDef_44 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, auxDef_6605 n d κ → β ≤ d - κ → ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → auxDef_2045 d κ β C F

def mvpolyDef_66 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, auxDef_6605 n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → auxDef_2045 d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def computableDef_21 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ mvpolyDef_66 fun n d t => C (n, d, t)

def auxDef_6390 (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)

def mvpolyDef_118 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, auxDef_6390 n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, AuxNs477 d F → auxDef_2045 d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def polyLogAevalDef_2 (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C * (1 + Real.log (AuxNs382 f)) ≤ Real.log y →
      (y : ℝ) ^ (-2 - ε) < |α - x / y|

def auxDef_7116 : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, polyLogAevalDef_2 d ε C

def auxDef_372 (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → polyLogAevalDef_2 d (1 / ((t : ℝ) + 1)) (C d t)

def computableDef_11 : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ auxDef_372 fun d t => C (d, t)

theorem aux_le_lem_10009 : auxDef_6605 2 3 (11 / 4) ∧ 1 / ((4 : ℕ) + 1 : ℝ) ≤ (3 : ℕ) - (11 / 4 : ℝ) := by
  refine ⟨⟨by norm_num, ?_⟩, by norm_num⟩
  simp [finsetSumDef_6, Finset.sum_range_succ, Nat.choose]
  norm_num

theorem aux_lem_26602 : auxDef_6390 15 3 (11 / 4) := by
  refine ⟨by norm_num, ?_⟩
  norm_num

theorem mvpoly_eq_lem_108 :
    (X 0 ^ 3 - C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      IsCoprime (5 : ℤ) 4 ∧ aux_sym_2598 (X 0 ^ 3 - C 2 * X 1 ^ 3) 5 4 = -3 := by
  have h2 : (C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 := by
    simpa using (isHomogeneous_C (Fin 2) (2 : ℤ)).mul (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 3)
  refine ⟨(isHomogeneous_X_pow _ _).sub h2, ?_, ?_⟩
  · exact ⟨1, -1, by norm_num⟩
  · norm_num [aux_sym_2598]

end aux_sym_5167.AuxNs191
