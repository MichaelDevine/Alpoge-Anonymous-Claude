module
public import Proofs.WittSubspace.CorollariesWittSubspaceExistsPart3

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

section h_step_hyp_45562

variable {p : ℕ} [Fact p.Prime]

def IsNormIffPred (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]) : Prop :=
  ‖x‖ ≤ 1 ∧ ‖2 * y + W.a₁ * x + W.a₃‖ < 1 ∧ ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1

theorem abelian_heights_iff_lem_34 (W : WeierstrassCurve ℤ_[p]) {x y : ℚ_[p]}
    (h : (W.baseChange ℚ_[p]).toAffine.Nonsingular x y) :
    Affine.Point.some x y h ∈ nonsingularPoints W ↔ ¬ IsNormIffPred W x y := by
  refine ⟨fun hP => hP x y h rfl, fun hP x' y' h' h_zmod_eq_hyp_14 => ?_⟩
  obtain ⟨rfl, rfl⟩ := Affine.Point.some.inj h_zmod_eq_hyp_14
  exact hP

theorem abelian_heights_mem_lem_132 (W : WeierstrassCurve ℤ_[p]) : 0 ∈ nonsingularPoints W :=
  fun _ _ _ h => nomatch h

def IsAbelianHeightsDvdPred (W : WeierstrassCurve ℤ_[p]) (x y : ℤ_[p]) : Prop :=
  W.toAffine.Equation x y ∧ (p : ℤ_[p]) ∣ x ∧ (p : ℤ_[p]) ∣ y

theorem abelian_heights_eq_lem_754 : IsAbelianHeightsDvdPred (⟨0, 0, 0, p, 0⟩ : WeierstrassCurve ℤ_[p]) 0 0 :=
  ⟨by simp [Affine.equation_iff], dvd_zero _, dvd_zero _⟩

def IsAbelianHeightsExistsPred78 (W : WeierstrassCurve ℤ_[p]) (A : Set ℤ_[p]) : Prop :=
  ∀ x₁ y₁ x₂ y₂ : ℤ_[p], IsAbelianHeightsDvdPred W x₁ y₁ → IsAbelianHeightsDvdPred W x₂ y₂ → x₁ ∈ A → x₂ ∈ A →
    ∃ k : ℕ, (p : ℤ_[p]) ^ k ∣ y₁ + y₂ + W.a₁ * x₁ + W.a₃ ∧
      ¬ (p : ℤ_[p]) ^ (k + 1) ∣
        x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂

def IsAbelianHeightsExistsPred102 (W : WeierstrassCurve ℤ_[p]) (B : Set ℤ_[p]) : Prop :=
  ∃ k : ℕ, ∀ x y : ℤ_[p], IsAbelianHeightsDvdPred W x y → x ∈ B →
    (p : ℤ_[p]) ^ k ∣ x ∧ ¬ (p : ℤ_[p]) ^ (k + 1) ∣ 2 * y + W.a₁ * x + W.a₃

def IsAbelianHeightsExistsPred246 (W : WeierstrassCurve ℤ_[p]) (m : ℕ) : Prop :=
  ∃ S T : List (Set ℤ_[p]), (∀ A ∈ S, IsAbelianHeightsExistsPred78 W A) ∧ (∀ B ∈ T, IsAbelianHeightsExistsPred102 W B) ∧
    (∀ x y : ℤ_[p], IsAbelianHeightsDvdPred W x y → (∃ A ∈ S, x ∈ A) ∨ ∃ B ∈ T, x ∈ B) ∧
    S.length + 2 * T.length ≤ m

def IsAbelianHeightsNeZeroPred34 (W : WeierstrassCurve ℤ_[p]) : Prop :=
  IsUnit W.b₂ ∧ W.b₈ ∣ W.b₄ ∧ W.b₈ ∣ W.b₆ ∧ (p : ℤ_[p]) ∣ W.b₈ ∧ W.b₈ ≠ 0

theorem abelian_heights_ne_zero_lem_354 : IsAbelianHeightsNeZeroPred34 (⟨1, 0, 0, 0, p⟩ : WeierstrassCurve ℤ_[p]) := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp [IsAbelianHeightsNeZeroPred34, b₂, b₄, b₆, b₈, hp]

end h_step_hyp_45562

def AbelianHeightsStruct144 : Prop :=
  ∀ (G : Type) [AddCommGroup G] (H : AddSubgroup G) (S T : List (Set G)),
    (∀ A ∈ S, ∀ x ∈ A, ∀ y ∈ A, x - y ∈ H) → (∀ B ∈ T, ∀ x ∈ B, ∀ y ∈ B, x - y ∈ H ∨ x + y ∈ H) →
    (∀ g : G, g ∈ H ∨ (∃ A ∈ S, g ∈ A) ∨ ∃ B ∈ T, g ∈ B) →
    1 ≤ H.index ∧ H.index ≤ 1 + S.length + 2 * T.length

def IsPrimeDvdPred6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (y c : ℤ_[p]) (k : ℕ), (p : ℤ_[p]) ^ (k + 1) ∣ c →
    (p : ℤ_[p]) ^ (2 * k + 1) ∣ y * (y + c) → (p : ℤ_[p]) ^ (k + 1) ∣ y

def IsPrimeNormLtPred4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x₀ y₀ x y : ℚ_[p]),
    (W.baseChange ℚ_[p]).toAffine.Equation x₀ y₀ → (W.baseChange ℚ_[p]).toAffine.Equation x y →
    IsNormIffPred W x₀ y₀ → ‖x - x₀‖ < 1 → IsNormIffPred W x y

open Classical in
def IsPrimeMemPred10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (P Q : (W.baseChange ℚ_[p]).toAffine.Point),
    P ∉ nonsingularPoints W → Q ∈ nonsingularPoints W → P + Q ∉ nonsingularPoints W

def IsAbelianHeightsEqPred782 : Prop := IsPrimeNormLtPred4 → IsPrimeMemPred10

def IsAbelianHeightsEqPred582 : Prop := IsPrimeMemPred10 → IsPrimeNeZeroPred4

def IsPrimeIffPred14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p])
    (x y X Y : ℚ_[p]), X = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * x + C.r →
    Y = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 3 * y + ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * C.s * x + C.t →
    (((C • W).baseChange ℚ_[p]).toAffine.Equation x y ↔
      (W.baseChange ℚ_[p]).toAffine.Equation X Y) ∧
    (IsNormIffPred (C • W) x y ↔ IsNormIffPred W X Y)

def IsAbelianHeightsEqPred686 : Prop :=
  AbelianHeightsStruct228 → IsPrimeNormLtPred4 → IsPrimeIffPred14 → IsPrimeEqPred12

def IsPrimeDvdPred30 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), ¬ (p : ℤ_[p]) ∣ W.Δ → localIndex W = 1

def IsPrimeExistsPred138 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : AbelianHeightsNs354), IsAbsEqZeroPred26 W κ →
    (∀ n, κ ≠ .val_fld_2236 n) → ∃ C : VariableChange ℤ_[p],
      HasCoefficientOrders (C • W) 1 1 1 1 1 ∧ IsAbsEqZeroPred26 (C • W) κ

def IsPrimeNormLtPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]),
    HasCoefficientOrders W 1 1 1 1 1 → (W.baseChange ℚ_[p]).toAffine.Equation x y →
    IsNormIffPred W x y → ‖x‖ < 1 ∧ ‖y‖ < 1

def IsAbelianHeightsEqPred1112 : Prop := IsPrimeNormLtPred → IsPrimeNormLePred

def IsPrimeLePred36 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (m : ℕ),
    HasCoefficientOrders W 1 1 1 1 1 → IsAbelianHeightsExistsPred246 W m →
    1 ≤ localIndex W ∧ localIndex W ≤ m + 1

def IsAbelianHeightsEqPred1012 : Prop := AbelianHeightsStruct144 → IsPrimeNormLtPred → IsPrimeNormLePred → IsPrimeLePred36

def IsPrimeEqPred48 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), HasCoefficientOrders W 1 1 1 1 1 →
    (IsAbsEqZeroPred26 W .val_fld_5436 → IsAbelianHeightsExistsPred246 W 0) ∧ (IsAbsEqZeroPred26 W .val_fld_5670 → IsAbelianHeightsExistsPred246 W 1) ∧
      (IsAbsEqZeroPred26 W .val_fld_2224 → IsAbelianHeightsExistsPred246 W 2)

def IsPrimeEqPred24 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    (IsAbsEqZeroPred26 W .val_fld_1134 → IsAbelianHeightsExistsPred246 W 2) ∧
      (IsAbsEqZeroPred26 W .val_fld_1782 → IsAbelianHeightsExistsPred246 W 1) ∧
      (IsAbsEqZeroPred26 W .val_fld_6626 → IsAbelianHeightsExistsPred246 W 0)

def IsAbelianHeightsEqPred1076 : Prop := IsPrimeDvdPred6 → IsPrimeEqPred24

def IsPrimeEqPred116 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    IsAbsEqZeroPred26 W (.val_fld_2836 0) → IsAbelianHeightsExistsPred246 W 3

def IsAbelianHeightsEqPred204 : Prop := IsPrimeDvdPred6 → IsPrimeEqPred116

def IsPrimeLePred58 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders W n →
    ∀ x y : ℤ_[p], IsAbelianHeightsDvdPred W x y → (p : ℤ_[p]) ^ 2 ∣ y ∧
      ((p : ℤ_[p]) ^ 2 ∣ x + W.a₂ ∨ (p : ℤ_[p]) ^ ((n + 3) / 2) ∣ x)

def IsAbelianHeightsEqPred478 : Prop := IsPrimeDvdPred6 → IsPrimeLePred58

def IsPrimeAbsLePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders W n →
    IsAbelianHeightsExistsPred78 W {x | (p : ℤ_[p]) ^ 2 ∣ x + W.a₂}

def IsAbelianHeightsEqPred6 : Prop := IsPrimeLePred58 → IsPrimeAbsLePred

def IsPrimeEqPred14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), Odd n →
    IsAbsEqZeroPred26 W (.val_fld_2836 n) → IsAbelianHeightsExistsPred246 W 3

def IsAbelianHeightsEqPred916 : Prop := IsPrimeLePred58 → IsPrimeAbsLePred → IsPrimeEqPred14

def IsPrimeLePred54 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), Even n → 1 ≤ n →
    IsAbsEqZeroPred26 W (.val_fld_2836 n) → IsAbelianHeightsExistsPred246 W 3

def IsAbelianHeightsEqPred760 : Prop := IsPrimeDvdPred6 → IsPrimeLePred58 → IsPrimeAbsLePred → IsPrimeLePred54

def IsPrimeExistsPred36 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 → (p : ℤ_[p]) ∣ W.Δ →
    ¬ (p : ℤ_[p]) ∣ W.c₄ → ∃ C : VariableChange ℤ_[p],
      IsAbelianHeightsNeZeroPred34 (C • W) ∧ Associated (C • W).b₈ W.Δ

def IsPrimeNormLtPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]), IsAbelianHeightsNeZeroPred34 W →
    (W.baseChange ℚ_[p]).toAffine.Equation x y → IsNormIffPred W x y → ‖x‖ < 1

def IsPrimeValNormLtPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]), IsAbelianHeightsNeZeroPred34 W →
    Odd W.b₈.valuation → (W.baseChange ℚ_[p]).toAffine.Equation x y → ‖W.b₈‖ < ‖x‖ ^ 2

def IsAbelianHeightsEqPred106 : Prop := IsPrimeDvdPred6 → IsPrimeValNormLtPred

open Classical in
def IsPrimeNormLePred4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (P Q : (W.baseChange ℚ_[p]).toAffine.Point), IsAbelianHeightsNeZeroPred34 W →
    (‖P.xRep 0‖ = ‖Q.xRep 0‖ → P - Q ∈ nonsingularPoints W ∨ P + Q ∈ nonsingularPoints W) ∧
      (‖P.xRep 0‖ ^ 2 ≤ ‖W.b₈‖ → ‖Q.xRep 0‖ ^ 2 ≤ ‖W.b₈‖ → P - Q ∈ nonsingularPoints W)

def IsAbelianHeightsEqPred620 : Prop := AbelianHeightsStruct120 → IsPrimeNormLtPred2 → IsPrimeNormLePred4

def IsPrimeValLePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), IsAbelianHeightsNeZeroPred34 W →
    1 ≤ localIndex W ∧ localIndex W ≤ W.b₈.valuation

def IsAbelianHeightsEqPred1164 : Prop := AbelianHeightsStruct144 → IsPrimeNormLtPred2 → IsPrimeValNormLtPred → IsPrimeNormLePred4 → IsPrimeValLePred

def IsAbelianHeightsEqPred58 : Prop := tamagawaProduct (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℤ) = 5

def IsAbelianHeightsEqPred982 : Prop := IsPrimeNeZeroPred4 → IsPrimeLePred2 → IsAbelianHeightsEqPred58

end Corollaries
