module
public import Proofs.Weierstrass.WeierstrassPrimeNorm2

@[expose] public section

namespace AuxNs3019

open AuxNs3019.AuxNs531 WeierstrassCurve

section h_step_40219

variable {p : ℕ} [Fact p.Prime]

def weierstrassNormDef (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]) : Prop :=
  ‖x‖ ≤ 1 ∧ ‖2 * y + W.a₁ * x + W.a₃‖ < 1 ∧ ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1

theorem iff_of_weierstrass_lem_3 (W : WeierstrassCurve ℤ_[p]) {x y : ℚ_[p]}
    (h : (W.baseChange ℚ_[p]).toAffine.Nonsingular x y) :
    Affine.Point.some x y h ∈ nonsingularPoints_2 W ↔ ¬ weierstrassNormDef W x y := by
  refine ⟨fun hP => hP x y h rfl, fun hP x' y' h' h_step_12015 => ?_⟩
  obtain ⟨rfl, rfl⟩ := Affine.Point.some.inj h_step_12015
  exact hP

theorem mem_of_weierstrass_lem_2 (W : WeierstrassCurve ℤ_[p]) : 0 ∈ nonsingularPoints_2 W :=
  fun _ _ _ h => nomatch h

def weierstrassDef_12 (W : WeierstrassCurve ℤ_[p]) (x y : ℤ_[p]) : Prop :=
  W.toAffine.Equation x y ∧ (p : ℤ_[p]) ∣ x ∧ (p : ℤ_[p]) ∣ y

theorem weierstrass_lem : weierstrassDef_12 (⟨0, 0, 0, p, 0⟩ : WeierstrassCurve ℤ_[p]) 0 0 :=
  ⟨by simp [Affine.equation_iff], dvd_zero _, dvd_zero _⟩

def weierstrassDef_17 (W : WeierstrassCurve ℤ_[p]) (A : Set ℤ_[p]) : Prop :=
  ∀ x₁ y₁ x₂ y₂ : ℤ_[p], weierstrassDef_12 W x₁ y₁ → weierstrassDef_12 W x₂ y₂ → x₁ ∈ A → x₂ ∈ A →
    ∃ k : ℕ, (p : ℤ_[p]) ^ k ∣ y₁ + y₂ + W.a₁ * x₁ + W.a₃ ∧
      ¬ (p : ℤ_[p]) ^ (k + 1) ∣
        x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂

def weierstrassDef_24 (W : WeierstrassCurve ℤ_[p]) (B : Set ℤ_[p]) : Prop :=
  ∃ k : ℕ, ∀ x y : ℤ_[p], weierstrassDef_12 W x y → x ∈ B →
    (p : ℤ_[p]) ^ k ∣ x ∧ ¬ (p : ℤ_[p]) ^ (k + 1) ∣ 2 * y + W.a₁ * x + W.a₃

def weierstrassListDef (W : WeierstrassCurve ℤ_[p]) (m : ℕ) : Prop :=
  ∃ S T : List (Set ℤ_[p]), (∀ A ∈ S, weierstrassDef_17 W A) ∧ (∀ B ∈ T, weierstrassDef_24 W B) ∧
    (∀ x y : ℤ_[p], weierstrassDef_12 W x y → (∃ A ∈ S, x ∈ A) ∨ ∃ B ∈ T, x ∈ B) ∧
    S.length + 2 * T.length ≤ m

def weierstrassDef_21 (W : WeierstrassCurve ℤ_[p]) : Prop :=
  IsUnit W.b₂ ∧ W.b₈ ∣ W.b₄ ∧ W.b₈ ∣ W.b₆ ∧ (p : ℤ_[p]) ∣ W.b₈ ∧ W.b₈ ≠ 0

theorem weierstrass_lem_5 : weierstrassDef_21 (⟨1, 0, 0, 0, p⟩ : WeierstrassCurve ℤ_[p]) := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp [weierstrassDef_21, b₂, b₄, b₆, b₈, hp]

end h_step_40219

def listDef_59 : Prop :=
  ∀ (G : Type) [AddCommGroup G] (H : AddSubgroup G) (S T : List (Set G)),
    (∀ A ∈ S, ∀ x ∈ A, ∀ y ∈ A, x - y ∈ H) → (∀ B ∈ T, ∀ x ∈ B, ∀ y ∈ B, x - y ∈ H ∨ x + y ∈ H) →
    (∀ g : G, g ∈ H ∨ (∃ A ∈ S, g ∈ A) ∨ ∃ B ∈ T, g ∈ B) →
    1 ≤ H.index ∧ H.index ≤ 1 + S.length + 2 * T.length

def primeDef_18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (y c : ℤ_[p]) (k : ℕ), (p : ℤ_[p]) ^ (k + 1) ∣ c →
    (p : ℤ_[p]) ^ (2 * k + 1) ∣ y * (y + c) → (p : ℤ_[p]) ^ (k + 1) ∣ y

def weierstrassPrimeNormDef_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x₀ y₀ x y : ℚ_[p]),
    (W.baseChange ℚ_[p]).toAffine.Equation x₀ y₀ → (W.baseChange ℚ_[p]).toAffine.Equation x y →
    weierstrassNormDef W x₀ y₀ → ‖x - x₀‖ < 1 → weierstrassNormDef W x y

open Classical in
def weierstrassPrimeDef_21 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (P Q : (W.baseChange ℚ_[p]).toAffine.Point),
    P ∉ nonsingularPoints_2 W → Q ∈ nonsingularPoints_2 W → P + Q ∉ nonsingularPoints_2 W

def auxDef_9382 : Prop := weierstrassPrimeNormDef_5 → weierstrassPrimeDef_21

def auxDef_6896 : Prop := weierstrassPrimeDef_21 → weierstrassPrimeDef_11

def weierstrassPrimeDef_37 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p])
    (x y X Y : ℚ_[p]), X = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * x + C.r →
    Y = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 3 * y + ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * C.s * x + C.t →
    (((C • W).baseChange ℚ_[p]).toAffine.Equation x y ↔
      (W.baseChange ℚ_[p]).toAffine.Equation X Y) ∧
    (weierstrassNormDef (C • W) x y ↔ weierstrassNormDef W X Y)

def auxDef_8085 : Prop :=
  weierstrassDef_73 → weierstrassPrimeNormDef_5 → weierstrassPrimeDef_37 → weierstrassPrimeDef_7

def weierstrassPrimeDef_58 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), ¬ (p : ℤ_[p]) ∣ W.Δ → auxDef_1900 W = 1

def weierstrassPrimeDef_33 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbolInternal), weierstrassDef_58 W κ →
    (∀ n, κ ≠ .ctor_4 n) → ∃ C : VariableChange ℤ_[p],
      AuxNs631 (C • W) 1 1 1 1 1 ∧ weierstrassDef_58 (C • W) κ

def weierstrassPrimeNormDef_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]),
    AuxNs631 W 1 1 1 1 1 → (W.baseChange ℚ_[p]).toAffine.Equation x y →
    weierstrassNormDef W x y → ‖x‖ < 1 ∧ ‖y‖ < 1

def auxDef_13212 : Prop := weierstrassPrimeNormDef_3 → weierstrassPrimeNormDef_2

def weierstrassPrimeDef_17 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (m : ℕ),
    AuxNs631 W 1 1 1 1 1 → weierstrassListDef W m →
    1 ≤ auxDef_1900 W ∧ auxDef_1900 W ≤ m + 1

def auxDef_12260 : Prop := listDef_59 → weierstrassPrimeNormDef_3 → weierstrassPrimeNormDef_2 → weierstrassPrimeDef_17

def weierstrassPrimeDef_22 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), AuxNs631 W 1 1 1 1 1 →
    (weierstrassDef_58 W .ctor_8 → weierstrassListDef W 0) ∧ (weierstrassDef_58 W .ctor_9 → weierstrassListDef W 1) ∧
      (weierstrassDef_58 W .ctor_3 → weierstrassListDef W 2)

def weierstrassPrimeDef_16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    (weierstrassDef_58 W .ctor → weierstrassListDef W 2) ∧
      (weierstrassDef_58 W .ctor_2 → weierstrassListDef W 1) ∧
      (weierstrassDef_58 W .ctor_10 → weierstrassListDef W 0)

def auxDef_12965 : Prop := primeDef_18 → weierstrassPrimeDef_16

def weierstrassPrimeDef_49 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    weierstrassDef_58 W (.ctor_5 0) → weierstrassListDef W 3

def auxDef_2606 : Prop := primeDef_18 → weierstrassPrimeDef_49

def weierstrassPrimeDef_26 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrdersInternal W n →
    ∀ x y : ℤ_[p], weierstrassDef_12 W x y → (p : ℤ_[p]) ^ 2 ∣ y ∧
      ((p : ℤ_[p]) ^ 2 ∣ x + W.a₂ ∨ (p : ℤ_[p]) ^ ((n + 3) / 2) ∣ x)

def auxDef_5540 : Prop := primeDef_18 → weierstrassPrimeDef_26

def weierstrassPrimeDef_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrdersInternal W n →
    weierstrassDef_17 W {x | (p : ℤ_[p]) ^ 2 ∣ x + W.a₂}

def auxDef_304 : Prop := weierstrassPrimeDef_26 → weierstrassPrimeDef_3

def weierstrassPrimeDef_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), Odd n →
    weierstrassDef_58 W (.ctor_5 n) → weierstrassListDef W 3

def auxDef_11162 : Prop := weierstrassPrimeDef_26 → weierstrassPrimeDef_3 → weierstrassPrimeDef_9

def weierstrassPrimeDef_25 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), Even n → 1 ≤ n →
    weierstrassDef_58 W (.ctor_5 n) → weierstrassListDef W 3

def auxDef_9149 : Prop := primeDef_18 → weierstrassPrimeDef_26 → weierstrassPrimeDef_3 → weierstrassPrimeDef_25

def weierstrassPrimeDef_12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 → (p : ℤ_[p]) ∣ W.Δ →
    ¬ (p : ℤ_[p]) ∣ W.c₄ → ∃ C : VariableChange ℤ_[p],
      weierstrassDef_21 (C • W) ∧ Associated (C • W).b₈ W.Δ

def weierstrassPrimeNormDef_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]), weierstrassDef_21 W →
    (W.baseChange ℚ_[p]).toAffine.Equation x y → weierstrassNormDef W x y → ‖x‖ < 1

def weierstrassPrimeNormDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]), weierstrassDef_21 W →
    Odd W.b₈.valuation → (W.baseChange ℚ_[p]).toAffine.Equation x y → ‖W.b₈‖ < ‖x‖ ^ 2

def auxDef_1338 : Prop := primeDef_18 → weierstrassPrimeNormDef

open Classical in
def weierstrassPrimeNormDef_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (P Q : (W.baseChange ℚ_[p]).toAffine.Point), weierstrassDef_21 W →
    (‖P.xRep 0‖ = ‖Q.xRep 0‖ → P - Q ∈ nonsingularPoints_2 W ∨ P + Q ∈ nonsingularPoints_2 W) ∧
      (‖P.xRep 0‖ ^ 2 ≤ ‖W.b₈‖ → ‖Q.xRep 0‖ ^ 2 ≤ ‖W.b₈‖ → P - Q ∈ nonsingularPoints_2 W)

def auxDef_7259 : Prop := weierstrassMultisetDef_2 → weierstrassPrimeNormDef_4 → weierstrassPrimeNormDef_6

def weierstrassPrimeDef_31 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), weierstrassDef_21 W →
    1 ≤ auxDef_1900 W ∧ auxDef_1900 W ≤ W.b₈.valuation

def auxDef_13811 : Prop := listDef_59 → weierstrassPrimeNormDef_4 → weierstrassPrimeNormDef → weierstrassPrimeNormDef_6 → weierstrassPrimeDef_31

def weierstrassDef_6 : Prop := tamagawaProduct_2 (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℤ) = 5

def auxDef_11937 : Prop := weierstrassPrimeDef_11 → weierstrassPrimeDef_2 → weierstrassDef_6

end AuxNs3019
