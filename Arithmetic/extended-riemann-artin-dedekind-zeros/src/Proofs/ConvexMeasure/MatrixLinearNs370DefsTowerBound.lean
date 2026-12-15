module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option warn.classDefReducibility false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370

abbrev towerBound := ConvexMeasureStruct2 CombinatoricsGraphNs16
abbrev convexMeasureDef_312 := SchemesCurvesNs400 CombinatoricsGraphNs16
def CoreArithmeticInjNs2 : Measure towerBound :=
  Measure.infinitePi fun m => (PMF.uniformOfFintype (Fin (ConvexMeasureTypeclass.size m))).toMeasure
instance : IsProbabilityMeasure CoreArithmeticInjNs2 := by unfold CoreArithmeticInjNs2; infer_instance
def card_abs_prod_le_lem (A : towerBound → Prop) : ℝ := CoreArithmeticInjNs2.real {ω | A ω}
open Classical in
def convexMeasureDef_588 (I : Finset CombinatoricsGraphNs16) (A : towerBound → Prop) : ℝ :=
  ComplexAnalyticNs196.card_abs_prod_le_lem fun x : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16)) => A (extend_2 I x)

section Defs
variable {Γ Δ Θ : Type}
def Loc (Z : towerBound → Γ) : Prop := ∃ I : Finset CombinatoricsGraphNs16, DependsOn Z (I : Set CombinatoricsGraphNs16)
abbrev mvpoly_poly_eq_lem_28 (Z : towerBound → Γ) (Z' : towerBound → Δ) : towerBound → Γ × Δ := fun ω => (Z ω, Z' ω)
abbrev convex_measure_eq_lem_1760 (g : convexMeasureDef_312) (Z : towerBound → Γ) : towerBound → Γ := Z ∘ g.1.symm
def IsPrimeLePred116 (I : Finset CombinatoricsGraphNs16) : towerBound → ((n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))) := fun ω n => ω n
def MatrixLinearNs1134 [Fintype Γ] (E : towerBound → Γ) : Prop := Loc E ∧ ∀ c, card_abs_prod_le_lem (fun ω => E ω = c) = 1 / Fintype.card Γ
def Indep (Z : towerBound → Γ) (Z' : towerBound → Δ) : Prop :=
  Loc Z ∧ Loc Z' ∧ ∀ c z, card_abs_prod_le_lem (fun ω => Z ω = c ∧ Z' ω = z) = card_abs_prod_le_lem (fun ω => Z ω = c) * card_abs_prod_le_lem (fun ω => Z' ω = z)
def CombinatoricsGraphNs454 {σ : Type} [Fintype σ] {Γ : σ → Type} (Z : ∀ α, towerBound → Γ α) : Prop :=
  (∀ α, Loc (Z α)) ∧ ∀ c : ∀ α, Γ α, card_abs_prod_le_lem (fun ω => ∀ α, Z α ω = c α) = ∏ α, card_abs_prod_le_lem (fun ω => Z α ω = c α)
def ConvexMeasureNs2060 (Z : towerBound → Γ) (Z' : towerBound → Δ) (E : towerBound → Θ) : Prop :=
  Loc Z ∧ Loc Z' ∧ Loc E ∧ ∀ c z e, card_abs_prod_le_lem (fun ω => Z ω = c ∧ Z' ω = z ∧ E ω = e) * card_abs_prod_le_lem (fun ω => E ω = e) =
    card_abs_prod_le_lem (fun ω => Z ω = c ∧ E ω = e) * card_abs_prod_le_lem (fun ω => Z' ω = z ∧ E ω = e)
def ConvexMeasureNs752 (Z Z' : towerBound → Γ) : Prop := ∀ c, card_abs_prod_le_lem (fun ω => Z ω = c) = card_abs_prod_le_lem (fun ω => Z' ω = c)
def IsConvexMeasureEqPred184 (Z' : towerBound → Δ) (Z : towerBound → Γ) : Prop := ∀ ω ω', Z ω = Z ω' → Z' ω = Z' ω'
def H (Z : towerBound → Γ) : ℝ := ∑ᶠ c, Real.negMulLog (card_abs_prod_le_lem fun ω => Z ω = c)
def CoreArithmeticNs118 [Fintype Γ] [Fintype Δ] (f : Γ → Δ) : Prop :=
  ∀ c, Nat.card {a // f a = c} * Fintype.card Δ = Fintype.card Γ
end Defs

def convexMeasureDef_94 (τ : ℕ → Equiv.Perm ℕ) (n : CombinatoricsGraphNs16) : CombinatoricsGraphNs16 := (n.1, τ n.1 n.2)
def convexMeasureDef_264 (τ : ℕ → Equiv.Perm ℕ) : Equiv.Perm towerBound where
  toFun ω n := ω (n.1, (τ n.1).symm n.2)
  invFun ω n := ω (n.1, τ n.1 n.2)
  left_inv ω := funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).symm_apply_apply n.2)
  right_inv ω := funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).apply_symm_apply n.2)
def CombinatoricsGraphNs702 (g : convexMeasureDef_312) (I I' : Finset CombinatoricsGraphNs16) : Prop :=
  ∃ τ : ℕ → Equiv.Perm ℕ, g.1 = convexMeasureDef_264 τ ∧ (∀ n, convexMeasureDef_94 τ (convexMeasureDef_94 τ n) = n) ∧ I.image (convexMeasureDef_94 τ) = I' ∧
    ∀ n, n ∉ I → n ∉ I' → convexMeasureDef_94 τ n = n

structure WittSubspaceNs122 where
  g : convexMeasureDef_312
  I : Finset CombinatoricsGraphNs16
namespace WittSubspaceNs122
def polynomialRingsDef_42 (B : WittSubspaceNs122) : ConvexMeasureNs106 CombinatoricsGraphNs16 := ConvexMeasureNs106.move B.g.1 (coreArithmeticDef_826 B.I)
def polynomial_rings_iff_lem_290 (B : WittSubspaceNs122) : ConvexMeasureNs106 CombinatoricsGraphNs16 := ConvexMeasureNs106.move B.g.1 (IsTensorLiouvilleLtPred B.I)
def Is {Γ : Type} (B : WittSubspaceNs122) (Z : towerBound → Γ) : Prop := Setoid.ker Z = B.polynomialRingsDef_42
def IsConvexMeasureLePred136 {Γ : Type} (B : WittSubspaceNs122) (Z : towerBound → Γ) : Prop := B.polynomialRingsDef_42 ≤ Setoid.ker Z
def IsConvexMeasureLePred66 {Γ : Type} (B : WittSubspaceNs122) (Z : towerBound → Γ) : Prop := Loc Z ∧ B.polynomial_rings_iff_lem_290 ≤ Setoid.ker Z
def move (g : convexMeasureDef_312) (B : WittSubspaceNs122) : WittSubspaceNs122 := ⟨g * B.g, B.I⟩
def core_arithmetic_le_lem_6 (I : Finset CombinatoricsGraphNs16) : WittSubspaceNs122 := ⟨1, I⟩
def MatrixLinearNs30 (B B₁ B₂ : WittSubspaceNs122) : Prop :=
  ∃ (g : convexMeasureDef_312) (I₁ I₂ : Finset CombinatoricsGraphNs16), Disjoint I₁ I₂ ∧ B₁.polynomialRingsDef_42 = (WittSubspaceNs122.mk g I₁).polynomialRingsDef_42 ∧ B₁.polynomial_rings_iff_lem_290 = (WittSubspaceNs122.mk g I₁).polynomial_rings_iff_lem_290 ∧
    B₂.polynomialRingsDef_42 = (WittSubspaceNs122.mk g I₂).polynomialRingsDef_42 ∧ B₂.polynomial_rings_iff_lem_290 = (WittSubspaceNs122.mk g I₂).polynomial_rings_iff_lem_290 ∧
    B.polynomialRingsDef_42 = (WittSubspaceNs122.mk g (I₁ ∪ I₂)).polynomialRingsDef_42 ∧ B.polynomial_rings_iff_lem_290 = (WittSubspaceNs122.mk g (I₁ ∪ I₂)).polynomial_rings_iff_lem_290
end WittSubspaceNs122

def val_iff_lem_8 (q l : ℕ) : CombinatoricsGraphNs16 := (q - 2, l)
def artinGaloisDef_50 (q l : ℕ) : towerBound → ZMod q := fun ω => ((ω (val_iff_lem_8 q l) : ℕ) : ZMod q)

end PlacedTensorLiouville.MatrixLinearNs370
