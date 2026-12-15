module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureTypeclass

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

open Classical in
def CoreArithmeticNs170.Sub.convexMeasureDef_624 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ) : M.Sub (ι × κ) :=
  (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : κ => S) ⊓
    (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : ι => T).tensorLiouvilleDef_10 fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {K : Type} [Field K]

def matrixDef_148 {M : ConvexMeasureNs826.{u} K} {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    M.Sub ρ :=
  ⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun j => (v j i : K)) (U i)

open Classical in
def convexMeasureDef_412 {M : ConvexMeasureNs826.{u} K} (F : ConvexMeasureNs406 N → M.F) : MatrixStruct66 N := fun {ρ _} s =>
  if h : Finite ρ then
    haveI := @Fintype.ofFinite ρ h
    ∫ b, (ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 s.v fun i => (F (s.x i)).step (b - s.β i)) -
      if b < 0 then (Fintype.card ρ : ℝ) else 0)
  else 0

def convexMeasureDef_138 {M : ConvexMeasureNs826.{u} K} (Q : ConvexMeasureNs406 N → Prop) (F : ConvexMeasureNs406 N → M.F) (I : Finset N) :
    Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ x.ConvexMeasureNs1992 I ∧ U = (F x).step a}

def ConvexMeasureNs808 {M : ConvexMeasureNs826.{u} K} (Q : ConvexMeasureNs406 N → Prop) (F : ConvexMeasureNs406 N → M.F) : Prop :=
  ∀ (I I' : Finset N), Disjoint I I' → ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ), CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 Q F I) ι S → CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 Q F I') κ T →
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 T) = ConvexMeasureNs826.matrixLinearDef_900 S * ConvexMeasureNs826.matrixLinearDef_900 T

def ConvexMeasureNs454 {M : ConvexMeasureNs826.{u} K} (Q : ConvexMeasureNs406 N → Prop) (F : ConvexMeasureNs406 N → M.F) : Prop :=
  ∀ (I : Finset N) (x x' : ConvexMeasureNs406 N), Q x → Q x' → ConvexMeasureNs406.CombinatoricsGraphNs962 I x x' → ∀ p q r : ℝ,
    p ^ 2 = ConvexMeasureNs406.integralDef_18 I x x → p * q = ConvexMeasureNs406.integralDef_18 I x x' →
    q ^ 2 + r ^ 2 = ConvexMeasureNs406.integralDef_18 I x' x' →
    ∀ a b, ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((F x).step a ⊓ (F x').step b) = IsAbsLePred114 p q r a b

open CoreArithmeticNs3666 in
structure ArtinGaloisNs80 where
  M : ConvexMeasureNs826.{0} ℚ
  mass : M.mass_2 = 1
  F : ConvexMeasureNs406 matrixDef_658 → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → ConvexMeasureNs406 matrixDef_658) (a : κ → ℝ)
    (g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)), (∀ i, (x i).Chain2) → ConvexMeasureNs1526 g →
    ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (F ((x i).move g)).step (a i)) =
      ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (F (x i)).step (a i))
  normal : ConvexMeasureNs454 ConvexMeasureNs406.Chain2 F
  add : ∀ (I I' : Finset matrixDef_658) (x x' : ConvexMeasureNs406 matrixDef_658), x.Chain2 → x'.Chain2 → x.ConvexMeasureNs1992 I → x'.ConvexMeasureNs1992 I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : ConvexMeasureNs808 ConvexMeasureNs406.Chain2 F
  Δ : ℕ → MatrixStruct66 matrixDef_658
  convex_measure_prop_of_prime_lem : PolynomialRingsNs2322 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 F) Δ

def IsConvexMeasureExistsPred10 : Prop := Nonempty ArtinGaloisNs80

end PlacedTensorLiouville
