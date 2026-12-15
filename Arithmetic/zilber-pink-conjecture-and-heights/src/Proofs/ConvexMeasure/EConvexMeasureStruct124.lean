import Proofs.ConvexMeasure.EConvexMeasure52
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E
open PlacedTensorLiouville PlacedTensorLiouville.Heights

def ConvexMeasureStruct124 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (π : ℝ),
  ConvexMeasureNs2086 Z z π → ∀ e : τ ↪ σ, ConvexMeasureNs2086 (Z ∘ e) (z ∘ e) π

def ConvexMeasureStruct38 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (π : ℝ),
  ConvexMeasureNs2086 Z z π → ∀ α, Sized2 (Z α) (z α) π

def ConvexMeasureStruct86 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (π : ℝ),
  ConvexMeasureNs2086 Z z π → ∀ g : SchemesCurvesNs400, ConvexMeasureNs2086 (convexMeasureDef_90 g Z) z π

def ConvexMeasureStruct6 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → convexMeasureDef_52) (z : σ → ℝ) (π π' : ℝ),
  ConvexMeasureNs2086 Z z π → (∀ α, Loc (Z' α)) → MatrixLinearNs2764 Z Z' π' → ConvexMeasureNs2086 Z' z (π + π')

def ConvexMeasureStruct140 : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → convexMeasureDef_52) (π : ℝ), MatrixLinearNs2764 Z Z' π →
  ∀ f : τ → (σ → ℤ) → ℤ, MatrixLinearNs2764 (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π

def IsExpAbsLePred4 : Prop := ∀ (X : convexMeasureDef_52) (x π : ℝ), Sized2 X x π → card_abs_prod_le_lem (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π

def ExpAbsStruct2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (π : ℝ), ConvexMeasureNs2086 Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    ConvexMeasureNs2086 (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z (π + 2 * N / Real.exp (z α))

def DisjointStruct6 : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset CombinatoricsGraphNs16) (w : τ → ℝ),
  ∃ (V : τ → convexMeasureDef_52) (I' : Finset CombinatoricsGraphNs16), Disjoint I I' ∧ CoreArithmeticNs822 V w I'

def ExpDisjointAbsStruct4 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (π π' : ℝ)
  (V Y : τ → convexMeasureDef_52) (w N : τ → ℝ) (I I' : Finset CombinatoricsGraphNs16),
  CoreArithmeticNs822 V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set CombinatoricsGraphNs16)) → (∀ α, DependsOn (Z α) (I : Set CombinatoricsGraphNs16)) →
  ConvexMeasureNs2086 Z z π → (∀ β, 0 ≤ N β) → card_abs_prod_le_lem (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  ConvexMeasureNs2086 (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w) (π + π' + ∑ β, 2 * N β / Real.exp (w β))

def DisjointStruct2 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z Z' : σ → convexMeasureDef_52) (V V' : τ → convexMeasureDef_52) (w : τ → ℝ)
  (I I' K K' : Finset CombinatoricsGraphNs16),
  CoreArithmeticNs822 V w I' → CoreArithmeticNs822 V' w K' → Disjoint I I' → Disjoint K K' → (∀ α, DependsOn (Z α) (I : Set CombinatoricsGraphNs16)) →
  (∀ α, DependsOn (Z' α) (K : Set CombinatoricsGraphNs16)) → schemes_curves_eq_lem_2 Z = schemes_curves_eq_lem_2 Z' → schemes_curves_eq_lem_2 (Sum.elim Z V) = schemes_curves_eq_lem_2 (Sum.elim Z' V')

def ConvexMeasureStruct118 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → convexMeasureDef_52) (I : Finset CombinatoricsGraphNs16) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set CombinatoricsGraphNs16)) → (∀ α, DependsOn (Z' α) (I : Set CombinatoricsGraphNs16)) → absMeasurableDef (schemes_curves_eq_lem_2 Z) (schemes_curves_eq_lem_2 Z') ≤ π →
  ∃ g : SchemesCurvesNs400, Renaming g.1 I ∧ MatrixLinearNs2764 (convexMeasureDef_90 g Z) Z' π

def ConvexMeasureStruct80 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → convexMeasureDef_52) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → absMeasurableDef (schemes_curves_eq_lem_2 Z) (schemes_curves_eq_lem_2 Z') ≤ π → ∃ g : SchemesCurvesNs400, MatrixLinearNs2764 (convexMeasureDef_90 g Z) Z' π

def IsConvexMeasureExistsPred130 : Prop := ∀ (X : convexMeasureDef_52) (x π : ℝ), Sized2 X x π → 0 ≤ x →
  ∃ g : SchemesCurvesNs400, card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g (MatrixLinearNs370.expDef x 0) ω ≠ X ω) ≤ π

def ExpSumStruct : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (π : ℝ), ConvexMeasureNs2086 Z z π →
  ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) → TensorRestricts Z Q (π + ∑ α, if Q α = 1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))

def ConvexMeasureStruct102 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → convexMeasureDef_52) (π : ℝ),
  (∀ α, Loc (Z α)) → TensorRestricts Z (fun _ => q) π → ∃ E, IsZmodZmodExistsPred4 q Z E π

def DisjointZmodStruct2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → convexMeasureDef_52) (I K : Finset CombinatoricsGraphNs16) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set CombinatoricsGraphNs16)) → TensorRestricts Z (fun _ => q) π →
  ∃ (E : σ → towerBound → ZMod q) (I' : Finset CombinatoricsGraphNs16), Disjoint K I' ∧ (∀ α, DependsOn (E α) ((I : Set CombinatoricsGraphNs16) ∪ I')) ∧ IsZmodZmodExistsPred4 q Z E π

def ZmodStruct38 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z Z' : σ → convexMeasureDef_52) (E : σ → towerBound → ZMod q)
  (p π : ℝ), IsZmodZmodExistsPred4 q Z E p → MatrixLinearNs2764 Z Z' π → IsZmodZmodExistsPred4 q Z' E (p + π)

def ZmodStruct4 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → convexMeasureDef_52) (E : σ → towerBound → ZMod q) (p : ℝ),
  IsZmodZmodExistsPred4 q Z E p → (∀ α, Loc (Z α)) → ∀ g : SchemesCurvesNs400, IsZmodZmodExistsPred4 q (convexMeasureDef_90 g Z) (fun α => convex_measure_eq_lem_1760 g (E α)) p

def SurjZmodStruct2 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ) [NeZero q]
  (Z : σ → convexMeasureDef_52) (E : σ → towerBound → ZMod q) (p : ℝ) (Y : τ → convexMeasureDef_52) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  IsZmodZmodExistsPred4 q Z E p → Function.Surjective Φ → (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  IsZmodZmodExistsPred4 q Y (fun β ω => Φ (fun α => E α ω) β) p

def ZmodStruct2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → convexMeasureDef_52) (E : σ → towerBound → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), IsZmodZmodExistsPred4 q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  IsZmodZmodExistsPred4 q (convexMeasureDef_476 Z α γ β χ) (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p

def ZmodStruct14 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → convexMeasureDef_52) (E' : σ → towerBound → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), α ≠ γ → IsUnit (β : ZMod q) → IsZmodZmodExistsPred4 q (convexMeasureDef_476 Z α γ β χ) E' p →
  ∃ E, IsZmodZmodExistsPred4 q Z E p ∧ E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω

def LogZmodStruct : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → convexMeasureDef_52) (E E' : σ → towerBound → ZMod q)
  (p p' : ℝ), IsZmodZmodExistsPred4 q Z E p → IsZmodZmodExistsPred4 q Z E' p' → p + p' ≤ 1 / 2 → ∀ α,
  MatrixLinearNs370.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q

def ConvexMeasureStruct108 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → convexMeasureDef_52) (π : ℝ), MatrixLinearNs2764 Z Z' π → MatrixLinearNs2764 Z' Z π

def ConvexMeasureStruct92 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → convexMeasureDef_52) (π π' : ℝ), MatrixLinearNs2764 Z Z' π → MatrixLinearNs2764 Z' Z'' π' → MatrixLinearNs2764 Z Z'' (π + π')

def ZmodStruct18 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → convexMeasureDef_52) (E : σ → towerBound → ZMod q) (p p' : ℝ),
  IsZmodZmodExistsPred4 q Z E p → p ≤ p' → IsZmodZmodExistsPred4 q Z E p'

def ZmodStruct36 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ) [NeZero q]
  (Z : σ → convexMeasureDef_52) (E : σ → towerBound → ZMod q) (p : ℝ), IsZmodZmodExistsPred4 q Z E p → ∀ e : τ ↪ σ, IsZmodZmodExistsPred4 q (Z ∘ e) (E ∘ e) p

def ConvexMeasureStruct22 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → convexMeasureDef_52) (π : ℝ) (g : SchemesCurvesNs400),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → MatrixLinearNs2764 Z Z' π → MatrixLinearNs2764 (convexMeasureDef_90 g Z) (convexMeasureDef_90 g Z') π

def ConvexMeasureStruct112 : Prop := ∀ {σ : Type} (g g' : SchemesCurvesNs400) (Z : σ → convexMeasureDef_52), convexMeasureDef_90 (g * g') Z = convexMeasureDef_90 g (convexMeasureDef_90 g' Z)

def ConvexMeasureStruct142 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (π π' : ℝ), ConvexMeasureNs2086 Z z π → π ≤ π' → ConvexMeasureNs2086 Z z π'

def ExpAbsStruct4 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (π : ℝ), ConvexMeasureNs2086 Z z π →
  ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ, ConvexMeasureNs2086 (convexMeasureDef_476 Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))

def ConvexMeasureStruct110 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → convexMeasureDef_52) (z : σ → ℝ) (π π' : ℝ),
  ConvexMeasureNs2086 Z z π → ConvexMeasureNs2086 Z' z π' → ∃ g : SchemesCurvesNs400, MatrixLinearNs2764 (convexMeasureDef_90 g Z) Z' (π + π')

def IsConvexMeasureEqPred252 : Prop :=
  ConvexMeasureStruct124 ∧ ConvexMeasureStruct38 ∧ ConvexMeasureStruct86 ∧ ConvexMeasureStruct6 ∧ ConvexMeasureStruct140 ∧ IsExpAbsLePred4 ∧ ExpAbsStruct2 ∧ DisjointStruct6 ∧ ExpDisjointAbsStruct4 ∧ ConvexMeasureStruct22 ∧ ConvexMeasureStruct112 ∧
  ConvexMeasureStruct118 ∧ ConvexMeasureStruct80 ∧ IsConvexMeasureExistsPred130 ∧ ExpSumStruct ∧ ConvexMeasureStruct102 ∧ DisjointZmodStruct2 ∧ ZmodStruct38 ∧ ZmodStruct4 ∧ SurjZmodStruct2 ∧ ZmodStruct2 ∧
  ZmodStruct14 ∧ LogZmodStruct ∧ ConvexMeasureStruct108 ∧ ConvexMeasureStruct92 ∧ ZmodStruct18 ∧ ZmodStruct36 ∧ ConvexMeasureStruct142 ∧ ExpAbsStruct4 ∧ ConvexMeasureStruct110

end Arithmetic2.E
