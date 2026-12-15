module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart4

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2722
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]

def coreArithmeticDef_448 {I : Type} [DecidableEq I] (T : (V → X) → ℚ) (u : V) (c : X → I)
    (z : Option V → X × I) : ℚ :=
  if c (z (some u)).1 = (z none).2 then T fun v => (z (some v)).1 else 0

variable {I J P : Type} [DecidableEq I] [DecidableEq J]

def ConvexMeasureNs1152 (G : Type) [SMul G I] (T : (V → X) → ℚ) (u : V) (c : X → I) : Prop :=
  ∀ g : G, ∃ r : V → X → X,
    (∀ x : V → X, T (fun v => r v (x v)) = T x) ∧ ∀ a, c (r u a) = g • c a

def core_arithmetic_prop_of_tendsto_lem_2 (A : Finset I) (T : (V → X) → ℚ) (u : V) (c : X → I) (x : V → X) : ℚ :=
  if c (x u) ∈ A then T x else 0

abbrev coreArithmeticDef_2770 (p : P) (y : V → P) : Option V → P := fun o => o.elim p y

abbrev coreArithmeticDef_588 (q p : P) (y : V → P) : Option (Option V) → P := coreArithmeticDef_2770 q (coreArithmeticDef_2770 p y)

def IsCoreArithmeticEqPred2 (T : (V → X) → ℚ) (u : V) (c : X → I) (z : Option (Option V) → X × I) : ℚ :=
  if c (z (some (some u))).1 = (z (some none)).2 ∧ c (z (some (some u))).1 = (z none).2
    then T fun v => (z (some (some v))).1 else 0

def mvpolyPolyDef_18 {G : Type} [SMul G I] (w : J → G) (T : (V → X) → ℚ) (u : V) (c : X → I)
    (z : Option (Option V) → (X × I) × J) : ℚ :=
  if (∀ v, (z (some (some v))).2 = (z (some (some u))).2) ∧
      c (z (some (some u))).1.1 = (z (some none)).1.2 ∧
      w (z (some (some u))).2 • c (z (some (some u))).1.1 = (z none).1.2
    then T fun v => (z (some (some v))).1.1 else 0

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2722
