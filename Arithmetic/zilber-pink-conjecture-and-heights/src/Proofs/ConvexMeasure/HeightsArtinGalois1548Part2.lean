module

public import Proofs.ConvexMeasure.HeightsConvexMeasureLogPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

def artinGaloisDef_1548 {n : ℕ} (o : Fin n) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if j = o then t else 0

def IsConvexMeasureLtPred16 {n : ℕ} (o : Fin n) (i : ℕ) (j : Fin n) : ℝ≥0 :=
  if j = o then i else if j < o then 1 else 0

def convexMeasureDef_292 {σ : Type} {n : ℕ} (o : σ → Fin n) (t : σ → ℝ≥0) (p : σ × Fin n) : ℝ≥0 :=
  artinGaloisDef_1548 (o p.1) (t p.1) p.2

namespace ConvexMeasureNs2052
variable (R : ConvexMeasureNs2052)

def ConvexMeasurePermNs (Y : convexMeasureDef_416) : Prop := ∀ ε > 0, R.Below Y fun i => Real.exp (ε * R.J i)

end ConvexMeasureNs2052

namespace ConvexMeasureNs1562
variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R)

def convexMeasureDef_824 (o : Fin R.n) (t : ℝ≥0) (Z : convexMeasureDef_416) : W.X :=
  W.K (fun _ : Unit => Z) fun p => artinGaloisDef_1548 o t p.2

def CoreArithmeticNs3364 : Prop := ∀ (u u' : ℕ → ℕ) (ξ val_fld_48 : ℝ≥0) (x z : W.X), (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R → (CoreArithmeticNs226.inf u').ConvexMeasureSitesNs2 R →
  ξ * (CoreArithmeticNs226.inf u).depth R = val_fld_48 * (CoreArithmeticNs226.inf u').depth R →
  (CoreArithmeticNs226.inf u).depth R * W.convexMeasureDef_398 _ x (W.ν (.inf u) (ξ • z)) =
    (CoreArithmeticNs226.inf u').depth R * W.convexMeasureDef_398 _ x (W.ν (.inf u') (val_fld_48 • z))

def Top (𝔭 : CoreArithmeticNs226) (w : W.X) : Prop := ∀ x, W.convexMeasureDef_398 𝔭 x (W.ν 𝔭 w) ≤ W.D x

def ConvexMeasureNs108 (𝔭 : CoreArithmeticNs226) (w Θ : W.X) : Prop :=
  ∀ x, W.convexMeasureDef_398 𝔭 x (W.ν 𝔭 w) + tensorLiouvilleDef_126 x Θ ≤ W.convexMeasureDef_398 𝔭 x (W.ν 𝔭 (w ⊞ Θ))

end ConvexMeasureNs1562
end PlacedTensorLiouville.Heights
