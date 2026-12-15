module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleExtPart2
public import Foundations.TensorSpectrum.CoreArithmeticNs1034AbsExistsPred10Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace LogPlacedTensorCost
variable {P : Type} (F : LogPlacedTensorCost P)

theorem spec {V : Type} [Fintype V] [DecidableEq V] [Inhabited V] (y : V → P) :
    CoreArithmeticNs226.Spec ℚ V fun u v => F.d (y u) (y v) := by
  have h0 : 0 < F.g y + 1 := by linarith [F.log_le_lem_16 y]
  refine subset_closure ⟨V, inferInstance, inferInstance, inferInstance, F.expDef_16 y (F.g y + 1),
    F.g y + 1, id, F.tensor_liouville_le_lem_16 y (by linarith) h0, h0, ?_⟩
  simp [F.tensor_liouville_eq_lem_116 y h0, mul_div_cancel₀ _ h0.ne']

theorem combinatoricsGraphDef_36 {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) :
    F.d c z ^ 2 ≤ (1 - r) * F.d x z ^ 2 + r * F.d v z ^ 2 - r * (1 - r) * F.d x v ^ 2 := by
  simpa using SchemesCurvesNs492.CoreArithmeticNs1034.cat (F.spec ![x, v, c, z]) (x := 0) (v := 1) (c := 2) hr
    (by simp [CoreArithmeticNs226.M.ArtinGaloisNs28, h₁, h₂]) 3

theorem convexMeasureDef_116 (a b c e : P) :
    F.d a c ^ 2 + F.d b e ^ 2 ≤ F.d a b ^ 2 + F.d b c ^ 2 + F.d c e ^ 2 + F.d e a ^ 2 := by
  simpa [F.log_card_ne_zero_lem c b, F.log_card_ne_zero_lem a e] using CoreArithmeticNs226.schemes_curves_le_lem_194 (F.spec ![a, b, c, e]) 0 1 2 3

end LogPlacedTensorCost

end PlacedTensorLiouville
