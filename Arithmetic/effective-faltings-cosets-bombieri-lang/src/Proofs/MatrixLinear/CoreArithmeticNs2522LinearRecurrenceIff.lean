import Mathlib.Algebra.Module.StablyFree.Basic
import Proofs.SchemesCurves.AbelianVarietySchemesCurvesNs526
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisStruct642Part2

section

open ExplicitBounds ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs
namespace CoreArithmeticNs2522

open Matrix Submodule

section
variable {F ι : Type} [Field F] [Fintype ι] {R : Set (ι → F)}

theorem linear_recurrence_iff_lem_74 {w : ι → F} :
    w ∈ span F R ↔ ∀ d, (∀ r ∈ R, d ⬝ᵥ r = 0) → d ⬝ᵥ w = 0 := by
  classical
  refine ⟨fun h d k => span_le (p := LinearMap.ker (dotProductBilin F F d)) |>.2 k h, fun h =>
    by_contra fun o => ?_⟩
  obtain ⟨φ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem o inferInstance
  have e (v) : (fun i => φ (Pi.single i 1)) ⬝ᵥ v = φ v := by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [dotProduct, mul_comm]
  exact h₁ (e w ▸ h _ fun r hr => (e r).trans (h₂.le (mem_map_of_mem (subset_span hr))))

end

end CoreArithmeticNs2522

end

section

open ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522

theorem CoreArithmeticNs3336.schemes_curves_prop_lem_950 {K : schemesCurvesDef_174} {x : ArtinGaloisStruct642} {A B : SchemesCurvesStruct128 K}
    (h : CoreArithmeticNs3336 x A) (k : CoreArithmeticNs3336 x B) :
    Isomorphic A B := by
  obtain ⟨-, -, c, z, h⟩ := h
  obtain ⟨-, -, c', z', k⟩ := k
  exact schemes_curves_prop_lem_506 c c' (fun y => (h y).trans (k y).symm) z z'

end CoreArithmeticNs2522

end
