import Mathlib
set_option autoImplicit false

namespace aux_sym_3085.P.AuxNs717
open Matrix
theorem aux_sym_1139 {n : Type} [Fintype n] [DecidableEq n] (Ω : Matrix n n ℂ) (h : (Ω.map Complex.im).PosDef) (z : n → ℂ) :
    ∃ a b : n → ℝ, Ω *ᵥ (fun i => (a i : ℂ)) + (fun i => (b i : ℂ)) = z := by
  obtain ⟨a, ha⟩ := mulVec_surjective_iff_isUnit.2 h.isUnit fun i => (z i).im
  refine ⟨a, fun i => (z i - (Ω *ᵥ fun i => (a i : ℂ)) i).re, funext fun i => Complex.ext (by simp) ?_⟩
  have := congrFun ha i
  simp only [mulVec, dotProduct, map_apply] at this
  simp [mulVec, dotProduct, this]
end aux_sym_3085.P.AuxNs717
