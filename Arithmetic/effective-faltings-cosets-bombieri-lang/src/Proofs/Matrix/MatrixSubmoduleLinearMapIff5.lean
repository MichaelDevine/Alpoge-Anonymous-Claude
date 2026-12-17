import Mathlib.Algebra.Module.StablyFree.Basic
import Proofs.Scheme.SchemeNumberFieldRingHom5
import Proofs.IntermediateField.IntermediateFieldNumberFieldList

section

open aux_sym_4781 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs25
namespace AuxNs4304

open Matrix Submodule

section
variable {F ι : Type} [Field F] [Fintype ι] {R : Set (ι → F)}

theorem aux_iff_lem_1391 {w : ι → F} :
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

end AuxNs4304

end

section

open aux_sym_4781.AuxNs326
namespace AuxNs4304

theorem AuxNs5676.aux_lem_19266 {K : intermediateFieldDef_13} {x : listDef_93} {A B : SchemeStruct7 K}
    (h : AuxNs5676 x A) (k : AuxNs5676 x B) :
    AuxNs6453 A B := by
  obtain ⟨-, -, c, z, h⟩ := h
  obtain ⟨-, -, c', z', k⟩ := k
  exact aux_lem_10412 c c' (fun y => (h y).trans (k y).symm) z z'

end AuxNs4304

end
