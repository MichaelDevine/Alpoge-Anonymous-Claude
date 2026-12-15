module
public import Proofs.TorusFourier.TorusFourierNs14CubicVinogradovTorus

@[expose] public section

namespace Arithmetic2.TorusFourierNs28.TorusFourierNs14

namespace SchemesCurvesNs798

theorem abs_le_lem_2106 {N a b : ℤ} (ha : 2 * N ≤ a ∧ a ≤ 4 * N) (hb : 2 * N ≤ b ∧ b ≤ 4 * N) :
    3 * |a - b| ≤ a + b := by
  obtain ⟨ha₁, ha₂⟩ := ha
  obtain ⟨hb₁, hb₂⟩ := hb
  rcases abs_cases (a - b) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

end SchemesCurvesNs798

open SchemesCurvesNs798 in
theorem mvpolyPolyDef_1202 : SchemesCurvesNs798 := by
  intro N x hx
  have h := fun i => Finset.mem_Icc.mp (hx i)
  obtain ⟨h0, h_deriv_hyp_28⟩ := h 0
  obtain ⟨h1, h_eq_hyp_8490⟩ := h 1
  obtain ⟨h2, h2'⟩ := h 2
  obtain ⟨h3, h_eq_hyp_9622⟩ := h 3
  simp only [Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := abs_le_lem_2106 (N := (N : ℤ)) (a := x 0 + x 1) (b := x 2 + x 3)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [show x 0 + x 1 - x 2 - x 3 = x 0 + x 1 - (x 2 + x 3) by ring]
    linarith
  · have := abs_le_lem_2106 (N := (N : ℤ)) (a := x 0 + x 2) (b := x 1 + x 3)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [show x 0 - x 1 + x 2 - x 3 = x 0 + x 2 - (x 1 + x 3) by ring]
    linarith
  · have := abs_le_lem_2106 (N := (N : ℤ)) (a := x 0 + x 3) (b := x 1 + x 2)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [show x 0 - x 1 - x 2 + x 3 = x 0 + x 3 - (x 1 + x 2) by ring]
    linarith
  · ring

end Arithmetic2.TorusFourierNs28.TorusFourierNs14
