import Proofs.AbelianHeights.CoreArithmeticNs750AbelianHeightsStruct220

noncomputable section
namespace Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
open Arithmetic2.V.SharpForm

namespace CoreArithmeticNs566

theorem core_arithmetic_mem_lem_152 (h_step_hyp_21180 : MvpolyPolySumStruct8) {F₀ : Type} [Field F₀] [CharZero F₀] (𝒢 : Germ F₀) {a X L : ℕ}
    (hR : 𝒢.SchemesCurvesNs180 a X L 2) {f : 𝒢.K} (hf : 𝒢.MatrixLinearNs2330 X L f) (i : Fin 𝒢.s) : 𝒢.D i f ∈ 𝒢.z.A := by
  obtain ⟨-, h_step_hyp_46074, -, -, -, hderiv, -⟩ := h_step_hyp_21180 F₀ 𝒢 a X L
  have hX : 2 ≤ X := hR.2.2.1
  exact (hderiv f (𝒢.D i) hR hf fun k => (h_step_hyp_46074 hX).1.2 i k).1

end CoreArithmeticNs566

open CoreArithmeticNs566 in
theorem matrix_deriv_eq_lem_6 : CoreArithmeticNs566 := by
  intro h_step_hyp_21180 F₀ F _ _ _ _ 𝒢 𝒢' ε a X L ι g hR hg
  refine ⟨fun l => (ε.val (g l) (hg l).1).2, ?_⟩
  ext i l
  simp only [Germ.polynomial_rings_eq_lem_4394, Matrix.of_apply, Matrix.map_apply, Function.comp_apply]
  rw [(ε.deriv (g l)).1 i]
  exact (ε.val _ (core_arithmetic_mem_lem_152 h_step_hyp_21180 𝒢 hR (hg l) i)).2

end Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
