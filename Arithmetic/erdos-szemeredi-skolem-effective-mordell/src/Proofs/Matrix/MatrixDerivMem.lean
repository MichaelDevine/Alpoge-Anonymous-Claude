import Proofs.NumberField.NumberFieldDerivationMvpoly22

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
open aux_sym_5167.V.AuxNs1303

namespace AuxNs1087

theorem aux_sym_1272 (h_step_18731 : derivationMvpolyLogDef) {F₀ : Type} [Field F₀] [CharZero F₀] (𝒢 : Germ F₀) {a X L : ℕ}
    (hR : 𝒢.AuxNs1374 a X L 2) {f : 𝒢.K} (hf : 𝒢.aux_sym_8954 X L f) (i : Fin 𝒢.s) : 𝒢.D i f ∈ 𝒢.z.A := by
  obtain ⟨-, h_step_40667, -, -, -, hderiv, -⟩ := h_step_18731 F₀ 𝒢 a X L
  have hX : 2 ≤ X := hR.2.2.1
  exact (hderiv f (𝒢.D i) hR hf fun k => (h_step_40667 hX).1.2 i k).1

end AuxNs1087

open AuxNs1087 in
theorem aux_lem_12222 : AuxNs1087 := by
  intro h_step_18731 F₀ F _ _ _ _ 𝒢 𝒢' ε a X L ι g hR hg
  refine ⟨fun l => (ε.val (g l) (hg l).1).2, ?_⟩
  ext i l
  simp only [Germ.aux_sym_6674, Matrix.of_apply, Matrix.map_apply, Function.comp_apply]
  rw [(ε.deriv (g l)).1 i]
  exact (ε.val _ (aux_sym_1272 h_step_18731 𝒢 hR (hg l) i)).2

end aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
