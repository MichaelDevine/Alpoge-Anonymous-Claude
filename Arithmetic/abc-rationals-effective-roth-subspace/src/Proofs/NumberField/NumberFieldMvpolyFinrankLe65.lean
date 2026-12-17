import Proofs.NumberField.NumberFieldMod43

namespace aux_sym_4781.AuxNs1710
open NumberField Module aux_sym_5167 _root_.aux_sym_4157

theorem mordell_planeCurves (δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* AuxNs5932.aux_sym_4014) (G : MvPolynomial (Fin 2) K) (η : ℝ) (hδ : G.totalDegree ≤ δ)
    (hG : AuxNs5932.auxDef_9401 (MvPolynomial.map i G)) (hη : ∀ m, ht (G.coeff m) ≤ η) (x y : K)
    (h : MvPolynomial.eval ![x, y] G = 0) :
    max (ht x) (ht y) ≤ (15 * δ * finrank ℚ K : ℝ) ^ (2 * 10 ^ 9 * finrank ℚ K) *
      (1 + η + Real.log |(discr K : ℝ)|) +
        (15 * δ * finrank ℚ K : ℝ) ^ (4 * 10 ^ 16 * finrank ℚ K) :=
  have both := aux_sym_3472 _ δ K i G η rfl hδ hG hη ![x, y] h
  max_le (both 0) (both 1)

end aux_sym_4781.AuxNs1710
