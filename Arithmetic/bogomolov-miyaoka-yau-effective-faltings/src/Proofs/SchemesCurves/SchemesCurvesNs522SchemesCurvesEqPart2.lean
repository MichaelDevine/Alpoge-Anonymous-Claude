import Proofs.SchemesCurves.SchemesCurvesNs522MatrixLinearEq

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12
open SchemesCurvesNs916

theorem schemes_curves_eq_lem_382 (h : SchemesCurvesStruct34) : IsLogHeightDiscrFinrankExistsPred14 := by
  intro K L _ _ _ _ Φ d S W U hW matrixLinearDef_184
  obtain ⟨γ, g⟩ := h.val_fld_5252 K L Φ d S
  obtain ⟨τ, c⟩ := h.val_fld_4354 K L Φ d S W hW
  obtain ⟨y, n, -, e⟩ := c U fun a => (matrixLinearDef_184 a).2
  obtain ⟨m, hm, V, s, polynomial_rings_mem_lem_236, u, r⟩ := Φ.core_arithmetic_eq_lem_17060 ⊤ y trivial
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ex (val_mem_lem_76 n.1 u).2.1
  refine ⟨m, hm, v * γ y ^ m, γ y, size g n, by rw [map_mul, val_eq_lem_210 n u core_arithmetic_eq_lem_15176, one_mul, map_pow], fun U' c' => ?_⟩
  obtain ⟨z, n', sp, -⟩ := c U' c'
  refine ⟨γ z, size g n', ?_⟩
  have w := mul core_arithmetic_eq_lem_15176 (pow ((g y n.1).2.1 z n'.1) m)
  rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ (val_ne_zero_lem_28 (witt_subspace_eq_of_mvpoly_poly_lem_350 _).2.1 y))] at w
  have := (U'.valuation_le_one_iff _).2 (coeff_mem_of_mvpoly_poly_lem (n'.2 _ (r z (sp.mem_open V.2 (e matrixLinearDef_184 ▸ polynomial_rings_mem_lem_236))).1) w)
  rwa [div_pow, ← mul_div_assoc, map_div₀, map_pow,
    div_le_one₀ (pow_pos (zero_lt_iff.2 (by simpa using (g z n'.1).1)) _)] at this

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
