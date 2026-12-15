import Proofs.ArtinGalois.ConeIdeal2

namespace Arithmetic2.MilnorWood.Cone
open AbcStatement NumberField Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966 Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390

theorem core_arithmetic_eq_lem_23700 : IsCoreArithmeticEqPred568 := by
  intro G sum s n r X x h₀ hx top hτ sumDef_588 E _ _ z hz
  choose T hT using hτ
  have hT' : x ∘ T = X.τ := funext hT
  obtain ⟨hP, hD⟩ := CoreArithmeticNs2252.artin_galois_prop_lem_1898 h₀ hx top hT' sumDef_588
  have h := sum s (X.idealDef_2 x h₀ hx top) T hP hD E ⟨z.A, z.φ⟩ fun f hf => hz f (by simpa only [hT', wittSubspaceDef_390] using hf)
  simp only [CoreArithmeticNs2252.matrix_det_le_lem_14, hT', det_sum_eq_of_poly_finrank_lem, combinatorics_graph_eq_lem_4364, artin_galois_eq_lem_3004, matrix_linear_eq_lem_226, artin_galois_eq_lem_8770, wittSubspaceDef_390] at h
  exact h.imp id fun h ℓ hℓ hw => h ℓ hℓ fun w => (hw w).imp fun _ hu => ⟨hu.1.1, hu.1.2, hu.2⟩

end Arithmetic2.MilnorWood.Cone
