import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56

theorem matrix_linear_eq_lem_1920 : IsMatrixLinearEqPred316 := by
  intro hL h_step_hyp_54660 h_step_hyp_14140 h_step_hyp_7826 n X _ U V φ B s t hU hφ hB hs h_step_hyp_30200
  obtain ⟨⟨J, hUV⟩, h, hh, infPlaceFinPlaceDiscrDef⟩ := h_step_hyp_30200
  obtain ⟨hV, h_prod_eq_hyp_14, h_step_hyp_27640, -⟩ := hL.change (n + 1) X U V J hU hUV
  have h_step_hyp_34350 : V.ConvexMeasureAlgebraNs V.α := Submodule.subset_span (hL.matrix_linear_prop_of_norm_lem_16 (n + 1) X V hV.1).2.2.2.2.2.2.1
  have h_eq_hyp_3410 : V.ConvexMeasureAlgebraNs φ := h_step_hyp_27640 φ hφ
  have h_step_hyp_290 : V.ConvexMeasureAlgebraNs B := Submodule.subset_span (h_prod_eq_hyp_14 B hB)
  have hψ : V.ConvexMeasureAlgebraNs (V.α + (s * t) • B) :=
    Submodule.add_mem _ h_step_hyp_34350 (Submodule.smul_mem _ _ h_step_hyp_290)
  have hβ : V.ConvexMeasureAlgebraNs (s • φ - V.α) := Submodule.sub_mem _ (Submodule.smul_mem _ _ h_eq_hyp_3410) h_step_hyp_34350
  have h_step_hyp_29762 : V.EffectiveForm (s • φ - V.α) := ⟨1, one_pos, h, by simpa using hh, infPlaceFinPlaceDiscrDef⟩
  have hmono := (h_step_hyp_54660 n X V (V.α + (s * t) • B) hV hψ).2.2.2.1 (s • φ - V.α) hβ h_step_hyp_29762 1 zero_le_one
  have h_step_hyp_7254 := (h_step_hyp_7826 n X V hV).2.2 B (h_prod_eq_hyp_14 B hB) (s * t)
  have hTU : U.ConvexMeasureAlgebraNs (φ + t • B) :=
    Submodule.add_mem _ hφ (Submodule.smul_mem _ _ (Submodule.subset_span hB))
  have hhom := (h_step_hyp_54660 n X V (φ + t • B) hV (h_step_hyp_27640 _ hTU)).2.1 s hs
  have hch := (h_step_hyp_14140 n X U V J (φ + t • B) hU hUV hTU).1
  have heq : V.α + (s * t) • B + (1 : ℝ) • (s • φ - V.α) = s • (φ + t • B) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [heq, hhom, hch] at hmono
  have hs1 : 0 < s ^ (n + 1) := pow_pos hs _
  have hs0 : s ^ n ≠ 0 := (pow_pos hs n).ne'
  calc _ = ((V.deg_ne_lem : ℝ) + (s * t) * ((n + 1) * V.IsAbsEventuallyPred14 B)) / s ^ (n + 1) := by
        field_simp
        ring
    _ ≤ U.convex_measure_eq_lem_7024 (φ + t • B) := by
        rw [div_le_iff₀ hs1]
        linarith

end Arithmetic2.MilnorWood.CoreArithmeticNs56
