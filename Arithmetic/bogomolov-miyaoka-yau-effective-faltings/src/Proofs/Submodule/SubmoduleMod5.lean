import Proofs.Measure.MeasureMvpolyLinIndep

namespace aux_sym_5167.aux_sym_7962.aux_sym_116

theorem aux_lem_4606 : auxDef_2495 := by
  intro hL h_step_48409 h_step_12460 h_step_6888 n X _ U V φ B s t hU hφ hB hs h_step_26655
  obtain ⟨⟨J, hUV⟩, h, hh, aux_sym_8602⟩ := h_step_26655
  obtain ⟨hV, h_step_36524, h_step_24441, -⟩ := hL.change (n + 1) X U V J hU hUV
  have h_step_30271 : V.AuxNs627 V.α := Submodule.subset_span (hL.aux_sym_11016 (n + 1) X V hV.1).2.2.2.2.2.2.1
  have h_step_19384 : V.AuxNs627 φ := h_step_24441 φ hφ
  have h_step_228 : V.AuxNs627 B := Submodule.subset_span (h_step_36524 B hB)
  have hψ : V.AuxNs627 (V.α + (s * t) • B) :=
    Submodule.add_mem _ h_step_30271 (Submodule.smul_mem _ _ h_step_228)
  have hβ : V.AuxNs627 (s • φ - V.α) := Submodule.sub_mem _ (Submodule.smul_mem _ _ h_step_19384) h_step_30271
  have h_step_26297 : V.aux_sym_7037 (s • φ - V.α) := ⟨1, one_pos, h, by simpa using hh, aux_sym_8602⟩
  have hmono := (h_step_48409 n X V (V.α + (s * t) • B) hV hψ).2.2.2.1 (s • φ - V.α) hβ h_step_26297 1 zero_le_one
  have h_step_6366 := (h_step_6888 n X V hV).2.2 B (h_step_36524 B hB) (s * t)
  have hTU : U.AuxNs627 (φ + t • B) :=
    Submodule.add_mem _ hφ (Submodule.smul_mem _ _ (Submodule.subset_span hB))
  have hhom := (h_step_48409 n X V (φ + t • B) hV (h_step_24441 _ hTU)).2.1 s hs
  have hch := (h_step_12460 n X U V J (φ + t • B) hU hUV hTU).1
  have heq : V.α + (s * t) • B + (1 : ℝ) • (s • φ - V.α) = s • (φ + t • B) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [heq, hhom, hch] at hmono
  have hs1 : 0 < s ^ (n + 1) := pow_pos hs _
  have hs0 : s ^ n ≠ 0 := (pow_pos hs n).ne'
  calc _ = ((V.aux_sym_377 : ℝ) + (s * t) * ((n + 1) * V.aux_sym_8850 B)) / s ^ (n + 1) := by
        field_simp
        ring
    _ ≤ U.aux_sym_10069 (φ + t • B) := by
        rw [div_le_iff₀ hs1]
        linarith

end aux_sym_5167.aux_sym_7962.aux_sym_116
