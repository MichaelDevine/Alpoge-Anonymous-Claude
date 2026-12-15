import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308

open Arithmetic2.V

namespace Arithmetic2.WittSubspaceNs904.MatrixLinearNs2310

variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {w : AbsoluteValue F ℝ}

lemma matrix_linear_ne_zero_lem_10 {s : z.A} (hs : z.φ s ≠ 0) : (s : K) ≠ 0 := fun e =>
  hs (by rw [show s = 0 from Subtype.ext e, map_zero])

def matrixLinearDef_848 (hw : IsNonarchimedean w) : Subring K where
  carrier := {y | ∃ x s : z.A, z.φ s ≠ 0 ∧ y = x / s ∧ w (z.φ x) ≤ w (z.φ s)}
  mul_mem' := by
    rintro _ _ ⟨x, s, hs, rfl, h⟩ ⟨x', s', hs', rfl, h'⟩
    refine ⟨x * x', s * s', by simp [hs, hs'], by push_cast; rw [div_mul_div_comm], ?_⟩
    simp only [map_mul]
    exact mul_le_mul h h' (w.nonneg _) (w.nonneg _)
  one_mem' := ⟨1, 1, by simp, by simp, le_rfl⟩
  add_mem' := by
    rintro _ _ ⟨x, s, hs, rfl, h⟩ ⟨x', s', hs', rfl, h'⟩
    have h0 := matrix_linear_ne_zero_lem_10 z hs
    have h_deriv_hyp_28 := matrix_linear_ne_zero_lem_10 z hs'
    refine ⟨x * s' + x' * s, s * s', by simp [hs, hs'], by push_cast; field_simp, ?_⟩
    simp only [map_add, map_mul]
    refine (hw _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_mul_of_nonneg_right h (w.nonneg _)
    · rw [map_mul, mul_comm (w (z.φ s))]
      exact mul_le_mul_of_nonneg_right h' (w.nonneg _)
  zero_mem' := ⟨0, 1, by simp, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨x, s, hs, rfl, h⟩
    exact ⟨-x, s, hs, by push_cast; ring, by simpa using h⟩

def idealDef_202 (hw : IsNonarchimedean w) : Ideal (matrixLinearDef_848 z hw) where
  carrier := {y | ∃ x s : z.A, z.φ s ≠ 0 ∧ (y : K) = x / s ∧ w (z.φ x) < w (z.φ s)}
  add_mem' := by
    rintro a b ⟨x, s, hs, ha, h⟩ ⟨x', s', hs', hb, h'⟩
    have h0 := matrix_linear_ne_zero_lem_10 z hs
    have h_deriv_hyp_28 := matrix_linear_ne_zero_lem_10 z hs'
    refine ⟨x * s' + x' * s, s * s', by simp [hs, hs'], ?_, ?_⟩
    · rw [Subring.coe_add, ha, hb]
      push_cast
      field_simp
    · simp only [map_add, map_mul]
      refine (hw _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_mul]
        exact mul_lt_mul_of_pos_right h (w.pos hs')
      · rw [map_mul, mul_comm (w (z.φ s))]
        exact mul_lt_mul_of_pos_right h' (w.pos hs)
  zero_mem' := ⟨0, 1, by simp, by simp, by simp⟩
  smul_mem' := by
    rintro ⟨c, x, s, hs, rfl, h⟩ b ⟨x', s', hs', hb, h'⟩
    refine ⟨x * x', s * s', by simp [hs, hs'], ?_, ?_⟩
    · rw [smul_eq_mul, Subring.coe_mul, hb]
      push_cast
      rw [div_mul_div_comm]
    · simp only [map_mul]
      exact mul_lt_mul' h h' (w.nonneg _) (w.pos hs)

lemma matrix_linear_ne_lem_108 (hw : IsNonarchimedean w) : idealDef_202 z hw ≠ ⊤ := by
  intro htop
  have h1 : (1 : matrixLinearDef_848 z hw) ∈ idealDef_202 z hw := htop ▸ Submodule.mem_top
  obtain ⟨x, s, hs, e, hlt⟩ := h1
  have hxs : x = s := Subtype.ext ((div_eq_one_iff_eq (matrix_linear_ne_zero_lem_10 z hs)).mp e.symm)
  rw [hxs] at hlt
  exact lt_irrefl _ hlt

end Arithmetic2.WittSubspaceNs904.MatrixLinearNs2310

namespace Arithmetic2.WittSubspaceNs904

open MatrixLinearNs2310 in
theorem ArtinGaloisNs2454 : ValStruct30 := by
  intro K F _ _ z w hw
  obtain ⟨B, hle, hsub⟩ := Ideal.image_subset_nonunits_valuationSubring _ (matrix_linear_ne_lem_108 z hw)
  refine ⟨B, fun a ha => ?_⟩
  have zmodDef_48 : z.val a = z.φ ⟨a, ha⟩ := by simp [CoreArithmeticNs62.val, ha]
  rw [zmodDef_48]
  have hinv : 1 ≤ w (z.φ ⟨a, ha⟩) → a ≠ 0 ∧ a⁻¹ ∈ matrixLinearDef_848 z hw := by
    intro h
    have hφ : z.φ ⟨a, ha⟩ ≠ 0 := fun e => by simp [e] at h; linarith
    exact ⟨fun e => hφ (by simp [show (⟨a, ha⟩ : z.A) = 0 from Subtype.ext e]),
      1, ⟨a, ha⟩, hφ, by simp, by simpa using h⟩
  refine ⟨⟨fun h_step_hyp_15194 => ?_, fun h => hle ⟨⟨a, ha⟩, 1, by simp, by simp, by simpa using h⟩⟩,
    ⟨fun core_arithmetic_eq_lem_15176 => ?_, fun h => ?_⟩⟩
  · by_contra h
    push Not at h
    obtain ⟨ha0, hmem⟩ := hinv h.le
    have hI : (⟨a⁻¹, hmem⟩ : matrixLinearDef_848 z hw) ∈ idealDef_202 z hw :=
      ⟨1, ⟨a, ha⟩, fun e => by simp [e] at h; linarith,
      by simp, by simpa using h⟩
    have := hsub ⟨_, hI, rfl⟩
    exact ((B.inv_mem_nonunits_iff.mp this).resolve_left ha0) h_step_hyp_15194
  · by_contra h
    push Not at h
    obtain ⟨ha0, hmem⟩ := hinv h
    have h1 : B.valuation a⁻¹ ≤ 1 := (B.valuation_le_one_iff _).mpr (hle hmem)
    rw [map_inv₀] at h1
    have hpos : 0 < B.valuation a := B.valuation.pos_iff.mpr ha0
    exact absurd ((inv_le_one₀ hpos).mp h1) (not_le.mpr core_arithmetic_eq_lem_15176)
  · have hD : a ∈ matrixLinearDef_848 z hw := ⟨⟨a, ha⟩, 1, by simp, by simp, by simpa using h.le⟩
    have hI : (⟨a, hD⟩ : matrixLinearDef_848 z hw) ∈ idealDef_202 z hw :=
      ⟨⟨a, ha⟩, 1, by simp, by simp, by simpa using h⟩
    exact B.mem_nonunits_iff.mp (hsub ⟨_, hI, rfl⟩)

end Arithmetic2.WittSubspaceNs904
