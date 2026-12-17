import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.Submodule.FinrankSubmoduleLinearMapEq9

namespace aux_sym_5167.AuxNs6291.Pair

open Module FinrankSubmoduleNs5

theorem aux_lem_21114 : auxDef_10862 := by
  intro hL hS hB hO k F F' _ _ _ _ _ _ _ X X' g U aux_sym_5952 c hc h_step_40367 h_step_47979
  obtain ⟨aux_sym_3576, h_step_9428⟩ := aux_sym_5952.aux_sym_2928
  have hUf : FiniteDimensional k U := of_submodule_lem_33 hL aux_sym_5952
  have h_step_40416 : FiniteDimensional k (U ^ 100 : Submodule k (F × F')) :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hUf).pow 100)
  have hinj : ∀ V ≤ U, finrank k (V.map (LinearMap.fst k F F')) = finrank k V ∧
      finrank k (V.map (LinearMap.snd k F F')) = finrank k V := by
    intro V hV
    have : FiniteDimensional k V := Submodule.finiteDimensional_of_le hV
    have h1 := finrank_submodule_eq_lem_9 (LinearMap.fst k F F') V
    have h2 := finrank_submodule_eq_lem_9 (LinearMap.snd k F F') V
    have e1 : (LinearMap.ker (LinearMap.fst k F F') ⊓ V : Submodule k (F × F')) = ⊥ := by
      rw [eq_bot_iff]
      rintro u ⟨hu1, hu2⟩
      exact aux_sym_5952.inj u (hV hu2) (Or.inl hu1)
    have e2 : (LinearMap.ker (LinearMap.snd k F F') ⊓ V : Submodule k (F × F')) = ⊥ := by
      rw [eq_bot_iff]
      rintro u ⟨hu1, hu2⟩
      exact aux_sym_5952.inj u (hV hu2) (Or.inr hu1)
    rw [e1, finrank_bot] at h1
    rw [e2, finrank_bot] at h2
    omega
  obtain ⟨aux_sym_8118, aux_sym_3777⟩ := hinj U le_rfl
  have h_step_22516 : U.map (LinearMap.fst k F F') ≤ X.R 2 0 := Submodule.map_le_iff_le_comap.mpr
    fun u hu => (aux_sym_5952.le hu).1
  have h_step_22545 : U.map (LinearMap.snd k F F') ≤ X'.R 2 0 := Submodule.map_le_iff_le_comap.mpr
    fun u hu => (aux_sym_5952.le hu).2
  obtain ⟨E, hE, h_step_47149, h_step_40074⟩ := hB k F X (U.map (LinearMap.fst k F F')) c h_step_22516
    (by rw [aux_sym_3576, aux_sym_8118]; omega) (by rw [aux_sym_3576]; omega)
  obtain ⟨E', h_step_42058, h_step_19568, h_step_46725⟩ := hB k F' X' (U.map (LinearMap.snd k F F')) c h_step_22545
    (by rw [h_step_9428, aux_sym_3777]; omega) (by rw [h_step_9428]; omega)
  have h1 := hO k F X (U.map (LinearMap.fst k F F')) (U.map (LinearMap.fst k F F')) c E h_step_22516 le_rfl
    (by rw [aux_sym_3576, aux_sym_8118]; omega) (by rw [aux_sym_3576]; omega) hE (by rw [aux_sym_8118]; omega) h_step_47149 h_step_40074
  rw [show U.map (LinearMap.fst k F F') ^ 95 * U.map (LinearMap.fst k F F') ^ 5 =
      (U ^ 100).map (LinearMap.fst k F F') by rw [linear_map_eq_of_submodule_lem_2, ← pow_add], aux_sym_3576] at h1
  obtain ⟨a, ha⟩ : ∃ a, finrank k U = 2 * g + 1 + a := ⟨finrank k U - (2 * g + 1), by omega⟩
  obtain ⟨V, hVU, E₁, hV, h_step_20940, h_step_10745, h_step_11222⟩ := aux_sym_188 hS a U ((2 : ℤ) • X.K + 0) E' aux_sym_5952 ha h_step_22516 h_step_42058
  have hV2 := (hinj V hVU).2
  have h2 := hO k F' X' (U.map (LinearMap.snd k F F')) (V.map (LinearMap.snd k F F')) c E' h_step_22545
    (Submodule.map_mono hVU) (by rw [h_step_9428, aux_sym_3777]; omega) (by rw [h_step_9428]; omega) h_step_11222
    (by rw [hV2]; omega) h_step_19568 h_step_46725
  rw [← linear_map_eq_of_submodule_lem, ← linear_map_eq_of_submodule_lem, ← linear_map_of_submodule_lem_2, h_step_9428] at h2
  have hT : (V ^ 95 * U ^ 5 : Submodule k (F × F')) ≤ U ^ 100 := by
    rw [show U ^ 100 = U ^ 95 * U ^ 5 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' hVU 95) le_rfl
  have h3 : ((V ^ 95 * U ^ 5 : Submodule k (F × F')).map (LinearMap.fst k F F')) ≤
      aux_sym_2217 k (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0)) := by
    rw [linear_map_of_submodule_lem, linear_map_eq_of_submodule_lem_2, linear_map_eq_of_submodule_lem_2]
    refine (mul_le_mul' ?_ ?_).trans (aux_le_lem_4247 hL _ _)
    · exact (pow_le_pow_left' h_step_10745 95).trans (aux_le_lem_5802 hL E₁ 95)
    · exact (pow_le_pow_left' h_step_22516 5).trans (aux_le_lem_5802 hL _ 5)
  have : FiniteDimensional k (aux_sym_2217 k (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0))) :=
    hL.fld_1753 k F _
  have h4 := Submodule.finrank_mono h3
  have h5 := finrank_le_lem_14 hL (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0))
  have aux_sym_10106 := finrank_le_of_submodule_linear_map_lem_2 (LinearMap.fst k F F') hT
  have : FiniteDimensional k (V ^ 95 * U ^ 5 : Submodule k (F × F')) :=
    Submodule.finiteDimensional_of_le hT
  have h7 := Submodule.finrank_map_le (LinearMap.snd k F F') (V ^ 95 * U ^ 5 : Submodule k (F × F'))
  have h0 : (0 : AuxNs84 k F).aux_sym_377 = 0 := Finsupp.sum_zero_index
  simp only [AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, h0, hL.fld_1093 k F X, aux_sym_3576, le_max_iff] at h5 h_step_20940
  push_cast at *
  omega

end aux_sym_5167.AuxNs6291.Pair
