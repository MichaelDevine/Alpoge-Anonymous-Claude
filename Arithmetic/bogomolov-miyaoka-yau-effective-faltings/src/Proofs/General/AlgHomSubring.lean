import Proofs.General.AuxLemmas639

namespace aux_sym_5167.AuxNs5216.AuxNs2191

private noncomputable def aux_sym_5414 {L : Type} [Field L] (h_step_40655 : ValuationSubring L) (y : L) :
    (h_step_40655.ValueGroup)ˣ := by
  classical
  exact if hy : y = 0 then 1 else Units.mk0 (h_step_40655.valuation y) ((map_ne_zero _).mpr hy)

private lemma aux_eq_lem_3340 {L : Type} [Field L] (h_step_40655 : ValuationSubring L) {y : L} (hy : y ≠ 0) :
    (aux_sym_5414 h_step_40655 y : h_step_40655.ValueGroup) = h_step_40655.valuation y := by
  simp [aux_sym_5414, hy]

theorem aux_lem_18932 {L : Type} [Field L] (h_step_40655 : ValuationSubring L) {x : L} (hx : x ≠ 0)
    (aux_sym_6589 : h_step_40655.valuation x ≠ 1) : ∃ l : L → ℚ, auxDef_725 h_step_40655 l ∧ l x ≠ 0 := by
  let g : Additive (h_step_40655.ValueGroup)ˣ := Additive.ofMul (aux_sym_5414 h_step_40655 x)
  have hi : Function.Injective (zmultiplesHom _ g) := by
    refine (injective_iff_map_eq_zero _).mpr fun n hn => ?_
    have h1 : (aux_sym_5414 h_step_40655 x) ^ n = 1 := congrArg Additive.toMul hn
    have h2 : (h_step_40655.valuation x) ^ n = 1 := by
      rw [← aux_eq_lem_3340 h_step_40655 hx, ← Units.val_zpow_eq_zpow_val, h1, Units.val_one]
    exact (zpow_eq_one_iff_right₀ zero_le aux_sym_6589).mp h2
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom _ hi
    (Int.castAddHom ℚ)
  refine ⟨fun y => f (Additive.ofMul (aux_sym_5414 h_step_40655 y)), ⟨fun y z hy hz => ?_, fun y hy => ?_⟩, ?_⟩
  · have : aux_sym_5414 h_step_40655 (y * z) = aux_sym_5414 h_step_40655 y * aux_sym_5414 h_step_40655 z := by
      ext
      simp [aux_eq_lem_3340 h_step_40655 (mul_ne_zero hy hz), aux_eq_lem_3340 h_step_40655 hy, aux_eq_lem_3340 h_step_40655 hz]
    simp only [this, ofMul_mul, map_add]
  · have : aux_sym_5414 h_step_40655 y = 1 := by
      by_cases hy0 : y = 0
      · simp [aux_sym_5414, hy0]
      · ext
        simp [aux_eq_lem_3340 h_step_40655 hy0, hy]
    simp [this]
  · have := DFunLike.congr_fun hf 1
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, zmultiplesHom_apply, one_smul,
      Int.coe_castAddHom, Int.cast_one] at this
    simp [g, this]

theorem aux_lem_544 {K L : Type} [Field K] [Field L] [Algebra K L] (O : ValuationSubring K) :
    ∃ h_step_40655 : ValuationSubring L, ∀ x : K, algebraMap K L x ∈ h_step_40655 ↔ x ∈ O := by
  obtain ⟨B, hle, hloc⟩ := (O.toLocalSubring.map (algebraMap K L)).exists_le_valuationSubring
  refine ⟨B, fun x => ⟨fun hx => ?_, fun hx => hle ⟨x, hx, rfl⟩⟩⟩
  by_contra h_step_30374
  have hx0 : x ≠ 0 := by rintro rfl; exact h_step_30374 O.zero_mem
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left h_step_30374
  let y : (O.toLocalSubring.map (algebraMap K L)).toSubring :=
    ⟨algebraMap K L x⁻¹, ⟨x⁻¹, hinv, rfl⟩⟩
  have hy : IsUnit (Subring.inclusion hle y) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap K L x, hx⟩, Subtype.ext ?_⟩
    change algebraMap K L x⁻¹ * algebraMap K L x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  obtain ⟨⟨z, w, hw, rfl⟩, hz⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit y hy)
  have : algebraMap K L x⁻¹ * algebraMap K L w = 1 := congrArg Subtype.val hz
  rw [← map_mul, ← map_one (algebraMap K L), (algebraMap K L).injective.eq_iff,
    inv_mul_eq_iff_eq_mul₀ hx0, mul_one] at this
  exact h_step_30374 (this ▸ hw)

end aux_sym_5167.AuxNs5216.AuxNs2191
