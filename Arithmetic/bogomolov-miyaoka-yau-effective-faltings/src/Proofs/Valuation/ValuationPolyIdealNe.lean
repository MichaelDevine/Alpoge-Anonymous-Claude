import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

private theorem ideal_ne_lem_11 {k F : Type} [Field k] [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) :
    Ideal.span {(⟨x, Algebra.subset_adjoin rfl⟩ : (Algebra.adjoin k {x}).toSubring)} ≠ ⊤ := by
  intro h
  rw [Ideal.span_singleton_eq_top] at h
  obtain ⟨⟨y, hy⟩, hxy⟩ := isUnit_iff_exists_inv.mp h
  have hy' : y ∈ Algebra.adjoin k {x} := hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨p, rfl⟩ := hy'
  have aux_sym_1515 : x * Polynomial.aeval x p = 1 := congrArg Subtype.val hxy
  have aux_sym_6647 : Polynomial.aeval x (Polynomial.X * p - 1) = 0 := by
    simp [aux_sym_1515]
  have hp := (transcendental_iff.mp hx) _ aux_sym_6647
  have hc := congrArg (fun q => Polynomial.coeff q 0) hp
  simp at hc

theorem aux_lem_21827 : auxDef_3611 := by
  intro _ h_step_30922 _ h_step_54658 k F _ _ _ _ x hx
  have aux_sym_6778 := (h_step_30922 k F x hx).1
  have hx0 : x ≠ 0 := by simpa using hx 0
  obtain ⟨V, h_step_1720, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _
    (ideal_ne_lem_11 aux_sym_6778)
  have hxV : x ∈ V.nonunits := hV ⟨_, Ideal.subset_span rfl, rfl⟩
  rw [ValuationSubring.mem_nonunits_iff] at hxV
  have h_step_52958 : x ∈ V := (V.valuation_le_one_iff x).mp hxV.le
  have h_step_48036 : x⁻¹ ∉ V := by
    intro h
    have h1 := (V.valuation_le_one_iff x⁻¹).mpr h
    rw [map_inv₀] at h1
    have hpos : 0 < V.valuation x := by
      rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
      exact hx0
    exact absurd hxV (not_lt.mpr ((inv_le_one₀ hpos).mp h1))
  let P : aux_sym_9762 k F :=
    { R := V
      alg_hom_fld_13 := fun c => h_step_1720 (Subalgebra.algebraMap_mem (Algebra.adjoin k {x}) c)
      ne_top := fun h => h_step_48036 (h ▸ ValuationSubring.mem_top _) }
  refine ⟨P, ?_⟩
  have h_step_26621 : P.aux_sym_61 x = (P.localRingDef_6 x : ℤ) := by
    simp only [aux_sym_9762.aux_sym_61]
    exact ite_eq_left_iff.mpr fun h => absurd h_step_52958 h
  rw [h_step_26621, Nat.cast_pos, Nat.pos_iff_ne_zero]
  intro hn
  apply h_step_48036
  have aux_sym_1561 : P.aux_decl_218 0 x⁻¹ := by
    right
    have : P.aux_sym_61 x⁻¹ = -(P.localRingDef_6 x⁻¹⁻¹ : ℤ) := by
      simp only [aux_sym_9762.aux_sym_61]
      exact ite_eq_right_iff.mpr fun h => absurd h h_step_48036
    rw [this, inv_inv, hn]
    simp
  exact (h_step_54658 k F P x⁻¹).mpr aux_sym_1561

end aux_sym_5167.AuxNs6291
