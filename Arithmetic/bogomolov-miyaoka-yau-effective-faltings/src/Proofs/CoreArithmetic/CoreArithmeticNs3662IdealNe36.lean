import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

private theorem ideal_ne_lem_36 {k F : Type} [Field k] [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) :
    Ideal.span {(⟨x, Algebra.subset_adjoin rfl⟩ : (Algebra.adjoin k {x}).toSubring)} ≠ ⊤ := by
  intro h
  rw [Ideal.span_singleton_eq_top] at h
  obtain ⟨⟨y, hy⟩, hxy⟩ := isUnit_iff_exists_inv.mp h
  have hy' : y ∈ Algebra.adjoin k {x} := hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨p, rfl⟩ := hy'
  have zmodDef_48 : x * Polynomial.aeval x p = 1 := congrArg Subtype.val hxy
  have witt_subspace_eq_zero_lem_174 : Polynomial.aeval x (Polynomial.X * p - 1) = 0 := by
    simp [zmodDef_48]
  have hp := (transcendental_iff.mp hx) _ witt_subspace_eq_zero_lem_174
  have hc := congrArg (fun q => Polynomial.coeff q 0) hp
  simp at hc

theorem core_arithmetic_eq_lem_16828 : IsArtinGaloisEqPred590 := by
  intro _ h_step_hyp_35068 _ h_step_hyp_61766 k F _ _ _ _ x hx
  have matrix_linear_mem_lem_1702 := (h_step_hyp_35068 k F x hx).1
  have hx0 : x ≠ 0 := by simpa using hx 0
  obtain ⟨V, h_step_hyp_1986, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _
    (ideal_ne_lem_36 matrix_linear_mem_lem_1702)
  have hxV : x ∈ V.nonunits := hV ⟨_, Ideal.subset_span rfl, rfl⟩
  rw [ValuationSubring.mem_nonunits_iff] at hxV
  have h_step_hyp_59856 : x ∈ V := (V.valuation_le_one_iff x).mp hxV.le
  have h_step_hyp_54252 : x⁻¹ ∉ V := by
    intro h
    have h1 := (V.valuation_le_one_iff x⁻¹).mpr h
    rw [map_inv₀] at h1
    have hpos : 0 < V.valuation x := by
      rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
      exact hx0
    exact absurd hxV (not_lt.mpr ((inv_le_one₀ hpos).mp h1))
  let P : Place k F :=
    { R := V
      prop_fld_770 := fun c => h_step_hyp_1986 (Subalgebra.algebraMap_mem (Algebra.adjoin k {x}) c)
      ne_top := fun h => h_step_hyp_54252 (h ▸ ValuationSubring.mem_top _) }
  refine ⟨P, ?_⟩
  have h_step_hyp_30152 : P.nat_deg_exists_lem x = (P.IsIdealAbsExistsPred6 x : ℤ) := by
    simp only [Place.nat_deg_exists_lem]
    exact ite_eq_left_iff.mpr fun h => absurd h_step_hyp_59856 h
  rw [h_step_hyp_30152, Nat.cast_pos, Nat.pos_iff_ne_zero]
  intro hn
  apply h_step_hyp_54252
  have IsSumExistsPred28 : P.suppSumProdDef 0 x⁻¹ := by
    right
    have : P.nat_deg_exists_lem x⁻¹ = -(P.IsIdealAbsExistsPred6 x⁻¹⁻¹ : ℤ) := by
      simp only [Place.nat_deg_exists_lem]
      exact ite_eq_right_iff.mpr fun h => absurd h h_step_hyp_54252
    rw [this, inv_inv, hn]
    simp
  exact (h_step_hyp_61766 k F P x⁻¹).mpr IsSumExistsPred28

end Arithmetic2.CoreArithmeticNs3662
