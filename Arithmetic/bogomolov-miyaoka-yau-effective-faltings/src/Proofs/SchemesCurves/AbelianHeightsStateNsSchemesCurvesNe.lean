import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace SchemesCurvesNs316
open CategoryTheory AlgebraicGeometry Module KaehlerDifferential

theorem schemes_curves_ne_zero_lem_20 {K : Type} [Field K] (W : ValuationSubring K) [IsDiscreteValuationRing W]
    {z a : K} (hz : z ∉ W) (ha : a ∈ W) (ha0 : a ≠ 0) :
    ∃ e p : ℕ, 0 < p ∧ z ^ e * a ^ p ≠ 0 ∧ z ^ e * a ^ p ∈ W ∧ (z ^ e * a ^ p)⁻¹ ∈ W := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  have hzi : z⁻¹ ∈ W := (W.mem_or_inv_mem z).resolve_left hz
  have h_step_hyp_21172 : z ≠ 0 := fun h => hz (h ▸ W.zero_mem)
  have h_ne_zero_hyp_308 : (⟨z⁻¹, hzi⟩ : W) ≠ 0 := fun h => h_step_hyp_21172 (inv_eq_zero.mp (congrArg Subtype.val h))
  have h_ne_zero_hyp_982 : (⟨a, ha⟩ : W) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  obtain ⟨p, u₁, h₁⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h_ne_zero_hyp_308 hϖ
  obtain ⟨e, tensorLiouvilleDef_56, h₂⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h_ne_zero_hyp_982 hϖ
  have hinv : ∀ u : Wˣ, (W.subtype (u : W))⁻¹ = W.subtype ((u⁻¹ : Wˣ) : W) :=
    fun u => (map_units_inv W.subtype u).symm
  have coeff_ne_zero_of_val_lem : ∀ u : Wˣ, W.subtype (u : W) ≠ 0 := fun u => (u.isUnit.map W.subtype).ne_zero
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exfalso
      apply hz
      have h1 : z⁻¹ = W.subtype (u₁ : W) := by
        have := congrArg W.subtype h₁
        simpa using this
      have h2 : z = W.subtype ((u₁⁻¹ : Wˣ) : W) := by rw [← hinv, ← h1, inv_inv]
      rw [h2]
      exact SetLike.coe_mem _
    · exact hp
  have coreArithmeticDef_2274 : (⟨a, ha⟩ : W) ^ p * (u₁ : W) ^ e = (⟨z⁻¹, hzi⟩ : W) ^ e * (tensorLiouvilleDef_56 : W) ^ p := by
    rw [h₁, h₂]
    ring
  have h_eq_hyp_2952 := congrArg W.subtype coreArithmeticDef_2274
  simp only [map_mul, map_pow] at h_eq_hyp_2952
  change a ^ p * W.subtype (u₁ : W) ^ e = z⁻¹ ^ e * W.subtype (tensorLiouvilleDef_56 : W) ^ p at h_eq_hyp_2952
  set v₁ := W.subtype (u₁ : W)
  set v₂ := W.subtype (tensorLiouvilleDef_56 : W)
  have hv1 : v₁ ≠ 0 := coeff_ne_zero_of_val_lem u₁
  have matrix_linear_eq_lem_4296 : v₂ ≠ 0 := coeff_ne_zero_of_val_lem tensorLiouvilleDef_56
  have key : z ^ e * a ^ p = v₂ ^ p * v₁⁻¹ ^ e := by
    calc z ^ e * a ^ p = z ^ e * a ^ p * (v₁ ^ e * (v₁ ^ e)⁻¹) := by
          rw [mul_inv_cancel₀ (pow_ne_zero _ hv1), mul_one]
      _ = z ^ e * (a ^ p * v₁ ^ e) * (v₁ ^ e)⁻¹ := by ring
      _ = z ^ e * ((z ^ e)⁻¹ * v₂ ^ p) * (v₁ ^ e)⁻¹ := by rw [h_eq_hyp_2952, inv_pow]
      _ = v₂ ^ p * v₁⁻¹ ^ e := by
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h_step_hyp_21172), one_mul, inv_pow]
  have m1 : v₁⁻¹ ∈ W := by rw [hinv]; exact SetLike.coe_mem _
  have log_sum_prod_exists_lem : v₂⁻¹ ∈ W := by rw [hinv]; exact SetLike.coe_mem _
  have n1 : v₁ ∈ W := SetLike.coe_mem _
  have polynomial_rings_not_lem_24 : v₂ ∈ W := SetLike.coe_mem _
  refine ⟨e, p, hp, ?_, ?_, ?_⟩
  · rw [key]
    exact mul_ne_zero (pow_ne_zero _ matrix_linear_eq_lem_4296) (pow_ne_zero _ (inv_ne_zero hv1))
  · rw [key]
    exact mul_mem (pow_mem polynomial_rings_not_lem_24 _) (pow_mem m1 _)
  · rw [key, mul_inv, inv_pow, inv_inv, ← inv_pow]
    exact mul_mem (pow_mem log_sum_prod_exists_lem _) (pow_mem n1 _)

end SchemesCurvesNs316

theorem SchemesCurvesNs316 : IsCoreArithmeticEqPred556 := by
  intro g F _ _ C t c hc hgen y
  obtain ⟨h_mem_hyp_1504, e, he⟩ := g.val_fld_5968 F C
  obtain ⟨hff, -⟩ := g.words' F C
  have mem : ∀ z x, x ∈ localRing z ↔ x ∈ (e z).1 := fun z x => by
    rw [← (he z).1]
    rfl
  obtain ⟨hfin, -, hbij⟩ := g.val_fld_3932 F C.field h_mem_hyp_1504
  have hsep : IsDerivCoeffExistsPred2 F t := by
    have : FiniteDimensional (IntermediateField.adjoin F {t}) C.field := hfin t hc.1
    exact ⟨hc.1, inferInstance⟩
  have hbot : C.forms ≠ ⊥ := by
    intro h
    have h' : C.genus = 0 := by
      unfold SmoothCurve.genus
      rw [h]
      exact finrank_bot _ _
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨f, rfl⟩ := (hbij t hsep).2 w
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    exact hw0 (zero_smul _ _)
  have hreg : ∀ z, f / c z ∈ (e z).1 := fun z => by
    rw [← mem]
    exact ((hc.2 z).2 f).mp (Submodule.mem_iInf _ |>.mp hw z)
  by_cases hW : (e y).1 = ⊤
  · refine ⟨1, one_pos, f, fun z => by rw [pow_one, mem]; exact hreg z, ?_⟩
    refine ⟨div_ne_zero core_arithmetic_eq_zero_lem_46 (pow_ne_zero _ (hc.2 y).1), ?_, ?_⟩
    all_goals rw [mem, hW]; exact ValuationSubring.mem_top _
  · have : IsDiscreteValuationRing (e y).1 :=
      ((g.val_fld_6026 F C.field h_mem_hyp_1504).2.2.2 (e y).1 (e y).2).1 hW |>.1
    obtain ⟨submoduleDef_176, h_eq_hyp_7932, h_step_hyp_37254⟩ := g.val_fld_1790 F C.field h_mem_hyp_1504 hff (e y).1 (e y).2 hW
    have hc0 := (hc.2 y).1
    obtain ⟨e₀, p, hp, coeff_ne_zero_of_val_lem, hmem, hinv⟩ := SchemesCurvesNs316.schemes_curves_ne_zero_lem_20 (e y).1 h_eq_hyp_7932 (hreg y)
      (div_ne_zero core_arithmetic_eq_zero_lem_46 hc0)
    have hs : ∀ z, submoduleDef_176 ^ e₀ * f ^ p / c z ^ p = submoduleDef_176 ^ e₀ * (f / c z) ^ p := fun z => by
      rw [div_pow, mul_div_assoc]
    refine ⟨p, hp, submoduleDef_176 ^ e₀ * f ^ p, fun z => ?_, ?_⟩
    · rw [hs, mem]
      by_cases hzy : z = y
      · subst hzy
        exact hmem
      · have hne' : (e z).1 ≠ (e y).1 := fun h => hzy (e.injective (Subtype.ext h))
        exact mul_mem (pow_mem (h_step_hyp_37254 _ hne' (e z).2) _) (pow_mem (hreg z) _)
    · rw [hs]
      exact ⟨coeff_ne_zero_of_val_lem, (mem y _).mpr hmem, (mem y _).mpr hinv⟩

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
