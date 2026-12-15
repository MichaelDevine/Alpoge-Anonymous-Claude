module
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct38

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry NumberField SchemesCurvesNs610

variable {k : Type} [Field k] [NumberField k] (V : SchemesCurvesNs610 k)

private theorem schemes_curves_eq_lem_3368 (θ : 𝓞 k) :
    V.schemesCurvesDef_318 θ ⟨1, by omega⟩ = algebraMap k V.K (θ : k) := by
  simp [schemesCurvesDef_318, schemesCurvesDef_662, div_self (V.core_arithmetic_ne_zero_lem_780 0)]

private theorem schemes_curves_prop_lem_836 (θ : 𝓞 k) (i : Fin (V.M + 1)) :
    V.schemesCurvesDef_318 θ ⟨2 * i.val, by have := i.isLt; omega⟩ = V.coord i / V.coord 0 := by
  have h₁ : (⟨2 * i.val / 2, by have := i.isLt; omega⟩ : Fin (V.M + 1)) = i :=
    Fin.ext (by simp)
  have h₂ : 2 * i.val % 2 = 0 := by omega
  simp only [schemesCurvesDef_318, schemesCurvesDef_662, h₁, h₂, pow_zero, mul_one]

private theorem schemes_curves_mem_lem_22 (θ : 𝓞 k)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) (c : k) :
    algebraMap k V.K c ∈ IntermediateField.adjoin ℚ (Set.range (V.schemesCurvesDef_318 θ)) := by
  let f : k →ₐ[ℚ] V.K := (algebraMap k V.K).toRatAlgHom
  have hθ : f (θ : k) ∈ IntermediateField.adjoin ℚ (Set.range (V.schemesCurvesDef_318 θ)) := by
    have : f (θ : k) = V.schemesCurvesDef_318 θ ⟨1, by omega⟩ := (schemes_curves_eq_lem_3368 V θ).symm
    rw [this]
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have hc : f c ∈ (IntermediateField.adjoin ℚ {(θ : k)}).map f := by
    refine ⟨c, ?_, rfl⟩
    rw [hgen]
    exact IntermediateField.mem_top
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hc
  exact IntermediateField.adjoin_simple_le_iff.mpr hθ hc

private theorem schemes_curves_mem_lem_244 (θ : 𝓞 k)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) (b : Fin (V.M + 1)) {z : V.K}
    (hz : z ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b)) :
    z ∈ IntermediateField.adjoin ℚ (Set.range (V.schemesCurvesDef_318 θ)) := by
  set L := IntermediateField.adjoin ℚ (Set.range (V.schemesCurvesDef_318 θ))
  have hmem : ∀ i : Fin (V.M + 1), V.coord i / V.coord 0 ∈ L := fun i => by
    rw [← schemes_curves_prop_lem_836 V θ i]
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    beta_reduce
    have h : V.coord i / V.coord b = (V.coord i / V.coord 0) / (V.coord b / V.coord 0) := by
      rw [div_div_div_cancel_right₀ (V.core_arithmetic_ne_zero_lem_780 0)]
    rw [h]
    exact L.div_mem (hmem i) (hmem b)
  | algebraMap c => exact schemes_curves_mem_lem_22 V θ hgen c
  | add x y _ _ hx hy => exact L.add_mem hx hy
  | mul x y _ _ hx hy => exact L.mul_mem hx hy

omit [NumberField k] in
private theorem schemes_curves_mem_lem_60 (b : Fin (V.M + 1))
    [Nonempty (V.artin_galois_eq_lem_7100 b).1] (s : Γ(V.X, (V.artin_galois_eq_lem_7100 b).1)) :
    V.X.germToFunctionField (V.artin_galois_eq_lem_7100 b).1 s ∈
      Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b) := by
  rw [← V.prop_fld_1564 b]
  intro x hx
  exact ⟨V.X.presheaf.germ (V.artin_galois_eq_lem_7100 b).1 x hx s,
    Scheme.algebraMap_germ_eq_germToFunctionField V.X hx s⟩

theorem schemes_curves_eq_lem_1646 : SchemesCurvesStruct232 := by
  intro k _ _ V θ _ hgen
  obtain ⟨b, hb⟩ := V.prop_fld_1276 (Nonempty.some inferInstance)
  have : Nonempty (V.artin_galois_eq_lem_7100 b).1 := ⟨⟨_, hb⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen V.X (V.artin_galois_eq_lem_7100 b).1 (V.artin_galois_eq_lem_7100 b).2
  have h_step_hyp_7254 : ∀ s : Γ(V.X, (V.artin_galois_eq_lem_7100 b).1),
      algebraMap Γ(V.X, (V.artin_galois_eq_lem_7100 b).1) V.K s ∈
        IntermediateField.adjoin ℚ (Set.range (V.schemesCurvesDef_318 θ)) := fun s =>
    schemes_curves_mem_lem_244 V θ hgen b (schemes_curves_mem_lem_60 V b s)
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors Γ(V.X, (V.artin_galois_eq_lem_7100 b).1)) y
  show IsLocalization.mk' V.K a s ∈ _
  rw [IsFractionRing.mk'_eq_div]
  exact IntermediateField.div_mem _ (h_step_hyp_7254 a) (h_step_hyp_7254 s)

end Arithmetic2.V.SchemeSetting
