import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

theorem schemes_curves_eq_lem_3270 : IsSchemesCurvesEqPred376 := by
  intro hk A B K _ _ _ _ δ φ hft h_step_hyp_55254 hb hinj W hW
  obtain ⟨n, u, hu, h_mem_hyp_2074⟩ := hk.val_fld_1264 A B δ hft h_step_hyp_55254
  have hex : ∃ l, φ (δ (u l)) ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨b, hb⟩ := hb
    have hm : δ b ∈ Ideal.span (Set.range fun l => δ (u l)) := by
      rw [h_mem_hyp_2074]; exact Ideal.subset_span ⟨b, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 hm
    apply hb
    rw [← hc, map_sum]
    simp [h]
  obtain ⟨convexMeasureDef_642, h_ne_zero_hyp_608⟩ := hex
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ
    (fun j => W.valuation (φ (δ (u j)))) ⟨convexMeasureDef_642, Finset.mem_univ _⟩
  have coeff_ne_zero_of_val_lem : φ (δ (u l)) ≠ 0 := by
    intro h0
    have h1 := hl convexMeasureDef_642 (Finset.mem_univ _)
    rw [h0, map_zero] at h1
    exact h_ne_zero_hyp_608 ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))
  have h_eq_hyp_4880 : ∀ j, φ (δ (u j)) / φ (δ (u l)) ∈ W := by
    intro j
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    have hpos : W.valuation (φ (δ (u l))) ≠ 0 := (Valuation.ne_zero_iff _).2 coeff_ne_zero_of_val_lem
    rw [div_le_one₀ (zero_lt_iff.2 hpos)]
    exact hl j (Finset.mem_univ _)
  refine ⟨u l, ?_, coeff_ne_zero_of_val_lem, ?_⟩
  · intro h0
    apply coeff_ne_zero_of_val_lem
    have h2 : u l = 0 := hinj (by rw [h0, map_zero])
    rw [h2, map_zero, map_zero]
  · have hmem : u l ∈ Ideal.span (Set.range fun j => δ (u j)) := by
      rw [h_mem_hyp_2074]; exact hu l
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 hmem
    have hsum : φ (u l) = ∑ j, φ (c j) * φ (δ (u j)) := by
      rw [← hc, map_sum]; simp only [smul_eq_mul, map_mul]
    rw [hsum, Finset.sum_div]
    refine sum_mem (fun j _ => ?_)
    rw [mul_div_assoc]
    exact W.mul_mem _ _ (hW _) (h_eq_hyp_4880 j)

end Arithmetic2.Parshin.Scheme
