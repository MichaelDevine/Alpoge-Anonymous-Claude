import Proofs.CombinatoricsGraph.EffectiveFormPolynomialRingsEq
noncomputable section
namespace Arithmetic2.EffectiveForm
open V.SchemeSetting SearchHeights Encodable CombinatoricsGraphNs536

theorem core_arithmetic_eq_lem_21288 : IsArtinGaloisEqPred636 := by
  intro _T S L IsCoreArithmeticLePred128 D Γ R hR
  obtain ⟨G, tendstoDef_4, IsCoreArithmeticLePred128⟩ := IsCoreArithmeticLePred128
  obtain ⟨W, convexMeasureDef_648, hL⟩ := L
  obtain ⟨B, artinGaloisDef_92, coreArithmeticDef_2210, hB⟩ := convexMeasureDef_648
  have hT : PolynomialRingsNs1346 (Γ.abelian_heights_le_lem_14 fun _ => Unit) fun _ x => x.2 () := (D.var (Γ := Γ) fun _ => Unit).core_arithmetic_exists_lem_24 (Hom.core_arithmetic_eq_lem_114 (Γ.abelian_heights_le_lem_14 fun _ => Unit)) fun _ => ()
  obtain ⟨c, prod_eq_of_matrix_sum_lem, hc⟩ := hR _ (Hom.polynomialRingsDef_836 Γ fun _ => Unit) _ hT
  refine ⟨fun π => B (G (c π)), (ArtinGaloisNs2378.polynomial_rings_le_of_computable_lem artinGaloisDef_92).comp (tendstoDef_4.comp prod_eq_of_matrix_sum_lem), fun π x h_card_hyp_132 => ?_⟩
  obtain ⟨R', ⟨E, v, hE, hRE⟩, hR'⟩ := hc π
  obtain ⟨y, hy⟩ := Γ.ex π x
  let w : ℕ → Option ℕ := fun i => match v i with
    | none => none
    | some (Sum.inl _) => some (i + 1)
    | some (Sum.inr _) => some 0
  obtain ⟨E', h_exp_le_hyp_114, hO⟩ := IsCoreArithmeticLePred128.order ℕ (fun z => IsLinearRecurrenceExistsPred2 E fun i => (w i).elim 0 z) (fun k => min k (c π)) (c π)
    ⟨E, w, hE, fun _ => Iff.rfl⟩ fun k => min_le_right k (c π)
  let x' : ℕ → ℂ := fun k => match v k with
    | some (Sum.inl u) => y u
    | _ => 0
  have key : ∀ t, R π x t ↔ IsLinearRecurrenceExistsPred2 E' (computable_eq_lem_6 t x') := by
    intro t
    refine (hR' (x, fun _ => t) (Sum.elim y fun _ => t) ⟨by rw [Sum.elim_comp_inl]; exact hy, by
      rw [Sum.elim_comp_inr]⟩).trans ?_
    rw [hRE, ← hO]
    refine combinatorics_graph_iff_lem_130 S fun i hi => ?_
    rcases h_eq_hyp_7176 : v i with _ | u | u
    · simp [w, h_eq_hyp_7176]
    · have h1 : min (i + 1) (c π) = i + 1 := min_eq_left (by omega)
      simp [w, x', h_eq_hyp_7176, h1, polynomial_rings_eq_zero_lem_100]
    · simp [w, h_eq_hyp_7176, polynomial_rings_eq_lem_6916]
  obtain ⟨p, hp, coeff_ne_zero_of_val_lem, h_mem_hyp_3830⟩ := hL E' x'
  have h_step_hyp_24618 : encode p ≤ B (G (c π)) := hp.trans ((hB _ : W _ ≤ B _).trans (coreArithmeticDef_2210 h_exp_le_hyp_114))
  obtain ⟨hfin, hcard⟩ := ncard_abs_eq_zero_lem_16 S p x' coeff_ne_zero_of_val_lem
  rcases h_mem_hyp_3830 with h1 | h1
  · have hsub : {t | R π x t} ⊆ {t | p.val (computable_eq_lem_6 t x') = 0} := fun t ht => h1 t ((key t).1 ht)
    exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans (hcard.trans h_step_hyp_24618)⟩
  · have hsub : {t | R π x t}ᶜ ⊆ {t | p.val (computable_eq_lem_6 t x') = 0} := fun t ht => h1 t fun h => ht ((key t).2 h)
    exact absurd (by simpa using h_card_hyp_132.union (hfin.subset hsub).countable) not_countable_complex

end Arithmetic2.EffectiveForm
