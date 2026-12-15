import Proofs.PolynomialRings.EffectiveFormPolynomialRingsEqPart14
noncomputable section
namespace Arithmetic2.EffectiveForm
open V.SchemeSetting SearchHeights Encodable PolynomialRingsNs700

theorem polynomial_rings_eq_lem_2530 : IsArtinGaloisEqPred1078 := by
  intro _T S L IsCoreArithmeticLePred128 h_step_hyp_58908 h_step_hyp_3216 P _ V κ a R hκ hR
  obtain ⟨G, tendstoDef_4, IsCoreArithmeticLePred128⟩ := IsCoreArithmeticLePred128
  obtain ⟨W, convexMeasureDef_648, hL⟩ := L
  obtain ⟨B, artinGaloisDef_92, coreArithmeticDef_2210, hB⟩ := convexMeasureDef_648
  obtain ⟨c, prod_eq_of_matrix_sum_lem, hc⟩ := hR
  have mkPlacedTensor := hκ.2
  have matrix_linear_le_lem_412 := ArtinGaloisNs2378.polynomial_rings_le_of_computable_lem artinGaloisDef_92
  refine ⟨fun π => 2 * B (G (G (G (c π + G (Nat.card (κ π) + G (2 * encode polynomialRingsDef_934)) + G (2 * encode polynomialRingsDef_934) + 3))
    + Nat.card (κ π))), by fun_prop, fun π y v hy h_card_hyp_132 => ?_⟩
  have := hκ.1 π
  obtain ⟨R', hd, hR'⟩ := hc π
  have h_le_hyp_2508 : ∀ y' : V π → ℂ, R π y' ↔ R' (Sum.elim Empty.elim y') := fun y' =>
    hR' (PUnit.unit, y') (Sum.elim Empty.elim y') ⟨trivial, by rw [Sum.elim_comp_inr]⟩
  have hA : PolynomialRingsNs194 (c π) fun z : Option (κ π) ⊕ V π → ℂ => R π (z ∘ Sum.inr) := by
    refine PolynomialRingsNs194.congr' (PolynomialRingsNs194.core_arithmetic_eq_lem_22754 hd (Sum.elim Empty.elim Sum.inr : Empty ⊕ V π → Option (κ π) ⊕ V π)) fun z => ?_
    rw [h_le_hyp_2508]
    have : (Sum.elim Empty.elim (z ∘ Sum.inr) : Empty ⊕ V π → ℂ) = z ∘ Sum.elim Empty.elim Sum.inr :=
      funext fun o => by rcases o with e | u; exact e.elim; rfl
    rw [this]
  have h_zmod_eq_hyp_14 : PolynomialRingsNs194 (G (Nat.card (κ π) + G (2 * encode polynomialRingsDef_934)))
      fun z : Option (κ π) ⊕ V π → ℂ => ∀ k, z (Sum.inr (a π k)) = z (Sum.inl (some k)) :=
    IsCoreArithmeticLePred128.all _ (κ π) (fun k z => z (Sum.inr (a π k)) = z (Sum.inl (some k))) _ (by omega)
      fun k => PolynomialRingsNs194.mono' (polynomial_rings_eq_lem_5092 S IsCoreArithmeticLePred128 _ _) (by omega)
  have hV : PolynomialRingsNs194 (G (2 * encode polynomialRingsDef_934)) fun z : Option (κ π) ⊕ V π → ℂ => z (Sum.inr v) = z (Sum.inl none) :=
    polynomial_rings_eq_lem_5092 S IsCoreArithmeticLePred128 _ _
  let PolynomialRingsNs1156 : Fin 3 → (Option (κ π) ⊕ V π → ℂ) → Prop := ![fun z => R π (z ∘ Sum.inr),
    fun z => ∀ k, z (Sum.inr (a π k)) = z (Sum.inl (some k)), fun z => z (Sum.inr v) = z (Sum.inl none)]
  have h3 := IsCoreArithmeticLePred128.all _ (Fin 3) PolynomialRingsNs1156 (c π + G (Nat.card (κ π) + G (2 * encode polynomialRingsDef_934)) + G (2 * encode polynomialRingsDef_934) + 3)
    (by simp) fun j => by
      fin_cases j
      · exact PolynomialRingsNs194.mono' hA (by omega)
      · exact PolynomialRingsNs194.mono' h_zmod_eq_hyp_14 (by omega)
      · exact PolynomialRingsNs194.mono' hV (by omega)
  have hQ := IsCoreArithmeticLePred128.ex (Option (κ π)) (V π) (fun z => ∀ j, PolynomialRingsNs1156 j z) _ h3
  let enum : κ π ≃ Fin (Nat.card (κ π)) := Finite.equivFin (κ π)
  let e : Option (κ π) → ℕ := fun o => o.elim 0 fun k => (enum k : ℕ) + 1
  obtain ⟨E', h_exp_le_hyp_114, hO⟩ := IsCoreArithmeticLePred128.order (Option (κ π)) _ e (G (G (c π + G (Nat.card (κ π) + G (2 * encode polynomialRingsDef_934)) + G (2 * encode polynomialRingsDef_934) + 3)) + Nat.card (κ π))
    (PolynomialRingsNs194.mono' hQ (Nat.le_add_right _ (Nat.card (κ π))))
    fun o => by rcases o with _ | k <;> simp [e]; have := (enum k).2; omega
  let x' : ℕ → ℂ := fun k => if h : k < Nat.card (κ π) then y (a π (enum.symm ⟨k, h⟩)) else 0
  have hce : ∀ t, computable_eq_lem_6 t x' ∘ e = fun o => o.elim t (y ∘ a π) := fun t => funext fun o => by
    rcases o with _ | k
    · rfl
    · simp [e, x', polynomial_rings_eq_zero_lem_100]
  have key : ∀ t, (∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t) ↔ IsLinearRecurrenceExistsPred2 E' (computable_eq_lem_6 t x') := by
    intro t
    rw [← hO, hce]
    constructor
    · rintro ⟨y', h1, h2, h3⟩
      refine ⟨y', fun j => ?_⟩
      fin_cases j
      · exact h1
      · exact fun k => congrFun h2 k
      · exact h3
    · rintro ⟨y', h⟩
      exact ⟨y', h 0, funext fun k => h 1 k, h 2⟩
  obtain ⟨p, hp, coeff_ne_zero_of_val_lem, h_mem_hyp_3830⟩ := hL E' x'
  have h_step_hyp_24618 : encode p ≤ B (G (G (G (c π + G (Nat.card (κ π) + G (2 * encode polynomialRingsDef_934)) + G (2 * encode polynomialRingsDef_934) + 3))
      + Nat.card (κ π))) := hp.trans ((hB _ : W _ ≤ B _).trans (coreArithmeticDef_2210 h_exp_le_hyp_114))
  obtain ⟨hfin, -⟩ := ncard_abs_eq_zero_lem_16 S p x' coeff_ne_zero_of_val_lem
  rcases h_mem_hyp_3830 with h1 | h1
  · let v₀ : ℕ → Option (Option (κ π)) := computable_eq_lem_6 (some none) fun k =>
      if h : k < Nat.card (κ π) then some (some (enum.symm ⟨k, h⟩)) else none
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ t : ℂ, MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π))
        (SearchProcedure.val (fun i => (v₀ i).elim 0 (MvPolynomial.X : Option (κ π) → MvPolynomial (Option (κ π)) ℤ)) p) =
          p.val (computable_eq_lem_6 t x') := by
      intro t
      rw [show ∀ q : MvPolynomial (Option (κ π)) ℤ, MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π)) q =
        (MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π))).toRingHom q from fun _ => rfl, artin_galois_eq_lem_8756]
      congr 1
      funext i
      rcases i with _ | k
      · simp [v₀, polynomial_rings_eq_lem_6916]
      · simp only [Function.comp, v₀, x', polynomial_rings_eq_zero_lem_100]
        split_ifs <;> simp
    refine ⟨_, (S.linear_recurrence_exists_of_abs_lem _ p v₀).trans (by beta_reduce; omega), ?_, ?_⟩
    · rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
      exact h1 _ ((key _).1 ⟨y, hy, rfl, rfl⟩)
    · obtain ⟨t, ht⟩ := coeff_ne_zero_of_val_lem
      exact ⟨t, by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact ht⟩
  · have hsub : {t | ∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t}ᶜ ⊆ {t | p.val (computable_eq_lem_6 t x') = 0} :=
      fun t ht => h1 t fun h => ht ((key t).2 h)
    exact absurd (by simpa using h_card_hyp_132.union (hfin.subset hsub).countable) not_countable_complex

end Arithmetic2.EffectiveForm
