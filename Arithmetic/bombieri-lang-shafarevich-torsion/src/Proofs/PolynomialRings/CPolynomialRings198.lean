import Proofs.PolynomialRings.CPolynomialRingsEq
import Proofs.ArtinGalois.EffectiveFormMvpolyPolyEq
import Proofs.PolynomialRings.MatrixLinearNs2768ArtinGaloisStruct2

set_option autoImplicit false
noncomputable section
open MvPolynomial SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm ProjectiveVarieties.E ProjectiveVarieties.B
open Filter hiding map

namespace ProjectiveVarieties.C

theorem polynomial_rings_prop_lem_198 : PolynomialRingsStruct340 → IsPolynomialRingsExistsPred294 → IsAbelianHeightsLtPred36 → IsPrimeIffPred8 → ValAbsStruct12 → AbelianHeightsStruct90 → IsAbelianHeightsEventuallyPred → IsAbelianHeightsExistsPred66 →
    E.CompleteVarieties IsAbelianHeightsExistsPred282 := by
  rintro o fb subsetLogPrice ii cc matrix_linear_le_lem_368 bi matrix_linear_iff_lem_120 ⟨s, N, n, d, a, b, e, T, G, y, g⟩
  by_cases h1 : ∀ k, IsProdExistsPred14 (N - (n + 1)) d k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h1
    exact ⟨k, fun _ _ _ h => (hk (h k le_rfl)).elim⟩
  by_cases h2 : ∀ k, IsTotDegExistsPred2 k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h2
    exact ⟨k, fun _ _ _ _ h => (hk h).elim⟩
  by_cases h3 : (0 < a ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧ IsDerivSumExistsPred2 n d a e G ∧ IsAbelianHeightsEqPred1146 (artinGaloisDef_934 y) (N - (n + 1)) e G
  swap
  · exact ⟨0, fun _ p q _ _ r t => (h3 ⟨p, q, r, t⟩).elim⟩
  obtain ⟨⟨a0, hN⟩, hG, gt, rc⟩ := h3
  have matrix_linear_le_lem_2338 := (o.polynomial_rings_iff_of_mvpoly_poly_lem_10 N d ℂ _ G hG _).2 h1
  have pr := (ii N d ℂ _ G hG _ matrix_linear_le_lem_2338).2 h2
  have fa : IsMatrixLinearExistsPred82 n d 0 0 G := ⟨hG, matrix_linear_le_lem_2338, 0, (o.val_fld_4548 N d ℂ _ G hG n 0 0 0 hN matrix_linear_le_lem_2338).1 ⟨fun _ _ => 1,
    fun _ _ => by simpa using isHomogeneous_one (Fin N) ℂ, fun x _ => ⟨⟨⟨n, hN⟩, Fin.elim0, by simp⟩,
      fun _ _ _ _ _ _ => by simp⟩⟩⟩
  obtain ⟨K, _, _, _, z, rfl, top⟩ := SmoothHypersurfaces.EffectiveForm.ArtinGaloisNs714.gen y
  have sub : ∀ O : Set K, 0 ∈ O → (∀ i, z i ∈ O) → artinGaloisDef_934 (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' O := fun O convexMeasureDef_642 l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, convexMeasureDef_642, map_zero _⟩, ⟨z i, l i, rfl⟩]
  obtain ⟨G₀, rfl, hG₀⟩ := MatrixLinearNs2768.ideal_prime_eq_zero_lem (algebraMap K ℂ) G
    (fun j α => Set.image_subset_range _ _ (sub Set.univ trivial (fun _ => trivial) ((rc.1 j).2 α))) hG
  obtain ⟨φ, hφ⟩ := MatrixLinearNs2768.lift (K := K)
  have f₀ := MatrixLinearNs2768.lin_indep_exists_lem o.val_fld_6188 _ G₀ hG₀ fa
  obtain ⟨R, _, _, x, g₀, t₀, ge⟩ := o.val_fld_1260 N n d K _ G₀ f₀ (MatrixLinearNs2768.card_abs_prod_le_lem o.field o.gen φ _ (by rwa [MatrixLinearNs2768.matrix_det_ne_zero_of_lin_indep_lem_4, hφ]))
  obtain ⟨pt, -, -, ex⟩ := o.val_fld_4734 N d K R _ G₀ x hG₀ g₀
  obtain ⟨R₁, _, _, j₁, l₁⟩ := (ex _ (algebraMap K (AlgebraicClosure K))).1
  obtain ⟨R₂, _, _, j₂, l₂⟩ := (ex ℂ (algebraMap K ℂ)).1
  obtain ⟨g₂, -, q₂⟩ := (ex ℂ _).2 R₂ j₂ ge l₂
  obtain ⟨w, hw⟩ := MatrixLinearNs2768.ArtinGaloisStruct2 (l₂.2.2.trans t₀)
  obtain ⟨D, hD⟩ := (o.matrixLinearDef_1116 ℂ R₂ (o.val_fld_4734 N d ℂ R₂ _ _ _ hG g₂).2.1 (Fin n) w hw).1.exists
  obtain ⟨p, m, τ, π, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792⟩ := fb N n d K R R₁ _ _ z G₀ x j₁ top f₀ pt t₀ ge
    (q₂.1 (subsetLogPrice N n d ℂ R₂ _ _ _ w D fa g₂ hD a e a0 gt)) l₁
  have c1 := cc _ K p m z τ π top core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 fun O hO => by
    have h := core_arithmetic_le_lem_3792 O hO
    rwa [show {u | (∀ i, z i ∈ O) ∧ IsPolynomialRingsExistsPred106 (N - (n + 1)) O G₀ → O.valuation u = 1} =
      {u | (∀ i, z i ∈ O) → O.valuation u = 1} from Set.ext fun u => ⟨fun k l => k ⟨l,
        (matrix_linear_iff_lem_120.1 N _ e K ℂ _ _ G₀).2 O _ (sub O O.zero_mem l) rc⟩, fun k l => k l.1⟩] at h
  have c2 := bi N n d p _ K R₁ _ φ z τ (complexAnalyticDef_134 _ G₀) _ top (fun j => (hG₀ j).map _) ((ex _ _).2 R₁ j₁ ge l₁).1 (l₁.2.2.trans t₀) core_arithmetic_le_lem_3670
  rw [MatrixLinearNs2768.matrix_det_ne_zero_of_lin_indep_lem_4, ← Function.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, hφ] at c2
  obtain ⟨k, ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, linear_recurrence_eq_lem_320⟩ := ((c1.and c2).and (eventually_ge_atTop p)).exists
  exact ⟨k, fun E _ _ _ _ _ _ => ⟨p, linear_recurrence_eq_lem_320, _, (matrix_linear_le_lem_368 _ K ℂ _ E k p z _).2 ⟨τ, rfl, linear_recurrence_eq_lem_486 E⟩, linear_recurrence_eq_lem_500⟩⟩

end ProjectiveVarieties.C
