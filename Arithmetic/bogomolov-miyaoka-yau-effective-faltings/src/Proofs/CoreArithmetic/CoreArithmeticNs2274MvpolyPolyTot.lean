import Proofs.PolynomialRings.CoreArithmeticNs2274PolynomialRingsEq
noncomputable section
namespace Arithmetic2.EffectiveForm.CoreArithmeticNs2274
open CoreArithmeticNs3662

def mvpoly_poly_tot_deg_le_lem_236 (g n : ℕ) : ℕ := g + 1 + (n + 1) ^ 2

theorem core_arithmetic_iff_lem_852 (L : LinearRecurrenceNs64) (fd : IsMatrixLinearEqPred118) (rep : CoreArithmeticNs42) {C : ArtinGaloisNs1732} {n g : ℕ} (hn : C.PolynomialRingsLemmasNs n)
    (hg : genus ℂ C.K ≤ g) (u : C.K) :
    (∃ P : Place ℂ C.K, ∀ Q, Q.suppSumProdDef 1 u ↔ Q = P) ↔ Z u u ∧ ∀ y, C.linearRecurrenceDef (mvpoly_poly_tot_deg_le_lem_236 g n) y ≠ 0 →
      Z u (C.linearRecurrenceDef (mvpoly_poly_tot_deg_le_lem_236 g n) y) → ¬Z u (C.linearRecurrenceDef (mvpoly_poly_tot_deg_le_lem_236 g n) y)⁻¹ ∧
        ∀ a : ℂ, a ≠ 0 → ¬Z u (C.linearRecurrenceDef (mvpoly_poly_tot_deg_le_lem_236 g n) y - algebraMap ℂ C.K a) := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨⟨P, (hP P).2 rfl, (hP P).2 rfl⟩, fun y hy ⟨Q, h_step_hyp_42156, hQf⟩ => ⟨?_, ?_⟩⟩
    · rintro ⟨Q', h_step_hyp_59834, h_step_hyp_13848⟩
      have e : Q' = Q := ((hP Q').1 h_step_hyp_59834).trans ((hP Q).1 h_step_hyp_42156).symm
      rw [e] at h_step_hyp_13848
      rw [artin_galois_iff_lem_16 Q hy] at hQf
      rw [artin_galois_iff_lem_16 Q (inv_ne_zero hy), artin_galois_eq_lem_9850 L Q hy] at h_step_hyp_13848
      omega
    · rintro a ha ⟨Q', h_step_hyp_59834, h_step_hyp_13848⟩
      have e : Q' = Q := ((hP Q').1 h_step_hyp_59834).trans ((hP Q).1 h_step_hyp_42156).symm
      rw [e] at h_step_hyp_13848
      have := matrix_linear_eq_lem_4472 L Q hQf h_step_hyp_13848
      rw [sub_sub_cancel] at this
      exact matrix_linear_not_lem_26 L Q ha this
  · rintro ⟨⟨P, h_val_hyp_196, -⟩, h⟩
    refine ⟨P, fun Q => ⟨fun hQ => ?_, fun e => e ▸ h_val_hyp_196⟩⟩
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨f, hfd, hf⟩ := (fd ℂ C.K).single P
    obtain ⟨y, rfl⟩ := (rep C n hn).2 f (mvpoly_poly_tot_deg_le_lem_236 g n)
      (Nat.add_le_add_right (hfd.trans (Nat.add_le_add_right hg 1)) _)
    have core_arithmetic_eq_zero_lem_46 : C.linearRecurrenceDef (mvpoly_poly_tot_deg_le_lem_236 g n) y ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem ((hf Q).1 (Or.inl h0))
    obtain ⟨h1, h2⟩ := h y core_arithmetic_eq_zero_lem_46 ⟨P, h_val_hyp_196, (hf P).2 rfl⟩
    have hQf : ¬Q.suppSumProdDef 1 (C.linearRecurrenceDef (mvpoly_poly_tot_deg_le_lem_236 g n) y) := fun h' => coeff_ne_zero_of_val_lem ((hf Q).1 h')
    by_cases h0 : Q.suppSumProdDef 0 (C.linearRecurrenceDef (mvpoly_poly_tot_deg_le_lem_236 g n) y)
    · have core_arithmetic_eq_lem_15176 := L.val_fld_4816 ℂ C.K Q _ h0
      by_cases ha : Q.val (C.linearRecurrenceDef (mvpoly_poly_tot_deg_le_lem_236 g n) y) = 0
      · rw [ha, map_zero, sub_zero] at core_arithmetic_eq_lem_15176
        exact hQf core_arithmetic_eq_lem_15176
      · exact h2 _ ha ⟨Q, hQ, core_arithmetic_eq_lem_15176⟩
    · refine h1 ⟨Q, hQ, Or.inr ?_⟩
      rw [artin_galois_eq_lem_9850 L Q core_arithmetic_eq_zero_lem_46]
      rw [artin_galois_iff_lem_16 Q core_arithmetic_eq_zero_lem_46] at h0
      omega

theorem core_arithmetic_iff_lem_346 (L : LinearRecurrenceNs64) (dl : ArtinGaloisStruct68) (IsMatrixLinearExistsPred212 : ArtinGaloisStruct208) (fd : IsMatrixLinearEqPred118) (rep : CoreArithmeticNs42)
    (rel : ArtinGaloisNs24) (kl : MatrixLinearStruct66) {Γ : ComplexAnalyticNs64} {C : ∀ π, Γ.X π → ArtinGaloisNs1732} {u : ∀ π x, (C π x).K}
    (hc : ConvexMeasureNs1422 Γ C) (hu : ArtinGaloisNs1644 Γ C u) :
    PolynomialRingsNs30 Γ fun π x => ∃ P : Place ℂ (C π x).K, ∀ Q, Q.suppSumProdDef 1 (u π x) ↔ Q = P := by
  obtain ⟨n, mkPlacedTensor, hn⟩ := hc.1
  obtain ⟨g, tg, hg⟩ := kl.val_fld_1770 hc
  have coreArithmeticDef_2268 : ArtinGaloisNs2378 fun π => mvpoly_poly_tot_deg_le_lem_236 (g π) (n π) :=
    (tg.add (.const 1)).add ((mkPlacedTensor.add (.const 1)).pow (.const 2))
  refine PolynomialRingsNs30.congr ?_ fun π x => core_arithmetic_iff_lem_852 L fd rep (hn π x) (hg π x) (u π x)
  refine dl.and (polynomial_rings_eq_lem_3912 dl IsMatrixLinearExistsPred212 rel kl hc hu hu) (dl.prop_fld_1022 fun Γ' ρ a ha => ?_)
  have hc' := hc.pull ρ
  have hf := kl.el hc' (coreArithmeticDef_2268.comp ρ.core_arithmetic_prop_of_prime_lem_8) ha
  refine dl.imp (dl.not (kl.eq hc' hf (kl.zero hc'))) (dl.imp (polynomial_rings_eq_lem_3912 dl IsMatrixLinearExistsPred212 rel kl hc' (hu.pull ρ) hf)
    (dl.and (dl.not (polynomial_rings_eq_lem_3912 dl IsMatrixLinearExistsPred212 rel kl hc' (hu.pull ρ) (kl.inv hc' hf)))
      (dl.prop_fld_2034 fun Γ'' ρ' b hb => ?_)))
  have prop_fld_290 := hc'.pull ρ'
  exact dl.imp (IsMatrixLinearExistsPred212.ne hb IsMatrixLinearExistsPred212.zero) (dl.not (polynomial_rings_eq_lem_3912 dl IsMatrixLinearExistsPred212 rel kl prop_fld_290 ((hu.pull ρ).pull ρ')
    (kl.sub prop_fld_290 (hf.pull ρ') (kl.const prop_fld_290 hb))))

end Arithmetic2.EffectiveForm.CoreArithmeticNs2274
