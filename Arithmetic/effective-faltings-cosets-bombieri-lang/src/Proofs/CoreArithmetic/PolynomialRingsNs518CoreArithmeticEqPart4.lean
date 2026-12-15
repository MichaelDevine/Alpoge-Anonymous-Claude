module
public import Proofs.PolynomialRings.PolynomialRingsNs518AbelianHeightsNs48

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

variable {F : Type} [Field F]

private theorem core_arithmetic_eq_lem_25340 {x y : Fin 2 → F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : abelianHeightsDef_2 x y = 0) : Projectivization.mk F x hx = Projectivization.mk F y hy := by
  unfold abelianHeightsDef_2 at h
  rw [Projectivization.mk_eq_mk_iff']
  by_cases h0 : y 0 = 0
  · have h1 : y 1 ≠ 0 := fun h1 => hy (funext fun i => by fin_cases i <;> simp [h0, h1])
    refine ⟨x 1 / y 1, funext fun i => ?_⟩
    fin_cases i
    · have : x 0 = 0 := by
        rw [h0, mul_zero, sub_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_right h1
      simp [h0, this]
    · simp [h1]
  · refine ⟨x 0 / y 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
      field_simp
      linear_combination h

private theorem core_arithmetic_ne_zero_lem_400 {P Q : Projectivization F (Fin 2 → F)} (hPQ : P ≠ Q) :
    abelianHeightsDef_2 P.rep Q.rep ≠ 0 := fun h => hPQ <| by
  rw [← Projectivization.mk_rep P, ← Projectivization.mk_rep Q]
  exact core_arithmetic_eq_lem_25340 _ _ h

theorem ncard_abs_lt_lem : IsPolynomialRingsEqPred1060 := by
  intro h_step_hyp_29076 h_step_hyp_42310 h_not_hyp_46 F _ _ δ f hf
  have hlt : (2 : ℕ∞) < {P : Projectivization F (Fin 2 → F) | f.IsAbelianHeightsExistsPred148 P.rep}.encard :=
    lt_of_not_ge hf
  obtain ⟨t, primeSpectrumIdealPrimeDef, ht⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  obtain ⟨P, Q, R, hPQ, hPR, hQR, rfl⟩ := Set.encard_eq_three.mp ht
  have hP : f.IsAbelianHeightsExistsPred148 P.rep := primeSpectrumIdealPrimeDef (by simp)
  have hQ : f.IsAbelianHeightsExistsPred148 Q.rep := primeSpectrumIdealPrimeDef (by simp)
  have hR : f.IsAbelianHeightsExistsPred148 R.rep := primeSpectrumIdealPrimeDef (by simp)
  obtain ⟨g₀, M₀, hg₀, h_step_hyp_61798⟩ := h_step_hyp_42310 F δ f P.rep Q.rep R.rep hP hQ hR
    (core_arithmetic_ne_zero_lem_400 hPQ) (core_arithmetic_ne_zero_lem_400 hPR) (core_arithmetic_ne_zero_lem_400 hQR)
  set V : Set ℝ := {s | s ≤ g₀.size ∧ ∃ (g : AbelianHeightsNs180 F δ) (M : GL (Fin 2) F), f.ArtinGaloisNs4 g M ∧ g.CoreArithmeticNs2054 ∧ g.size = s}
  have hV : V.Finite := (h_step_hyp_29076 F δ g₀.size).subset fun s ⟨hs, g, _, _, _, hgs⟩ => ⟨hs, g, hgs⟩
  have coeff_ne_zero_of_val_lem : V.Nonempty := ⟨g₀.size, le_rfl, g₀, M₀, hg₀, h_step_hyp_61798, rfl⟩
  obtain ⟨s, ⟨hs, g, M, hg, hgf, rfl⟩, artin_galois_exists_of_submodule_matrix_lem⟩ := Set.exists_min_image V id hV coeff_ne_zero_of_val_lem
  refine ⟨g, M, hg, hgf, fun g' N hN h_step_hyp_28546 => ?_⟩
  by_cases hle : g'.size ≤ g₀.size
  · exact artin_galois_exists_of_submodule_matrix_lem _ ⟨hle, g', N * M, h_not_hyp_46 F δ f g g' M N hg hN, h_step_hyp_28546, rfl⟩
  · exact hs.trans (le_of_not_ge hle)

end Arithmetic2.PolynomialRingsNs518
