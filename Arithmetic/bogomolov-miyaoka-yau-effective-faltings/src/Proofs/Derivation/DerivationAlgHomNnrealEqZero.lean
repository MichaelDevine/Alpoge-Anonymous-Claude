import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module
open scoped NNReal Classical

private theorem aux_sym_290 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (cl : AuxNs2638)
    (P : aux_sym_9762 k F) : P.val 0 = 0 := (P.aux_iff_lem_8 cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem aux_ne_zero_lem_585 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    {P : aux_sym_9762 k F} {a : F} (h : P.aux_sym_61 a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.aux_sym_210

theorem aux_lem_22810 : auxDef_586 := by
  intro cl k F _ _ _ hc X P
  have : CharZero k := hc.fld_2218
  have hz := P.aux_eq_lem_12895 cl.fld_1474
  set z := P.aux_sym_350
  have h_step_18726 : z ≠ 0 := aux_ne_zero_lem_585 (P := P) (by omega)
  obtain ⟨hD, hK⟩ := X.aux_ne_zero_lem_1183 cl.fld_124 cl.aux_sym_4124 cl.fld_949 cl.fld_1197 P hz
  have keep : ∀ f, P.aux_decl_218 0 f → P.aux_decl_218 0 ((X.D z)⁻¹ * X.D f) := fun f hf =>
    (cl.aux_sym_1768 k F P _).1 ((cl.fld_264 k F P z (((X.D z)⁻¹ • X.D).restrictScalars ℤ) 0 hz fun c => by simp).1.2
      (by simp [hD]) f ((cl.aux_sym_1768 k F P _).2 hf))
  have hinv : P.aux_sym_61 (X.D z)⁻¹ = X.K P := by rw [P.aux_eq_lem_15486 cl.aux_sym_7194 hD, hK]
  refine ⟨fun c h => ?_, fun h => ?_, fun u c hu hn => ?_⟩
  · have := X.hD
    rw [h] at this
    simp at this
  · have := keep _ h
    rwa [X.hD, mul_one, P.aux_iff_lem_967 (inv_ne_zero hD), hinv] at this
  · have h_step_21322 : X.D (u • X.x + algebraMap k F c) = algebraMap k F u := by
      simp [X.hD, Algebra.algebraMap_eq_smul_one]
    generalize u • X.x + algebraMap k F c = t at hn h_step_21322
    have ht : t ≠ 0 := aux_ne_zero_lem_585 hn
    obtain ⟨s, hs0, hs, aux_sym_1270⟩ : ∃ s, s ≠ 0 ∧ P.aux_sym_61 s = 0 ∧ t = z ^ P.aux_sym_61 t * s := by
      refine ⟨t / z ^ P.aux_sym_61 t, div_ne_zero ht (zpow_ne_zero _ h_step_18726), ?_, (mul_div_cancel₀ _ (zpow_ne_zero _ h_step_18726)).symm⟩
      rw [P.aux_eq_lem_10546 cl.aux_sym_7194 ht (zpow_ne_zero _ h_step_18726), P.aux_eq_lem_11419 cl.aux_sym_7194 h_step_18726, hz]
      ring
    generalize P.aux_sym_61 t = n at hn aux_sym_1270
    have hn' : (n : k) ≠ 0 := by exact_mod_cast hn
    have e : algebraMap k F u * (X.D z)⁻¹ =
        algebraMap k F n * (z ^ (n - 1) * s) + z ^ n * ((X.D z)⁻¹ * X.D s) := by
      rw [← h_step_21322, aux_sym_1270, Derivation.leibniz, Derivation.leibniz_zpow]
      simp only [smul_eq_mul, zsmul_eq_mul, map_intCast]
      field_simp
      ring
    have h1 : P.aux_sym_61 (algebraMap k F n * (z ^ (n - 1) * s)) = n - 1 := by
      rw [P.alg_hom_eq_lem_51 cl.aux_sym_7194 cl.fld_124 hn', cl.aux_sym_7194 k F P _ _ (zpow_ne_zero _ h_step_18726) hs0,
        P.aux_eq_lem_11419 cl.aux_sym_7194 h_step_18726, hz, hs]
      ring
    rw [← hinv, ← P.alg_hom_eq_lem_51 cl.aux_sym_7194 cl.fld_124 hu, e]
    rcases P.aux_sym_1014 cl.aux_sym_7194 (Or.inr (le_refl (P.aux_sym_61 (z ^ n)))) (keep s (Or.inr hs.ge)) with h | h
    · rw [h, add_zero, h1]
    · rw [P.aux_eq_lem_11419 cl.aux_sym_7194 h_step_18726, hz] at h
      rw [P.aux_lem_25731 cl (mul_ne_zero ((map_ne_zero _).2 hn') (mul_ne_zero (zpow_ne_zero _ h_step_18726) hs0)) (by omega), h1]

end aux_sym_5167.AuxNs6291.AuxNs6813
