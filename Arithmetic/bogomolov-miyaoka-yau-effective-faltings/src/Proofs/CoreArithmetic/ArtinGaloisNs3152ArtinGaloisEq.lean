import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module
open scoped NNReal Classical

private theorem artin_galois_eq_zero_lem_6 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (cl : LinearRecurrenceNs64)
    (P : Place k F) : P.val 0 = 0 := (P.matrix_linear_iff_lem_4 cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem combinatorics_graph_ne_zero_lem_260 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    {P : Place k F} {a : F} (h : P.nat_deg_exists_lem a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.artin_galois_eq_zero_lem_4

theorem core_arithmetic_eq_lem_17604 : IsArtinGaloisEqPred44 := by
  intro cl k F _ _ _ hc X P
  have : CharZero k := hc.val_fld_5046
  have hz := P.matrix_linear_exists_lem_1188 cl.val_fld_3306
  set z := P.polynomial_rings_exists_lem_18
  have h_step_hyp_21172 : z ≠ 0 := combinatorics_graph_ne_zero_lem_260 (P := P) (by omega)
  obtain ⟨hD, hK⟩ := X.matrix_linear_ne_zero_lem_864 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 cl.val_fld_2682 P hz
  have keep : ∀ f, P.suppSumProdDef 0 f → P.suppSumProdDef 0 ((X.D z)⁻¹ * X.D f) := fun f hf =>
    (cl.val_fld_892 k F P _).1 ((cl.val_fld_568 k F P z (((X.D z)⁻¹ • X.D).restrictScalars ℤ) 0 hz fun c => by simp).1.2
      (by simp [hD]) f ((cl.val_fld_892 k F P _).2 hf))
  have hinv : P.nat_deg_exists_lem (X.D z)⁻¹ = X.K P := by rw [P.artin_galois_eq_lem_9850 cl.val_eq_lem_308 hD, hK]
  refine ⟨fun c h => ?_, fun h => ?_, fun u c hu hn => ?_⟩
  · have := X.hD
    rw [h] at this
    simp at this
  · have := keep _ h
    rwa [X.hD, mul_one, P.matrix_linear_iff_lem_570 (inv_ne_zero hD), hinv] at this
  · have h_step_hyp_24056 : X.D (u • X.x + algebraMap k F c) = algebraMap k F u := by
      simp [X.hD, Algebra.algebraMap_eq_smul_one]
    generalize u • X.x + algebraMap k F c = t at hn h_step_hyp_24056
    have ht : t ≠ 0 := combinatorics_graph_ne_zero_lem_260 hn
    obtain ⟨s, hs0, hs, primeSpectrumIdealPrimeDef⟩ : ∃ s, s ≠ 0 ∧ P.nat_deg_exists_lem s = 0 ∧ t = z ^ P.nat_deg_exists_lem t * s := by
      refine ⟨t / z ^ P.nat_deg_exists_lem t, div_ne_zero ht (zpow_ne_zero _ h_step_hyp_21172), ?_, (mul_div_cancel₀ _ (zpow_ne_zero _ h_step_hyp_21172)).symm⟩
      rw [P.sum_prod_ne_zero_lem_10 cl.val_eq_lem_308 ht (zpow_ne_zero _ h_step_hyp_21172), P.artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 h_step_hyp_21172, hz]
      ring
    generalize P.nat_deg_exists_lem t = n at hn primeSpectrumIdealPrimeDef
    have hn' : (n : k) ≠ 0 := by exact_mod_cast hn
    have e : algebraMap k F u * (X.D z)⁻¹ =
        algebraMap k F n * (z ^ (n - 1) * s) + z ^ n * ((X.D z)⁻¹ * X.D s) := by
      rw [← h_step_hyp_24056, primeSpectrumIdealPrimeDef, Derivation.leibniz, Derivation.leibniz_zpow]
      simp only [smul_eq_mul, zsmul_eq_mul, map_intCast]
      field_simp
      ring
    have h1 : P.nat_deg_exists_lem (algebraMap k F n * (z ^ (n - 1) * s)) = n - 1 := by
      rw [P.matrix_linear_eq_lem_1704 cl.val_eq_lem_308 cl.val_fld_270 hn', cl.val_eq_lem_308 k F P _ _ (zpow_ne_zero _ h_step_hyp_21172) hs0,
        P.artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 h_step_hyp_21172, hz, hs]
      ring
    rw [← hinv, ← P.matrix_linear_eq_lem_1704 cl.val_eq_lem_308 cl.val_fld_270 hu, e]
    rcases P.matrix_linear_le_lem_176 cl.val_eq_lem_308 (Or.inr (le_refl (P.nat_deg_exists_lem (z ^ n)))) (keep s (Or.inr hs.ge)) with h | h
    · rw [h, add_zero, h1]
    · rw [P.artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 h_step_hyp_21172, hz] at h
      rw [P.core_arithmetic_eq_lem_19856 cl (mul_ne_zero ((map_ne_zero _).2 hn') (mul_ne_zero (zpow_ne_zero _ h_step_hyp_21172) hs0)) (by omega), h1]

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
