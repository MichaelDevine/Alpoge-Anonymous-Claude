import Proofs.PolynomialRings.PolynomialRingsNs232MvpolyPolyStruct156Part2
import Proofs.WittSubspace.WittSubspaceNs82PolynomialRingsEq
import Proofs.PolynomialRings.WittSubspaceNs82MatrixLinear898
import Proofs.WittSubspace.WittSubspaceNs82WittSumLe1502

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open MvPolynomial

theorem polynomial_rings_lt_lem_162 : MvpolyPolyStruct156 := by
  intro R S _ _ f r K G s₀ n₀ M i
  fin_cases i <;>
    simp [mvpolyPolyMvpolyDef_270, map_sub, map_mul, map_add, map_pow, map_prod, map_C, map_X, map_rename]

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open NumberField Arithmetic2.WittSubspaceNs70

variable {F : Type} [Field F] [NumberField F]

private theorem core_arithmetic_le_lem_3054 (x : F) : 0 < max 1 (house x) :=
  lt_max_of_lt_left one_pos

private theorem witt_subspace_le_lem_774 {u v : ℝ} (core_arithmetic_eq_lem_15176 : 0 ≤ v) :
    max 1 (u * v) ≤ max 1 u * max 1 v :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) core_arithmetic_eq_lem_15176 (zero_le_one.trans (le_max_left _ _)))

private theorem polynomial_rings_le_lem_316 (x y : 𝓞 F) : logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y := by
  unfold logHeightFinrankDef_2
  rw [← Real.log_mul (core_arithmetic_le_lem_3054 _).ne' (core_arithmetic_le_lem_3054 _).ne']
  refine Real.log_le_log (core_arithmetic_le_lem_3054 _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans
    (witt_subspace_le_lem_774 (house_nonneg _))

private theorem finrank_abs_le_lem_4 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

private theorem finrank_le_lem_330 (x : 𝓞 F) : logNorm x ≤ logHeightFinrankDef_2 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm artinGaloisDef logHeightFinrankDef_2
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((finrank_abs_le_lem_4 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem core_arithmetic_eq_lem_19088 : WittSubspaceNs340 := fun _ _ _ x y => ⟨polynomial_rings_le_lem_316 x y, finrank_le_lem_330 x⟩

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs856

theorem coeff_eq_lem_564 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : ArtinGaloisNs1088 p ι K)
    (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  rw [IsPolynomialRingsExistsPred102, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ideal_eq_lem_354 (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem coeff_ne_zero_of_witt_prime_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {w : WittVector p K}
    (hw : IsUnit w) :
    w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

end WittSubspaceNs856

theorem witt_subspace_exists_lem_66 : WittSubspaceNs856 := by
  intro p _ ι n z a E hn ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [map_pow, map_pow, WittSubspaceNs856.coeff_eq_lem_564]
  exact pow_ne_zero _ (pow_ne_zero _ (WittSubspaceNs856.coeff_ne_zero_of_witt_prime_lem ha))

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open MvPolynomial NumberField Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

theorem polynomial_rings_eq_lem_4654 : MvpolyPolyDerivStruct12 := by
  intro F _ _ q j G B hq hG hsq matrix_linear_le_lem_662 hB h_step_hyp_40776
  have h_eventually_hyp_76 : mvpolyPolyMvpolyDef_28 j G = wittSubspaceDef_454 (j : 𝓞 F) G := rfl
  obtain ⟨hhom, -, -, mvpoly_poly_coeff_eq_lem_106, -⟩ := polynomial_rings_eq_lem_5218 (𝓞 F) (j : 𝓞 F) G
  have h_sqrt_le_hyp_24 : Squarefree (map (algebraMap (𝓞 F) F) (mvpolyPolyMvpolyDef_28 j G)) := by
    rw [h_eventually_hyp_76, mvpoly_poly_coeff_eq_lem_106, map_natCast]
    exact polynomial_rings_eq_lem_4864 polynomial_rings_eq_lem_5218 F _ _ hsq
  exact polynomial_rings_eq_lem_2824 supp_mem_lem_28 polynomial_rings_eq_lem_6572 matrix_linear_eq_lem_4130 F q (mvpolyPolyMvpolyDef_28 j G) B hq
      (hhom q hG) h_sqrt_le_hyp_24 matrix_linear_le_lem_662 hB h_step_hyp_40776

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open MvPolynomial Arithmetic2.WittSubspaceNs82

namespace PolynomialRingsNs1356

theorem polynomial_rings_eq_of_mvpoly_poly_lem_776 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    eval ![0, 1] (map f G) = f (eval ![0, 1] G) := by
  rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

end PolynomialRingsNs1356

open PolynomialRingsNs1356 in
theorem polynomial_rings_eq_lem_7088 : PolynomialRingsNs1356 := by
  intro F _ _ p _ σ q G h_step_hyp_61374 u w hq hG hrel hg hΔ
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : coeffSumDef_4 (map σ G) 0 1 = σ (eval ![0, 1] G) := polynomial_rings_eq_of_mvpoly_poly_lem_776 σ G
  have mvpoly_poly_coeff_eq_lem_106 : u.map σ * polyMvpolyPolyDef_2 (map σ G) + w.map σ * Polynomial.derivative
      (polyMvpolyPolyDef_2 (map σ G)) =
      Polynomial.C (σ h_step_hyp_61374) := by
    rw [PolynomialRingsNs1514.polynomial_rings_eq_of_mvpoly_poly_lem_720, Polynomial.derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul,
      ← Polynomial.map_add, hrel, Polynomial.map_C]
  obtain ⟨θ, hinj, hfac⟩ := witt_subspace_eq_lem_310 p q (map σ G) hq (hG.map σ) (matrix_linear_eq_of_mvpoly_poly_lem_12 ▸ hg) (σ h_step_hyp_61374) (u.map σ)
      (w.map σ) hΔ mvpoly_poly_coeff_eq_lem_106
  exact ⟨θ, hinj, by rw [hfac, matrix_linear_eq_of_mvpoly_poly_lem_12]; rfl⟩

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232

end
