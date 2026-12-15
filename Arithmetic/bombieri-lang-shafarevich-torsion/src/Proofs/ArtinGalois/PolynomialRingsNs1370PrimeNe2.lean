import Proofs.MatrixLinear.PolynomialRingsNs1370MatrixLinearLe
import Proofs.ArtinGalois.PolynomialRingsNs1370ArtinGaloisNot
import Proofs.ArtinGalois.PolynomialRingsNs1370ArtinGalois1600
import Proofs.ArtinGalois.PolynomialRingsNs1370ArtinGaloisEqPart3
import Proofs.ArtinGalois.PolynomialRingsNs1370ArtinGaloisEq
import Proofs.ArtinGalois.PolynomialRingsNs1370ArtinGalois154
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial IntermediateField PolynomialRingsNs
open ArtinGaloisNs3042 (linear_recurrence_le_lem)
variable {κ : Type} [Field κ]

theorem prime_ne_lem_2 : IsArtinGaloisEqPred12 := fun core_arithmetic_eq_of_prime_lem_4 convexMeasureDef_234 κ _ _ _ f d2 T O E matrix_linear_le_lem_2338 hE artinGaloisDef_1418 polynomial_rings_exists_of_coeff_lem_6 hT => by
  classical
  have cp : ∀ i j, i ≠ j → IsRelPrime ((f.pow i).pull E) ((f.pow j).pull E) := fun i j ne => by
    wlog l : i < j generalizing i j
    · exact (this j i ne.symm (by omega)).symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
    rw [add_assoc, mvpoly_poly_lin_indep_le_lem_2]
    exact (core_arithmetic_eq_of_prime_lem_4.1 κ 2 _).2 _ _ (hE.irreducible.isRelPrime_iff_not_dvd.2 fun h => polynomial_rings_exists_of_coeff_lem_6 ⟨artinGaloisDef_1418, fun E' _ d =>
      ⟨E, 0, ⟨hE, artinGaloisDef_1418, k + 1, k.succ_pos, h⟩, by rwa [ArtinGaloisNs82.matrix_linear_eq_lem_4376, ArtinGaloisNs82.deriv_sum_eq_lem_24]⟩⟩)
  obtain ⟨H, hH⟩ : ∃ H, H = fun i : Fin 4 => (f.pow i).pull E ^ f.d ^ (3 - i : ℕ) := ⟨_, rfl⟩
  have H0 : ∀ i, H i ≠ 0 := fun i => hH ▸ pow_ne_zero _ ((f.pow i).tot_deg_ne_zero_lem_4 artinGaloisDef_1418).1.1
  have H1 : ∀ i j, i ≠ j → IsRelPrime (H i) (H j) := fun i j ne => hH ▸ (cp i j (Fin.val_ne_of_ne ne)).pow
  have H2 : ∀ i, ¬ IsUnit (H i) := fun i u => by
    have := (isUnit_iff_totalDegree_of_isReduced.1 ((isUnit_pow_iff (pow_pos f.d_pos _).ne').1 (hH ▸ u :))).2
    rw [((f.pow i).tot_deg_ne_zero_lem_4 artinGaloisDef_1418).2, mul_eq_zero, or_iff_right (f.pow i).d_pos.ne', totalDegree_eq_zero_iff_eq_C] at this
    exact hE.not_unit (this ▸ (Ne.isUnit fun z => hE.ne_zero (this.trans (by simp [z]))).map C)
  have hh : ∀ i, (H i).IsHomogeneous (f.d ^ 3 * E.totalDegree) := fun i => by
    have := ((f.pow i).matrix_linear_eq_lem_4342 artinGaloisDef_1418.2).pow (f.d ^ (3 - i : ℕ))
    rwa [f.abs_eq_lem_504, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ i.2), ← congrFun hH i] at this
  have hG : ∀ i, H i ∣ (∏ i ∈ Finset.range 4, (f.pow i).pull E) ^ f.d ^ 3 := fun i => by
    rw [congrFun hH i]
    exact (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun i => (f.pow i).pull E) (Finset.mem_range.2 i.2)) _).trans
      (pow_dvd_pow _ (Nat.pow_le_pow_right f.d_pos (Nat.sub_le _ _)))
  obtain ⟨m, A, B, hA, hB, constantZero, artinGaloisDef_1218, sum_le_lem_288⟩ := matrix_linear_ne_of_prime_lem matrix_linear_le_lem_2338 hh H0 H1 H2 hG fun A n h => hT A (f.d ^ 3 * n) 4 (by rwa [pow_mul])
  have inj := IsFractionRing.injective (MatrixLinearNs2040 κ 2) (MatrixLinearNs718 κ)
  have core_arithmetic_eq_lem_19620 : Transcendental κ (matrix_linear_exists_lem A B) := fun h => by
    obtain ⟨a, z⟩ := deg_exists_lem_12 h
    refine sum_le_lem_288 a (inj ?_)
    rw [map_mul]
    exact ((eq_div_iff ((map_ne_zero_iff _ inj).2 constantZero)).1 ((IsScalarTower.algebraMap_apply κ (MatrixLinearNs2040 κ 2) (MatrixLinearNs718 κ) a).symm.trans z)).symm
  have coreArithmeticDef_1016 : MatrixLinearNs1918 κ ≤ adjoin κ (linear_recurrence_le_lem fun i : Fin (2 + 1) => algebraMap (MatrixLinearNs2040 κ 2) (MatrixLinearNs718 κ) (X i)) :=
    adjoin.mono κ _ _ fun a ⟨i, h⟩ => ⟨i.1, i.2, h.symm⟩
  exact artin_galois_prop_lem_154 (AlgebraicClosure (MatrixLinearNs718 κ)) core_arithmetic_eq_of_prime_lem_4 convexMeasureDef_234 d2 hA hB core_arithmetic_eq_lem_19620 (schemes_curves_iff_lem_152 (IsScalarTower.toAlgHom κ (MatrixLinearNs718 κ) (AlgebraicClosure (MatrixLinearNs718 κ)))
    (artin_galois_prop_lem_1600 matrix_linear_le_lem_2338.lt matrix_linear_le_lem_2338.tac_step_34 (fun a m => artin_galois_eq_lem_2108 _ a fun i => coreArithmeticDef_1016 (m i)) artinGaloisDef_1218 (matrix_linear_le_lem_2338.pull _ _ artinGaloisDef_1218) core_arithmetic_eq_lem_19620))

theorem artin_galois_eq_lem_10298 : IsArtinGaloisEqPred816 := artin_galois_eq_lem_5644 artin_galois_eq_lem_3340

end ArtinGaloisNs2890.PolynomialRingsNs1370
