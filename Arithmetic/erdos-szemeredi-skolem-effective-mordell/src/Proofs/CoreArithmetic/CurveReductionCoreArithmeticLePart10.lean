module
public import Proofs.CoreArithmetic.CurveReductionPointCoreArithmeticLt
public import Proofs.LinearRecurrence.CurveReductionLevelLinearRecurrenceLe
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3424

@[expose] public section

noncomputable section

open NumberField Polynomial
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ}
include hG

theorem core_arithmetic_le_lem_4472 {p : F[X]} {r : ℕ} (hr : r ≤ G^[i] b) (hp : (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b) :
    (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size (natDegDef_2 r p) ≤ G^[i + 8] b := by
  unfold natDegDef_2
  have hc : (coreArithmeticDef_1356 F J).size p.leadingCoeff⁻¹ ≤ G^[i + 1] b := by
    rw [core_arithmetic_le_lem_1478]
    exact (coreArithmeticDef_1356 F J).coeff_abs_le_of_finrank_lem hG hp _
  have h1 : (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size (p * C p.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG (hG.up hp (by omega)) ((coreArithmeticDef_1356 F J).core_arithmetic_le_lem_4586 hG hc)
  have h2 : (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size ((X : F[X]) ^ (r - p.natDegree)) ≤ G^[i + 2] b :=
    (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.artin_galois_le_of_nat_deg_lem hG ((coreArithmeticDef_1356 F J).core_arithmetic_le_lem_4300 hG)
      (hG.up ((Nat.sub_le _ _).trans hr) (by omega))
  exact hG.up ((coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG h2 h1) (by omega)

theorem core_arithmetic_le_lem_3066 {p q D : F[X]} (hD : D ≠ 0) (h : q * D = p)
    (hp : (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b) (hD' : (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size D ≤ G^[i] b) :
    (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size q ≤ G^[i + 16] b := by
  have h_step_hyp_18768 := monic_mul_leadingCoeff_inv hD
  have hq : q = (p * C D.leadingCoeff⁻¹) /ₘ (D * C D.leadingCoeff⁻¹) := by
    rw [← h, mul_assoc, mul_comm q, mul_divByMonic_cancel_left q h_step_hyp_18768]
  have hc : (coreArithmeticDef_1356 F J).size D.leadingCoeff⁻¹ ≤ G^[i + 1] b := by
    rw [core_arithmetic_le_lem_1478]
    exact (coreArithmeticDef_1356 F J).coeff_abs_le_of_finrank_lem hG hD' _
  have h1 : (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size (p * C D.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG (hG.up hp (by omega)) ((coreArithmeticDef_1356 F J).core_arithmetic_le_lem_4586 hG hc)
  have h2 : (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size (D * C D.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG (hG.up hD' (by omega)) ((coreArithmeticDef_1356 F J).core_arithmetic_le_lem_4586 hG hc)
  rw [hq]
  exact hG.up ((coreArithmeticDef_1356 F J).combinatorics_graph_le_lem_642 hG h1 h2) (by omega)

theorem core_arithmetic_le_of_deg_lem_2 {m n a : F[X]} (hm : m.Monic) (IsPolyCoeffNatDegLePred6 : a.degree < m.degree) (h : m ∣ 1 - a * n)
    (hm' : (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size m ≤ G^[i] b) (hn : (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size n ≤ G^[i] b) :
    (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size a ≤ G^[i + 16] b := by
  by_cases hd : m.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hm hd, degree_one] at IsPolyCoeffNatDegLePred6
    have ha : a = 0 := by
      by_contra ha
      exact absurd (zero_le_degree_iff.mpr ha) (not_le.mpr IsPolyCoeffNatDegLePred6)
    rw [ha]
    exact (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.convex_measure_le_lem_52 hG
  obtain ⟨k, hk⟩ := h
  have hcop : IsCoprime m n := ⟨k, a, by linear_combination -hk⟩
  obtain ⟨u, v, -, core_arithmetic_eq_lem_15176, huv, -, hvs⟩ := (coreArithmeticDef_1356 F J).deg_le_of_nat_deg_lem hG hm' hn
    ((coreArithmeticDef_1356 F J).nat_deg_abs_le_lem_2 hG hm') ((coreArithmeticDef_1356 F J).nat_deg_abs_le_lem_2 hG hn) le_rfl le_rfl (Or.inl hd)
  have hres : resultant m n m.natDegree n.natDegree ≠ 0 := resultant_ne_zero m n hcop
  set r := resultant m n m.natDegree n.natDegree with hr
  have h_eq_hyp_2206 : C r⁻¹ * C r = 1 := by rw [← C_mul, inv_mul_cancel₀ hres, C_1]
  have hw : m ∣ (a - C r⁻¹ * v) * n :=
    ⟨-k + C r⁻¹ * u, by linear_combination -hk - C r⁻¹ * huv - h_eq_hyp_2206⟩
  have h_deg_hyp_22 : (a - C r⁻¹ * v).degree < m.degree := by
    refine (degree_sub_le _ _).trans_lt (max_lt IsPolyCoeffNatDegLePred6 ?_)
    rw [degree_C_mul (inv_ne_zero hres), degree_eq_natDegree hm.ne_zero]
    exact core_arithmetic_eq_lem_15176
  have ha : a = C r⁻¹ * v :=
    sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt (hcop.dvd_of_dvd_mul_right hw) h_deg_hyp_22)
  have hrs : (coreArithmeticDef_1356 F J).size r⁻¹ ≤ G^[i + 9] b := by
    rw [core_arithmetic_le_lem_1478]
    exact hG.up ((coreArithmeticDef_1356 F J).linear_recurrence_le_lem_6 hG hm' hn ((coreArithmeticDef_1356 F J).nat_deg_abs_le_lem_2 hG hm')
      ((coreArithmeticDef_1356 F J).nat_deg_abs_le_lem_2 hG hn)) (by omega)
  rw [ha]
  exact hG.up ((coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG ((coreArithmeticDef_1356 F J).core_arithmetic_le_lem_4586 hG hrs) hvs) (by omega)

end Arithmetic2.CurveReduction
