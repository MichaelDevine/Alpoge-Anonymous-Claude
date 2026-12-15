module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoeffNatDeg

public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open MvPolynomial Arithmetic2.V.EffectiveForm

private def polynomialRingsDef_546 (n : ℕ) (q : ℚ) : ℤ := q.num * (n / q.den : ℕ)

private theorem polynomial_rings_eq_lem_4430 {n : ℕ} {q : ℚ} (h : q.den ∣ n) :
    (polynomialRingsDef_546 n q : ℚ) = q * n := by
  obtain ⟨k, rfl⟩ := h
  rw [polynomialRingsDef_546, Nat.mul_div_cancel_left _ q.den_pos]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

private def mvpolyPolyMvpolyDef_174 (n : ℕ) (Q : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℤ :=
  ∑ m ∈ Q.support, monomial m (polynomialRingsDef_546 n (Q.coeff m))

private theorem coeff_eq_of_mvpoly_poly_lem_246 (n : ℕ) (Q : MvPolynomial (Fin 2) ℚ) (m : Fin 2 →₀ ℕ) :
    (mvpolyPolyMvpolyDef_174 n Q).coeff m = polynomialRingsDef_546 n (Q.coeff m) := by
  rw [mvpolyPolyMvpolyDef_174, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.1 hm]
    simp [polynomialRingsDef_546]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_628 {n : ℕ} {Q : MvPolynomial (Fin 2) ℚ}
    (h : ∀ m, (Q.coeff m).den ∣ n) :
    map (Int.castRingHom ℚ) (mvpolyPolyMvpolyDef_174 n Q) = C (n : ℚ) * Q := by
  ext m
  rw [coeff_map, coeff_C_mul, coeff_eq_of_mvpoly_poly_lem_246, eq_intCast, polynomial_rings_eq_lem_4430 (h m),
    mul_comm]

private theorem card_supp_le_of_mvpoly_poly_lem_30 {g : ℕ} {Q : MvPolynomial (Fin 2) ℚ} (hQ : Q.totalDegree ≤ g) :
    Q.support.card ≤ (g + 1) ^ 2 := by
  have hle {m : Fin 2 →₀ ℕ} (hm : m ∈ Q.support) (i : Fin 2) : m i ≤ g :=
    ((Finsupp.le_degree i m).trans (le_totalDegree hm)).trans hQ
  calc Q.support.card ≤ (Finset.range (g + 1) ×ˢ Finset.range (g + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m ↦ (m 0, m 1)) (fun m hm ↦ ?_) ?_
        · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
          exact ⟨Nat.lt_succ_of_le (hle hm 0), Nat.lt_succ_of_le (hle hm 1)⟩
        · intro m _ m' _ hmm'
          simp only [Prod.mk.injEq] at hmm'
          ext i
          fin_cases i
          exacts [hmm'.1, hmm'.2]
    _ = (g + 1) ^ 2 := by simp [sq]

theorem coeff_dvd_lem_10 : IsAbelianHeightsEqPred1180 := by
  intro G G' hG g Q hQ IsPolyCoeffNatDegLePred6 hcoeff t ht
  have hden (m : Fin 2 →₀ ℕ) : (Q.coeff m).den ∣ g.factorial :=
    Nat.dvd_factorial (Q.coeff m).den_pos (hcoeff m).2
  have mvpoly_poly_coeff_eq_lem_106 := polynomial_rings_eq_of_mvpoly_poly_lem_628 hden
  set H := mvpolyPolyMvpolyDef_174 g.factorial Q
  have hsupp : H.support ⊆ Q.support := fun m hm ↦ by
    rw [mem_support_iff, coeff_eq_of_mvpoly_poly_lem_246] at hm
    rw [mem_support_iff]
    rintro h0
    simp [h0, polynomialRingsDef_546] at hm
  have h_coeff_le_hyp_8 (m : Fin 2 →₀ ℕ) : (H.coeff m).natAbs ≤ g * g.factorial := by
    rw [coeff_eq_of_mvpoly_poly_lem_246, polynomialRingsDef_546, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (hcoeff m).1 (Nat.div_le_self _ _)
  have hsum : ∑ m ∈ H.support, (H.coeff m).natAbs ≤ (g + 1) ^ 2 * (g * g.factorial) :=
    calc ∑ m ∈ H.support, (H.coeff m).natAbs ≤ ∑ m ∈ Q.support, (H.coeff m).natAbs :=
          Finset.sum_le_sum_of_subset hsupp
      _ ≤ Q.support.card * (g * g.factorial) := Finset.sum_le_card_nsmul _ _ _ fun m _ ↦ h_coeff_le_hyp_8 m
      _ ≤ (g + 1) ^ 2 * (g * g.factorial) := Nat.mul_le_mul_right _ (card_supp_le_of_mvpoly_poly_lem_30 IsPolyCoeffNatDegLePred6)
  have hg₀ : g ≤ G^[0] g := le_rfl
  have hg₁ : g + 1 ≤ G^[1] g := by simpa using hG.1.core_arithmetic_le_lem_36 g
  have htwo : 2 ≤ G^[1] g := by
    have := hG.1.witt_subspace_le_lem_236 g
    rw [Function.iterate_one]
    omega
  have hsq : (g + 1) ^ 2 ≤ G^[2] g := hG.1.artin_galois_le_of_nat_deg_lem hg₁ htwo
  have mvpoly_poly_tot_deg_le_lem_206 : g * g.factorial ≤ G^[2] g :=
    hG.1.tensor_liouville_le_lem_8 (hG.1.up hg₀ (by norm_num)) (hG.1.core_arithmetic_le_lem_62 hg₀)
  have hN : (g + 1) ^ 2 * (g * g.factorial) ≤ G' g := hG.le (hG.1.tensor_liouville_le_lem_8 hsq mvpoly_poly_tot_deg_le_lem_206) (by norm_num)
  refine ⟨H, fun h0 ↦ ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [h0, map_zero, eq_comm, mul_eq_zero, C_eq_zero, Nat.cast_eq_zero] at mvpoly_poly_coeff_eq_lem_106
    exact mvpoly_poly_coeff_eq_lem_106.elim g.factorial_ne_zero hQ
  · refine (mem_restrictTotalDegree (Fin 2) _ H).mp fun m hm ↦ ?_
    exact ((le_totalDegree (hsupp hm)).trans IsPolyCoeffNatDegLePred6).trans (hG.le hg₀ (by norm_num))
  · exact (hsum.trans hN).trans Nat.lt_two_pow_self.le
  · rw [aeval_def, algebraMap_int_eq, ← eval_map, mvpoly_poly_coeff_eq_lem_106, eval_mul, ht, mul_zero]

end Corollaries.AbelianHeightsNs156
