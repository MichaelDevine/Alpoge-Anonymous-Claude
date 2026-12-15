import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.PolynomialRings.GTotDegLe
import Proofs.PolynomialRings.GCoeffSumMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.G

namespace PolynomialRingsNs1720

open MvPolynomial

abbrev PolynomialRingsNs612 : Type := MvPolynomial (Fin 5) ℤ

theorem coeff_eq_lem_280 (f : PolynomialRingsNs612) : AbelianHeightsNs446.D ℤ f = pderiv 0 f - (2 * AbelianHeightsNs446.abelianHeightsDef_204 ℤ ^ 2 * (2 * AbelianHeightsNs446.abelianHeightsDef_498 ℤ - 1)) * pderiv 1 f +
    AbelianHeightsNs446.abelianHeightsDef_204 ℤ * ((AbelianHeightsNs446.abelianHeightsDef_604 ℤ ^ 2 - AbelianHeightsNs446.abelianHeightsDef_854 ℤ) * pderiv 2 f + (4 * (AbelianHeightsNs446.abelianHeightsDef_604 ℤ * AbelianHeightsNs446.abelianHeightsDef_854 ℤ - AbelianHeightsNs446.abelianHeightsDef_766 ℤ)) * pderiv 3 f +
      (6 * (AbelianHeightsNs446.abelianHeightsDef_604 ℤ * AbelianHeightsNs446.abelianHeightsDef_766 ℤ - AbelianHeightsNs446.abelianHeightsDef_854 ℤ ^ 2)) * pderiv 4 f) + AbelianHeightsNs446.abelianHeightsDef_244 ℤ * pderiv 2 f := by
  simp only [AbelianHeightsNs446.D, AbelianHeightsNs446.e, AbelianHeightsNs446.artin_galois_prop_of_ideal_lem_22, Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply,
    smul_eq_mul]

theorem tot_deg_le_lem_158 {a b : PolynomialRingsNs612} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a + b).totalDegree ≤ n :=
  (totalDegree_add a b).trans (max_le ha hb)

theorem tot_deg_le_lem_38 {a b : PolynomialRingsNs612} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a - b).totalDegree ≤ n :=
  (totalDegree_sub a b).trans (max_le ha hb)

theorem tot_deg_le_lem_128 {a b : PolynomialRingsNs612} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a * b).totalDegree ≤ p + q :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

theorem tot_deg_le_lem_46 {a : PolynomialRingsNs612} {p : ℕ} (n : ℕ) (ha : a.totalDegree ≤ p) :
    (a ^ n).totalDegree ≤ n * p :=
  (totalDegree_pow a n).trans (Nat.mul_le_mul_left n ha)

theorem tot_deg_le_lem_232 (i : Fin 5) : (X i : PolynomialRingsNs612).totalDegree ≤ 1 := by
  rw [totalDegree_X]

theorem tot_deg_le_lem (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : PolynomialRingsNs612).totalDegree ≤ 0 := by
  rw [← map_ofNat C n, totalDegree_C]

theorem deriv_tot_deg_le_lem : (1 : PolynomialRingsNs612).totalDegree ≤ 0 := by
  rw [totalDegree_one]

theorem deriv_supp_coeff_le_lem (i : Fin 5) (f : PolynomialRingsNs612) : (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine totalDegree_finsetSum_le fun m hm => ?_
  by_cases hmi : m i = 0
  · rw [hmi, Nat.cast_zero, mul_zero, monomial_zero, totalDegree_zero]
    exact Nat.zero_le _
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hle : Finsupp.single i 1 ≤ m := by
      rw [Finsupp.single_le_iff]
      omega
    have hsplit : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
    have hsum : (m.sum fun _ e => e) = ((m - Finsupp.single i 1).sum fun _ e => e) + 1 := by
      conv_lhs => rw [hsplit]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    have := le_totalDegree hm
    have hb : ((m - Finsupp.single i 1).sum fun _ => id) = ((m - Finsupp.single i 1).sum fun _ e => e) := rfl
    omega

theorem mvpoly_poly_deriv_le_lem (f : PolynomialRingsNs612) : (AbelianHeightsNs446.D ℤ f).totalDegree ≤ f.totalDegree + 2 := by
  rcases Nat.eq_zero_or_pos f.totalDegree with h0 | hpos
  · rw [totalDegree_eq_zero_iff_eq_C.mp h0, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap,
      totalDegree_zero]
    exact Nat.zero_le _
  · have hp : ∀ k : Fin 5, (pderiv k f).totalDegree ≤ f.totalDegree - 1 := fun k => deriv_supp_coeff_le_lem k f
    have key : (AbelianHeightsNs446.D ℤ f).totalDegree ≤ 3 + (f.totalDegree - 1) := by
      rw [coeff_eq_lem_280]
      refine tot_deg_le_lem_158 (tot_deg_le_lem_158 (tot_deg_le_lem_38 ?_ ?_) ?_) ?_
      · exact (hp 0).trans (by omega)
      · refine (tot_deg_le_lem_128 (tot_deg_le_lem_128 (tot_deg_le_lem_128 (tot_deg_le_lem 2) (tot_deg_le_lem_46 2 (tot_deg_le_lem_232 1)))
          (tot_deg_le_lem_38 (tot_deg_le_lem_128 (tot_deg_le_lem 2) (tot_deg_le_lem_232 0)) (deriv_tot_deg_le_lem.trans (Nat.zero_le 1)))) (hp 1)).trans ?_
        omega
      · refine (tot_deg_le_lem_128 (tot_deg_le_lem_232 1) (tot_deg_le_lem_158 (n := 2 + (f.totalDegree - 1)) (tot_deg_le_lem_158 ?_ ?_) ?_)).trans
          (Nat.le_of_eq (by omega))
        · exact (tot_deg_le_lem_128 (tot_deg_le_lem_38 (tot_deg_le_lem_46 2 (tot_deg_le_lem_232 2)) ((tot_deg_le_lem_232 3).trans (by omega))) (hp 2)).trans
            (by omega)
        · exact (tot_deg_le_lem_128 (tot_deg_le_lem_128 (tot_deg_le_lem 4)
            (tot_deg_le_lem_38 (tot_deg_le_lem_128 (tot_deg_le_lem_232 2) (tot_deg_le_lem_232 3)) ((tot_deg_le_lem_232 4).trans (by omega)))) (hp 3)).trans
            (by omega)
        · exact (tot_deg_le_lem_128 (tot_deg_le_lem_128 (tot_deg_le_lem 6)
            (tot_deg_le_lem_38 (tot_deg_le_lem_128 (tot_deg_le_lem_232 2) (tot_deg_le_lem_232 4)) (tot_deg_le_lem_46 2 (tot_deg_le_lem_232 3)))) (hp 4)).trans (by omega)
      · exact (tot_deg_le_lem_128 (tot_deg_le_lem_128 (tot_deg_le_lem_128 (tot_deg_le_lem_232 1) (tot_deg_le_lem_232 0)) (tot_deg_le_lem_38 (tot_deg_le_lem_232 0)
          (deriv_tot_deg_le_lem.trans (Nat.zero_le 1)))) (hp 2)).trans (by omega)
    omega

theorem polynomial_rings_eq_lem_904 (i : Fin 5) : mvpolyPolySuppDef_6 (X i : PolynomialRingsNs612) = 1 := by
  rw [X, ArtinGaloisCoreNs6.mvpoly_poly_supp_le_lem_116]
  rfl

theorem supp_coeff_le_lem_10 (f : PolynomialRingsNs612) : mvpolyPolySuppDef_6 (-f) = mvpolyPolySuppDef_6 f := by
  unfold mvpolyPolySuppDef_6
  rw [support_neg]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_neg, Int.natAbs_neg]

theorem polynomial_rings_le_lem_1708 (f g : PolynomialRingsNs612) : mvpolyPolySuppDef_6 (f - g) ≤ mvpolyPolySuppDef_6 f + mvpolyPolySuppDef_6 g := by
  rw [sub_eq_add_neg, ← supp_coeff_le_lem_10 g]
  exact ArtinGaloisCoreNs6.polynomial_rings_le_of_mvpoly_poly_lem_184 _ _

theorem polynomial_rings_le_lem_1546 (n : ℕ) [n.AtLeastTwo] : mvpolyPolySuppDef_6 (OfNat.ofNat n : PolynomialRingsNs612) = n := by
  rw [← map_ofNat C n, ArtinGaloisCoreNs6.mvpoly_poly_le_lem_98]
  rfl

theorem polynomial_rings_le_lem_1144 {a b : PolynomialRingsNs612} {p q : ℕ} (ha : mvpolyPolySuppDef_6 a ≤ p) (hb : mvpolyPolySuppDef_6 b ≤ q) :
    mvpolyPolySuppDef_6 (a * b) ≤ p * q :=
  (ArtinGaloisCoreNs6.poly_le_lem_24 a b).trans (Nat.mul_le_mul ha hb)

theorem polynomial_rings_le_lem_1854 {a b : PolynomialRingsNs612} {p q : ℕ} (ha : mvpolyPolySuppDef_6 a ≤ p) (hb : mvpolyPolySuppDef_6 b ≤ q) :
    mvpolyPolySuppDef_6 (a + b) ≤ p + q :=
  (ArtinGaloisCoreNs6.polynomial_rings_le_of_mvpoly_poly_lem_184 a b).trans (Nat.add_le_add ha hb)

theorem polynomial_rings_le_lem_1870 {a b : PolynomialRingsNs612} {p q : ℕ} (ha : mvpolyPolySuppDef_6 a ≤ p) (hb : mvpolyPolySuppDef_6 b ≤ q) :
    mvpolyPolySuppDef_6 (a - b) ≤ p + q :=
  (polynomial_rings_le_lem_1708 a b).trans (Nat.add_le_add ha hb)

theorem polynomial_rings_le_lem_1762 {a : PolynomialRingsNs612} {p : ℕ} (n : ℕ) (ha : mvpolyPolySuppDef_6 a ≤ p) : mvpolyPolySuppDef_6 (a ^ n) ≤ p ^ n :=
  (ArtinGaloisCoreNs6.abs_le_of_mvpoly_poly_lem_8 a n).trans (Nat.pow_le_pow_left ha n)

theorem polynomial_rings_le_lem_1418 (i : Fin 5) : mvpolyPolySuppDef_6 (X i : PolynomialRingsNs612) ≤ 1 := (polynomial_rings_eq_lem_904 i).le

theorem tot_deg_le_lem_30 (n : ℕ) [n.AtLeastTwo] : mvpolyPolySuppDef_6 (OfNat.ofNat n : PolynomialRingsNs612) ≤ n := (polynomial_rings_le_lem_1546 n).le

theorem deriv_tot_deg_le_lem_2 (f : PolynomialRingsNs612) : mvpolyPolySuppDef_6 (AbelianHeightsNs446.D ℤ f) ≤ 31 * (f.totalDegree * mvpolyPolySuppDef_6 f) := by
  have hp : ∀ k : Fin 5, mvpolyPolySuppDef_6 (pderiv k f) ≤ f.totalDegree * mvpolyPolySuppDef_6 f :=
    fun k => (deriv_supp_coeff_mem_lem (Fin 5) k f).1
  rw [coeff_eq_lem_280]
  have c1 : mvpolyPolySuppDef_6 (2 * AbelianHeightsNs446.abelianHeightsDef_204 ℤ ^ 2 * (2 * AbelianHeightsNs446.abelianHeightsDef_498 ℤ - 1) : PolynomialRingsNs612) ≤ 2 * 1 ^ 2 * (2 * 1 + 1) :=
    polynomial_rings_le_lem_1144 (polynomial_rings_le_lem_1144 (tot_deg_le_lem_30 2) (polynomial_rings_le_lem_1762 2 (polynomial_rings_le_lem_1418 1)))
      (polynomial_rings_le_lem_1870 (polynomial_rings_le_lem_1144 (tot_deg_le_lem_30 2) (polynomial_rings_le_lem_1418 0)) ArtinGaloisCoreNs6.mvpoly_poly_le_lem_42)
  have c2 : mvpolyPolySuppDef_6 (AbelianHeightsNs446.abelianHeightsDef_604 ℤ ^ 2 - AbelianHeightsNs446.abelianHeightsDef_854 ℤ : PolynomialRingsNs612) ≤ 1 ^ 2 + 1 :=
    polynomial_rings_le_lem_1870 (polynomial_rings_le_lem_1762 2 (polynomial_rings_le_lem_1418 2)) (polynomial_rings_le_lem_1418 3)
  have matrix_linear_eq_lem_12938 : mvpolyPolySuppDef_6 (4 * (AbelianHeightsNs446.abelianHeightsDef_604 ℤ * AbelianHeightsNs446.abelianHeightsDef_854 ℤ - AbelianHeightsNs446.abelianHeightsDef_766 ℤ) : PolynomialRingsNs612) ≤ 4 * (1 * 1 + 1) :=
    polynomial_rings_le_lem_1144 (tot_deg_le_lem_30 4) (polynomial_rings_le_lem_1870 (polynomial_rings_le_lem_1144 (polynomial_rings_le_lem_1418 2) (polynomial_rings_le_lem_1418 3)) (polynomial_rings_le_lem_1418 4))
  have combinatoricsGraphDef_634 : mvpolyPolySuppDef_6 (6 * (AbelianHeightsNs446.abelianHeightsDef_604 ℤ * AbelianHeightsNs446.abelianHeightsDef_766 ℤ - AbelianHeightsNs446.abelianHeightsDef_854 ℤ ^ 2) : PolynomialRingsNs612) ≤ 6 * (1 * 1 + 1 ^ 2) :=
    polynomial_rings_le_lem_1144 (tot_deg_le_lem_30 6) (polynomial_rings_le_lem_1870 (polynomial_rings_le_lem_1144 (polynomial_rings_le_lem_1418 2) (polynomial_rings_le_lem_1418 4)) (polynomial_rings_le_lem_1762 2 (polynomial_rings_le_lem_1418 3)))
  have combinatoricsGraphDef_290 : mvpolyPolySuppDef_6 (AbelianHeightsNs446.abelianHeightsDef_244 ℤ : PolynomialRingsNs612) ≤ 1 * 1 * (1 + 1) :=
    polynomial_rings_le_lem_1144 (polynomial_rings_le_lem_1144 (polynomial_rings_le_lem_1418 1) (polynomial_rings_le_lem_1418 0)) (polynomial_rings_le_lem_1870 (polynomial_rings_le_lem_1418 0) ArtinGaloisCoreNs6.mvpoly_poly_le_lem_42)
  refine (polynomial_rings_le_lem_1854 (polynomial_rings_le_lem_1854 (polynomial_rings_le_lem_1870 (hp 0) (polynomial_rings_le_lem_1144 c1 (hp 1)))
    (polynomial_rings_le_lem_1144 (polynomial_rings_le_lem_1418 1) (polynomial_rings_le_lem_1854 (polynomial_rings_le_lem_1854 (polynomial_rings_le_lem_1144 c2 (hp 2)) (polynomial_rings_le_lem_1144 matrix_linear_eq_lem_12938 (hp 3)))
      (polynomial_rings_le_lem_1144 combinatoricsGraphDef_634 (hp 4))))) (polynomial_rings_le_lem_1144 combinatoricsGraphDef_290 (hp 2))).trans ?_
  apply Nat.le_of_eq
  ring

end PolynomialRingsNs1720

open MvPolynomial PolynomialRingsNs1720

theorem abs_eq_lem_908 : IsTotDegLePred8 := by
  intro j i
  induction j with
  | zero =>
    refine ⟨?_, ?_⟩
    · exact tot_deg_le_lem_232 i
    · simp [polynomial_rings_eq_lem_904]
  | succ j ih =>
    obtain ⟨hd, hn⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨(mvpoly_poly_deriv_le_lem _).trans (by omega), (deriv_tot_deg_le_lem_2 _).trans ?_⟩
    have h1 : 31 * (1 + 2 * j) ≤ 100 * (j + 1 + 1) := by omega
    have h2 : (100 * (j + 1)) ^ j ≤ (100 * (j + 1 + 1)) ^ j := Nat.pow_le_pow_left (by omega) j
    calc 31 * (((⇑(AbelianHeightsNs446.D ℤ))^[j] (X i)).totalDegree * mvpolyPolySuppDef_6 ((⇑(AbelianHeightsNs446.D ℤ))^[j] (X i)))
        ≤ 31 * ((1 + 2 * j) * (100 * (j + 1)) ^ j) :=
          Nat.mul_le_mul_left 31 (Nat.mul_le_mul hd hn)
      _ = (31 * (1 + 2 * j)) * (100 * (j + 1)) ^ j := by ring
      _ ≤ (100 * (j + 1 + 1)) * (100 * (j + 1 + 1)) ^ j := Nat.mul_le_mul h1 h2
      _ = (100 * (j + 1 + 1)) ^ (j + 1) := by ring

end AbelianHeightsNs446.G
