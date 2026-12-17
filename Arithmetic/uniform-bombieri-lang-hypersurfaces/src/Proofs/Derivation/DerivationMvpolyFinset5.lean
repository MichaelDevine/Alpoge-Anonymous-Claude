import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.MvPolynomial.Mvpoly23
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq6

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.G

namespace DerivationMvpolyNs34

open MvPolynomial

abbrev aux_sym_2651 : Type := MvPolynomial (Fin 5) ℤ

theorem aux_eq_lem_4613 (f : aux_sym_2651) : aux_sym_8266.D ℤ f = pderiv 0 f - (2 * aux_sym_8266.aux_sym_2453 ℤ ^ 2 * (2 * aux_sym_8266.aux_sym_6285 ℤ - 1)) * pderiv 1 f +
    aux_sym_8266.aux_sym_2453 ℤ * ((aux_sym_8266.aux_sym_7821 ℤ ^ 2 - aux_sym_8266.auxDef_14107 ℤ) * pderiv 2 f + (4 * (aux_sym_8266.aux_sym_7821 ℤ * aux_sym_8266.auxDef_14107 ℤ - aux_sym_8266.auxDef_12785 ℤ)) * pderiv 3 f +
      (6 * (aux_sym_8266.aux_sym_7821 ℤ * aux_sym_8266.auxDef_12785 ℤ - aux_sym_8266.auxDef_14107 ℤ ^ 2)) * pderiv 4 f) + aux_sym_8266.aux_sym_2906 ℤ * pderiv 2 f := by
  simp only [aux_sym_8266.D, aux_sym_8266.e, aux_sym_8266.aux_sym_5926, Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply,
    smul_eq_mul]

theorem mvpoly_le_lem_279 {a b : aux_sym_2651} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a + b).totalDegree ≤ n :=
  (totalDegree_add a b).trans (max_le ha hb)

theorem mvpoly_le_lem_71 {a b : aux_sym_2651} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a - b).totalDegree ≤ n :=
  (totalDegree_sub a b).trans (max_le ha hb)

theorem mvpoly_le_lem_234 {a b : aux_sym_2651} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a * b).totalDegree ≤ p + q :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

theorem mvpoly_le_lem_95 {a : aux_sym_2651} {p : ℕ} (n : ℕ) (ha : a.totalDegree ≤ p) :
    (a ^ n).totalDegree ≤ n * p :=
  (totalDegree_pow a n).trans (Nat.mul_le_mul_left n ha)

theorem mvpoly_le_lem_350 (i : Fin 5) : (X i : aux_sym_2651).totalDegree ≤ 1 := by
  rw [totalDegree_X]

theorem mvpoly_le_lem_5 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : aux_sym_2651).totalDegree ≤ 0 := by
  rw [← map_ofNat C n, totalDegree_C]

theorem mvpoly_le_lem_83 : (1 : aux_sym_2651).totalDegree ≤ 0 := by
  rw [totalDegree_one]

theorem mvpoly_le_lem_261 (i : Fin 5) (f : aux_sym_2651) : (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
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

theorem mvpoly_le_lem_2 (f : aux_sym_2651) : (aux_sym_8266.D ℤ f).totalDegree ≤ f.totalDegree + 2 := by
  rcases Nat.eq_zero_or_pos f.totalDegree with h0 | hpos
  · rw [totalDegree_eq_zero_iff_eq_C.mp h0, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap,
      totalDegree_zero]
    exact Nat.zero_le _
  · have hp : ∀ k : Fin 5, (pderiv k f).totalDegree ≤ f.totalDegree - 1 := fun k => mvpoly_le_lem_261 k f
    have key : (aux_sym_8266.D ℤ f).totalDegree ≤ 3 + (f.totalDegree - 1) := by
      rw [aux_eq_lem_4613]
      refine mvpoly_le_lem_279 (mvpoly_le_lem_279 (mvpoly_le_lem_71 ?_ ?_) ?_) ?_
      · exact (hp 0).trans (by omega)
      · refine (mvpoly_le_lem_234 (mvpoly_le_lem_234 (mvpoly_le_lem_234 (mvpoly_le_lem_5 2) (mvpoly_le_lem_95 2 (mvpoly_le_lem_350 1)))
          (mvpoly_le_lem_71 (mvpoly_le_lem_234 (mvpoly_le_lem_5 2) (mvpoly_le_lem_350 0)) (mvpoly_le_lem_83.trans (Nat.zero_le 1)))) (hp 1)).trans ?_
        omega
      · refine (mvpoly_le_lem_234 (mvpoly_le_lem_350 1) (mvpoly_le_lem_279 (n := 2 + (f.totalDegree - 1)) (mvpoly_le_lem_279 ?_ ?_) ?_)).trans
          (Nat.le_of_eq (by omega))
        · exact (mvpoly_le_lem_234 (mvpoly_le_lem_71 (mvpoly_le_lem_95 2 (mvpoly_le_lem_350 2)) ((mvpoly_le_lem_350 3).trans (by omega))) (hp 2)).trans
            (by omega)
        · exact (mvpoly_le_lem_234 (mvpoly_le_lem_234 (mvpoly_le_lem_5 4)
            (mvpoly_le_lem_71 (mvpoly_le_lem_234 (mvpoly_le_lem_350 2) (mvpoly_le_lem_350 3)) ((mvpoly_le_lem_350 4).trans (by omega)))) (hp 3)).trans
            (by omega)
        · exact (mvpoly_le_lem_234 (mvpoly_le_lem_234 (mvpoly_le_lem_5 6)
            (mvpoly_le_lem_71 (mvpoly_le_lem_234 (mvpoly_le_lem_350 2) (mvpoly_le_lem_350 4)) (mvpoly_le_lem_95 2 (mvpoly_le_lem_350 3)))) (hp 4)).trans (by omega)
      · exact (mvpoly_le_lem_234 (mvpoly_le_lem_234 (mvpoly_le_lem_234 (mvpoly_le_lem_350 1) (mvpoly_le_lem_350 0)) (mvpoly_le_lem_71 (mvpoly_le_lem_350 0)
          (mvpoly_le_lem_83.trans (Nat.zero_le 1)))) (hp 2)).trans (by omega)
    omega

theorem aux_eq_lem_2250 (i : Fin 5) : aux_sym_1060 (X i : aux_sym_2651) = 1 := by
  rw [X, AuxNs4928.aux_eq_lem_10134]
  rfl

theorem aux_eq_lem_13664 (f : aux_sym_2651) : aux_sym_1060 (-f) = aux_sym_1060 f := by
  unfold aux_sym_1060
  rw [support_neg]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_neg, Int.natAbs_neg]

theorem aux_le_lem_9367 (f g : aux_sym_2651) : aux_sym_1060 (f - g) ≤ aux_sym_1060 f + aux_sym_1060 g := by
  rw [sub_eq_add_neg, ← aux_eq_lem_13664 g]
  exact AuxNs4928.aux_le_lem_10031 _ _

theorem aux_eq_lem_13119 (n : ℕ) [n.AtLeastTwo] : aux_sym_1060 (OfNat.ofNat n : aux_sym_2651) = n := by
  rw [← map_ofNat C n, AuxNs4928.mvpoly_eq_lem_60]
  rfl

theorem aux_le_lem_6170 {a b : aux_sym_2651} {p q : ℕ} (ha : aux_sym_1060 a ≤ p) (hb : aux_sym_1060 b ≤ q) :
    aux_sym_1060 (a * b) ≤ p * q :=
  (AuxNs4928.aux_le_lem_3409 a b).trans (Nat.mul_le_mul ha hb)

theorem aux_le_lem_10094 {a b : aux_sym_2651} {p q : ℕ} (ha : aux_sym_1060 a ≤ p) (hb : aux_sym_1060 b ≤ q) :
    aux_sym_1060 (a + b) ≤ p + q :=
  (AuxNs4928.aux_le_lem_10031 a b).trans (Nat.add_le_add ha hb)

theorem aux_le_lem_10136 {a b : aux_sym_2651} {p q : ℕ} (ha : aux_sym_1060 a ≤ p) (hb : aux_sym_1060 b ≤ q) :
    aux_sym_1060 (a - b) ≤ p + q :=
  (aux_le_lem_9367 a b).trans (Nat.add_le_add ha hb)

theorem aux_le_lem_9585 {a : aux_sym_2651} {p : ℕ} (n : ℕ) (ha : aux_sym_1060 a ≤ p) : aux_sym_1060 (a ^ n) ≤ p ^ n :=
  (AuxNs4928.le_of_mvpoly_lem_127 a n).trans (Nat.pow_le_pow_left ha n)

theorem aux_le_lem_7827 (i : Fin 5) : aux_sym_1060 (X i : aux_sym_2651) ≤ 1 := (aux_eq_lem_2250 i).le

theorem aux_le_lem_1516 (n : ℕ) [n.AtLeastTwo] : aux_sym_1060 (OfNat.ofNat n : aux_sym_2651) ≤ n := (aux_eq_lem_13119 n).le

theorem mvpoly_le_lem_214 (f : aux_sym_2651) : aux_sym_1060 (aux_sym_8266.D ℤ f) ≤ 31 * (f.totalDegree * aux_sym_1060 f) := by
  have hp : ∀ k : Fin 5, aux_sym_1060 (pderiv k f) ≤ f.totalDegree * aux_sym_1060 f :=
    fun k => (aux_lem_11785 (Fin 5) k f).1
  rw [aux_eq_lem_4613]
  have c1 : aux_sym_1060 (2 * aux_sym_8266.aux_sym_2453 ℤ ^ 2 * (2 * aux_sym_8266.aux_sym_6285 ℤ - 1) : aux_sym_2651) ≤ 2 * 1 ^ 2 * (2 * 1 + 1) :=
    aux_le_lem_6170 (aux_le_lem_6170 (aux_le_lem_1516 2) (aux_le_lem_9585 2 (aux_le_lem_7827 1)))
      (aux_le_lem_10136 (aux_le_lem_6170 (aux_le_lem_1516 2) (aux_le_lem_7827 0)) AuxNs4928.mvpoly_le_lem_54)
  have c2 : aux_sym_1060 (aux_sym_8266.aux_sym_7821 ℤ ^ 2 - aux_sym_8266.auxDef_14107 ℤ : aux_sym_2651) ≤ 1 ^ 2 + 1 :=
    aux_le_lem_10136 (aux_le_lem_9585 2 (aux_le_lem_7827 2)) (aux_le_lem_7827 3)
  have aux_sym_10146 : aux_sym_1060 (4 * (aux_sym_8266.aux_sym_7821 ℤ * aux_sym_8266.auxDef_14107 ℤ - aux_sym_8266.auxDef_12785 ℤ) : aux_sym_2651) ≤ 4 * (1 * 1 + 1) :=
    aux_le_lem_6170 (aux_le_lem_1516 4) (aux_le_lem_10136 (aux_le_lem_6170 (aux_le_lem_7827 2) (aux_le_lem_7827 3)) (aux_le_lem_7827 4))
  have aux_sym_10046 : aux_sym_1060 (6 * (aux_sym_8266.aux_sym_7821 ℤ * aux_sym_8266.auxDef_12785 ℤ - aux_sym_8266.auxDef_14107 ℤ ^ 2) : aux_sym_2651) ≤ 6 * (1 * 1 + 1 ^ 2) :=
    aux_le_lem_6170 (aux_le_lem_1516 6) (aux_le_lem_10136 (aux_le_lem_6170 (aux_le_lem_7827 2) (aux_le_lem_7827 4)) (aux_le_lem_9585 2 (aux_le_lem_7827 3)))
  have aux_sym_4544 : aux_sym_1060 (aux_sym_8266.aux_sym_2906 ℤ : aux_sym_2651) ≤ 1 * 1 * (1 + 1) :=
    aux_le_lem_6170 (aux_le_lem_6170 (aux_le_lem_7827 1) (aux_le_lem_7827 0)) (aux_le_lem_10136 (aux_le_lem_7827 0) AuxNs4928.mvpoly_le_lem_54)
  refine (aux_le_lem_10094 (aux_le_lem_10094 (aux_le_lem_10136 (hp 0) (aux_le_lem_6170 c1 (hp 1)))
    (aux_le_lem_6170 (aux_le_lem_7827 1) (aux_le_lem_10094 (aux_le_lem_10094 (aux_le_lem_6170 c2 (hp 2)) (aux_le_lem_6170 aux_sym_10146 (hp 3)))
      (aux_le_lem_6170 aux_sym_10046 (hp 4))))) (aux_le_lem_6170 aux_sym_4544 (hp 2))).trans ?_
  apply Nat.le_of_eq
  ring

end DerivationMvpolyNs34

open MvPolynomial DerivationMvpolyNs34

theorem aux_lem_19739 : mvpolyDef_237 := by
  intro j i
  induction j with
  | zero =>
    refine ⟨?_, ?_⟩
    · exact mvpoly_le_lem_350 i
    · simp [aux_eq_lem_2250]
  | succ j ih =>
    obtain ⟨hd, hn⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨(mvpoly_le_lem_2 _).trans (by omega), (mvpoly_le_lem_214 _).trans ?_⟩
    have h1 : 31 * (1 + 2 * j) ≤ 100 * (j + 1 + 1) := by omega
    have h2 : (100 * (j + 1)) ^ j ≤ (100 * (j + 1 + 1)) ^ j := Nat.pow_le_pow_left (by omega) j
    calc 31 * (((⇑(aux_sym_8266.D ℤ))^[j] (X i)).totalDegree * aux_sym_1060 ((⇑(aux_sym_8266.D ℤ))^[j] (X i)))
        ≤ 31 * ((1 + 2 * j) * (100 * (j + 1)) ^ j) :=
          Nat.mul_le_mul_left 31 (Nat.mul_le_mul hd hn)
      _ = (31 * (1 + 2 * j)) * (100 * (j + 1)) ^ j := by ring
      _ ≤ (100 * (j + 1 + 1)) * (100 * (j + 1 + 1)) ^ j := Nat.mul_le_mul h1 h2
      _ = (100 * (j + 1 + 1)) ^ (j + 1) := by ring

end aux_sym_8266.G
