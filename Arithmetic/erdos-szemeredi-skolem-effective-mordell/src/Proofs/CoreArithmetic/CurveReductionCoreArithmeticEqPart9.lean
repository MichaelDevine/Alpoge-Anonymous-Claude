module
public import Proofs.PolynomialRings.CurveReductionPolynomialRingsStruct68
public import Proofs.ArtinGalois.CurveReductionCoeffNatDeg

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {d e n : ℕ} {u v G : R[X][Y]}

theorem core_arithmetic_eq_lem_2872 (A : CoreArithmeticStruct2 d → R) : ArtinGaloisNs2758 d (polynomial_rings_eq_lem_4146 A) := by
  intro i j hij
  by_contra hlt
  exact hij (coeff_eq_zero_lem_104 A (by omega))

theorem core_arithmetic_eq_lem_5554 (A : CoreArithmeticStruct2 n → R) : ArtinGaloisNs2758 n (polynomial_rings_eq_lem_2550 A) := by
  intro i j hij
  by_contra hlt
  exact hij (coeff_eq_zero_lem_88 A (by omega))

theorem coeff_eq_lem_558 (a : Fin (n + 1) × Fin (n - 1)) : ArtinGaloisNs2758 (2 * n) (polynomial_rings_prop_lem_984 R n a) := by
  intro i j hij
  rw [polynomial_rings_prop_lem_984, coeff_monomial] at hij
  split_ifs at hij with hj
  · rw [coeff_monomial] at hij
    split_ifs at hij with hi
    · have := a.1.isLt
      have := a.2.isLt
      omega
    · exact absurd rfl hij
  · exact absurd (coeff_zero i) hij

theorem ArtinGaloisNs2758.smul (h : ArtinGaloisNs2758 d u) (c : R) : ArtinGaloisNs2758 d (c • u) := by
  intro i j hij
  simp only [coeff_smul, smul_eq_mul] at hij
  exact h i j (right_ne_zero_of_mul hij)

theorem ArtinGaloisNs2758.polynomial_rings_eq_lem_2266 (h : ArtinGaloisNs2758 d u) : ArtinGaloisNs2758 (d - 1) (polynomial_rings_eq_lem_2266 u) := by
  intro i j hij
  rw [poly_deriv_coeff_lt_lem, coeff_derivative] at hij
  have := h (i + 1) j (left_ne_zero_of_mul hij)
  omega

theorem ArtinGaloisNs2758.polynomial_rings_eq_lem_660 (hG : ArtinGaloisNs2758 n G) (h : ArtinGaloisNs2758 d u) : ArtinGaloisNs2758 (n + d - 1) (polynomial_rings_eq_lem_660 G u) := by
  exact ((hG.mvpoly_poly_deriv_mem_lem.mul h.polynomial_rings_eq_lem_2266).core_arithmetic_prop_lem_12 (hG.polynomial_rings_eq_lem_2266.mul h.mvpoly_poly_deriv_mem_lem)).mono (by omega)

theorem ArtinGaloisNs2758.polynomial_rings_eq_lem_1032 (hG : ArtinGaloisNs2758 n G) (h : ArtinGaloisNs2758 d u) (h' : ArtinGaloisNs2758 e v) :
    ArtinGaloisNs2758 (n + d + e) (polynomial_rings_eq_lem_1032 G u v) := by
  exact ((h.mul (hG.polynomial_rings_eq_lem_660 h')).mono (by omega)).core_arithmetic_prop_lem_12 ((h'.mul (hG.polynomial_rings_eq_lem_660 h)).mono (by omega))

private theorem nat_deg_lt_lem_26 (hm : G.Monic) (hG : ArtinGaloisNs2758 G.natDegree G) :
    ∀ (k : ℕ) (u : R[X][Y]), u.natDegree < k → ArtinGaloisNs2758 d u → ArtinGaloisNs2758 d (u %ₘ G) := by
  intro k
  induction k with
  | zero => intro u hk; omega
  | succ k ih =>
    intro u hk h
    cases subsingleton_or_nontrivial R with
    | inl hR => exact fun i j hij => absurd (Subsingleton.elim _ _) hij
    | inr hR =>
    rcases eq_or_ne u 0 with rfl | hu0
    · rwa [zero_modByMonic]
    by_cases hlt : u.degree < G.degree
    · rwa [(modByMonic_eq_self_iff hm).2 hlt]
    have hle : G.degree ≤ u.degree := not_lt.1 hlt
    have hN : G.natDegree ≤ u.natDegree := natDegree_le_natDegree hle
    have hud := h.nat_deg_abs_le_lem_2
    set t : R[X][Y] := C u.leadingCoeff * Y ^ (u.natDegree - G.natDegree) with ht
    have IsPolyCoeffNatDegLePred6 := div_wf_lemma ⟨hle, hu0⟩ hm
    have key : u %ₘ G = (u - G * t) %ₘ G := by
      rw [sub_modByMonic, self_mul_modByMonic hm, sub_zero]
    have h_le_hyp_7034 : ArtinGaloisNs2758 d (u - G * t) := by
      refine h.core_arithmetic_prop_lem_12 ((hG.mul ((coeff_eq_of_nat_deg_lem_2 (h.coeff_nat_deg_abs_eq_zero_lem u.natDegree)).mul
        (deriv_coeff_eq_lem_78.pow (u.natDegree - G.natDegree)))).mono ?_)
      omega
    rw [key]
    rcases eq_or_ne (u - G * t) 0 with h0 | h0
    · rw [h0, zero_modByMonic]
      exact fun i j hij => by simp at hij
    exact ih _ ((natDegree_lt_natDegree h0 IsPolyCoeffNatDegLePred6).trans_le (Nat.lt_succ_iff.1 hk)) h_le_hyp_7034

theorem ArtinGaloisNs2758.matrix_linear_prop_of_nat_deg_lem (hm : G.Monic) (hG : ArtinGaloisNs2758 G.natDegree G) (h : ArtinGaloisNs2758 d u) :
    ArtinGaloisNs2758 d (u %ₘ G) := by
  exact nat_deg_lt_lem_26 hm hG (u.natDegree + 1) u (Nat.lt_succ_self _) h

theorem ArtinGaloisNs2758.coeffNatDegSumDef_20 {a b c : R[X][Y]} (ha : ArtinGaloisNs2758 e a) (hb : ArtinGaloisNs2758 e b) (hc : ArtinGaloisNs2758 e c) (d : ℕ)
    (q : R[X][Y]) : ArtinGaloisNs2758 (d * e) (coeffNatDegSumDef_20 d q a b c) := by
  refine ArtinGaloisNs2758.core_arithmetic_prop_lem_8 _ fun j hj => ArtinGaloisNs2758.core_arithmetic_prop_lem_8 _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  have h0 : ArtinGaloisNs2758 0 (algebraMap R R[X][Y] ((q.coeff j).coeff i)) := by
    rw [Polynomial.algebraMap_apply]
    exact coeff_eq_of_nat_deg_lem_2 (by simp)
  refine (((h0.mul (hb.pow i)).mul (hc.pow j)).mul (ha.pow (d - i - j))).mono (le_of_eq ?_)
  have hd : i + j + (d - i - j) = d := by omega
  calc 0 + i * e + j * e + (d - i - j) * e = (i + j + (d - i - j)) * e := by ring
    _ = d * e := by rw [hd]

theorem core_arithmetic_eq_lem_7376 [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) (d : ℕ) (q : R[X][Y]) (a b c : S) :
    f (coeffNatDegSumDef_20 d q a b c) = coeffNatDegSumDef_20 d q (f a) (f b) (f c) := by
  simp only [coeffNatDegSumDef_20, map_sum, map_mul, map_pow, AlgHom.commutes]

theorem core_arithmetic_eq_lem_24518 (f : R →+* S) (d : ℕ) (q a b c : R[X][Y]) :
    coeffNatDegSumDef_20 d (q.map (mapRingHom f)) (a.map (mapRingHom f)) (b.map (mapRingHom f)) (c.map (mapRingHom f)) =
      (coeffNatDegSumDef_20 d q a b c).map (mapRingHom f) := by
  simp [coeffNatDegSumDef_20, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, coeff_map]

theorem sum_mem_lem_200 [Algebra R S] {α : Type} (s : Finset α) (d : ℕ) (t : α → R) (q : α → R[X][Y])
    (a b c : S) : coeffNatDegSumDef_20 d (∑ l ∈ s, t l • q l) a b c = ∑ l ∈ s, t l • coeffNatDegSumDef_20 d (q l) a b c := by
  simp only [coeffNatDegSumDef_20, finsetSum_coeff, coeff_smul, smul_eq_mul, map_sum, map_mul, Finset.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def]
  ring

theorem ArtinGaloisNs2758.core_arithmetic_eq_lem_3334 [Algebra R S] (h : ArtinGaloisNs2758 d u) (w a b : S) :
    Arithmetic2.CurveReduction.coeffNatDegSumDef_20 d u w (a * w) (b * w) = w ^ d * aevalAeval a b u := by
  rw [h.artin_galois_eq_lem_3922, ← artin_galois_eq_lem_1866, mul_one, mul_comm a, mul_comm b]

theorem PolynomialRingsNs1922.coeffNatDegSumDef_20 {ι : Type} {E A B C : PolynomialRingsStruct126 ι} (hE : PolynomialRingsNs1922 E) (hA : PolynomialRingsNs1922 A) (hB : PolynomialRingsNs1922 B)
    (hC : PolynomialRingsNs1922 C) (d : ℕ) : PolynomialRingsNs1922 fun R _ x => Arithmetic2.CurveReduction.coeffNatDegSumDef_20 d (E R x) (A R x) (B R x) (C R x) := by
  intro R S _ _ f x
  simp only [hE R S f x, hA R S f x, hB R S f x, hC R S f x]
  exact core_arithmetic_eq_lem_24518 f d _ _ _ _

end Arithmetic2.CurveReduction
