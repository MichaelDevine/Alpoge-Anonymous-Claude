module
public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open Polynomial IntermediateField

namespace ArtinGaloisNs906

section h_step_hyp_43856
variable {K L : Type} [Field K] [Field L]

theorem mvpoly_poly_val_iff_lem (O : ValuationSubring K) (z : K) : O.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ O := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [← ValuationSubring.valuation_le_one_iff, not_le,
      Valuation.one_lt_val_iff _ (inv_ne_zero hz),
      inv_inv]
    simp [hz]

theorem val_iff_lem_14 (O : ValuationSubring K) (z : K) :
    O.valuation z = 1 ↔ z ∈ O ∧ ¬ O.valuation z < 1 := by
  rw [← ValuationSubring.valuation_le_one_iff, not_lt, le_antisymm_iff]

variable {O : ValuationSubring K} {O' : ValuationSubring L} {g : K →+* L}

theorem val_iff_lem_372 (h : O'.comap g = O) (z : K) : O'.valuation (g z) < 1 ↔ O.valuation z < 1 := by
  rw [mvpoly_poly_val_iff_lem, mvpoly_poly_val_iff_lem, ← h, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem val_iff_lem_24 (h : O'.comap g = O) (z : K) : O'.valuation (g z) = 1 ↔ O.valuation z = 1 := by
  rw [val_iff_lem_14, val_iff_lem_14, val_iff_lem_372 h, ← h, ValuationSubring.mem_comap]

theorem polynomial_rings_ne_lem (h : O'.comap g = O) (hO : O ≠ ⊤) : O' ≠ ⊤ := by
  rintro rfl
  apply hO
  rw [← h]
  ext z
  simp

theorem sum_lt_lem_26 {x y : K} (hx : O.valuation x < 1) (hy : O.valuation y < 1) :
    O.valuation (x - y) < 1 := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])

theorem linear_recurrence_le_lem_2 {x y : K} (hx : x ∈ O) (hy : O.valuation y < 1) : O.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt
    (mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).mpr hx)) hy

theorem artin_galois_mem_of_poly_coeff_lem_6 (p : K[X]) (hp : p.Monic) (hc : ∀ n, p.coeff n ∈ O) {z : K}
    (hz : p.eval z = 0) :
    z ∈ O := by
  have hl : p ∈ lifts (algebraMap O K) := (lifts_iff_coeff_lifts p).mpr fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hm⟩ := lifts_and_natDegree_eq_and_monic hl hp
  have hi : IsIntegral O z := ⟨q, hm, by rw [← eval_map, hq, hz]⟩
  obtain ⟨r, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).mp hi
  exact r.2

end h_step_hyp_43856

section ArtinGaloisNs2148
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {O : ValuationSubring K}

theorem val_mem_lem_68 {z : K} (hz : WittSubspaceNs64 O z) : z ∈ O := by
  have := hz X X_ne_zero
  rw [aeval_X] at this
  rw [← ValuationSubring.valuation_le_one_iff]
  exact this.le

theorem abs_mem_lem_398 {z : K} (hz : WittSubspaceNs64 O z) (q : ℚ) : (q : K) ∈ O := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have := hz (C q) (C_ne_zero.mpr hq)
    rw [aeval_C, eq_ratCast] at this
    rw [← ValuationSubring.valuation_le_one_iff]
    exact this.le

theorem artin_galois_prop_lem_750 {O' : ValuationSubring L} {g : K →+* L} (h : O'.comap g = O) {x : K}
    (hx : WittSubspaceNs64 O' (g x)) : WittSubspaceNs64 O x := fun p hp => by
  have := hx p hp
  rwa [show aeval (g x) p = g (aeval x p) from aeval_algHom_apply g.toRatAlgHom x p,
    val_iff_lem_24 h] at this

def artinGaloisDef_982 (O : ValuationSubring K) (hq : ∀ q : ℚ, (q : K) ∈ O) : Subalgebra ℚ K :=
  { O.toSubring with algebraMap_mem' := fun q => (eq_ratCast (algebraMap ℚ K) q).symm ▸ hq q }

theorem artin_galois_eq_lem_9708 {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (x y : A) (G : BinaryPolynomial) : aevalAeval (φ x) (φ y) G = φ (aevalAeval x y G) := by
  have : (aevalAeval (φ x) (φ y) : BinaryPolynomial →ₐ[ℚ] B) = φ.comp (aevalAeval x y) :=
    (aevalAevalEquiv ℚ B).symm.injective (by simp)
  exact congr($this G)

theorem artin_galois_mem_of_mvpoly_poly_lem_90 (hq : ∀ q : ℚ, (q : K) ∈ O) {x : K} (hx : x ∈ O) (p : ℚ[X]) : aeval x p ∈ O := by
  have h : aeval x p = (artinGaloisDef_982 O hq).val (aeval (⟨x, hx⟩ : artinGaloisDef_982 O hq) p) :=
    aeval_algHom_apply (artinGaloisDef_982 O hq).val (⟨x, hx⟩ : artinGaloisDef_982 O hq) p
  rw [h]
  exact (aeval (⟨x, hx⟩ : artinGaloisDef_982 O hq) p).2

theorem witt_subspace_mem_of_zmod_lem (P : Plane K) (hq : ∀ q : ℚ, (q : K) ∈ O) (hx : P.x ∈ O) (hy : P.y ∈ O) (G : BinaryPolynomial) :
    P.polynomial_rings_eq_lem_74 G ∈ O := by
  have h : P.polynomial_rings_eq_lem_74 G =
      (artinGaloisDef_982 O hq).val (aevalAeval (⟨P.x, hx⟩ : artinGaloisDef_982 O hq) ⟨P.y, hy⟩ G) :=
    artin_galois_eq_lem_9708 (artinGaloisDef_982 O hq).val ⟨P.x, hx⟩ ⟨P.y, hy⟩ G
  rw [h]
  exact (aevalAeval (⟨P.x, hx⟩ : artinGaloisDef_982 O hq) ⟨P.y, hy⟩ G).2

theorem core_arithmetic_eq_lem_14874 {P : Plane K} {P' : Plane L} (g : K →+* L) (hx : P'.x = g P.x) (hy : P'.y = g P.y)
    (G : BinaryPolynomial) : P'.polynomial_rings_eq_lem_74 G = g (P.polynomial_rings_eq_lem_74 G) := by
  rw [Plane.polynomial_rings_eq_lem_74, Plane.polynomial_rings_eq_lem_74, hx, hy]
  exact artin_galois_eq_lem_9708 g.toRatAlgHom P.x P.y G

theorem artin_galois_eq_lem_6436 (x y : K) (n : ℕ) (p : ℚ[X]) :
    aevalAeval x y (monomial n p : BinaryPolynomial) = aeval x p * y ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]

theorem artin_galois_eq_lem_1058 (P : Plane K) (f : BinaryPolynomial) (q : ℚ) : P.polynomial_rings_eq_lem_74 (f - C (C q)) = P.polynomial_rings_eq_lem_74 f - q := by
  rw [Plane.polynomial_rings_eq_lem_74, Plane.polynomial_rings_eq_lem_74, map_sub, aevalAeval_C, aeval_C, eq_ratCast]

theorem poly_abs_eq_zero_lem_2 (P : Plane K) (f : BinaryPolynomial) : P.polynomial_rings_eq_lem_74 f = (f.map (aeval P.x).toRingHom).eval P.y := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [Plane.polynomial_rings_eq_lem_74] at *; rw [map_add, hp, hq, Polynomial.map_add, eval_add]
  | monomial n p =>
    rw [Plane.polynomial_rings_eq_lem_74, artin_galois_eq_lem_6436, Polynomial.map_monomial, eval_monomial]
    rfl

theorem deriv_eq_zero_lem_148 (D : Derivation ℚ K K) (q : ℚ) : D (q : K) = 0 := by
  rw [← eq_ratCast (algebraMap ℚ K) q]
  exact D.map_algebraMap q

theorem poly_deriv_abs_eq_lem_2 (P : Plane K) (G : BinaryPolynomial) : P.D₂ (P.polynomial_rings_eq_lem_74 G) = P.polynomial_rings_eq_lem_74 (derivative G) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Plane.polynomial_rings_eq_lem_74] at *
    rw [map_add, map_add, hp, hq, derivative_add, map_add]
  | monomial n p =>
    rw [Plane.polynomial_rings_eq_lem_74, Plane.polynomial_rings_eq_lem_74, derivative_monomial, artin_galois_eq_lem_6436, artin_galois_eq_lem_6436,
      Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval, P.dual.2.2.1, P.dual.2.2.2]
    simp only [map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul, mul_one]
    ring

theorem deg_nat_deg_val_ne_lem {f : BinaryPolynomial} (hf : f.Monic) (hd : 0 < f.natDegree) (c : ℚ) : (f - C (C c)).Monic :=
  hf.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hd))

end ArtinGaloisNs2148

section CoreArithmeticNs2430
variable {K : Type} [Field K] [CharZero K]

theorem polynomial_rings_mem_of_has_deriv_deriv_lem (hS : ConvexMeasureNs18) (P : Plane K) (O : ValuationSubring K) (f : BinaryPolynomial) (a b : ℚ) (s : K)
    (hf : f.Monic) (hd : 0 < f.natDegree) (hab : a ≠ b) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : Smooth2 (f - C (C a)))
    (hx : WittSubspaceNs64 O P.x) (hG : O.valuation (P.polynomial_rings_eq_lem_74 f - a) < 1) (h0 : P.polynomial_rings_eq_lem_74 f - a ≠ 0)
    (hs : s ^ 3 * (P.polynomial_rings_eq_lem_74 f - b) = P.polynomial_rings_eq_lem_74 f - a) :
    P.y ∈ O ∧ s ∈ O ∧ P.polynomial_rings_eq_lem_74 (derivative f) ≠ 0 ∧ (P.polynomial_rings_eq_lem_74 (derivative f))⁻¹ ∈ O ∧ s ≠ 0 ∧
      P.matrix_linear_eq_lem_128 P.x s = P.polynomial_rings_eq_lem_74 (derivative f) * (a - b) / (3 * s ^ 2 * (P.polynomial_rings_eq_lem_74 f - b) ^ 2) := by
  have hq := abs_mem_lem_398 hx
  have h_eq_hyp_5250 := val_mem_lem_68 hx
  have h_eq_hyp_7290 : P.polynomial_rings_eq_lem_74 f - a ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff]
    exact hG.le
  have h_mem_hyp_1946 : P.polynomial_rings_eq_lem_74 f ∈ O := by simpa using add_mem h_eq_hyp_7290 (hq a)
  have h_mem_hyp_2612 : P.y ∈ O := by
    refine artin_galois_mem_of_poly_coeff_lem_6 (f.map (aeval P.x).toRingHom - C (P.polynomial_rings_eq_lem_74 f)) ?_ (fun n => ?_) ?_
    · exact (hf.map _).sub_of_left (degree_C_le.trans_lt
        (by rw [hf.degree_map]; exact natDegree_pos_iff_degree_pos.mp hd))
    · rw [coeff_sub, coeff_map, coeff_C]
      split_ifs
      · exact sub_mem (artin_galois_mem_of_mvpoly_poly_lem_90 hq h_eq_hyp_5250 _) h_mem_hyp_1946
      · rw [sub_zero]
        exact artin_galois_mem_of_mvpoly_poly_lem_90 hq h_eq_hyp_5250 _
    · rw [eval_sub, eval_C, ← poly_abs_eq_zero_lem_2, sub_self]
  have h_step_hyp_46372 : O.valuation ((a : K) - b) = 1 := by
    have := hx (C (a - b)) (C_ne_zero.mpr (sub_ne_zero.mpr hab))
    rwa [aeval_C, eq_ratCast, Rat.cast_sub] at this
  have h_eq_hyp_696 : P.polynomial_rings_eq_lem_74 f - b ≠ 0 ∧ (P.polynomial_rings_eq_lem_74 f - b)⁻¹ ∈ O := by
    have : ¬ O.valuation (P.polynomial_rings_eq_lem_74 f - b) < 1 := fun h => by
      have h2 := sum_lt_lem_26 h hG
      rw [show P.polynomial_rings_eq_lem_74 f - b - (P.polynomial_rings_eq_lem_74 f - a) = (a : K) - b by ring, h_step_hyp_46372] at h2
      exact lt_irrefl _ h2
    rw [mvpoly_poly_val_iff_lem, not_or, not_not] at this
    exact this
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply h0
    rw [← hs]
    ring
  have h_eq_hyp_2826 : s ∈ O := by
    refine artin_galois_mem_of_poly_coeff_lem_6 (X ^ 3 - C (s ^ 3)) (monic_X_pow_sub_C _ (by norm_num)) (fun n => ?_) ?_
    · have h3 : s ^ 3 ∈ O := by
        rw [show s ^ 3 = (P.polynomial_rings_eq_lem_74 f - a) * (P.polynomial_rings_eq_lem_74 f - b)⁻¹ by rw [← hs]; field_simp [h_eq_hyp_696.1]]
        exact mul_mem h_eq_hyp_7290 h_eq_hyp_696.2
      rw [coeff_sub, coeff_X_pow, coeff_C]
      split_ifs <;> first | omega | simp [h3, O.one_mem]
    · rw [eval_sub, eval_pow, eval_X, eval_C, sub_self]
  obtain ⟨w, p, q, hw, hpq⟩ := hS _ (deg_nat_deg_val_ne_lem hf hd a) polynomial_rings_eq_of_mvpoly_poly_lem_560
  rw [derivative_sub, derivative_C, sub_zero] at hpq
  have e := congrArg P.polynomial_rings_eq_lem_74 hpq
  rw [show P.polynomial_rings_eq_lem_74 (p * (f - C (C a)) + q * derivative f) =
      P.polynomial_rings_eq_lem_74 p * P.polynomial_rings_eq_lem_74 (f - C (C a)) + P.polynomial_rings_eq_lem_74 q * P.polynomial_rings_eq_lem_74 (derivative f) by
        simp only [Plane.polynomial_rings_eq_lem_74, map_add, map_mul],
    artin_galois_eq_lem_1058, show P.polynomial_rings_eq_lem_74 (C w) = aeval P.x w from aevalAeval_C _ _ _] at e
  have hfy : P.polynomial_rings_eq_lem_74 (derivative f) ≠ 0 ∧ (P.polynomial_rings_eq_lem_74 (derivative f))⁻¹ ∈ O := by
    have : ¬ O.valuation (P.polynomial_rings_eq_lem_74 (derivative f)) < 1 := fun h => by
      have h2 := Valuation.map_add_lt _ (linear_recurrence_le_lem_2 (witt_subspace_mem_of_zmod_lem P hq h_eq_hyp_5250 h_mem_hyp_2612 p) hG)
        (linear_recurrence_le_lem_2 (witt_subspace_mem_of_zmod_lem P hq h_eq_hyp_5250 h_mem_hyp_2612 q) h)
      rw [e, hx w hw] at h2
      exact lt_irrefl _ h2
    rw [mvpoly_poly_val_iff_lem, not_or, not_not] at this
    exact this
  refine ⟨h_mem_hyp_2612, h_eq_hyp_2826, hfy.1, hfy.2, hs0, ?_⟩
  have hD := congrArg P.D₂ hs
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, poly_deriv_abs_eq_lem_2, deriv_eq_zero_lem_148, sub_zero,
    smul_eq_mul, nsmul_eq_mul] at hD
  rw [Plane.matrix_linear_eq_lem_128, P.dual.1, P.dual.2.2.1, one_mul, zero_mul, sub_zero,
    eq_div_iff (mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero _ hs0)) (pow_ne_zero _ h_eq_hyp_696.1))]
  norm_num at hD
  linear_combination (P.polynomial_rings_eq_lem_74 f - b) * hD - P.polynomial_rings_eq_lem_74 (derivative f) * hs

end CoreArithmeticNs2430

theorem nat_deg_lt_lem_40 (hS : ConvexMeasureNs18) (hF : Frame) (hV : IsMatrixLinearEqZeroPred40) (hH : ValStruct32) : PolynomialRingsStruct236 := by
  intro K _ _ P s f A₁ A₂ B a b hK hf hab hs hsa finrank_le_lem_260 h₁ h₂ hB O hO
  have hd : 0 < f.natDegree := by
    have := h₁.1
    rw [natDegree_sub_C] at this
    omega
  by_cases h0 : P.polynomial_rings_eq_lem_74 f - a = 0 ∨ P.polynomial_rings_eq_lem_74 f - b = 0
  · refine ⟨0, O.zero_mem, 0, O.zero_mem, 0, O.zero_mem, ?_⟩
    rcases h0 with h0 | h0 <;> simp [h0]
  rw [not_or] at h0
  obtain ⟨ha0, polynomial_rings_eq_lem_496⟩ := h0
  have hq : ∀ q : ℚ, (q : K) ∈ O := abs_mem_lem_398 hO.2.choose_spec
  have hA : P.polynomial_rings_eq_lem_74 (A₁ * A₂ * B) = P.polynomial_rings_eq_lem_74 A₁ * P.polynomial_rings_eq_lem_74 A₂ * P.polynomial_rings_eq_lem_74 B := by simp only [Plane.polynomial_rings_eq_lem_74, map_mul]
  have hab' : (a : K) - b ≠ 0 := by rwa [sub_ne_zero, Ne, Rat.cast_inj]
  by_cases c1 : WittSubspaceNs64 O P.x ∧ O.valuation (P.polynomial_rings_eq_lem_74 f - a) < 1
  · obtain ⟨hy, h_eq_hyp_2826, hfy, h_step_hyp_7052, hs0, hj⟩ := polynomial_rings_mem_of_has_deriv_deriv_lem hS P O f a b s hf hd hab hsa c1.1 c1.2 ha0 hs
    have h_eq_hyp_5250 := val_mem_lem_68 c1.1
    refine ⟨P.x, h_eq_hyp_5250, s, h_eq_hyp_2826, 27 * P.polynomial_rings_eq_lem_74 (A₁ * A₂ * B) * (P.polynomial_rings_eq_lem_74 f - b) ^ 3 *
      (P.polynomial_rings_eq_lem_74 (derivative f))⁻¹ ^ 3 * (((a - b)⁻¹ : ℚ) : K) ^ 3, ?_, ?_⟩
    · refine mul_mem (mul_mem (mul_mem (mul_mem (by simp) (witt_subspace_mem_of_zmod_lem P hq h_eq_hyp_5250 hy _))
        (pow_mem (sub_mem (witt_subspace_mem_of_zmod_lem P hq h_eq_hyp_5250 hy _) (hq b)) _)) (pow_mem h_step_hyp_7052 _)) (pow_mem (hq _) _)
    · rw [hj, ← hs]
      push_cast
      field_simp
      ring
  by_cases c2 : WittSubspaceNs64 O P.x ∧ O.valuation (P.polynomial_rings_eq_lem_74 f - b) < 1
  · have hs0 : s ≠ 0 := by
      rintro rfl
      apply ha0
      rw [← hs]
      ring
    have hs' : s⁻¹ ^ 3 * (P.polynomial_rings_eq_lem_74 f - a) = P.polynomial_rings_eq_lem_74 f - b := by
      rw [← hs]
      field_simp
    obtain ⟨hy, h_mem_hyp_2992, hfy, h_step_hyp_7052, matrix_linear_exists_lem_1318, hj⟩ :=
      polynomial_rings_mem_of_has_deriv_deriv_lem hS P O f b a s⁻¹ hf hd hab.symm finrank_le_lem_260 c2.1 c2.2 polynomial_rings_eq_lem_496 hs'
    have h_eq_hyp_5250 := val_mem_lem_68 c2.1
    refine ⟨P.x, h_eq_hyp_5250, s⁻¹, h_mem_hyp_2992, 27 * P.polynomial_rings_eq_lem_74 (A₁ * A₂ * B) * (P.polynomial_rings_eq_lem_74 f - a) ^ 2 * (P.polynomial_rings_eq_lem_74 f - b) *
      (P.polynomial_rings_eq_lem_74 (derivative f))⁻¹ ^ 3 * (((b - a)⁻¹ : ℚ) : K) ^ 3, ?_, ?_⟩
    · have matrix_eq_lem_2288 := sub_mem (witt_subspace_mem_of_zmod_lem P hq h_eq_hyp_5250 hy f) (hq a)
      have hfb := sub_mem (witt_subspace_mem_of_zmod_lem P hq h_eq_hyp_5250 hy f) (hq b)
      refine mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (by simp) (witt_subspace_mem_of_zmod_lem P hq h_eq_hyp_5250 hy _))
        (pow_mem matrix_eq_lem_2288 _)) hfb) (pow_mem h_step_hyp_7052 _)) (pow_mem (hq _) _)
    · have hba : (b : K) - a ≠ 0 := fun h => hab' (by linear_combination -h)
      rw [hj, ← hs']
      push_cast
      field_simp
      ring
  obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, P', O', hx', hy', hc, h_step_hyp_39358⟩ := hF K P O hK hO
  have matrix_eq_lem_224 : ∀ g, P'.polynomial_rings_eq_lem_74 g = algebraMap K _ (P.polynomial_rings_eq_lem_74 g) := core_arithmetic_eq_lem_14874 (algebraMap K _) hx' hy'
  have hq' : ∀ q : ℚ, (q : AlgebraicClosure K) ∈ O' := fun q => by
    rw [← map_ratCast (algebraMap K (AlgebraicClosure K)) q, ← ValuationSubring.mem_comap, hc]
    exact hq q
  have hpos : ∀ (c : ℚ) (A : BinaryPolynomial), Smooth2 (f - C (C c)) → IsContExistsPred2 (f - C (C c)) A →
      (WittSubspaceNs64 O P.x → ¬ O.valuation (P.polynomial_rings_eq_lem_74 f - c) < 1) →
        ∃ e ∈ O, P.polynomial_rings_eq_lem_74 A / (P.polynomial_rings_eq_lem_74 f - c) = e * P.matrix_linear_eq_lem_128 u v := by
    intro c A polynomial_rings_eq_of_mvpoly_poly_lem_560 combinatoricsGraphDef_90 hnot
    apply h_step_hyp_39358
    rw [← artin_galois_eq_lem_1058 P f c, map_div₀, ← matrix_eq_lem_224, ← matrix_eq_lem_224]
    by_cases hxF : WittSubspaceNs64 O' P'.x
    · refine hH _ P' O' _ A (deg_nat_deg_val_ne_lem hf hd c) polynomial_rings_eq_of_mvpoly_poly_lem_560 combinatoricsGraphDef_90 (polynomial_rings_ne_lem hc hO.1) hxF ?_
      rw [matrix_eq_lem_224, artin_galois_eq_lem_1058, ← not_lt, val_iff_lem_372 hc]
      rw [hx'] at hxF
      exact hnot (artin_galois_prop_lem_750 hc hxF)
    · exact hV _ P' O' _ A (deg_nat_deg_val_ne_lem hf hd c) polynomial_rings_eq_of_mvpoly_poly_lem_560 combinatoricsGraphDef_90 hq' hxF
  have n1 : WittSubspaceNs64 O P.x → ¬ O.valuation (P.polynomial_rings_eq_lem_74 f - a) < 1 := fun hx h => c1 ⟨hx, h⟩
  obtain ⟨e₁, he₁, E₁⟩ := hpos a A₁ hsa h₁ n1
  obtain ⟨e₂, he₂, E₂⟩ := hpos a A₂ hsa h₂ n1
  obtain ⟨e₃, h_le_hyp_8948, E₃⟩ := hpos b B finrank_le_lem_260 hB fun hx h => c2 ⟨hx, h⟩
  refine ⟨u, hu, v, core_arithmetic_eq_lem_15176, e₁ * e₂ * e₃, mul_mem (mul_mem he₁ he₂) h_le_hyp_8948, ?_⟩
  rw [hA, show P.polynomial_rings_eq_lem_74 A₁ * P.polynomial_rings_eq_lem_74 A₂ * P.polynomial_rings_eq_lem_74 B / ((P.polynomial_rings_eq_lem_74 f - a) ^ 2 * (P.polynomial_rings_eq_lem_74 f - b)) =
    P.polynomial_rings_eq_lem_74 A₁ / (P.polynomial_rings_eq_lem_74 f - a) * (P.polynomial_rings_eq_lem_74 A₂ / (P.polynomial_rings_eq_lem_74 f - a)) * (P.polynomial_rings_eq_lem_74 B / (P.polynomial_rings_eq_lem_74 f - b)) by
      rw [div_mul_div_comm, div_mul_div_comm, sq], E₁, E₂, E₃]
  ring

end ArtinGaloisNs906

theorem artin_galois_eq_lem_214 : ArtinGaloisNs906 := ArtinGaloisNs906.nat_deg_lt_lem_40
end Arithmetic2.Deduction.RationalValues
