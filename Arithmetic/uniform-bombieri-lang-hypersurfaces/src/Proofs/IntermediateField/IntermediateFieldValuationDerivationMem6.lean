import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs9

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938

namespace AuxNs2254

open Polynomial

section
variable {K Ω : Type} [Field K] [Field Ω] [CharZero Ω] [Algebra K Ω] (O : ValuationSubring Ω)

omit [CharZero Ω] in
theorem aux_sym_8037 (hK : ∀ a, algebraMap K Ω a ∈ O) {w : Ω} (hw : w ∈ O) (P : K[X]) :
    aeval w P ∈ O := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial k c => rw [Polynomial.aeval_monomial]; exact mul_mem (hK c) (pow_mem hw k)

theorem aeval_mem_of_derivation_poly_lem_2 (D : Derivation ℚ Ω Ω) (hK : ∀ a, algebraMap K Ω a ∈ O)
    (h_step_41128 : ∀ a, D (algebraMap K Ω a) ∈ O) {w : Ω} (hw : w ∈ O) (h_step_10580 : D w ∈ O) (P : K[X]) :
    D (aeval w P) ∈ O := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
    refine add_mem (mul_mem (hK c) (mul_mem (natCast_mem _ k) (mul_mem (pow_mem hw _) h_step_10580)))
      (mul_mem (pow_mem hw k) (h_step_41128 c))

omit [CharZero Ω] in
theorem alg_hom_eq_lem_4 (hK : ∀ a, algebraMap K Ω a ∈ O) {c : K} (hc : c ≠ 0) :
    O.valuation (algebraMap K Ω c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).2 (hK c)
  have h2 := (O.valuation_le_one_iff _).2 (hK c⁻¹)
  have h3 : O.valuation (algebraMap K Ω c) * O.valuation (algebraMap K Ω c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : O.ValueGroup) = _ := h3.symm
    _ ≤ O.valuation (algebraMap K Ω c) * 1 := mul_le_mul_right h2 _
    _ = _ := mul_one _

omit [CharZero Ω] in
theorem aeval_eq_of_poly_alg_hom_lem_17 (hK : ∀ a, algebraMap K Ω a ∈ O) {w : Ω} (hw : O.valuation w < 1)
    (q : K[X]) (hq : q.coeff 0 ≠ 0) : O.valuation (aeval w q) = 1 := by
  have h_step_18087 : w ∈ O := (O.valuation_le_one_iff _).1 hw.le
  have e : aeval w q = w * aeval w (divX q) + algebraMap K Ω (q.coeff 0) := by
    have := congrArg (Polynomial.aeval w) (X_mul_divX_add q)
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at this
    exact this.symm
  rw [e, Valuation.map_add_eq_of_lt_right, alg_hom_eq_lem_4 O hK hq]
  rw [alg_hom_eq_lem_4 O hK hq, map_mul]
  calc O.valuation w * O.valuation (aeval w (divX q)) ≤ O.valuation w * 1 :=
        mul_le_mul_right ((O.valuation_le_one_iff _).2 (aux_sym_8037 O hK h_step_18087 _)) _
    _ < 1 := by rw [mul_one]; exact hw

theorem aux_eq_lem_310 (D : Derivation ℚ Ω Ω) {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_786 (D : Derivation ℚ Ω Ω) {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem aux_eq_lem_6416 (D : Derivation ℚ Ω Ω) {x : Ω} (hx : x ≠ 0) (k : ℕ) :
    D (x ^ k) / x ^ k = k * (D x / x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, aux_eq_lem_310 D (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem mem_of_derivation_lem_8 (D : Derivation ℚ Ω Ω) {x : Ω} (hx : O.valuation x = 1) (hD : D x ∈ O) :
    D x / x ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, hx, div_one, O.valuation_le_one_iff]
  exact hD

theorem aeval_mem_of_derivation_poly_lem_3 (D : Derivation ℚ Ω Ω) (hK : ∀ a, algebraMap K Ω a ∈ O)
    (h_step_41128 : ∀ a, D (algebraMap K Ω a) ∈ O) {w : Ω} (hw : O.valuation w < 1) (hw0 : w ≠ 0)
    (h_step_10580 : D w ∈ O) (h_step_54001 : D w / w ∈ O) (P : K[X]) (hP : aeval w P ≠ 0) :
    D (aeval w P) / aeval w P ∈ O := by
  have h_step_18087 : w ∈ O := (O.valuation_le_one_iff _).1 hw.le
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  obtain ⟨q, h_step_8840, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 0
  rw [map_zero, sub_zero, X_dvd_iff] at hnd
  rw [map_zero, sub_zero] at h_step_8840
  have aux_sym_1386 := aeval_eq_of_poly_alg_hom_lem_17 O hK hw q hnd
  have aux_sym_2439 : aeval w q ≠ 0 := by
    intro h; rw [h, map_zero] at aux_sym_1386; exact zero_ne_one aux_sym_1386
  rw [h_step_8840, map_mul, map_pow, Polynomial.aeval_X, aux_eq_lem_310 D (pow_ne_zero _ hw0) aux_sym_2439, aux_eq_lem_6416 D hw0]
  exact add_mem (mul_mem (natCast_mem _ _) h_step_54001)
    (mem_of_derivation_lem_8 O D aux_sym_1386 (aeval_mem_of_derivation_poly_lem_2 O D hK h_step_41128 h_step_18087 h_step_10580 q))

theorem mem_of_derivation_poly_lem_2 (D : Derivation ℚ Ω Ω) (hK : ∀ a, algebraMap K Ω a ∈ O)
    (h_step_41128 : ∀ a, D (algebraMap K Ω a) ∈ O) {w : Ω} (hw : O.valuation w < 1) (hw0 : w ≠ 0)
    (h_step_10580 : D w ∈ O) (h_step_54001 : D w / w ∈ O) (hgen : ∀ x : Ω, ∃ r s : K[X], x = aeval w r / aeval w s)
    (x : Ω) : D x / x ∈ O := by
  by_cases hx : x = 0
  · rw [hx, div_zero]; exact zero_mem _
  obtain ⟨r, s, rfl⟩ := hgen x
  have hr : aeval w r ≠ 0 := fun h => hx (by rw [h, zero_div])
  have hs : aeval w s ≠ 0 := fun h => hx (by rw [h, div_zero])
  rw [eq_of_derivation_lem_786 D hr hs]
  exact sub_mem (aeval_mem_of_derivation_poly_lem_3 O D hK h_step_41128 hw hw0 h_step_10580 h_step_54001 r hr)
    (aeval_mem_of_derivation_poly_lem_3 O D hK h_step_41128 hw hw0 h_step_10580 h_step_54001 s hs)

theorem mem_of_derivation_poly_lem_5 (D : Derivation ℚ Ω Ω) (hK : ∀ a, algebraMap K Ω a ∈ O)
    (h_step_41128 : ∀ a, D (algebraMap K Ω a) ∈ O) {w : Ω} (h_step_18087 : w ∈ O) (h_step_10580 : D w ∈ O)
    (hgen : ∀ x : Ω, ∃ r s : K[X], x = aeval w r / aeval w s)
    (x : Ω) (hx : O.valuation x = 1) : D x / x ∈ O := by
  classical
  have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact zero_ne_one hx
  obtain ⟨r, s, hrs⟩ := hgen x
  have hs : aeval w s ≠ 0 := fun h => hx0 (by rw [hrs, h, div_zero])
  have hs0 : s ≠ 0 := by rintro rfl; exact hs (map_zero _)
  set g := GCDMonoid.gcd r s
  have hg0 : g ≠ 0 := gcd_ne_zero_of_right hs0
  have hr' : g * (r / g) = r := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left r s)
  have hs' : g * (s / g) = s := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right r s)
  obtain ⟨A, B, hAB⟩ := isCoprime_div_gcd_div_gcd (p := r) hs0
  set aux_sym_6736 := aeval w (r / g)
  set S1 := aeval w (s / g)
  have h_step_41195 : aeval w g ≠ 0 := by
    intro h; apply hs; rw [← hs', map_mul, h, zero_mul]
  have hS1 : S1 ≠ 0 := by
    intro h; apply hs; rw [← hs', map_mul]; simp [S1] at h; simp [h]
  have hxe : x = aux_sym_6736 / S1 := by
    rw [hrs, ← hr', ← hs', map_mul, map_mul, mul_div_mul_left _ _ h_step_41195]
  have hsum : aeval w A * aux_sym_6736 + aeval w B * S1 = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hAB, map_one]
  have aux_sym_4613 : ∀ P : K[X], O.valuation (aeval w P) ≤ 1 := fun P =>
    (O.valuation_le_one_iff _).2 (aux_sym_8037 O hK h_step_18087 P)
  have hRS : O.valuation aux_sym_6736 = O.valuation S1 := by
    have : aux_sym_6736 = x * S1 := by rw [hxe, div_mul_cancel₀ _ hS1]
    rw [this, map_mul, hx, one_mul]
  have h_step_31375 : O.valuation S1 = 1 := by
    refine le_antisymm (aux_sym_4613 _) (not_lt.1 fun hlt => ?_)
    have h1 : O.valuation (aeval w A * aux_sym_6736 + aeval w B * S1) < 1 := by
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc _ ≤ 1 * O.valuation aux_sym_6736 := mul_le_mul_left (aux_sym_4613 A) _
          _ < 1 := by rw [one_mul, hRS]; exact hlt
      · rw [map_mul]
        calc _ ≤ 1 * O.valuation S1 := mul_le_mul_left (aux_sym_4613 B) _
          _ < 1 := by rw [one_mul]; exact hlt
    rw [hsum, map_one] at h1
    exact lt_irrefl _ h1
  have h_step_41483 : O.valuation aux_sym_6736 = 1 := hRS.trans h_step_31375
  have hR1 : aux_sym_6736 ≠ 0 := by intro h; rw [h, map_zero] at h_step_41483; exact zero_ne_one h_step_41483
  rw [hxe, eq_of_derivation_lem_786 D hR1 hS1]
  exact sub_mem (mem_of_derivation_lem_8 O D h_step_41483 (aeval_mem_of_derivation_poly_lem_2 O D hK h_step_41128 h_step_18087 h_step_10580 _))
    (mem_of_derivation_lem_8 O D h_step_31375 (aeval_mem_of_derivation_poly_lem_2 O D hK h_step_41128 h_step_18087 h_step_10580 _))

end

end AuxNs2254

theorem AuxNs2254 : algHomDef_145 := by
  intro n X R O ξ hK hu
  have hu0 : R.u ≠ 0 := fun h => R.free (h ▸ isAlgebraic_zero)
  have h_step_41128 : ∀ a c, R.D a (algebraMap X.K R.Ω c) ∈ O := by
    intro a c
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [R.euler.2]; exact zero_mem _
    · rw [(R.extend j).2]; exact hK _
  have h_step_32482 : ∀ a, R.D a R.u = R.u ∨ R.D a R.u = 0 := fun a =>
    Fin.cases (Or.inl R.euler.1) (fun j => Or.inr (R.extend j).1) a
  have hgen : ∀ x : R.Ω, ∃ r s : Polynomial X.K,
      x = Polynomial.aeval R.u r / Polynomial.aeval R.u s := fun x =>
    (IntermediateField.mem_adjoin_simple_iff X.K x).1
      (by rw [R.top]; exact IntermediateField.mem_top)
  have h_step_1308 : ∀ a i, R.D a (ξ i) / ξ i ∈ O := by
    intro a i
    rcases lt_trichotomy (O.valuation R.u) 1 with h | h | h
    · have h_step_11422 : R.u ∈ O := (O.valuation_le_one_iff _).1 h.le
      have h_step_7830 : R.D a R.u ∈ O := by
        rcases h_step_32482 a with e | e <;> rw [e]
        · exact h_step_11422
        · exact zero_mem _
      have hdu : R.D a R.u / R.u ∈ O := by
        rcases h_step_32482 a with e | e <;> rw [e]
        · rw [div_self hu0]; exact one_mem _
        · rw [zero_div]; exact zero_mem _
      exact AuxNs2254.mem_of_derivation_poly_lem_2 O (R.D a) hK (h_step_41128 a) h hu0 h_step_7830 hdu hgen (ξ i)
    · have h_step_11422 : R.u ∈ O := (O.valuation_le_one_iff _).1 h.le
      have h_step_7830 : R.D a R.u ∈ O := by
        rcases h_step_32482 a with e | e <;> rw [e]
        · exact h_step_11422
        · exact zero_mem _
      exact AuxNs2254.mem_of_derivation_poly_lem_5 O (R.D a) hK (h_step_41128 a) h_step_11422 h_step_7830 hgen (ξ i) (hu h i)
    · have hw : O.valuation R.u⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
      have hw0 : R.u⁻¹ ≠ 0 := inv_ne_zero hu0
      have h_step_18087 : R.u⁻¹ ∈ O := (O.valuation_le_one_iff _).1 hw.le
      have h_step_10580 : R.D a R.u⁻¹ = -R.u⁻¹ ∨ R.D a R.u⁻¹ = 0 := by
        rw [Derivation.leibniz_inv, smul_eq_mul]
        rcases h_step_32482 a with e | e <;> rw [e]
        · left; field_simp
        · right; simp
      have h_step_4115 : R.D a R.u⁻¹ ∈ O := by
        rcases h_step_10580 with e | e <;> rw [e]
        · exact neg_mem h_step_18087
        · exact zero_mem _
      have h_step_54001 : R.D a R.u⁻¹ / R.u⁻¹ ∈ O := by
        rcases h_step_10580 with e | e <;> rw [e]
        · rw [neg_div, div_self hw0]; exact neg_mem (one_mem _)
        · rw [zero_div]; exact zero_mem _
      have htop : IntermediateField.adjoin X.K {R.u⁻¹} = ⊤ := by
        refine top_le_iff.1 ?_
        rw [← R.top, IntermediateField.adjoin_simple_le_iff]
        have := inv_mem (IntermediateField.mem_adjoin_simple_self X.K R.u⁻¹)
        rwa [inv_inv] at this
      have h_step_41060 : ∀ x : R.Ω, ∃ r s : Polynomial X.K,
          x = Polynomial.aeval R.u⁻¹ r / Polynomial.aeval R.u⁻¹ s := fun x =>
        (IntermediateField.mem_adjoin_simple_iff X.K x).1
          (by rw [htop]; exact IntermediateField.mem_top)
      exact AuxNs2254.mem_of_derivation_poly_lem_2 O (R.D a) hK (h_step_41128 a) hw hw0 h_step_4115 h_step_54001 h_step_41060 (ξ i)
  unfold auxDef_13294
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem (prod_mem fun i _ => ?_) _
  simp only [Matrix.of_apply]
  exact h_step_1308 _ _

end aux_sym_5167.aux_sym_7962.Cone
