import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.ArtinGalois.ConeConvexMeasureNs108

noncomputable section

namespace Arithmetic2.MilnorWood.Cone

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966

namespace ArtinGaloisNs966

open Polynomial

section
variable {K Ω : Type} [Field K] [Field Ω] [CharZero Ω] [Algebra K Ω] (O : ValuationSubring Ω)

omit [CharZero Ω] in
theorem artin_galois_mem_of_mvpoly_poly_lem_90 (hK : ∀ a, algebraMap K Ω a ∈ O) {w : Ω} (hw : w ∈ O) (P : K[X]) :
    aeval w P ∈ O := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial k c => rw [Polynomial.aeval_monomial]; exact mul_mem (hK c) (pow_mem hw k)

theorem artin_galois_mem_lem_1046 (D : Derivation ℚ Ω Ω) (hK : ∀ a, algebraMap K Ω a ∈ O)
    (h_ne_zero_hyp_1494 : ∀ a, D (algebraMap K Ω a) ∈ O) {w : Ω} (hw : w ∈ O) (h_le_hyp_2874 : D w ∈ O) (P : K[X]) :
    D (aeval w P) ∈ O := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
    refine add_mem (mul_mem (hK c) (mul_mem (natCast_mem _ k) (mul_mem (pow_mem hw _) h_le_hyp_2874)))
      (mul_mem (pow_mem hw k) (h_ne_zero_hyp_1494 c))

omit [CharZero Ω] in
theorem polynomial_rings_mem_lem (hK : ∀ a, algebraMap K Ω a ∈ O) {c : K} (hc : c ≠ 0) :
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
theorem val_eq_of_coeff_lem_12 (hK : ∀ a, algebraMap K Ω a ∈ O) {w : Ω} (hw : O.valuation w < 1)
    (q : K[X]) (hq : q.coeff 0 ≠ 0) : O.valuation (aeval w q) = 1 := by
  have h_ideal_mem_hyp_32 : w ∈ O := (O.valuation_le_one_iff _).1 hw.le
  have e : aeval w q = w * aeval w (divX q) + algebraMap K Ω (q.coeff 0) := by
    have := congrArg (Polynomial.aeval w) (X_mul_divX_add q)
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at this
    exact this.symm
  rw [e, Valuation.map_add_eq_of_lt_right, polynomial_rings_mem_lem O hK hq]
  rw [polynomial_rings_mem_lem O hK hq, map_mul]
  calc O.valuation w * O.valuation (aeval w (divX q)) ≤ O.valuation w * 1 :=
        mul_le_mul_right ((O.valuation_le_one_iff _).2 (artin_galois_mem_of_mvpoly_poly_lem_90 O hK h_ideal_mem_hyp_32 _)) _
    _ < 1 := by rw [mul_one]; exact hw

theorem polynomial_rings_eq_lem_116 (D : Derivation ℚ Ω Ω) {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem artin_galois_eq_lem_10268 (D : Derivation ℚ Ω Ω) {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem abs_sum_prod_ne_zero_lem_2 (D : Derivation ℚ Ω Ω) {x : Ω} (hx : x ≠ 0) (k : ℕ) :
    D (x ^ k) / x ^ k = k * (D x / x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, polynomial_rings_eq_lem_116 D (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem artin_galois_mem_of_val_lem_4 (D : Derivation ℚ Ω Ω) {x : Ω} (hx : O.valuation x = 1) (hD : D x ∈ O) :
    D x / x ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, hx, div_one, O.valuation_le_one_iff]
  exact hD

theorem artin_galois_mem_of_val_lem_48 (D : Derivation ℚ Ω Ω) (hK : ∀ a, algebraMap K Ω a ∈ O)
    (h_ne_zero_hyp_1494 : ∀ a, D (algebraMap K Ω a) ∈ O) {w : Ω} (hw : O.valuation w < 1) (hw0 : w ≠ 0)
    (h_le_hyp_2874 : D w ∈ O) (h_deg_hyp_22 : D w / w ∈ O) (P : K[X]) (hP : aeval w P ≠ 0) :
    D (aeval w P) / aeval w P ∈ O := by
  have h_ideal_mem_hyp_32 : w ∈ O := (O.valuation_le_one_iff _).1 hw.le
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  obtain ⟨q, h_eq_hyp_1520, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 0
  rw [map_zero, sub_zero, X_dvd_iff] at hnd
  rw [map_zero, sub_zero] at h_eq_hyp_1520
  have polynomial_rings_eq_lem_774 := val_eq_of_coeff_lem_12 O hK hw q hnd
  have polynomial_rings_eq_lem_1442 : aeval w q ≠ 0 := by
    intro h; rw [h, map_zero] at polynomial_rings_eq_lem_774; exact zero_ne_one polynomial_rings_eq_lem_774
  rw [h_eq_hyp_1520, map_mul, map_pow, Polynomial.aeval_X, polynomial_rings_eq_lem_116 D (pow_ne_zero _ hw0) polynomial_rings_eq_lem_1442, abs_sum_prod_ne_zero_lem_2 D hw0]
  exact add_mem (mul_mem (natCast_mem _ _) h_deg_hyp_22)
    (artin_galois_mem_of_val_lem_4 O D polynomial_rings_eq_lem_774 (artin_galois_mem_lem_1046 O D hK h_ne_zero_hyp_1494 h_ideal_mem_hyp_32 h_le_hyp_2874 q))

theorem artin_galois_mem_of_val_lem_6 (D : Derivation ℚ Ω Ω) (hK : ∀ a, algebraMap K Ω a ∈ O)
    (h_ne_zero_hyp_1494 : ∀ a, D (algebraMap K Ω a) ∈ O) {w : Ω} (hw : O.valuation w < 1) (hw0 : w ≠ 0)
    (h_le_hyp_2874 : D w ∈ O) (h_deg_hyp_22 : D w / w ∈ O) (hgen : ∀ x : Ω, ∃ r s : K[X], x = aeval w r / aeval w s)
    (x : Ω) : D x / x ∈ O := by
  by_cases hx : x = 0
  · rw [hx, div_zero]; exact zero_mem _
  obtain ⟨r, s, rfl⟩ := hgen x
  have hr : aeval w r ≠ 0 := fun h => hx (by rw [h, zero_div])
  have hs : aeval w s ≠ 0 := fun h => hx (by rw [h, div_zero])
  rw [artin_galois_eq_lem_10268 D hr hs]
  exact sub_mem (artin_galois_mem_of_val_lem_48 O D hK h_ne_zero_hyp_1494 hw hw0 h_le_hyp_2874 h_deg_hyp_22 r hr)
    (artin_galois_mem_of_val_lem_48 O D hK h_ne_zero_hyp_1494 hw hw0 h_le_hyp_2874 h_deg_hyp_22 s hs)

theorem artin_galois_mem_of_val_lem_46 (D : Derivation ℚ Ω Ω) (hK : ∀ a, algebraMap K Ω a ∈ O)
    (h_ne_zero_hyp_1494 : ∀ a, D (algebraMap K Ω a) ∈ O) {w : Ω} (h_ideal_mem_hyp_32 : w ∈ O) (h_le_hyp_2874 : D w ∈ O)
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
  set ArtinGaloisNs1956 := aeval w (r / g)
  set S1 := aeval w (s / g)
  have h_step_hyp_46626 : aeval w g ≠ 0 := by
    intro h; apply hs; rw [← hs', map_mul, h, zero_mul]
  have hS1 : S1 ≠ 0 := by
    intro h; apply hs; rw [← hs', map_mul]; simp [S1] at h; simp [h]
  have hxe : x = ArtinGaloisNs1956 / S1 := by
    rw [hrs, ← hr', ← hs', map_mul, map_mul, mul_div_mul_left _ _ h_step_hyp_46626]
  have hsum : aeval w A * ArtinGaloisNs1956 + aeval w B * S1 = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hAB, map_one]
  have witt_subspace_le_of_fin_place_ideal_lem_2 : ∀ P : K[X], O.valuation (aeval w P) ≤ 1 := fun P =>
    (O.valuation_le_one_iff _).2 (artin_galois_mem_of_mvpoly_poly_lem_90 O hK h_ideal_mem_hyp_32 P)
  have hRS : O.valuation ArtinGaloisNs1956 = O.valuation S1 := by
    have : ArtinGaloisNs1956 = x * S1 := by rw [hxe, div_mul_cancel₀ _ hS1]
    rw [this, map_mul, hx, one_mul]
  have h_val_hyp_184 : O.valuation S1 = 1 := by
    refine le_antisymm (witt_subspace_le_of_fin_place_ideal_lem_2 _) (not_lt.1 fun hlt => ?_)
    have h1 : O.valuation (aeval w A * ArtinGaloisNs1956 + aeval w B * S1) < 1 := by
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc _ ≤ 1 * O.valuation ArtinGaloisNs1956 := mul_le_mul_left (witt_subspace_le_of_fin_place_ideal_lem_2 A) _
          _ < 1 := by rw [one_mul, hRS]; exact hlt
      · rw [map_mul]
        calc _ ≤ 1 * O.valuation S1 := mul_le_mul_left (witt_subspace_le_of_fin_place_ideal_lem_2 B) _
          _ < 1 := by rw [one_mul]; exact hlt
    rw [hsum, map_one] at h1
    exact lt_irrefl _ h1
  have h_val_hyp_256 : O.valuation ArtinGaloisNs1956 = 1 := hRS.trans h_val_hyp_184
  have hR1 : ArtinGaloisNs1956 ≠ 0 := by intro h; rw [h, map_zero] at h_val_hyp_256; exact zero_ne_one h_val_hyp_256
  rw [hxe, artin_galois_eq_lem_10268 D hR1 hS1]
  exact sub_mem (artin_galois_mem_of_val_lem_4 O D h_val_hyp_256 (artin_galois_mem_lem_1046 O D hK h_ne_zero_hyp_1494 h_ideal_mem_hyp_32 h_le_hyp_2874 _))
    (artin_galois_mem_of_val_lem_4 O D h_val_hyp_184 (artin_galois_mem_lem_1046 O D hK h_ne_zero_hyp_1494 h_ideal_mem_hyp_32 h_le_hyp_2874 _))

end

end ArtinGaloisNs966

theorem ArtinGaloisNs966 : IsValMemPred := by
  intro n X R O ξ hK hu
  have hu0 : R.u ≠ 0 := fun h => R.free (h ▸ isAlgebraic_zero)
  have h_ne_zero_hyp_1494 : ∀ a c, R.D a (algebraMap X.K R.Ω c) ∈ O := by
    intro a c
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [R.euler.2]; exact zero_mem _
    · rw [(R.extend j).2]; exact hK _
  have h_step_hyp_36800 : ∀ a, R.D a R.u = R.u ∨ R.D a R.u = 0 := fun a =>
    Fin.cases (Or.inl R.euler.1) (fun j => Or.inr (R.extend j).1) a
  have hgen : ∀ x : R.Ω, ∃ r s : Polynomial X.K,
      x = Polynomial.aeval R.u r / Polynomial.aeval R.u s := fun x =>
    (IntermediateField.mem_adjoin_simple_iff X.K x).1
      (by rw [R.top]; exact IntermediateField.mem_top)
  have h_step_hyp_1538 : ∀ a i, R.D a (ξ i) / ξ i ∈ O := by
    intro a i
    rcases lt_trichotomy (O.valuation R.u) 1 with h | h | h
    · have h_mem_hyp_922 : R.u ∈ O := (O.valuation_le_one_iff _).1 h.le
      have h_mem_hyp_642 : R.D a R.u ∈ O := by
        rcases h_step_hyp_36800 a with e | e <;> rw [e]
        · exact h_mem_hyp_922
        · exact zero_mem _
      have hdu : R.D a R.u / R.u ∈ O := by
        rcases h_step_hyp_36800 a with e | e <;> rw [e]
        · rw [div_self hu0]; exact one_mem _
        · rw [zero_div]; exact zero_mem _
      exact ArtinGaloisNs966.artin_galois_mem_of_val_lem_6 O (R.D a) hK (h_ne_zero_hyp_1494 a) h hu0 h_mem_hyp_642 hdu hgen (ξ i)
    · have h_mem_hyp_922 : R.u ∈ O := (O.valuation_le_one_iff _).1 h.le
      have h_mem_hyp_642 : R.D a R.u ∈ O := by
        rcases h_step_hyp_36800 a with e | e <;> rw [e]
        · exact h_mem_hyp_922
        · exact zero_mem _
      exact ArtinGaloisNs966.artin_galois_mem_of_val_lem_46 O (R.D a) hK (h_ne_zero_hyp_1494 a) h_mem_hyp_922 h_mem_hyp_642 hgen (ξ i) (hu h i)
    · have hw : O.valuation R.u⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
      have hw0 : R.u⁻¹ ≠ 0 := inv_ne_zero hu0
      have h_ideal_mem_hyp_32 : R.u⁻¹ ∈ O := (O.valuation_le_one_iff _).1 hw.le
      have h_le_hyp_2874 : R.D a R.u⁻¹ = -R.u⁻¹ ∨ R.D a R.u⁻¹ = 0 := by
        rw [Derivation.leibniz_inv, smul_eq_mul]
        rcases h_step_hyp_36800 a with e | e <;> rw [e]
        · left; field_simp
        · right; simp
      have h_mem_hyp_358 : R.D a R.u⁻¹ ∈ O := by
        rcases h_le_hyp_2874 with e | e <;> rw [e]
        · exact neg_mem h_ideal_mem_hyp_32
        · exact zero_mem _
      have h_deg_hyp_22 : R.D a R.u⁻¹ / R.u⁻¹ ∈ O := by
        rcases h_le_hyp_2874 with e | e <;> rw [e]
        · rw [neg_div, div_self hw0]; exact neg_mem (one_mem _)
        · rw [zero_div]; exact zero_mem _
      have htop : IntermediateField.adjoin X.K {R.u⁻¹} = ⊤ := by
        refine top_le_iff.1 ?_
        rw [← R.top, IntermediateField.adjoin_simple_le_iff]
        have := inv_mem (IntermediateField.mem_adjoin_simple_self X.K R.u⁻¹)
        rwa [inv_inv] at this
      have h_step_hyp_46490 : ∀ x : R.Ω, ∃ r s : Polynomial X.K,
          x = Polynomial.aeval R.u⁻¹ r / Polynomial.aeval R.u⁻¹ s := fun x =>
        (IntermediateField.mem_adjoin_simple_iff X.K x).1
          (by rw [htop]; exact IntermediateField.mem_top)
      exact ArtinGaloisNs966.artin_galois_mem_of_val_lem_6 O (R.D a) hK (h_ne_zero_hyp_1494 a) hw hw0 h_mem_hyp_358 h_deg_hyp_22 h_step_hyp_46490 (ξ i)
  unfold matrixLinearDef_1496
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem (prod_mem fun i _ => ?_) _
  simp only [Matrix.of_apply]
  exact h_step_hyp_1538 _ _

end Arithmetic2.MilnorWood.Cone
