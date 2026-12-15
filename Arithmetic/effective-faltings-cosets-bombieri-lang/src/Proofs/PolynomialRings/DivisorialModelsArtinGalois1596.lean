module
public import Proofs.PolynomialRings.DivisorialModelsSizePolynomialRingsMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs76

variable {K : Type} [Field K]

theorem artin_galois_prop_lem_1596 [CharZero K] {n : ℕ} {z : Fin n → K} {x : K}
    (hx : ∀ V : ValuationSubring K, (∀ j, z j ∈ V) → x ∈ V) : IsIntegral (ring z) x := by
  let s : Set K := Set.range z ∪ Set.range (algebraMap ℚ K)
  have hle : Subring.closure s ≤ (ring z).toSubring := Subring.closure_le.mpr <|
    Set.union_subset Algebra.subset_adjoin (by rintro _ ⟨c, rfl⟩; exact (ring z).algebraMap_mem c)
  have hmem : x ∈ (⨅ V : {V : ValuationSubring K // s ⊆ V.toSubring}, V.1.toSubring) :=
    Subring.mem_iInf.mpr fun V => hx V.1 fun j => V.2 (Or.inl ⟨j, rfl⟩)
  rw [iInf_valuationSubring_superset] at hmem
  exact IsIntegral.map_of_comp_eq (ψ := RingHom.id K)
    ((Subring.closure s).subtype.codRestrict (ring z) fun y => hle y.2) (by ext; rfl) hmem

theorem polynomial_rings_eq_lem_388 {a : K} (ha : a ≠ 0) (l r : ℕ) : a ^ l * a⁻¹ ^ (l + r) = a⁻¹ ^ r := by
  rw [pow_add, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]

end PolynomialRingsNs76

theorem polynomial_rings_eq_lem_2732 : PolynomialRingsNs76 := by
  intro K _ _ O n h z i a hz hO ha h_mem_hyp_1278
  classical
  obtain ⟨p, hpa, hpb, hpX⟩ := MatrixLinearNs122.mvpoly_poly_sum_exists_lem_48 i hz ha
  set c : ℕ → K := fun l => aeval z (p.coeff l) with hc
  set D := p.natDegree
  have h_mem_hyp_2126 : ∀ j, z j ∈ O := hO.1.2
  set k := Nat.findGreatest (fun l => ¬ X i ∣ p.coeff l) D
  have h_le_hyp_5516 : k ≤ D := Nat.findGreatest_le D
  have h_step_hyp_880 : ¬ X i ∣ p.coeff k := by
    obtain ⟨l, hl⟩ := hpX
    have h_le_hyp_15032 : l ≤ D := by
      by_contra hlt
      push_neg at hlt
      exact hl (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]; exact dvd_zero _)
    exact Nat.findGreatest_spec (P := fun l => ¬ X i ∣ p.coeff l) h_le_hyp_15032 hl
  have h_step_hyp_28640 : ∀ l, k < l → X i ∣ p.coeff l := fun l hl => by
    by_cases h_le_hyp_15032 : l ≤ D
    · exact not_not.mp (Nat.findGreatest_is_greatest hl h_le_hyp_15032)
    · push_neg at h_le_hyp_15032
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt h_le_hyp_15032]
      exact dvd_zero _
  have hsum : ∑ l ∈ Finset.range (D + 1), c l * a ^ l = 0 := by
    have h1 := hpa
    rw [Polynomial.eval_eq_sum_range' (n := D + 1) (Nat.lt_succ_of_le Polynomial.natDegree_map_le)] at h1
    simpa [Polynomial.coeff_map, hc] using h1
  set b := ∑ l ∈ Finset.Ico k (D + 1), c l * a ^ (l - k) with hb
  have hsplit : a ^ k * b = -∑ l ∈ Finset.range k, c l * a ^ l := by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le h_le_hyp_5516)] at hsum
    rw [eq_neg_iff_add_eq_zero, add_comm, ← hsum, hb, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_Ico] at hl
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hl.1]
  have zmodDef_48 : O.valuation b = 1 := by
    have h_eq_hyp_9468 : O.valuation (c k) = 1 := hO.2.2 _ (hpb k) h_step_hyp_880
    have h_prod_mem_hyp_4 : O.valuation (b - c k) < 1 := by
      have h_le_hyp_774 : b - c k = ∑ l ∈ Finset.Ico (k + 1) (D + 1), c l * a ^ (l - k) := by
        rw [hb, Finset.sum_eq_sum_Ico_succ_bot (by omega : k < D + 1), Nat.sub_self, pow_zero, mul_one,
          add_sub_cancel_left]
      rw [h_le_hyp_774]
      refine Valuation.map_sum_lt _ one_ne_zero fun l hl => ?_
      rw [Finset.mem_Ico] at hl
      obtain ⟨d, hd⟩ := h_step_hyp_28640 l (by omega)
      have ht : aeval z d * a ^ (l - k) ∈ O :=
        mul_mem (MatrixLinearNs122.artin_galois_mem_of_mvpoly_poly_lem_90 (S := O.toSubring) h_mem_hyp_2126 d) (pow_mem h_mem_hyp_1278 _)
      have he : c l * a ^ (l - k) = z i * (aeval z d * a ^ (l - k)) := by
        simp only [hc, hd, map_mul, aeval_X]
        ring
      rw [he, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 ht)) hO.2.1
    calc O.valuation b = O.valuation (c k + (b - c k)) := by congr 1; ring
      _ = 1 := by rw [O.valuation.map_add_eq_of_lt_left (x := c k) (y := b - c k) (by rw [h_eq_hyp_9468]; exact h_prod_mem_hyp_4), h_eq_hyp_9468]
  have core_arithmetic_exists_lem_758 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      have polynomial_rings_eq_lem_496 : a ^ k * b = 0 := by rw [hsplit, h0, Finset.range_zero, Finset.sum_empty, neg_zero]
      rw [h0, pow_zero, one_mul] at polynomial_rings_eq_lem_496
      rw [polynomial_rings_eq_lem_496, map_zero] at zmodDef_48
      exact zero_ne_one zmodDef_48
    · exact h0
  have hV : ∀ V : ValuationSubring K, (∀ j, z j ∈ V) → ∀ j ≤ 1, b * a ^ j ∈ V := by
    intro V hzV j hj
    have h_mem_hyp_452 : ∀ l, c l ∈ V := fun l => MatrixLinearNs122.artin_galois_mem_of_mvpoly_poly_lem_90 (S := V.toSubring) hzV (p.coeff l)
    by_cases h_subset_hyp_164 : a ∈ V
    · exact mul_mem (sum_mem fun l _ => mul_mem (h_mem_hyp_452 l) (pow_mem h_subset_hyp_164 _)) (pow_mem h_subset_hyp_164 _)
    have ha0 : a ≠ 0 := by rintro rfl; exact h_subset_hyp_164 (zero_mem V)
    have h_mem_hyp_2536 : a⁻¹ ∈ V := (V.mem_or_inv_mem a).resolve_left h_subset_hyp_164
    have h1 : a ^ k * a⁻¹ ^ k = 1 := by simpa using PolynomialRingsNs76.polynomial_rings_eq_lem_388 ha0 k 0
    have h2 := PolynomialRingsNs76.polynomial_rings_eq_lem_388 ha0 j (k - j)
    rw [Nat.add_sub_cancel' (by omega : j ≤ k)] at h2
    have h3 : b * a ^ j = (a ^ k * b) * (a ^ j * a⁻¹ ^ k) := by
      linear_combination (-(b * a ^ j)) * h1
    rw [h3, hsplit, h2, neg_mul, Finset.sum_mul]
    refine neg_mem (sum_mem fun l hl => ?_)
    rw [Finset.mem_range] at hl
    have h4 := PolynomialRingsNs76.polynomial_rings_eq_lem_388 ha0 l (k - j - l)
    rw [Nat.add_sub_cancel' (by omega : l ≤ k - j)] at h4
    rw [mul_assoc, h4]
    exact mul_mem (h_mem_hyp_452 l) (pow_mem h_mem_hyp_2536 _)
  refine ⟨b, PolynomialRingsNs76.artin_galois_prop_lem_1596 fun V hzV => by simpa using hV V hzV 0 (by omega),
    PolynomialRingsNs76.artin_galois_prop_lem_1596 fun V hzV => by simpa using hV V hzV 1 le_rfl, zmodDef_48⟩

end Arithmetic2.DivisorialModels
