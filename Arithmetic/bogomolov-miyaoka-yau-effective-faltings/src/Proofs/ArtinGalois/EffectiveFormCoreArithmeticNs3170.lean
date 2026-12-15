import Proofs.ArtinGalois.EffectiveFormMatrixLinearNonempty
noncomputable section
namespace Arithmetic2.EffectiveForm
namespace ArtinGaloisNs1310
open MvPolynomial V.SchemeSetting SearchHeights

def CoreArithmeticNs3170 (E : List SearchProcedure) (x : ℕ → ℂ) (n : ℕ) (D : MvPolynomial ℕ ℤ) (ArtinGaloisNs444 R : ℕ → MvPolynomial ℕ ℤ) : Prop :=
  aeval x D ≠ 0 ∧ ∀ θ : ℂ, aeval x D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x (ArtinGaloisNs444 k) * θ ^ k = 0 →
    ∀ c ∈ E, c.val (coreArithmeticDef_1216 x fun i => if i < core_arithmetic_lt_lem_330 E then aeval (computable_eq_lem_6 θ x) (R i) / aeval x D else 0) = 0

theorem poly_nat_deg_mem_of_mvpoly_lem (x : ℕ → ℂ) (D : MvPolynomial ℕ ℤ) (p : Polynomial (IntermediateField.adjoin ℚ (Set.range x)))
    (P : ℕ → MvPolynomial ℕ ℤ) (hP : ∀ k, (p.coeff k : ℂ) * aeval x D = aeval x (P k)) (s : ℂ) :
    aeval (computable_eq_lem_6 s x) (∑ k ∈ Finset.range (p.natDegree + 1), rename Nat.succ (P k) * X 0 ^ k) =
      aeval x D * Polynomial.aeval s p := by
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : (computable_eq_lem_6 s x ∘ Nat.succ) = x := rfl
  have e0 : computable_eq_lem_6 s x 0 = s := rfl
  rw [e1, e0, ← hP k, Algebra.smul_def, IntermediateField.algebraMap_apply]
  ring

theorem IsMatrixLinearPropPred (IsMatrixLinearExistsPred212 : IsConvexMeasureIffPred20) (E : List SearchProcedure) (x : ℕ → ℂ) (hs : IsLinearRecurrenceExistsPred2 E x) :
    ∃ n D ArtinGaloisNs444 R, CoreArithmeticNs3170 E x n D ArtinGaloisNs444 R := by
  classical
  obtain ⟨y, hy, halg⟩ := IsMatrixLinearExistsPred212.witness E x hs
  obtain ⟨θ, hθ, q, hq⟩ := deriv_val_exists_of_mvpoly_poly_lem E x y hy halg
  let W := minpoly (IntermediateField.adjoin ℚ (Set.range x)) θ
  have hN : 0 < W.natDegree := minpoly.natDegree_pos hθ
  have h_step_hyp_18768 : W.coeff W.natDegree = 1 := (minpoly.monic hθ).coeff_natDegree
  let l : List ℂ := (List.range (W.natDegree + 1)).map (fun k => (W.coeff k : ℂ)) ++
    (List.range (core_arithmetic_lt_lem_330 E)).flatMap fun i => (List.range ((q i).natDegree + 1)).map fun k => ((q i).coeff k : ℂ)
  have hl : ∀ z ∈ l, z ∈ IntermediateField.adjoin ℚ (Set.range x) := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
      exact (W.coeff k).2
    · obtain ⟨i, -, hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
      exact ((q i).coeff k).2
  obtain ⟨D, hD, hP⟩ := mvpoly_poly_eq_lem_2200 x l hl
  have h_step_hyp_48220 : ∀ k, ∃ P : MvPolynomial ℕ ℤ, (W.coeff k : ℂ) * aeval x D = aeval x P := by
    intro k
    by_cases hk : k < W.natDegree + 1
    · exact hP _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
    · refine ⟨0, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have h_eq_hyp_1520 : ∀ i k, ∃ P : MvPolynomial ℕ ℤ, i < core_arithmetic_lt_lem_330 E → ((q i).coeff k : ℂ) * aeval x D = aeval x P := by
    intro i k
    by_cases hi : i < core_arithmetic_lt_lem_330 E
    · by_cases hk : k < (q i).natDegree + 1
      · obtain ⟨P, e⟩ := hP _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩))
        exact ⟨P, fun _ => e⟩
      · refine ⟨0, fun _ => ?_⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    · exact ⟨0, fun h => absurd h hi⟩
  choose ArtinGaloisNs444 h_step_hyp_48220 using h_step_hyp_48220
  choose PolynomialRingsNs782 h_eq_hyp_1520 using h_eq_hyp_1520
  let R : ℕ → MvPolynomial ℕ ℤ := fun i =>
    ∑ k ∈ Finset.range ((q i).natDegree + 1), rename Nat.succ (PolynomialRingsNs782 i k) * X 0 ^ k
  have hR : ∀ i < core_arithmetic_lt_lem_330 E, ∀ s, aeval (computable_eq_lem_6 s x) (R i) = aeval x D * Polynomial.aeval s (q i) :=
    fun i hi s => poly_nat_deg_mem_of_mvpoly_lem x D (q i) (PolynomialRingsNs782 i) (fun k => h_eq_hyp_1520 i k hi) s
  have h_eq_hyp_1750 : ∀ s : ℂ, aeval x D * s ^ (W.natDegree - 1 + 1) +
      ∑ k ∈ Finset.range (W.natDegree - 1 + 1), aeval x (ArtinGaloisNs444 k) * s ^ k = aeval x D * Polynomial.aeval s W := by
    intro s
    rw [Nat.sub_add_cancel hN, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, h_step_hyp_18768, mul_add, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← h_step_hyp_48220 k, Algebra.smul_def, IntermediateField.algebraMap_apply]
      ring
    · simp
  refine ⟨W.natDegree - 1, D, ArtinGaloisNs444, R, hD, fun θ' h_step_hyp_27092 c hc => ?_⟩
  rw [h_eq_hyp_1750] at h_step_hyp_27092
  have h_prod_ne_zero_hyp_6 : Polynomial.aeval θ' W = 0 := (mul_eq_zero.mp h_step_hyp_27092).resolve_left hD
  have := hq θ' h_prod_ne_zero_hyp_6 c hc
  refine Eq.trans ?_ this
  congr 2
  funext i
  by_cases hi : i < core_arithmetic_lt_lem_330 E
  · simp only [hi, ite_true]
    rw [hR i hi, mul_div_cancel_left₀ _ hD]
  · simp [hi]

end ArtinGaloisNs1310
end Arithmetic2.EffectiveForm
