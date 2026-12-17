import Proofs.IntermediateField.IntermediateFieldMvpolyPoly105
noncomputable section
namespace aux_sym_5167.aux_sym_7037
namespace AuxNs3005
open MvPolynomial V.aux_sym_956 AuxNs5782

def aux_sym_8606 (E : List AuxNs44) (x : ℕ → ℂ) (n : ℕ) (D : MvPolynomial ℕ ℤ) (aux_sym_1448 R : ℕ → MvPolynomial ℕ ℤ) : Prop :=
  aeval x D ≠ 0 ∧ ∀ θ : ℂ, aeval x D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x (aux_sym_1448 k) * θ ^ k = 0 →
    ∀ c ∈ E, c.val (aux_sym_4646 x fun i => if i < aux_sym_4440 E then aeval (aux_decl_83 θ x) (R i) / aeval x D else 0) = 0

theorem poly_finset_mem_of_intermediate_field_lem (x : ℕ → ℂ) (D : MvPolynomial ℕ ℤ) (p : Polynomial (IntermediateField.adjoin ℚ (Set.range x)))
    (P : ℕ → MvPolynomial ℕ ℤ) (hP : ∀ k, (p.coeff k : ℂ) * aeval x D = aeval x (P k)) (s : ℂ) :
    aeval (aux_decl_83 s x) (∑ k ∈ Finset.range (p.natDegree + 1), rename Nat.succ (P k) * X 0 ^ k) =
      aeval x D * Polynomial.aeval s p := by
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : (aux_decl_83 s x ∘ Nat.succ) = x := rfl
  have e0 : aux_decl_83 s x 0 = s := rfl
  rw [e1, e0, ← hP k, Algebra.smul_def, IntermediateField.algebraMap_apply]
  ring

theorem aux_decl_173 (aux_sym_4070 : aux_decl_904) (E : List AuxNs44) (x : ℕ → ℂ) (hs : auxDef_258 E x) :
    ∃ n D aux_sym_1448 R, aux_sym_8606 E x n D aux_sym_1448 R := by
  classical
  obtain ⟨y, hy, halg⟩ := aux_sym_4070.witness E x hs
  obtain ⟨θ, hθ, q, hq⟩ := aux_sym_168 E x y hy halg
  let W := minpoly (IntermediateField.adjoin ℚ (Set.range x)) θ
  have hN : 0 < W.natDegree := minpoly.natDegree_pos hθ
  have h_step_16576 : W.coeff W.natDegree = 1 := (minpoly.monic hθ).coeff_natDegree
  let l : List ℂ := (List.range (W.natDegree + 1)).map (fun k => (W.coeff k : ℂ)) ++
    (List.range (aux_sym_4440 E)).flatMap fun i => (List.range ((q i).natDegree + 1)).map fun k => ((q i).coeff k : ℂ)
  have hl : ∀ z ∈ l, z ∈ IntermediateField.adjoin ℚ (Set.range x) := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
      exact (W.coeff k).2
    · obtain ⟨i, -, hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
      exact ((q i).coeff k).2
  obtain ⟨D, hD, hP⟩ := mvpoly_aeval_ne_zero_of_intermediate_field_lem_11 x l hl
  have h_step_42658 : ∀ k, ∃ P : MvPolynomial ℕ ℤ, (W.coeff k : ℂ) * aeval x D = aeval x P := by
    intro k
    by_cases hk : k < W.natDegree + 1
    · exact hP _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
    · refine ⟨0, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have h_step_8840 : ∀ i k, ∃ P : MvPolynomial ℕ ℤ, i < aux_sym_4440 E → ((q i).coeff k : ℂ) * aeval x D = aeval x P := by
    intro i k
    by_cases hi : i < aux_sym_4440 E
    · by_cases hk : k < (q i).natDegree + 1
      · obtain ⟨P, e⟩ := hP _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩))
        exact ⟨P, fun _ => e⟩
      · refine ⟨0, fun _ => ?_⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    · exact ⟨0, fun h => absurd h hi⟩
  choose aux_sym_1448 h_step_42658 using h_step_42658
  choose aux_sym_3623 h_step_8840 using h_step_8840
  let R : ℕ → MvPolynomial ℕ ℤ := fun i =>
    ∑ k ∈ Finset.range ((q i).natDegree + 1), rename Nat.succ (aux_sym_3623 i k) * X 0 ^ k
  have hR : ∀ i < aux_sym_4440 E, ∀ s, aeval (aux_decl_83 s x) (R i) = aeval x D * Polynomial.aeval s (q i) :=
    fun i hi s => poly_finset_mem_of_intermediate_field_lem x D (q i) (aux_sym_3623 i) (fun k => h_step_8840 i k hi) s
  have h_step_10076 : ∀ s : ℂ, aeval x D * s ^ (W.natDegree - 1 + 1) +
      ∑ k ∈ Finset.range (W.natDegree - 1 + 1), aeval x (aux_sym_1448 k) * s ^ k = aeval x D * Polynomial.aeval s W := by
    intro s
    rw [Nat.sub_add_cancel hN, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, h_step_16576, mul_add, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← h_step_42658 k, Algebra.smul_def, IntermediateField.algebraMap_apply]
      ring
    · simp
  refine ⟨W.natDegree - 1, D, aux_sym_1448, R, hD, fun θ' h_step_23956 c hc => ?_⟩
  rw [h_step_10076] at h_step_23956
  have h_step_30850 : Polynomial.aeval θ' W = 0 := (mul_eq_zero.mp h_step_23956).resolve_left hD
  have := hq θ' h_step_30850 c hc
  refine Eq.trans ?_ this
  congr 2
  funext i
  by_cases hi : i < aux_sym_4440 E
  · simp only [hi, ite_true]
    rw [hR i hi, mul_div_cancel_left₀ _ hD]
  · simp [hi]

end AuxNs3005
end aux_sym_5167.aux_sym_7037
