module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly688
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

namespace PolynomialRingsNs1208

variable (P : PolynomialRingsNs1208 g M)

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_230 {σ : Type*} {I : Ideal (MvPolynomial σ ℤ)} {a : ℕ} (b : ℕ)
    {x : MvPolynomial σ ℤ} (hx : C (a : ℤ) * x ∈ I) : C ((a * b : ℕ) : ℤ) * x ∈ I := by
  have h : C ((a * b : ℕ) : ℤ) * x = C (b : ℤ) * (C (a : ℤ) * x) := by
    rw [Nat.cast_mul, C_mul]
    ring
  rw [h]
  exact I.mul_mem_left _ hx

private theorem ideal_lt_of_mvpoly_poly_lem_2 {α : Type*} (F : α → IsAbsMemPred30 g M) {c : ℕ} (hc : 0 < c)
    (W : α → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hW : ∀ f, aeval P.wittSubspaceDef_824 (W f) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (F f).1)
    {y : IsAbsMemPred30 g M} (hy : y ∈ (Ideal.span (Set.range F)).radical) {q : MvPolynomial P.WittSubspaceNs16 ℤ}
    (hq : aeval P.wittSubspaceDef_824 q = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) y.1) :
    ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * q ∈ (P.mvpolyPolyIdealDef_2 ⊔ Ideal.span (Set.range W)).radical := by
  obtain ⟨m, hm⟩ := hy
  obtain ⟨a, ha⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hm
  choose n G hn hG using fun i => P.mvpoly_poly_eq_of_matrix_lem_10 (a i).2
  set L : ℕ := ∏ i ∈ a.support, n i with h_log_abs_hyp_20
  have hL : 0 < L := Finset.prod_pos fun i _ => hn i
  set H : α → MvPolynomial P.WittSubspaceNs16 ℤ := fun i => C ((L / n i : ℕ) : ℤ) * G i with h_step_hyp_47006
  have hH : ∀ i ∈ a.support, aeval P.wittSubspaceDef_824 (H i) =
      L * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (a i).1 := by
    intro i hi
    have hdvd : n i ∣ L := Finset.dvd_prod_of_mem n hi
    simp only [h_step_hyp_47006, map_mul, map_natCast, hG]
    rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  let φ : IsAbsMemPred30 g M →+* WittSubspaceStruct322 g :=
    (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)).comp (IsAbsMemPred30 g M).val.toRingHom
  have hφ : ∀ z : IsAbsMemPred30 g M, φ z = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) z.1 := fun _ => rfl
  have hsum : φ (y ^ m) = ∑ i ∈ a.support, φ (a i) * φ (F i) := by
    rw [← ha, Finsupp.sum, map_sum]
    simp only [map_mul]
  set Q : MvPolynomial P.WittSubspaceNs16 ℤ :=
    C ((c * L : ℕ) : ℤ) * q ^ m - ∑ i ∈ a.support, H i * W i with h_step_hyp_55996
  have hQ : Q ∈ P.mvpolyPolyIdealDef_2 := by
    change Q ∈ RingHom.ker _
    rw [RingHom.mem_ker]
    have e1 : aeval P.wittSubspaceDef_824 (∑ i ∈ a.support, H i * W i) =
        ∑ i ∈ a.support, (c * L : WittSubspaceStruct322 g) * (φ (a i) * φ (F i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_mul, hH i hi, hW i, ← hφ, ← hφ]
      ring
    rw [h_step_hyp_55996, map_sub, e1, ← Finset.mul_sum, ← hsum, map_mul, map_pow, hq, ← hφ, map_pow]
    simp only [map_mul, map_natCast, Nat.cast_mul]
    ring
  refine ⟨c * L, Nat.mul_pos hc hL, m + 1, ?_⟩
  have hmem : C ((c * L : ℕ) : ℤ) * q ^ m ∈ P.mvpolyPolyIdealDef_2 ⊔ Ideal.span (Set.range W) := by
    have h : C ((c * L : ℕ) : ℤ) * q ^ m = Q + ∑ i ∈ a.support, H i * W i := by
      rw [h_step_hyp_55996, sub_add_cancel]
    rw [h]
    refine Ideal.add_mem _ (Ideal.mem_sup_left hQ) (Ideal.sum_mem _ fun i _ => ?_)
    exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
  have h : (C ((c * L : ℕ) : ℤ) * q) ^ (m + 1) =
      (C ((c * L : ℕ) : ℤ) ^ m * q) * (C ((c * L : ℕ) : ℤ) * q ^ m) := by
    ring
  rw [h]
  exact Ideal.mul_mem_left _ _ hmem

theorem polynomial_rings_prop_of_mvpoly_poly_lem_804 (h_integral_hyp_2 : IsIdealMatrixExistsPred g M) {c : ℕ} (hc : 0 < c)
    (W : Frame g M → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hW : ∀ f, aeval P.wittSubspaceDef_824 (W f) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (combinatoricsGraphDef_520 M f))
    (D : (Fin g → CoreArithmeticNs3768 g M) → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hD : ∀ E, aeval P.wittSubspaceDef_824 (D E) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (matrixDetDef_70 M E))
    {r : ℕ} (ch : Fin r → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hch : ∀ k, ∃ n : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ,
      (∀ σ, n σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ) ∧
        aeval P.wittSubspaceDef_824 (ch k) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n)) :
    ∃ N : ℕ, 0 < N ∧ ∀ k,
      C (N : ℤ) * ch k ∈ (P.mvpolyPolyIdealDef_2 ⊔ Ideal.span (Set.range W)).radical ∧
        C (N : ℤ) * ch k ∈ (P.mvpolyPolyIdealDef_2 ⊔ Ideal.span (Set.range D)).radical := by
  classical
  choose n hn hnq using hch
  let y : Fin r → IsAbsMemPred30 g M := fun k => ∑ σ, (n k σ : IsAbsMemPred30 g M) * IsProdIffPred4 M σ
  have hy : ∀ k, aeval P.wittSubspaceDef_824 (ch k) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (y k).1 := by
    intro k
    rw [hnq k, sumDef_478]
    congr 1
    simp [y]
  have hmem : ∀ k (S : Set (IsAbsMemPred30 g M)),
      (∀ σ, IsCombinatoricsGraphEqPred32 σ → IsProdIffPred4 M σ ∈ (Ideal.span S).radical) →
        y k ∈ (Ideal.span S).radical := by
    intro k S hS
    refine Ideal.sum_mem _ fun σ _ => ?_
    by_cases h0 : n k σ = 0
    · simp [h0]
    · exact Ideal.mul_mem_left _ _ (hS σ (hn k σ h0))
  have h_mem_hyp_1310 : ∀ k, ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * ch k ∈ (P.mvpolyPolyIdealDef_2 ⊔ Ideal.span (Set.range W)).radical :=
    fun k => P.ideal_lt_of_mvpoly_poly_lem_2 (fun f => ⟨combinatoricsGraphDef_520 M f, matrix_linear_mem_lem_1772 M f⟩) hc W hW
      (hmem k _ fun σ hσ => (h_integral_hyp_2.1 σ hσ).1) (hy k)
  have h_eq_hyp_7178 : ∀ k, ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * ch k ∈ (P.mvpolyPolyIdealDef_2 ⊔ Ideal.span (Set.range D)).radical :=
    fun k => P.ideal_lt_of_mvpoly_poly_lem_2 (fun E => ⟨matrixDetDef_70 M E, matrix_linear_mem_lem_2110 M E⟩) hc D hD
      (hmem k _ fun σ hσ => (h_integral_hyp_2.1 σ hσ).2) (hy k)
  choose IsZmodLePred2 h_eq_hyp_4796 h_step_hyp_57986 using h_mem_hyp_1310
  choose WittSubspaceNs386 h_eq_hyp_3928 h_step_hyp_45928 using h_eq_hyp_7178
  refine ⟨∏ k, IsZmodLePred2 k * WittSubspaceNs386 k, Finset.prod_pos fun k _ => Nat.mul_pos (h_eq_hyp_4796 k) (h_eq_hyp_3928 k), fun k => ?_⟩
  obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun k => IsZmodLePred2 k * WittSubspaceNs386 k) (Finset.mem_univ k)
  constructor
  · have h := polynomial_rings_mem_of_mvpoly_poly_lem_230 (WittSubspaceNs386 k * e) (h_step_hyp_57986 k)
    rwa [← mul_assoc, ← he] at h
  · have h := polynomial_rings_mem_of_mvpoly_poly_lem_230 (IsZmodLePred2 k * e) (h_step_hyp_45928 k)
    rwa [← mul_assoc, mul_comm (WittSubspaceNs386 k), ← he] at h

end PolynomialRingsNs1208

end Arithmetic2.AbelianHeights
