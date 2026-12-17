module
public import Proofs.MvPolynomial.MvpolyPolyRingHom8
public import Proofs.MvPolynomial.MvpolyMatrixIdeal8

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

namespace AuxNs3551

variable (P : AuxNs3551 g M)

private theorem mem_of_mvpoly_ideal_lem_36 {σ : Type*} {I : Ideal (MvPolynomial σ ℤ)} {a : ℕ} (b : ℕ)
    {x : MvPolynomial σ ℤ} (hx : C (a : ℤ) * x ∈ I) : C ((a * b : ℕ) : ℤ) * x ∈ I := by
  have h : C ((a * b : ℕ) : ℤ) * x = C (b : ℤ) * (C (a : ℤ) * x) := by
    rw [Nat.cast_mul, C_mul]
    ring
  rw [h]
  exact I.mul_mem_left _ hx

private theorem ideal_lt_of_mvpoly_alg_hom_lem {α : Type*} (F : α → aux_sym_7552 g M) {c : ℕ} (hc : 0 < c)
    (W : α → MvPolynomial P.AuxNs73 ℤ)
    (hW : ∀ f, aeval P.auxDef_10981 (W f) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (F f).1)
    {y : aux_sym_7552 g M} (hy : y ∈ (Ideal.span (Set.range F)).radical) {q : MvPolynomial P.AuxNs73 ℤ}
    (hq : aeval P.auxDef_10981 q = algebraMap (aux_sym_765 g) (aux_sym_10545 g) y.1) :
    ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * q ∈ (P.aux_decl_323 ⊔ Ideal.span (Set.range W)).radical := by
  obtain ⟨m, hm⟩ := hy
  obtain ⟨a, ha⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hm
  choose n G hn hG using fun i => P.aeval_lem_21 (a i).2
  set L : ℕ := ∏ i ∈ a.support, n i with h_step_47527
  have hL : 0 < L := Finset.prod_pos fun i _ => hn i
  set H : α → MvPolynomial P.AuxNs73 ℤ := fun i => C ((L / n i : ℕ) : ℤ) * G i with h_step_41540
  have hH : ∀ i ∈ a.support, aeval P.auxDef_10981 (H i) =
      L * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (a i).1 := by
    intro i hi
    have hdvd : n i ∣ L := Finset.dvd_prod_of_mem n hi
    simp only [h_step_41540, map_mul, map_natCast, hG]
    rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  let φ : aux_sym_7552 g M →+* aux_sym_10545 g :=
    (algebraMap (aux_sym_765 g) (aux_sym_10545 g)).comp (aux_sym_7552 g M).val.toRingHom
  have hφ : ∀ z : aux_sym_7552 g M, φ z = algebraMap (aux_sym_765 g) (aux_sym_10545 g) z.1 := fun _ => rfl
  have hsum : φ (y ^ m) = ∑ i ∈ a.support, φ (a i) * φ (F i) := by
    rw [← ha, Finsupp.sum, map_sum]
    simp only [map_mul]
  set Q : MvPolynomial P.AuxNs73 ℤ :=
    C ((c * L : ℕ) : ℤ) * q ^ m - ∑ i ∈ a.support, H i * W i with h_step_49587
  have hQ : Q ∈ P.aux_decl_323 := by
    change Q ∈ RingHom.ker _
    rw [RingHom.mem_ker]
    have e1 : aeval P.auxDef_10981 (∑ i ∈ a.support, H i * W i) =
        ∑ i ∈ a.support, (c * L : aux_sym_10545 g) * (φ (a i) * φ (F i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_mul, hH i hi, hW i, ← hφ, ← hφ]
      ring
    rw [h_step_49587, map_sub, e1, ← Finset.mul_sum, ← hsum, map_mul, map_pow, hq, ← hφ, map_pow]
    simp only [map_mul, map_natCast, Nat.cast_mul]
    ring
  refine ⟨c * L, Nat.mul_pos hc hL, m + 1, ?_⟩
  have hmem : C ((c * L : ℕ) : ℤ) * q ^ m ∈ P.aux_decl_323 ⊔ Ideal.span (Set.range W) := by
    have h : C ((c * L : ℕ) : ℤ) * q ^ m = Q + ∑ i ∈ a.support, H i * W i := by
      rw [h_step_49587, sub_add_cancel]
    rw [h]
    refine Ideal.add_mem _ (Ideal.mem_sup_left hQ) (Ideal.sum_mem _ fun i _ => ?_)
    exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
  have h : (C ((c * L : ℕ) : ℤ) * q) ^ (m + 1) =
      (C ((c * L : ℕ) : ℤ) ^ m * q) * (C ((c * L : ℕ) : ℤ) * q ^ m) := by
    ring
  rw [h]
  exact Ideal.mul_mem_left _ _ hmem

theorem ideal_lt_of_mvpoly_alg_hom_lem_3 (h_step_3470 : matrixIdealComplexDef g M) {c : ℕ} (hc : 0 < c)
    (W : Frame g M → MvPolynomial P.AuxNs73 ℤ)
    (hW : ∀ f, aeval P.auxDef_10981 (W f) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_10476 M f))
    (D : (Fin g → aux_sym_10374 g M) → MvPolynomial P.AuxNs73 ℤ)
    (hD : ∀ E, aeval P.auxDef_10981 (D E) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (matrixDetDef_33 M E))
    {r : ℕ} (ch : Fin r → MvPolynomial P.AuxNs73 ℤ)
    (hch : ∀ k, ∃ n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ,
      (∀ σ, n σ ≠ 0 → auxDef_13019 σ) ∧
        aeval P.auxDef_10981 (ch k) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n)) :
    ∃ N : ℕ, 0 < N ∧ ∀ k,
      C (N : ℤ) * ch k ∈ (P.aux_decl_323 ⊔ Ideal.span (Set.range W)).radical ∧
        C (N : ℤ) * ch k ∈ (P.aux_decl_323 ⊔ Ideal.span (Set.range D)).radical := by
  classical
  choose n hn hnq using hch
  let y : Fin r → aux_sym_7552 g M := fun k => ∑ σ, (n k σ : aux_sym_7552 g M) * prodDef_72 M σ
  have hy : ∀ k, aeval P.auxDef_10981 (ch k) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (y k).1 := by
    intro k
    rw [hnq k, sumDef_171]
    congr 1
    simp [y]
  have hmem : ∀ k (S : Set (aux_sym_7552 g M)),
      (∀ σ, auxDef_13019 σ → prodDef_72 M σ ∈ (Ideal.span S).radical) →
        y k ∈ (Ideal.span S).radical := by
    intro k S hS
    refine Ideal.sum_mem _ fun σ _ => ?_
    by_cases h0 : n k σ = 0
    · simp [h0]
    · exact Ideal.mul_mem_left _ _ (hS σ (hn k σ h0))
  have h_step_15942 : ∀ k, ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * ch k ∈ (P.aux_decl_323 ⊔ Ideal.span (Set.range W)).radical :=
    fun k => P.ideal_lt_of_mvpoly_alg_hom_lem (fun f => ⟨auxDef_10476 M f, aux_mem_lem_1733 M f⟩) hc W hW
      (hmem k _ fun σ hσ => (h_step_3470.1 σ hσ).1) (hy k)
  have h_step_41247 : ∀ k, ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * ch k ∈ (P.aux_decl_323 ⊔ Ideal.span (Set.range D)).radical :=
    fun k => P.ideal_lt_of_mvpoly_alg_hom_lem (fun E => ⟨matrixDetDef_33 M E, aux_mem_lem_2077 M E⟩) hc D hD
      (hmem k _ fun σ hσ => (h_step_3470.1 σ hσ).2) (hy k)
  choose aux_sym_2739 h_step_27826 h_step_51295 using h_step_15942
  choose aux_sym_3402 h_step_22190 h_step_40552 using h_step_41247
  refine ⟨∏ k, aux_sym_2739 k * aux_sym_3402 k, Finset.prod_pos fun k _ => Nat.mul_pos (h_step_27826 k) (h_step_22190 k), fun k => ?_⟩
  obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun k => aux_sym_2739 k * aux_sym_3402 k) (Finset.mem_univ k)
  constructor
  · have h := mem_of_mvpoly_ideal_lem_36 (aux_sym_3402 k * e) (h_step_51295 k)
    rwa [← mul_assoc, ← he] at h
  · have h := mem_of_mvpoly_ideal_lem_36 (aux_sym_2739 k * e) (h_step_40552 k)
    rwa [← mul_assoc, mul_comm (aux_sym_3402 k), ← he] at h

end AuxNs3551

end aux_sym_5167.aux_sym_6953
