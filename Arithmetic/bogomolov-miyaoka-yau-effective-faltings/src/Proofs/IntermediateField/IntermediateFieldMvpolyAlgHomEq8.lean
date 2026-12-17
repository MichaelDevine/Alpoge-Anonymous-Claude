import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

section h_step_32737

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem aeval_eq_of_mvpoly_lem_20 {σ R S : Type} [Fintype σ] [CommRing R] [CommRing S]
    [Algebra R S]
    {φ : MvPolynomial σ R} {n : ℕ} (h : φ.IsHomogeneous n) (c : S) (v : σ → S) :
    aeval (fun i => c * v i) φ = c ^ n * aeval v φ := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : Finsupp.weight 1 d = n := h (mem_support_iff.1 hd)
  have hsum : ∑ i, d i = n := by
    rw [← hd', Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  ring

def mvpolyFinsetSumDef_15 {M : ℕ} (N : ℕ) (P : MvPolynomial (Fin (M + 1)) L) :
    MvPolynomial (Fin (M + 1)) L :=
  ∑ k ∈ Finset.range (N + 1), X 0 ^ (N - k) * homogeneousComponent k P

theorem of_mvpoly_lem_118 {M : ℕ} (N : ℕ) (P : MvPolynomial (Fin (M + 1)) L) :
    (mvpolyFinsetSumDef_15 N P).IsHomogeneous N := by
  refine IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hk' : N - k + k = N := Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have h := (isHomogeneous_X_pow (0 : Fin (M + 1)) (N - k) (R := L)).mul
    (homogeneousComponent_isHomogeneous k P)
  rwa [hk'] at h

theorem aeval_eq_of_mvpoly_lem_225 {M : ℕ} (N : ℕ) (P : MvPolynomial (Fin (M + 1)) L)
    (hN : P.totalDegree ≤ N) (v : Fin (M + 1) → K) (aux_sym_6589 : v 0 = 1) :
    aeval v (mvpolyFinsetSumDef_15 N P) = aeval v P := by
  have hP : ∑ k ∈ Finset.range (N + 1), homogeneousComponent k P = P := by
    conv_rhs => rw [← sum_homogeneousComponent P]
    symm
    refine Finset.sum_subset (fun k hk => ?_) fun k _ hk => homogeneousComponent_eq_zero k P ?_
    · simp only [Finset.mem_range] at hk ⊢; omega
    · simp only [Finset.mem_range] at hk; omega
  conv_rhs => rw [← hP]
  simp only [mvpolyFinsetSumDef_15, map_sum, map_mul, map_pow, aeval_X, aux_sym_6589, one_pow, one_mul]

theorem mvpoly_aeval_ne_zero_lem_27 (X X' : AuxNs400 L K) : ∃ (N : ℕ)
    (q : Fin (X'.M + 1) → MvPolynomial (Fin (X.M + 1)) L), (∀ i, (q i).IsHomogeneous N) ∧
      aeval X.x (q 0) ≠ 0 ∧ ∀ i, aeval X.x (q i) = aeval X.x (q 0) * X'.x i := by
  classical
  have hx : (fun j => X.x j / X.x 0) = X.x := funext fun j => by rw [X.x_zero, div_one]
  have aux_sym_8159 : ∀ a ∈ X.aux_sym_7565 0, ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval X.x P = a := by
    intro a ha
    rw [AuxNs400.aux_sym_7565, Algebra.adjoin_range_eq_range_aeval, hx] at ha
    obtain ⟨P, hP⟩ := ha
    exact ⟨P, hP⟩
  choose a s ha hs hs0 aux_sym_2075 using fun i => aux_lem_33464 X 0 (X'.x i)
  choose A hA using fun i => aux_sym_8159 (a i) (ha i)
  choose S hS using fun i => aux_sym_8159 (s i) (hs i)
  let P : Fin (X'.M + 1) → MvPolynomial (Fin (X.M + 1)) L :=
    fun i => A i * ∏ j ∈ Finset.univ.erase i, S j
  have hP : ∀ i, aeval X.x (P i) = X'.x i * ∏ j, s j := by
    intro i
    simp only [P, map_mul, map_prod, hA, hS]
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i), aux_sym_2075 i, ← mul_assoc,
      div_mul_cancel₀ _ (hs0 i)]
  let N := Finset.univ.sup fun i => (P i).totalDegree
  have hq : ∀ i, aeval X.x (mvpolyFinsetSumDef_15 N (P i)) = X'.x i * ∏ j, s j := fun i => by
    rw [aeval_eq_of_mvpoly_lem_225 N (P i) (Finset.le_sup (f := fun i => (P i).totalDegree)
      (Finset.mem_univ i)) X.x X.x_zero, hP i]
  refine ⟨N, fun i => mvpolyFinsetSumDef_15 N (P i),
    fun i => of_mvpoly_lem_118 N (P i), ?_, fun i => ?_⟩
  · rw [hq 0, X'.x_zero, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun j _ => hs0 j
  · rw [hq i, hq 0, X'.x_zero]
    ring

theorem aeval_mem_of_intermediate_field_mvpoly_lem_2 [CharZero L] {σ : Type} (F' : IntermediateField ℚ L)
    (P : MvPolynomial σ L)
    (v : σ → L) (hc : ∀ d, P.coeff d ∈ F') (aux_sym_6589 : ∀ i, v i ∈ F') : aeval v P ∈ F' := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun d _ => mul_mem (hc d) (prod_mem fun i _ => pow_mem (aux_sym_6589 i) _)

end h_step_32737

theorem aux_lem_28876 : AuxNs228 := by
  intro L K _ _ _ _ X X' F _ _ _ hF hd
  classical
  obtain ⟨N, q, hq, aux_sym_2439, h_step_14307⟩ := mvpoly_aeval_ne_zero_lem_27 X X'
  obtain ⟨t, ht⟩ := hF
  let ι : F →ₐ[ℚ] L := (algebraMap F L).toRatAlgHom
  let C : Finset L := Finset.univ.biUnion fun i => (q i).support.image (q i).coeff
  let S : Finset L := t.image ι ∪ C
  let F' : IntermediateField ℚ L := IntermediateField.adjoin ℚ (S : Set L)
  have hF' : (⊤ : IntermediateField ℚ F').FG :=
    (IntermediateField.fg_top_iff (E := F')).2
      (IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_finset S))
  have hι : ∀ a : F, algebraMap F L a ∈ F' := by
    intro a
    have ha : a ∈ IntermediateField.adjoin ℚ (t : Set F) := ht ▸ IntermediateField.mem_top
    have h1 : ι a ∈ (IntermediateField.adjoin ℚ (t : Set F)).map ι :=
      (IntermediateField.mem_map _).2 ⟨a, ha, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    refine IntermediateField.adjoin.mono _ _ _ ?_ h1
    rintro _ ⟨b, hb, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb))
  have hcoeff : ∀ i d, (q i).coeff d ∈ F' := by
    intro i d
    by_cases h : (q i).coeff d = 0
    · rw [h]; exact zero_mem _
    · refine IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_union_right _ ?_))
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.2 h)⟩
  refine ⟨F', hF', fun G e hG h_step_41509 => ?_⟩
  have aux_sym_4336 : ((MvPolynomial.bind₁ q G) * q 0).IsHomogeneous (N * e + N) :=
    (hG.aeval q hq).mul (hq 0)
  have key := hd _ _ aux_sym_4336 fun y hy => by
    set z : Fin (X'.M + 1) → L := fun i => MvPolynomial.aeval (algebraMap F L ∘ y) (q i)
      with h_step_4499
    rw [map_mul, MvPolynomial.aeval_bind₁]
    by_cases hz : z = 0
    · have h0 : MvPolynomial.aeval (algebraMap F L ∘ y) (q 0) = 0 := congrFun hz 0
      rw [h0, mul_zero]
    · have h_step_10735 : ∀ i, z i ∈ F' := fun i =>
        aeval_mem_of_intermediate_field_mvpoly_lem_2 F' (q i) _ (hcoeff i) fun j => hι (y j)
      let y' : Fin (X'.M + 1) → F' := fun i => ⟨z i, h_step_10735 i⟩
      have hy' : (algebraMap F' L ∘ y') = z := funext fun i => rfl
      have aux_sym_2202 : auxDef_6025 X' (algebraMap F' L ∘ y') := by
        rw [hy']
        refine ⟨hz, fun R r hR h_step_12408 => ?_⟩
        have h1 := hy.2 (MvPolynomial.bind₁ q R) (N * r) (hR.aeval q hq) (by
          rw [MvPolynomial.aeval_bind₁, show (fun i => MvPolynomial.aeval X.x (q i)) =
            fun i => MvPolynomial.aeval X.x (q 0) * X'.x i
            from funext h_step_14307, aeval_eq_of_mvpoly_lem_20 hR, h_step_12408, mul_zero])
        rwa [MvPolynomial.aeval_bind₁] at h1
      have h2 := h_step_41509 y' aux_sym_2202
      rw [hy'] at h2
      rw [h2, zero_mul]
  rw [map_mul, MvPolynomial.aeval_bind₁, show (fun i => MvPolynomial.aeval X.x (q i)) =
            fun i => MvPolynomial.aeval X.x (q 0) * X'.x i
    from funext h_step_14307, aeval_eq_of_mvpoly_lem_20 hG] at key
  simpa [aux_sym_2439] using key

end aux_sym_5167.AuxNs4562
