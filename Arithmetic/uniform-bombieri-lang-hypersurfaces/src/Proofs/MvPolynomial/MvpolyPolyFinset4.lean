import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation8
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq6

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.E

namespace AuxNs5968

open MvPolynomial aux_sym_8266.G

noncomputable def aux_sym_10904 (z N : ℕ) (α : Fin z → Fin (N + 1)) : Fin 10 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if h : i.val < z then (α ⟨i.val, h⟩ : ℕ) else 0)

theorem aux_lem_15850 (z N : ℕ) (α : Fin z → Fin (N + 1)) (i : Fin 10) :
    aux_sym_10904 z N α i = if h : i.val < z then (α ⟨i.val, h⟩ : ℕ) else 0 := by
  simp [aux_sym_10904]

theorem aux_injective_lem_124 (z N : ℕ) (hz : z ≤ 10) : Function.Injective (aux_sym_10904 z N) := by
  intro α α' h
  funext i
  have := DFunLike.congr_fun h ⟨i.val, by omega⟩
  rw [aux_lem_15850, aux_lem_15850] at this
  simp only [i.2, dite_true] at this
  exact Fin.ext this

theorem sum_le_lem_259 (z N : ℕ) (α : Fin z → Fin (N + 1)) :
    ((aux_sym_10904 z N α).sum fun _ e => e) ≤ 10 * N := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i : Fin 10, aux_sym_10904 z N α i ≤ ∑ _i : Fin 10, N := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [aux_lem_15850]
        split_ifs with h
        · exact Nat.lt_succ_iff.mp (α ⟨i.val, h⟩).2
        · exact Nat.zero_le _
    _ = 10 * N := by simp

theorem aux_subset_lem_177 (z N : ℕ) (α : Fin z → Fin (N + 1)) :
    (aux_sym_10904 z N α).support ⊆ aux_sym_5967 z := by
  intro i hi
  rw [Finsupp.mem_support_iff, aux_lem_15850] at hi
  simp only [aux_sym_5967, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra h
  exact hi (dif_neg h)

theorem le_of_mvpoly_lem_128 {σ : Type} (f : MvPolynomial σ ℤ) (β n : ℕ) (hf : aux_sym_1060 f ≤ 2 ^ β) :
    aux_sym_1060 (f ^ n) ≤ 2 ^ (β * n) :=
  le_trans (AuxNs4928.le_of_mvpoly_lem_127 f n)
    (le_trans (Nat.pow_le_pow_left hf n) (by rw [← pow_mul]))

theorem aux_le_lem_6373 (δ : ℕ) (hδ : 1024 ≤ δ) : δ ^ 2 ≤ auxDef_13698 δ := by
  unfold auxDef_13698 aux_sym_7793
  have h1 : δ ^ 2 ≤ δ ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc δ ^ 2 ≤ δ ^ 10 := h1
    _ ≤ 11 ^ 10 * δ ^ 10 := Nat.le_mul_of_pos_left _ (by positivity)

theorem aux_le_lem_209 (δ γ : ℕ) (hδ : 1024 ≤ δ) : 11 * (auxDef_13698 δ * γ) ≤ δ ^ 14 * γ := by
  unfold auxDef_13698 aux_sym_7793
  have h4 : 11 ^ 11 ≤ δ ^ 4 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
  have : 11 * (11 ^ 10 * δ ^ 10 * γ) = 11 ^ 11 * δ ^ 10 * γ := by ring
  rw [this, show δ ^ 14 = δ ^ 4 * δ ^ 10 by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)

theorem aux_lem_18583 (z δ γ P : ℕ) (hz : z ≤ 10) (hP : P ≤ δ ^ 10) :
    1 * P * (11 * (auxDef_13698 δ * γ) + 0 * 1 + 1) ^ z < (auxDef_13698 δ * γ + 1) ^ z * (auxDef_13698 δ + 1) := by
  have h1 : (11 * (auxDef_13698 δ * γ) + 0 * 1 + 1) ^ z ≤ 11 ^ 10 * (auxDef_13698 δ * γ + 1) ^ z := by
    calc (11 * (auxDef_13698 δ * γ) + 0 * 1 + 1) ^ z ≤ (11 * (auxDef_13698 δ * γ + 1)) ^ z :=
          Nat.pow_le_pow_left (by omega) z
      _ = 11 ^ z * (auxDef_13698 δ * γ + 1) ^ z := mul_pow _ _ _
      _ ≤ 11 ^ 10 * (auxDef_13698 δ * γ + 1) ^ z :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hz)
  have hk : auxDef_13698 δ = 11 ^ 10 * δ ^ 10 := by unfold auxDef_13698 aux_sym_7793; rfl
  have hpos : 0 < (auxDef_13698 δ * γ + 1) ^ z := by positivity
  calc 1 * P * (11 * (auxDef_13698 δ * γ) + 0 * 1 + 1) ^ z
        ≤ δ ^ 10 * (11 ^ 10 * (auxDef_13698 δ * γ + 1) ^ z) := by
          rw [one_mul]; exact Nat.mul_le_mul hP h1
    _ = auxDef_13698 δ * (auxDef_13698 δ * γ + 1) ^ z := by rw [hk]; ring
    _ < (auxDef_13698 δ * γ + 1) ^ z * (auxDef_13698 δ + 1) := by nlinarith

end AuxNs5968

open MvPolynomial aux_sym_8266.G AuxNs5968 in
theorem aux_lem_21856 (h4 : mvpolyPolyCardDef_2) : mvpolyCoeffSumDef_2 := by
  classical
  intro z δ γ β m u v hz hδ hγ hβ h_step_35581 hdu h_step_37899 h_step_13830 h_step_48919
  set k := auxDef_13698 δ with hk
  let I := (Fin z → Fin (k * γ + 1)) × Fin (k + 1)
  let Ψ : I → MvPolynomial (Fin 10) ℤ := fun ι =>
    monomial (aux_sym_10904 z (k * γ) ι.1) (1 : ℤ) * u ^ (k - ι.2.val) * v ^ ι.2.val
  have aux_sym_8921 : ∀ ι, (Ψ ι).totalDegree ≤ 11 * (k * γ) := by
    intro ι
    have hi := Nat.lt_succ_iff.mp ι.2.2
    calc (Ψ ι).totalDegree ≤ (monomial (aux_sym_10904 z (k * γ) ι.1) (1 : ℤ)).totalDegree +
          (k - ι.2.val) * u.totalDegree + ι.2.val * v.totalDegree := by
          refine le_trans (totalDegree_mul _ _) (add_le_add (le_trans (totalDegree_mul _ _)
            (add_le_add le_rfl (totalDegree_pow _ _))) (totalDegree_pow _ _))
      _ ≤ 10 * (k * γ) + (k - ι.2.val) * γ + ι.2.val * γ := by
          gcongr
          exact le_trans (totalDegree_monomial_le _ _) (sum_le_lem_259 _ _ _)
      _ = 10 * (k * γ) + (k - ι.2.val + ι.2.val) * γ := by ring
      _ = 11 * (k * γ) := by rw [Nat.sub_add_cancel hi]; ring
  have hnorm : ∀ ι, aux_sym_1060 (Ψ ι) ≤ 2 ^ (β * k) := by
    intro ι
    have hi := Nat.lt_succ_iff.mp ι.2.2
    calc aux_sym_1060 (Ψ ι) ≤ aux_sym_1060 (monomial (aux_sym_10904 z (k * γ) ι.1) (1 : ℤ)) *
          aux_sym_1060 (u ^ (k - ι.2.val)) * aux_sym_1060 (v ^ ι.2.val) :=
          le_trans (AuxNs4928.aux_le_lem_3409 _ _)
            (Nat.mul_le_mul_right _ (AuxNs4928.aux_le_lem_3409 _ _))
      _ ≤ 1 * 2 ^ (β * (k - ι.2.val)) * 2 ^ (β * ι.2.val) := by
          gcongr
          · rw [AuxNs4928.aux_eq_lem_10134]; rfl
          · exact le_of_mvpoly_lem_128 _ _ _ h_step_13830
          · exact le_of_mvpoly_lem_128 _ _ _ h_step_48919
      _ = 2 ^ (β * k) := by
          rw [one_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hi]
  have h_step_11822 : ∀ j : Fin 10, z ≤ j.val → m j ≠ 0 := by
    intro j hj h0
    have := (h_step_35581 j hj).1.1.2
    rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact this rfl
  have aux_sym_9300 : ∀ j : Fin 10, z ≤ j.val →
      ∑ i ∈ (Polynomial.C (m j)).support, aux_sym_1060 ((Polynomial.C (m j)).coeff i) ≤ 2 ^ (β * k) := by
    intro j hj
    rw [Polynomial.support_C (h_step_11822 j hj), Finset.sum_singleton, Polynomial.coeff_C_zero]
    refine le_trans (h_step_35581 j hj).2.2 (Nat.pow_le_pow_right (by norm_num) ?_)
    exact le_trans (aux_le_lem_6373 δ hδ) (Nat.le_mul_of_pos_left _ hβ)
  have hP : ∏ j ∈ aux_sym_6156 (n := 10) z, ((Polynomial.C (m j)).coeff 0).totalDegree ≤ δ ^ 10 := by
    calc ∏ j ∈ aux_sym_6156 (n := 10) z, ((Polynomial.C (m j)).coeff 0).totalDegree
          ≤ δ ^ (aux_sym_6156 (n := 10) z).card := by
          refine Finset.prod_le_pow_card _ _ _ fun j hj => ?_
          rw [Polynomial.coeff_C_zero]
          exact (h_step_35581 j (Finset.mem_filter.mp hj).2).2.1
      _ ≤ δ ^ 10 := by
          refine Nat.pow_le_pow_right (by omega) ?_
          exact le_trans (Finset.card_filter_le _ _) (by simp)
  have hcard : Fintype.card I = (k * γ + 1) ^ z * (k + 1) := by
    simp [I, Fintype.card_prod]
  obtain ⟨w, hw0, hwb, A, h_step_29732, -, hrel⟩ := h4 10 z 1 0 (11 * (k * γ)) (β * k)
    (fun j => Polynomial.C (m j)) I Ψ
    (fun j hj => by rw [Polynomial.coeff_C_zero]; exact (h_step_35581 j hj).1)
    (fun j _ i hi => by
      rw [Polynomial.coeff_C, if_neg (by omega)]; simp)
    aux_sym_8921 hnorm aux_sym_9300
    (by rw [hcard]; exact aux_lem_18583 z δ γ _ hz hP)
  have h_step_3933 : Fintype.card I + 10 * 1 * (11 * (k * γ) + 0 * 1 + 1) ^ 10 ≤ auxDef_11546 z δ γ := by
    unfold auxDef_11546
    rw [hcard, ← hk]
    have := aux_le_lem_209 δ γ hδ
    rw [← hk] at this
    gcongr
    omega
  have hB : ∀ ι, |w ι| ≤ (auxDef_3150 z δ γ β : ℤ) := by
    intro ι
    refine le_trans (hwb ι) ?_
    unfold auxDef_3150
    push_cast
    refine pow_le_pow_right₀ (by norm_num) ?_
    rw [← hk]
    gcongr
  let b : Fin (k + 1) → MvPolynomial (Fin 10) ℤ := fun i =>
    ∑ α : Fin z → Fin (k * γ + 1), monomial (aux_sym_10904 z (k * γ) α) (w (α, i))
  have hcoeff : ∀ i α, (b i).coeff (aux_sym_10904 z (k * γ) α) = w (α, i) := by
    intro i α
    simp only [b, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single α]
    · simp
    · intro α' _ aux_sym_8036
      rw [if_neg]
      exact fun h => aux_sym_8036 (aux_injective_lem_124 z (k * γ) hz h)
    · simp
  refine ⟨b, ?_, ?_, ?_⟩
  · obtain ⟨ι, hι⟩ := Function.ne_iff.mp hw0
    refine ⟨ι.2, fun h0 => hι ?_⟩
    have := hcoeff ι.2 ι.1
    rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    rw [← this]
    rfl
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans (vars_sum_subset _ _) (Finset.biUnion_subset.mpr fun α _ => ?_)
      by_cases hc : w (α, i) = 0
      · rw [hc, monomial_zero]; simp
      · rw [vars_monomial hc]; exact aux_subset_lem_177 _ _ _
    · refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun α _ => ?_)
      refine le_trans (totalDegree_monomial_le _ _) (le_trans (sum_le_lem_259 _ _ _) ?_)
      have := aux_le_lem_209 δ γ hδ
      rw [← hk] at this
      omega
    · intro mon
      by_cases hex : ∃ α, aux_sym_10904 z (k * γ) α = mon
      · obtain ⟨α, rfl⟩ := hex
        rw [hcoeff]; exact hB _
      · have hex := not_exists.mp hex
        have : (b i).coeff mon = 0 := by
          simp only [b, coeff_sum, coeff_monomial]
          exact Finset.sum_eq_zero fun α _ => if_neg (hex α)
        rw [this, abs_zero]; exact Nat.cast_nonneg _
  · refine ⟨fun j => (A j).coeff 0, fun j => ?_, ?_⟩
    · show ((A j).coeff 0).totalDegree ≤ _
      have := h_step_29732 j 0
      have h2 := aux_le_lem_209 δ γ hδ
      rw [← hk] at h2
      omega
    · have h0 := hrel 0 (by norm_num)
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff] at h0
      simp only [Polynomial.coeff_mul_C] at h0
      rw [← sub_eq_zero, ← h0]
      congr 1
      simp only [b, Ψ, Finset.sum_mul]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_mul_assoc, ← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]

end aux_sym_8266.E
