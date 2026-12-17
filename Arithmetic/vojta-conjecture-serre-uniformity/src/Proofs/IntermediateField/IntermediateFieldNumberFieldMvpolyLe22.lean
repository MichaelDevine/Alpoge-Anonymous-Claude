import Proofs.NumberField.NumberFieldMvpolyRingHomIff

noncomputable section
namespace aux_sym_5167.AuxNs4750
open NumberField Polynomial IntermediateField Module
open AuxNs5932 (aux_sym_4014)

namespace AuxNs2851
variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_992 (x y : F) : aux_sym_4157.ht (x + y) ≤ 1 + aux_sym_4157.ht x + aux_sym_4157.ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [totalWeight_eq_finrank F] at h
  have h2 : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F :=
    mul_le_of_le_one_right hd.le (by linarith [Real.log_two_lt_d9])
  unfold aux_sym_4157.ht
  rw [add_assoc, ← add_div, add_div' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

theorem aux_sym_8418 (x y : F) : aux_sym_4157.ht (x * y) ≤ aux_sym_4157.ht x + aux_sym_4157.ht y := by
  unfold aux_sym_4157.ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem aux_sym_2843 (e : ℕ) : aux_sym_4157.ht (e : F) ≤ Real.log e := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sum_le (K := F) (Finset.range e) fun _ => 1
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    mul_zero, add_zero, totalWeight_eq_finrank F] at h
  unfold aux_sym_4157.ht
  rw [div_le_iff₀ hd, mul_comm]
  exact h

theorem aux_le_lem_4174 {n : ℤ} (hn : n ≠ 0) : aux_sym_4157.ht (n : F) ≤ Real.log (max 1 (house (n : ℚ))) := by
  have h : aux_sym_4157.ht (n : F) = aux_sym_4157.ht (n.natAbs : F) := by
    rcases Int.natAbs_eq n with h | h
    · conv_lhs => rw [h, Int.cast_natCast]
    · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast]
      unfold aux_sym_4157.ht
      rw [Height.logHeight₁_neg]
  rw [h, house_intCast]
  refine (aux_sym_2843 _).trans (Real.log_le_log (by exact_mod_cast Int.natAbs_pos.2 hn) (le_max_of_le_right ?_))
  rw [Nat.cast_natAbs]

theorem aux_le_lem_2789 {X Y : ℝ} (hX : 2 ≤ X) (hY : 1 ≤ Y) :
    2 * (X ^ 20 * Y) + 2 * X ^ 3 + X + 2 + 3 * (X ^ 150 * (X ^ 20 * (X ^ 20 * Y + 1) + 1)) ≤ X ^ 200 * Y := by
  have h1 : 1 ≤ X := by linarith
  have aux_sym_9569 : ∀ i : ℕ, i ≤ 190 → X ^ i ≤ X ^ 190 * Y := fun i hi =>
    (pow_le_pow_right₀ h1 hi).trans (le_mul_of_one_le_right (by positivity) hY)
  have a : X ^ 20 * Y ≤ X ^ 190 * Y := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by norm_num)) (by linarith)
  have b : 2 ^ 10 * (X ^ 190 * Y) ≤ X ^ 10 * (X ^ 190 * Y) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hX 10) (by positivity)
  have c : X ^ 150 * (X ^ 20 * (X ^ 20 * Y + 1) + 1) = X ^ 190 * Y + X ^ 170 + X ^ 150 := by ring
  have d : X ^ 200 * Y = X ^ 10 * (X ^ 190 * Y) := by ring
  have e := aux_sym_9569 1 (by norm_num)
  rw [pow_one] at e
  rw [c, d]
  linarith [aux_sym_9569 3 (by norm_num), aux_sym_9569 170 (by norm_num), aux_sym_9569 150 (by norm_num)]

end AuxNs2851

open AuxNs2851 in
theorem aux_lem_17350 : AuxNs2851 := by
  intro hS hF hP δ H f Ω _ _ x y hf hgen hg
  obtain ⟨M, C₀, κ, a₀, hκ, ha₀, aux_sym_2965, ht, hM, h_step_25190, -⟩ := hS δ ℚ (algebraMap ℚ aux_sym_4014)
    (MvPolynomial.map (Int.castRingHom ℚ) f) H Ω x y
    ((Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hf.1)
    (fun m => by
      rw [MvPolynomial.coeff_map]
      exact ((AuxNs1906.log_iff_lem_4 _ H).2 (hf.2 m)).trans
        (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])))
    (by rwa [MvPolynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom aux_sym_4014)])
  obtain ⟨M', C₁, b, hb, ht', hM', aux_sym_10493⟩ := hF δ _ M Ω C₀ _ hM h_step_25190
  obtain ⟨E, _, _, i, A, B, Q, u, hu, hQ, h_step_4351, e₁, e₂⟩ := hP δ _ M' Ω C₁ _ hM' aux_sym_10493 hg
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (a₀ : ℚ) = n := ⟨Rat.ringOfIntegersEquiv a₀, (Rat.ringOfIntegersEquiv_apply_coe a₀).symm⟩
  have aux_sym_1930 : n ≠ 0 := fun h => ha₀ (RingOfIntegers.coe_eq_zero_iff.1 (hn.trans (by rw [h, Int.cast_zero])))
  simp only [finrank_self, Nat.cast_one, mul_one] at aux_sym_2965 h_step_4351
  rw [hn] at aux_sym_2965 e₂
  rw [map_intCast, map_intCast] at e₂
  have aux_sym_989 : C₀.t - b ≠ 0 := fun h => C₀.transcendental (by
    rw [sub_eq_zero.1 h]; exact isAlgebraic_natCast b)
  have e₀ : (x - κ * y - b) * C₁.t = 1 := by rw [ht', ← ht]; exact mul_inv_cancel₀ aux_sym_989
  have h_step_37854 : A ≠ 0 := fun h => by
    rw [h, Polynomial.map_zero, map_zero, mul_eq_zero, ht', inv_eq_zero] at e₁
    have alg : IsAlgebraic aux_sym_4014 u := ⟨Q.map i, (Polynomial.map_ne_zero_iff i.injective).2 hQ, e₁.resolve_left aux_sym_989⟩
    have := isAlgebraic_adjoin_simple alg.isIntegral
    exact hgen.2.1 (IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (R := aux_sym_4014) (⟨x, hu ▸ mem_top⟩ : aux_sym_4014⟮u⟯)))
  generalize hX : (δ : ℝ) + 2 = Z at aux_sym_2965 h_step_4351 ⊢
  generalize hY : (H : ℝ) + 1 = Y at aux_sym_2965 h_step_4351 ⊢
  obtain ⟨dA, aux_sym_10768⟩ := h_step_4351 A (by simp)
  obtain ⟨h_step_10505, aux_sym_1795⟩ := h_step_4351 B (by simp)
  obtain ⟨aux_sym_10281, sQ⟩ := h_step_4351 Q (by simp)
  have hδ : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hZ2 : 2 ≤ Z := by linarith
  have h_step_40752 : 1 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) H]
  have num := aux_le_lem_2789 hZ2 h_step_40752
  have aux_sym_7584 := (aux_le_lem_4174 (F := E) aux_sym_1930).trans aux_sym_2965
  have aux_sym_6682 : aux_sym_4157.ht (b : E) ≤ 2 * Z ^ 3 := by
    have h₁ : (b : ℝ) ≤ 2 * (δ : ℝ) ^ 3 := by exact_mod_cast hb
    have h₂ : (δ : ℝ) ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ hδ (by linarith) 3
    linarith [aux_sym_2843 (F := E) b, Real.log_le_self (Nat.cast_nonneg (α := ℝ) b)]
  have h_step_8662 : aux_sym_4157.ht (κ : E) ≤ Z := by
    have h₁ : (κ : ℝ) ≤ δ := by exact_mod_cast hκ
    linarith [aux_sym_2843 (F := E) κ, Real.log_le_self (Nat.cast_nonneg (α := ℝ) κ)]
  have p₁ : (0 : ℝ) ≤ Z ^ 20 * Y := by positivity
  have p₂ : (0 : ℝ) ≤ Z ^ 3 := by positivity
  have p₃ : (0 : ℝ) ≤ Z ^ 150 * (Z ^ 20 * (Z ^ 20 * Y + 1) + 1) := by
    positivity
  refine ⟨E, inferInstance, inferInstance, i, C ((n : E) * b) * A + C (n : E) * Q + C (κ : E) * B, B, C (n : E) * A, u,
    hu, mul_ne_zero (C_ne_zero.2 (Int.cast_ne_zero.2 aux_sym_1930)) h_step_37854, fun P hP => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · refine ⟨natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans dA)
        ((natDegree_C_mul_le _ _).trans aux_sym_10281)) ((natDegree_C_mul_le _ _).trans h_step_10505), fun k => ?_⟩
      rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul]
      linarith [aux_le_lem_992 ((n : E) * b * A.coeff k + n * Q.coeff k) (κ * B.coeff k),
        aux_le_lem_992 ((n : E) * b * A.coeff k) (n * Q.coeff k), aux_sym_8418 ((n : E) * b) (A.coeff k),
        aux_sym_8418 (n : E) b, aux_sym_8418 (n : E) (Q.coeff k), aux_sym_8418 (κ : E) (B.coeff k), aux_sym_10768 k, aux_sym_1795 k, sQ k]
    · exact ⟨h_step_10505, fun k => by linarith [aux_sym_1795 k]⟩
    · refine ⟨(natDegree_C_mul_le _ _).trans dA, fun k => ?_⟩
      rw [coeff_C_mul]
      linarith [aux_sym_8418 (n : E) (A.coeff k), aux_sym_10768 k]
  · simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_add, map_mul, aeval_C, map_intCast, map_natCast,
      Polynomial.map_intCast, Polynomial.map_natCast]
    rw [← e₁, ← e₂]
    linear_combination ((n : Ω) * aeval u (Q.map i)) * e₀
  · simp only [Polynomial.map_mul, map_C, map_mul, aeval_C, map_intCast, Polynomial.map_intCast]
    rw [← e₁, ← e₂]
    ring

end aux_sym_5167.AuxNs4750
