import Proofs.NumberField.NumberFieldMvpolyTrace
import Proofs.NumberField.NumberFieldPlaceFinrankLe13

namespace aux_sym_5167.aux_sym_10058
open NumberField Module MvPolynomial

private theorem card_sum_mem_of_mvpoly_lem_4 (hA : mvpolyExpDef) {r k : ℕ} {ℓ B : ℝ} {ι : Type}
    (u : Finset ι) (f : ι → MvPolynomial (Fin r) ℤ) (hf : ∀ j ∈ u, AuxNs3545 ℓ k (f j) B) :
    AuxNs3545 ℓ k (∑ j ∈ u, f j) (u.card * B) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (hA r k k ℓ 0 0).1
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul,
      add_comm ((u.card : ℝ) * B) B]
    exact (hA r k k ℓ B (u.card * B)).2.2.1 _ _ (hf a (Finset.mem_insert_self a u))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem finrank_exp_le_of_number_field_lem_3 {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hP : aux_decl_163 s ℓ Λ) (hr : 0 < r) :
    8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ ∧ finrankExpLogDef F ≤ Real.exp Λ ∧
      finrankExpLogDef F * Real.exp (numberFieldFinrankLogDef_102 F) ≤ Real.exp Λ ∧ Real.exp ℓ ≤ Real.exp Λ ∧
      Real.exp r ≤ Real.exp Λ := by
  obtain ⟨h_step_6812, h_step_16932, hsize⟩ := hP.size
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have aux_sym_1538 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hL : 0 ≤ numberFieldFinrankLogDef_102 F := div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _)
  have h_step_47537 : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp hL
  have hS : 1 ≤ finrankExpLogDef F := Real.one_le_exp (by positivity)
  have aux_sym_3326 : 2 ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
  have aux_sym_5488 : 1 ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ aux_sym_1538
  have hc : 0 < 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F)) := by positivity
  have h_step_7688 : 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F)) *
      Real.exp (numberFieldFinrankLogDef_102 F) * finrankExpLogDef F * Real.exp r ≤ Real.exp Λ := by
    have h := Real.exp_le_exp.2 hsize
    rwa [Real.exp_add, Real.exp_add, logDef_110, Real.exp_add, finrankExpDef, Real.exp_log hc,
      Real.exp_log (by linarith)] at h
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F) :=
    one_le_mul_of_one_le_of_one_le aux_sym_5488 h_step_47537
  have h_step_8232 : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) * finrankExpLogDef F := one_le_mul_of_one_le_of_one_le h_step_47537 hS
  have aux_sym_9614 : finrankExpLogDef F * Real.exp (numberFieldFinrankLogDef_102 F) ≤ Real.exp Λ := by
    calc finrankExpLogDef F * Real.exp (numberFieldFinrankLogDef_102 F)
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F)) * Real.exp r) *
          (finrankExpLogDef F * Real.exp (numberFieldFinrankLogDef_102 F)) :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := h_step_7688
  refine ⟨?_, ?_, aux_sym_9614, Real.exp_le_exp.2 (by nlinarith), ?_⟩
  · calc 8 * (finrank ℚ F : ℝ) ^ 2
        ≤ (6 * (Real.exp (numberFieldFinrankLogDef_102 F) * (Real.exp (numberFieldFinrankLogDef_102 F) * finrankExpLogDef F)) *
          Real.exp r) * (finrank ℚ F : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) * (Real.exp (numberFieldFinrankLogDef_102 F) * finrankExpLogDef F) :=
            one_le_mul_of_one_le_of_one_le h_step_47537 h_step_8232
          nlinarith
      _ = _ := by ring
      _ ≤ _ := h_step_7688
  · nlinarith
  · calc Real.exp r
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F)) *
          (Real.exp (numberFieldFinrankLogDef_102 F) * finrankExpLogDef F)) * Real.exp r :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := h_step_7688

theorem aux_lem_21380 : auxDef_2688 := by
  intro hT aux_sym_5952 hA hN hV F _ _ r s ℓ Λ δ hP hδ h_step_36597 i
  obtain ⟨ω, hω⟩ := aux_sym_8425 F
  obtain ⟨ω', -, hsum, hmul, h_step_13444, hdiff⟩ := hT F ω hω
  choose z hz using hdiff δ hδ
  obtain ⟨h_step_44779, h_step_39188, aux_sym_9614, h_step_43543, h_step_52888⟩ := finrank_exp_le_of_number_field_lem_3 hP i.pos
  have aux_sym_1538 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have lift : ∀ x : 𝓞 F, ∃ P : MvPolynomial (Fin r) ℤ,
      AuxNs3545 ℓ 1 P (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
        aeval s P = x := by
    intro x
    obtain ⟨c, hc, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨P, hP1, hP2⟩ := (hN F r 1 1 1 s ℓ _ 0 hP.aux_sym_7599).2.2 c hw
    exact ⟨P, hP1, hP2.trans hc⟩
  choose Ω h_step_54887 h_step_16197 using fun j => lift (ω j)
  choose aux_sym_1056 h_step_51729 h_step_10516 using fun j => lift (z j)
  have h1 : ∀ j, s i * aeval s (Ω j) =
      ∑ k, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (Ω k) := by
    intro j
    simp only [h_step_16197]
    conv_lhs => rw [← ω.sum_repr (s i * ω j)]
    simp only [zsmul_eq_mul]
  have h2 : ∀ k, s i * aeval s (aux_sym_1056 k) =
      ∑ j, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (aux_sym_1056 j) := by
    intro k
    simp only [h_step_10516]
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_sum, map_intCast] at hz hmul ⊢
    rw [hz k, mul_left_comm, hmul (s i) k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz j]
    ring
  have h3 : ∑ j, aeval s (Ω j) * aeval s (aux_sym_1056 j) = δ := by
    simp only [h_step_16197, h_step_10516]
    apply RingOfIntegers.ext
    push_cast
    simp_rw [hz]
    calc ∑ j, ((ω j : 𝓞 F) : F) * ((δ : F) * ω' j)
        = (δ : F) * ∑ j, ((ω j : 𝓞 F) : F) * ω' j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = δ := by rw [hsum, mul_one]
  refine ⟨_, aux_sym_5952 F r _ s i (fun j k => ω.repr (s i * ω j) k) Ω aux_sym_1056 δ h1 h2 h3, ?_⟩
  set E := Real.exp Λ with hE
  have h_step_53876 : 8 ≤ E := by nlinarith
  have aux_sym_4735 : 1 ≤ E := by linarith
  have h_step_9963 : (finrank ℚ F : ℝ) ≤ E := by nlinarith
  have aux_sym_2947 : Real.exp (2 * Λ) = E ^ 2 := by
    rw [hE, ← Real.exp_nat_mul]
    norm_num
  have h_step_19626 : ∀ k : ℕ, Real.exp (k * r) ≤ E ^ k := fun k => by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h_step_52888 k
  have aux_sym_5024 : ∀ (c : ℝ) (n : ℕ), c ≤ E → c * E ^ n ≤ E ^ (n + 1) := fun c n h => by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have mono : ∀ (k k' : ℕ) (B B' : ℝ) (P : MvPolynomial (Fin r) ℤ), k ≤ k' → B ≤ B' →
      AuxNs3545 ℓ k P B → AuxNs3545 ℓ k' P B' :=
    fun k k' B B' P hk hB h => (hA r k k' ℓ B B').2.2.2.2 P hk hB h
  have h_step_14136 : ∀ j, house ((ω j : 𝓞 F) : F) ≤ E := fun j => (hω.aux_sym_7599 j).trans aux_sym_9614
  have h_step_20032 : ∀ j, house ((z j : 𝓞 F) : F) ≤ 2 * E ^ 2 := by
    intro j
    rw [hz j]
    calc house ((δ : F) * ω' j) ≤ house (δ : F) * house (ω' j) := house_mul_le _ _
      _ ≤ E * (2 * E) :=
          mul_le_mul h_step_36597 (by linarith [h_step_13444 j]) (house_nonneg _) (Real.exp_pos _).le
      _ = 2 * E ^ 2 := by ring
  have ht : ∀ j k, |((ω.repr (s i * ω j) k : ℤ) : ℝ)| ≤ E ^ 3 := by
    intro j k
    have hh : house (((s i * ω j : 𝓞 F)) : F) ≤ E * E := by
      calc house (((s i * ω j : 𝓞 F)) : F)
          = house (((s i : 𝓞 F) : F) * ((ω j : 𝓞 F) : F)) := by norm_cast
        _ ≤ house ((s i : 𝓞 F) : F) * house ((ω j : 𝓞 F) : F) := house_mul_le _ _
        _ ≤ E * E := mul_le_mul ((hP.aux_sym_7599 i).trans h_step_43543) (h_step_14136 j) (house_nonneg _)
            (Real.exp_pos _).le
    calc _ ≤ finrankExpLogDef F * house (((s i * ω j : 𝓞 F)) : F) := hω.fld_2188 _ k
      _ ≤ E * (E * E) := mul_le_mul h_step_39188 hh (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 3 := by ring
  have h_step_35005 : ∀ j, AuxNs3545 ℓ 1 (Ω j) (E ^ 3) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [aux_sym_2947]
      have := mul_le_mul h_step_44779 (h_step_14136 j) (house_nonneg _) (by positivity)
      have : 2 * E ^ 2 ≤ E ^ 3 := aux_sym_5024 2 2 (by linarith)
      linarith) (h_step_54887 j)
  have aux_sym_2854 : ∀ j, AuxNs3545 ℓ 1 (aux_sym_1056 j) (E ^ 4) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [aux_sym_2947]
      have := mul_le_mul h_step_44779 (h_step_20032 j) (house_nonneg _) (by positivity)
      have : 3 * E ^ 3 ≤ E ^ 4 := aux_sym_5024 3 3 (by linarith)
      have : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ aux_sym_4735 (by norm_num)
      linarith) (h_step_51729 j)
  have hX : AuxNs3545 ℓ 1 (X i : MvPolynomial (Fin r) ℤ) E :=
    mono 1 1 _ _ _ le_rfl h_step_43543 ((hA r 1 1 ℓ 0 0).2.1 i)
  have h_step_32424 : ∀ j, AuxNs3545 ℓ 2 (X i * Ω j) (E ^ 5) := fun j =>
    mono _ 2 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (h_step_19626 1) (by positivity : (0 : ℝ) ≤ E * E ^ 3)
      linarith) ((hN F r 1 1 1 s ℓ E (E ^ 3) hP.aux_sym_7599).2.1 _ _ hX (h_step_35005 j))
  have h_step_3329 : ∀ j, AuxNs3545 ℓ 2 (∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 7) := fun j =>
    mono 2 2 _ _ _ le_rfl (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact aux_sym_5024 _ 6 h_step_9963) (card_sum_mem_of_mvpoly_lem_4 hA Finset.univ _ fun k _ =>
        mono 1 2 _ _ _ (by norm_num) (by
          have := mul_le_mul_of_nonneg_right (ht j k) (by positivity : (0 : ℝ) ≤ E ^ 3)
          linarith) ((hA r 1 1 ℓ (E ^ 3) 0).2.2.2.1 (Ω k) _ (h_step_35005 k)))
  have hκ : ∀ j, AuxNs3545 ℓ 2 (X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 8) := by
    intro j
    have hneg := (hA r 2 2 ℓ (E ^ 7) 0).2.2.2.1 _ (-1) (h_step_3329 j)
    have aux_sym_1264 := (hA r 2 2 ℓ (E ^ 5) _).2.2.1 _ _ (h_step_32424 j) hneg
    rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at aux_sym_1264
    refine mono 2 2 _ _ _ le_rfl ?_ aux_sym_1264
    have : 2 * E ^ 7 ≤ E ^ 8 := aux_sym_5024 2 7 (by linarith)
    have : E ^ 5 ≤ E ^ 7 := pow_le_pow_right₀ aux_sym_4735 (by norm_num)
    norm_num
    linarith
  have h_step_40017 : ∀ j, AuxNs3545 ℓ 3 ((X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) * aux_sym_1056 j)
      (E ^ 14) := fun j =>
    mono _ 3 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (h_step_19626 2) (by positivity : (0 : ℝ) ≤ E ^ 8 * E ^ 4)
      linarith) ((hN F r 2 1 1 s ℓ (E ^ 8) (E ^ 4) hP.aux_sym_7599).2.1 _ _ (hκ j) (aux_sym_2854 j))
  refine mono 3 4 _ _ _ (by norm_num) ?_ (card_sum_mem_of_mvpoly_lem_4 hA Finset.univ _ fun j _ => h_step_40017 j)
  rw [Finset.card_univ, Fintype.card_fin,
    show (40 : ℝ) * Λ = ((40 : ℕ) : ℝ) * Λ by norm_num, Real.exp_nat_mul]
  exact (aux_sym_5024 _ 14 h_step_9963).trans (pow_le_pow_right₀ aux_sym_4735 (by norm_num))

end aux_sym_5167.aux_sym_10058
