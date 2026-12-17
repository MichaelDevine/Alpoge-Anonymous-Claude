module
public import Proofs.MvPolynomial.MvpolyPrimeLog4
public import Proofs.MvPolynomial.MvpolyComputableCard

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem log_le_of_mvpoly_lem (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (aux_sym_9593 Φ) := by
  rcases Finset.eq_empty_or_nonempty Φ.support with h | ⟨m, hm⟩
  · simp [aux_sym_9593, h]
  · apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ |(Φ.coeff m : ℝ)| := by
      have h0 : Φ.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
    unfold aux_sym_9593
    exact h1.trans (Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun i _ => abs_nonneg _) hm)

theorem aux_sym_10122 (a b : ℕ) (x y : ℤ) : 0 ≤ aux_sym_1849 a b x y :=
  le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)

theorem aux_lem_7618 {a b δ : ℕ} {β β' C0 C1 : ℝ} {Φ : MvPolynomial (Fin 2) ℤ} (hβ : β' ≤ β) (aux_sym_9176 : 1 ≤ C0)
    (aux_sym_9197 : 0 ≤ C1) (h : AuxNs203 a b δ β' C0 C1 Φ) : AuxNs203 a b δ β C0 C1 Φ := by
  intro x y hm hX
  have hL := log_le_of_mvpoly_lem Φ
  have aux_sym_5417 : 1 ≤ Real.log (aux_sym_1849 a b x y) := le_trans (by nlinarith [mul_nonneg aux_sym_9197 hL]) hX
  have hpos : 0 < aux_sym_1849 a b x y := by
    rcases (aux_sym_10122 a b x y).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at aux_sym_5417; linarith
  have hX1 : 1 ≤ aux_sym_1849 a b x y := by
    by_contra hc
    push_neg at hc
    have := Real.log_neg hpos hc
    linarith
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (h x y hm hX)

theorem aux_lem_21494 (h : mvpolyDef_15) : mvpolyDef_189 := by
  intro a b δ β hβ hβ' Φ hΦ
  obtain ⟨C0, C1, hC⟩ := h a b δ β hβ hβ'
  refine ⟨C0 + C1 * Real.log (aux_sym_9593 Φ), fun x y hxy hX => hC Φ hΦ x y hxy ?_⟩
  simpa using hX

theorem aux_exists_lem_299 {aux_sym_5464 : ℕ → ℕ} (hM : auxDef_195) (hC : cardListDef aux_sym_5464) (k : ℕ) (hk : 3 ≤ k) :
    ∃ J₀ Q : ℕ, AuxStruct12 (Fin 3) Unit Unit 2 1 k J₀ Q := by
  obtain ⟨𝒯, hT, h⟩ := hC (Fin 3) Unit Unit 2 1 k (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega)
  obtain ⟨J₀, Q, hH⟩ := mem_of_list_lem_4 hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

theorem aux_lem_25308 (hP : auxDef_7957) (hL : mvpolyDef_292)
    (hk : ∀ k : ℕ, 3 ≤ k → ∃ J₀ Q : ℕ, AuxStruct12 (Fin 3) Unit Unit 2 1 k J₀ Q) : mvpolyDef_15 := by
  intro a b δ β hβ h_step_25874
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hβ
  by_cases hd : 0 < a ∧ a ≤ b ∧ a + b < δ
  · obtain ⟨K, e, μ, hG, hN⟩ := hP a b δ n hd.1 hd.2.1 hd.2.2 (by linarith)
    obtain ⟨J₀, Q, hC⟩ := hk _ hG.1
    refine ⟨(J₀ : ℝ) + 1, (Q : ℝ) + 1, fun Φ hΦ => aux_lem_7618 hn.le ?_ (by positivity)
      (hL a b δ n _ K J₀ Q e μ hd.1 hd.2.1 hd.2.2 hG hN hC Φ hΦ)⟩
    have := (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)
    linarith
  · exact ⟨0, 0, fun Φ hΦ => absurd ⟨hΦ.pos, hΦ.le, hΦ.aux_sym_7269⟩ hd⟩

theorem of_mvpoly_lem_280 {B : ℕ → ℕ} (hB : cardDef_25 B) (hP : auxDef_7957) (hL : mvpolyDef_292) {a b δ n : ℕ}
    (hn : 1 / ((n : ℝ) + 1) ≤ δ - aux_sym_4938 a b δ) (Φ : MvPolynomial (Fin 2) ℤ) (hΦ : AuxStruct29 a b δ Φ) :
    AuxNs203 a b δ (1 / ((n : ℝ) + 1)) (auxDef_1525 B a b δ n) (auxDef_9507 B a b δ n) Φ := by
  obtain ⟨K, e, μ, hG, hN⟩ := hP a b δ n hΦ.pos hΦ.le hΦ.aux_sym_7269 hn
  have aux_sym_9068 : 3 ≤ auxDef_5623 δ n := hG.1
  have hC := hB (Fin 3) Unit Unit 2 1 (auxDef_5623 δ n) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega)
  have := hL a b δ n _ K _ _ e μ hΦ.pos hΦ.le hΦ.aux_sym_7269 hG hN hC Φ hΦ
  simpa [auxDef_1525, auxDef_9507] using this

theorem aux_lem_29246 {B : ℕ → ℕ} (hB : cardDef_25 B) (hP : auxDef_7957) (hL : mvpolyDef_292) : mvpolyDef_311 (auxDef_1525 B) (auxDef_9507 B) :=
  fun _ _ _ _ hn Φ hΦ => of_mvpoly_lem_280 hB hP hL hn Φ hΦ

theorem computable_lem_883 : Computable fun q : ℕ × ℕ × ℕ × ℕ => auxDef_5623 q.2.2.1 q.2.2.2 := by
  have hδ : Computable fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hn : Computable fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  exact aux_lem_67 (aux_sym_10502 (aux_sym_10502 hδ (aux_sym_828 (aux_sym_10502 (aux_sym_828 (aux_sym_435 3) hδ) (aux_sym_435 4)) (aux_sym_10502 hn (aux_sym_435 1)))) (aux_sym_435 2)) (aux_sym_435 8)

theorem computable_lem_514 : Computable fun q : ℕ × ℕ => auxDef_5623 q.1 q.2 :=
  aux_lem_67 (aux_sym_10502 (aux_sym_10502 Computable.fst (aux_sym_828 (aux_sym_10502 (aux_sym_828 (aux_sym_435 3) Computable.fst) (aux_sym_435 4))
    (aux_sym_10502 Computable.snd (aux_sym_435 1)))) (aux_sym_435 2)) (aux_sym_435 8)

theorem of_computable_lem_38 {B : ℕ → ℕ} (aux_sym_519 : Computable B) (h : mvpolyDef_311 (auxDef_1525 B) (auxDef_9507 B)) : mvpolyComputableDef := by
  have c0 : Computable fun q : ℕ × ℕ × ℕ × ℕ => auxDef_1525 B q.1 q.2.1 q.2.2.1 q.2.2.2 := aux_sym_10502 (aux_sym_519.comp computable_lem_883) (aux_sym_435 1)
  have c1 : Computable fun q : ℕ × ℕ × ℕ × ℕ => auxDef_9507 B q.1 q.2.1 q.2.2.1 q.2.2.2 := aux_sym_10502 (aux_sym_519.comp computable_lem_883) (aux_sym_435 1)
  exact ⟨_, _, c0, c1, fun a b δ n hn Φ hΦ => h a b δ n hn Φ hΦ⟩

theorem of_computable_lem_30 {B : ℕ → ℕ} (aux_sym_519 : Computable B) (h : sqrtDef_19 (auxDef_5432 (auxDef_1525 B)) (auxDef_3541 (auxDef_9507 B))) : sqrtComputableDef := by
  have c0 : Computable fun q : ℕ × ℕ => auxDef_5432 (auxDef_1525 B) q.1 q.2 :=
    aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_519.comp computable_lem_514) (aux_sym_435 1)) (aux_sym_828 (aux_sym_828 (aux_sym_435 4) Computable.fst) (aux_sym_10502 Computable.snd (aux_sym_435 1))))
      (aux_sym_435 4)
  have c1 : Computable fun q : ℕ × ℕ => auxDef_3541 (auxDef_9507 B) q.1 q.2 :=
    aux_sym_10502 (aux_sym_10502 (aux_sym_519.comp computable_lem_514) (aux_sym_435 1)) (aux_sym_828 (aux_sym_828 (aux_sym_435 4) (aux_sym_10502 Computable.fst (aux_sym_435 1)))
      (aux_sym_10502 Computable.snd (aux_sym_435 1)))
  exact ⟨_, _, c0, c1, fun d n hd hn => h d n hd hn⟩

theorem sqrt_eq_lem_2 (β : ℝ) : 6 - 2 * sqrtDef_6 β = 6 - Real.sqrt 30 - β := by
  unfold sqrtDef_6
  have h : Real.sqrt 30 = 2 * Real.sqrt (15 / 2) := by
    rw [show (30 : ℝ) = 2 ^ 2 * (15 / 2) by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  linarith

theorem aux_lem_18711 {β aux_sym_2679 : ℝ} (hX : sqrtDef_9 β aux_sym_2679) : auxDef_13927 β aux_sym_2679 := by
  intro c x y hD hF h_step_54353
  have hs := aux_eq_lem_12837 c x y
  have aux_sym_8036 : 4 * aux_sym_5587 c x y ^ 3 ≠ aux_sym_8878 c x y ^ 2 := by
    intro he
    have h0 : 27 * auxDef_6363 c * aux_sym_10335 c x y ^ 2 = 0 := by rw [← hs, he]; ring
    rcases mul_eq_zero.1 h0 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · norm_num at h2
      · exact hD h2
    · exact hF (pow_eq_zero_iff (by norm_num) |>.1 h1)
  have key := (hX (aux_sym_5587 c x y) (aux_sym_8878 c x y)).2 aux_sym_8036 h_step_54353
  have e2 : ((4 * aux_sym_5587 c x y ^ 3 - aux_sym_8878 c x y ^ 2 : ℤ) : ℝ) = 27 * (auxDef_6363 c : ℝ) * (aux_sym_10335 c x y : ℝ) ^ 2 := by
    rw [hs]; push_cast; ring
  rw [sqrt_eq_lem_2]
  refine lt_of_lt_of_eq key ?_
  rw [e2, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (aux_sym_10335 c x y : ℝ)), abs_of_pos (by norm_num : (0 : ℝ) < 27)]

theorem aux_lem_10277 (h : sqrtDef_28) : sqrtDef_17 :=
  fun β hβ hβ' => (h β hβ hβ').imp fun _ hX => aux_lem_18711 hX

theorem aux_lem_30303 {aux_sym_2679 : ℕ → ℕ} (hH : sqrtDef_10 aux_sym_2679) (aux_sym_8794 : sqrtDef_18) : auxDef_376 aux_sym_2679 ∧ sqrtDef_2 aux_sym_2679 := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have hf := aux_lem_18711 (hH n hn)
    exact ⟨hf, (aux_sym_8794 _ _ (by positivity) hn hf).1⟩
  · exact (aux_sym_8794 _ _ (by positivity) hn (aux_lem_18711 (hH n hn))).2

theorem aux_lem_16041 (h : sqrtDef_17) (aux_sym_8794 : sqrtDef_18) : sqrtDef_16 ∧ sqrtDef_5 :=
  ⟨fun β hβ hβ' => (h β hβ hβ').imp fun aux_sym_2679 hX => (aux_sym_8794 β aux_sym_2679 hβ hβ' hX).1,
   fun β hβ hβ' => (h β hβ hβ').imp fun aux_sym_2679 hX => (aux_sym_8794 β aux_sym_2679 hβ hβ' hX).2⟩

end aux_sym_5167.AuxNs191
