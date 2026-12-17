import Proofs.NumberField.NumberFieldIdealNorm
import Proofs.NumberField.NumberFieldPlaceFinrankLe82
import Proofs.NumberField.NumberFieldPlaceFinrankNeZero7
import Proofs.NumberField.NumberFieldIdealLogLe3
import Proofs.NumberField.NumberFieldMvpolyFinrank128

section

noncomputable section

namespace aux_sym_4781.AuxNs3872

open _root_.NumberField Module
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

section Helpers

variable {F : Type} [Field F] [NumberField F]

private theorem aux_le_lem_3448 : 0 ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold aux_sym_5167.aux_sym_349.aux_sym_7133
  linarith [Real.log_nonneg h]

private theorem sum_le_lem_246 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  have h : ∑ j, ex r j = r + ∑ i ∈ Finset.range (r ^ 2 + 1), i := by
    have h1 : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
      simp [ex, Fin.succ_ne_zero]
    rw [Fin.sum_univ_succ, Finset.sum_range_succ', Finset.sum_congr rfl fun i _ => h1 i,
      Fin.sum_univ_eq_sum_range (fun i => i + 1)]
    simp [ex]
  have hsum := Finset.sum_range_id_mul_two (r ^ 2 + 1)
  rw [Nat.add_sub_cancel] at hsum
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by
    rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  rw [h]
  nlinarith

private theorem ideal_ne_zero_lem_6 (U : Ideal (𝓞 F)) (hU : U ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = U * m ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 u ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F ∧
      aux_sym_4393 u = Real.log (Ideal.absNorm U : ℝ) + Real.log (Ideal.absNorm m : ℝ) ∧
      0 < Ideal.absNorm m ∧ Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F :=
          by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN : (0 : ℝ) < Ideal.absNorm U :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff]))
  obtain ⟨t, h_step_26333⟩ : ∃ t : ℝ, t = (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / finrank ℚ F) := ⟨_, rfl⟩
  have ht : t = Real.exp (Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F) := by
    rw [h_step_26333, Real.rpow_def_of_pos hN, mul_one_div]
  have htd : t ^ finrank ℚ F = Ideal.absNorm U := by
    rw [h_step_26333, ← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne',
      Real.rpow_one]
  obtain ⟨u, h_step_25903, hu0, hw⟩ := place_exp_ne_zero_of_number_field_lem U hU (fun _ => t)
    (fun _ => h_step_26333 ▸ Real.rpow_pos_of_pos hN _)
    (by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, htd])
  have hlh : aux_sym_5167.aux_sym_349.aux_sym_2211 u ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F := by
    refine le_of_place_exp_lem_3 u
      (add_nonneg aux_le_lem_3448 (div_nonneg (Real.log_nonneg (Nat.one_le_cast.2 ?_)) hd.le))
      fun w => (hw w).trans_eq (by rw [ht, Real.exp_add])
    exact_mod_cast hN
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 h_step_25903)
  have hm0 : 0 < Ideal.absNorm m := by
    refine Nat.pos_of_ne_zero fun h => hu0 ?_
    rw [← Ideal.span_singleton_eq_bot, hm, Ideal.absNorm_eq_zero_iff.1 h, Ideal.mul_bot]
  have hsplit : aux_sym_4393 u = Real.log (Ideal.absNorm U : ℝ) + Real.log (Ideal.absNorm m : ℝ) := by
    rw [ideal_log_eq_lem_3, hm, map_mul, Nat.cast_mul,
      Real.log_mul hN.ne' (Nat.cast_pos.2 hm0).ne']
  refine ⟨u, m, hu0, hm, hlh, hsplit, hm0, ?_⟩
  have h1 := (finrank_le_lem_39 u hu0).2
  have h2 : (finrank ℚ F : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_2211 u ≤ finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F + Real.log
      (Ideal.absNorm U : ℝ) := by
    calc (finrank ℚ F : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_2211 u
        ≤ finrank ℚ F * (aux_sym_5167.aux_sym_349.aux_sym_7133 F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F) :=
          mul_le_mul_of_nonneg_left hlh hd.le
      _ = _ := by rw [mul_add, mul_div_cancel₀ _ hd.ne']
  have h3 := h1.trans h2
  rw [hsplit, add_comm (_ * aux_sym_5167.aux_sym_349.aux_sym_7133 F)] at h3
  exact (add_le_add_iff_left _).1 h3

end Helpers

theorem aux_lem_18055 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r) (y : 𝓞 F)
    (hy : y ≠ 0) :
    ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y₂ : 𝓞 F), n ≠ 0 ∧
      Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F ∧
      (n : 𝓞 F) * y = (∏ j, u j ^ ex r j) * y₂ ∧
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
        aux_sym_5167.aux_sym_349.aux_sym_2211 (∏ j, u j ^ k j) ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 y + (r : ℝ) ^ 4 * aux_sym_5167.aux_sym_349.aux_sym_7133 F) ∧
      (1 - 2 / (r : ℝ)) * aux_sym_4393 y - numberFieldIdealLogDef_7 (Ideal.span {y}) ≤
        aux_sym_4393 (∏ j, u j ^ (ex r j - 1)) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hyb : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  obtain ⟨U, hdvd, hineq⟩ := ideal_log_le_of_number_field_lem_7 r hr _ hyb
  have hex : ∀ j, 1 ≤ ex r j := fun j => (aux_sym_4249.AuxNs4096.CoprimeLogNs.aux_lem_6415 (by omega) j).1
  have hU : ∀ j, U j ≠ ⊥ := fun j hj => hyb <| by
    rw [← Ideal.zero_eq_bot, ← zero_dvd_iff]
    refine dvd_trans ?_ hdvd
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, ← Ideal.zero_eq_bot,
      zero_pow (by have := hex j; omega)])]
  have h_step_17515 : ∀ j, 0 < Ideal.absNorm (U j) := fun j =>
    Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hU j)
  choose u m hu0 hum hlh h_step_8977 hm0 h_step_23904 using fun j => ideal_ne_zero_lem_6 (U j) (hU j)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ∏ j, (Ideal.absNorm (m j) : ℤ) ^ ex r j := ⟨_, rfl⟩
  have h_step_26873 : Ideal.span {∏ j, u j ^ ex r j} = (∏ j, U j ^ ex r j) * ∏ j, m j ^ ex r j := by
    rw [← Ideal.prod_span_singleton]
    simp only [← Ideal.span_singleton_pow, hum, mul_pow, Finset.prod_mul_distrib]
  have hmem : (n : 𝓞 F) * y ∈ Ideal.span {∏ j, u j ^ ex r j} := by
    rw [h_step_26873, mul_comm (n : 𝓞 F) y]
    refine Ideal.mul_mem_mul ((Ideal.dvd_iff_le.1 hdvd) (Ideal.mem_span_singleton_self y)) ?_
    rw [hn]
    push_cast
    exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (Ideal.absNorm_mem _) _
  obtain ⟨y₂, hy₂⟩ := Ideal.mem_span_singleton'.1 hmem
  have h_step_43492 : ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ) ≤ aux_sym_4393 y := by
    have hle : Ideal.absNorm (∏ j, U j ^ ex r j) ≤ Ideal.absNorm (Ideal.span {y}) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff]))
        (map_dvd Ideal.absNorm hdvd)
    have hc : (Ideal.absNorm (∏ j, U j ^ ex r j) : ℝ) =
        ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j := by
      simp [map_prod, map_pow]
    rw [ideal_log_eq_lem_3]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)
        = Real.log (∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j) := by
          rw [Real.log_prod fun j _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (h_step_17515 j).ne')]
          simp only [Real.log_pow]
      _ ≤ _ := Real.log_le_log (Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.2 (h_step_17515 j)) _)
          (hc ▸ Nat.cast_le.2 hle)
  refine ⟨u, n, y₂, ?_, ?_, (by rw [← hy₂, mul_comm]), fun k hk => ?_, ?_⟩
  · rw [hn]
    exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by exact_mod_cast (hm0 j).ne')
  · have aux_sym_5417 : Real.log |(n : ℝ)| = ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ) := by
      rw [hn]
      push_cast
      rw [abs_of_nonneg (by positivity),
        Real.log_prod fun j _ => pow_ne_zero _ (by exact_mod_cast (hm0 j).ne')]
      simp only [Real.log_pow]
    rw [aux_sym_5417]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ)
        ≤ ∑ j, (ex r j : ℝ) * (finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h_step_23904 j) (Nat.cast_nonneg _)
      _ = ((∑ j, ex r j : ℕ) : ℝ) * (finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F) :=
          by rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ ((r ^ 4 : ℕ) : ℝ) * (finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast sum_le_lem_246 hr)
            (mul_nonneg hd.le aux_le_lem_3448)
      _ = _ := by rw [Nat.cast_pow]; ring
  · have hyh := (finrank_le_lem_39 y hy).2
    have hj : ∀ j, (k j : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_2211 (u j) ≤
        (ex r j : ℝ) * (aux_sym_5167.aux_sym_349.aux_sym_7133 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            fun j =>
      mul_le_mul (by exact_mod_cast hk j) (hlh j)
        (by unfold aux_sym_5167.aux_sym_349.aux_sym_2211; exact Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)
    calc aux_sym_5167.aux_sym_349.aux_sym_2211 (∏ j, u j ^ k j) ≤ ∑ j, (k j : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_2211 (u j) := sum_prod_le_of_finset_lem_7 _ u k
      _ ≤ ∑ j, (ex r j : ℝ) * (aux_sym_5167.aux_sym_349.aux_sym_7133 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ
          F) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = ((∑ j, ex r j : ℕ) : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_7133 F +
            (∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)) / finrank ℚ F := by
          rw [Nat.cast_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ((r ^ 4 : ℕ) : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_7133 F + aux_sym_4393 y / finrank ℚ F :=
          add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast sum_le_lem_246 hr) aux_le_lem_3448)
            (div_le_div_of_nonneg_right h_step_43492 hd.le)
      _ ≤ (r : ℝ) ^ 4 * aux_sym_5167.aux_sym_349.aux_sym_7133 F + aux_sym_5167.aux_sym_349.aux_sym_2211 y := by
          rw [Nat.cast_pow]
          gcongr
          rw [div_le_iff₀ hd]
          exact hyh.trans_eq (mul_comm _ _)
      _ = aux_sym_5167.aux_sym_349.aux_sym_2211 y + (r : ℝ) ^ 4 * aux_sym_5167.aux_sym_349.aux_sym_7133 F := add_comm _ _
  · rw [sum_prod_eq_lem_3 u (fun j => ex r j - 1) hu0, ideal_log_eq_lem_3 y]
    refine hineq.trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Nat.cast_sub (hex j), Nat.cast_one, h_step_8977 j]
    have hm1 : 0 ≤ Real.log (Ideal.absNorm (m j) : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.2 (hm0 j))
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm1)
      (sub_nonneg.2 (Nat.one_le_cast.2 (hex j)))

end aux_sym_4781.AuxNs3872
