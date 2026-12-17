import Proofs.WittVector.WittNumberFieldMvpoly44
import Proofs.NumberField.NumberFieldPlaceValuation18
import Proofs.NumberField.NumberFieldPolyFinrankLe25
import Proofs.NumberField.NumberFieldPlaceFinrankLe68
import Proofs.NumberField.NumberFieldPlaceProd

noncomputable section
namespace aux_sym_5167.AuxNs4750.AuxNs3829
open NumberField Module IsDedekindDomain AuxNs4750.AuxNs4832
open scoped nonZeroDivisors
open aux_sym_10058 (aux_sym_7889 finrankExpDef aux_lem_30585 aux_lem_1296 aux_le_lem_6995 exp_le_lem_241
  aux_le_lem_6563)
variable {F : Type} [Field F] [NumberField F]

theorem aux_lem_28653 {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (r : InfinitePlace F → ℝ)
    (h : (Ideal.absNorm I : ℝ) ≤ Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * r w)) :
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F,
      2 * Real.exp (r w) ≤ w (u : F) ∧ w (u : F) ≤ Real.exp (2 * aux_sym_7889 F + r w) := by
  obtain ⟨u, hu, hb⟩ := aux_lem_30585 F (I : FractionalIdeal (𝓞 F)⁰ F) (fun w => Real.exp (r w))
    (by rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hI) (fun _ => Real.exp_pos _) (by
      rw [FractionalIdeal.coeIdeal_absNorm]
      simp only [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      push_cast
      exact h)
  obtain ⟨u, hm, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have lo : ∀ w : InfinitePlace F, 2 * Real.exp (r w) ≤ w (u : F) := fun w =>
    (mul_le_mul_of_nonneg_right aux_le_lem_6995 (Real.exp_pos _).le).trans (hb w).1
  refine ⟨u, hm, fun h0 => ?_, fun w => ⟨lo w, (hb w).2.trans ?_⟩⟩
  · have := lo (Classical.arbitrary _)
    rw [h0, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero] at this
    linarith [Real.exp_pos (r (Classical.arbitrary _))]
  · rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right exp_le_lem_241 (Real.exp_pos _).le

theorem place_exp_ne_zero_of_finset_lem {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} (aux_sym_9449 : t ≠ 0)
    (hm : 1 ≤ m) (hS : ∀ v ∉ S, v.valuation F t ≤ 1) :
    ∃ x u : 𝓞 F, u ≠ 0 ∧ (x : F) = t * (u : F) ^ m ∧ ∀ w : InfinitePlace F,
      2 * Real.exp (aux_sym_4157.ht t + m * numberFieldFinrankIdealDef_3 S - Real.log (max 1 (w t))) ≤ w ((u : F) ^ m) ∧
      w ((u : F) ^ m) ≤ Real.exp (aux_sym_4157.ht t + m * numberFieldFinrankIdealDef_3 S + m * (2 * aux_sym_7889 F) - Real.log (max 1 (w t))) := by
  have aux_sym_6653 : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F).ne'
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold numberFieldFinrankIdealDef_3
  obtain ⟨σ, h_step_55035⟩ : ∃ σ, ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) = σ := ⟨_, rfl⟩
  have hfin := place_finrank_le_of_finset_lem S aux_sym_9449
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hfin
  have h_step_34140 : ∀ v : HeightOneSpectrum (𝓞 F), Ideal.absNorm v.asIdeal ≠ 0 := fun v h0 =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  obtain ⟨b, h_step_48490⟩ : ∃ b : Ideal (𝓞 F), ∏ v ∈ S, v.asIdeal ^ ((auxDef_10480 v t + m - 1) / m) = b := ⟨_, rfl⟩
  have aux_sym_4348 := ideal_prod_le_of_finset_lem_2 S t m
  rw [h_step_48490] at aux_sym_4348
  have h_step_10436 : Ideal.absNorm b ≠ 0 := by
    rw [← h_step_48490, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [map_pow]; exact pow_ne_zero _ (h_step_34140 v)
  have hb : b ≠ ⊥ := fun h0 => h_step_10436 (Ideal.absNorm_eq_zero_iff.2 h0)
  have hQ : ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) = Real.exp σ := by
    rw [← h_step_55035, Real.exp_sum, Nat.cast_prod]
    exact Finset.prod_congr rfl fun v _ =>
      (Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (h_step_34140 v))).symm
  have h_step_40955 : (Ideal.absNorm b : ℝ) ^ m ≤ Real.exp ((finrank ℚ F : ℝ) * aux_sym_4157.ht t - Λ + m * σ) := by
    have h1 : ((Ideal.absNorm b ^ m : ℕ) : ℝ) ≤
        ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ auxDef_10480 v t : ℕ) : ℝ) *
          ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ m := by
      exact_mod_cast aux_sym_4348
    rw [Nat.cast_pow, hQ, ← Real.exp_nat_mul] at h1
    calc (Ideal.absNorm b : ℝ) ^ m ≤ _ := h1
      _ ≤ Real.exp ((finrank ℚ F : ℝ) * aux_sym_4157.ht t - Λ) * Real.exp (m * σ) := by gcongr
      _ = _ := by rw [← Real.exp_add]
  have h_step_38455 : (Ideal.absNorm b : ℝ) ≤ Real.exp (((finrank ℚ F : ℝ) * aux_sym_4157.ht t - Λ) / m + σ) := by
    have e1 : Real.exp (((finrank ℚ F : ℝ) * aux_sym_4157.ht t - Λ) / m + σ) ^ m =
        Real.exp ((finrank ℚ F : ℝ) * aux_sym_4157.ht t - Λ + m * σ) := by
      rw [← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ hm0]
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 ?_
    rw [e1]; exact h_step_40955
  rw [h_step_55035]
  obtain ⟨u, aux_sym_1520, hu0, huw⟩ := aux_lem_28653 hb
    (fun w => (aux_sym_4157.ht t + m * (σ / finrank ℚ F) - Real.log (max 1 (w t))) / m) (h_step_38455.trans_eq (by
      congr 1
      simp only [← mul_div_assoc, mul_sub]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hΛ, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
      field_simp
      ring))
  rw [← h_step_48490] at aux_sym_1520
  obtain ⟨x, hx⟩ := eq_of_finset_prod_lem hm hS aux_sym_1520
  refine ⟨x, u, hu0, hx, fun w => ⟨?_, ?_⟩⟩
  · rw [map_pow]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (huw w).1 m)
    rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two (by omega)) (Real.exp_pos _).le
  · rw [map_pow]
    refine (pow_le_pow_left₀ (w.1.nonneg _) (huw w).2 m).trans_eq ?_
    rw [← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ hm0]
    congr 1
    ring

theorem aux_lem_22464 : AuxNs4832 := by
  intro m F _ _ S t Y hm aux_sym_4050 hS hY
  have aux_sym_6653 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have h_step_32630 : ∀ w : InfinitePlace F, 1 / 2 ≤ w t := fun w => by
    have := aux_sym_4050 w.embedding; rwa [w.norm_embedding_eq] at this
  have aux_sym_9449 : t ≠ 0 := fun h0 => by
    have := h_step_32630 (Classical.arbitrary _)
    rw [h0, map_zero] at this; norm_num at this
  have hσ : 0 ≤ numberFieldFinrankIdealDef_3 S := div_nonneg (Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _) aux_sym_6653.le
  have hfe := aux_le_lem_6563 (F := F)
  have hh : 0 ≤ aux_sym_4157.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  obtain ⟨x, u, hu0, hx, hw⟩ := place_exp_ne_zero_of_finset_lem aux_sym_9449 hm hS
  have h_step_50965 : Y ≤ m * Y := le_mul_of_one_le_left (by linarith) hm1
  have h_step_52631 : 0 ≤ m * numberFieldFinrankIdealDef_3 S := by positivity
  have aux_sym_10764 : m * numberFieldFinrankIdealDef_3 S + m * (2 * aux_sym_7889 F) ≤ 2 * (m * Y) := by
    have := mul_le_mul_of_nonneg_left hY (by linarith : (0 : ℝ) ≤ m)
    linarith
  have h_step_47125 : ∀ w : InfinitePlace F,
      w ((u : F) ^ m) ≤ Real.exp (aux_sym_4157.ht t + 2 * (m * Y) - Real.log (max 1 (w t))) :=
    fun w => (hw w).2.trans (Real.exp_le_exp.2 (by linarith))
  obtain ⟨hnorm, h_step_45524⟩ := aux_le_lem_7895 h_step_32630 aux_sym_9449 hu0 hx h_step_47125
  have hx1 : ∀ w : InfinitePlace F, 1 ≤ w (x : F) := fun w => by
    have a : Real.exp (Real.log (max 1 (w t))) ≤ 2 * w t := by
      rw [Real.exp_log (by positivity)]; exact max_le (by linarith [h_step_32630 w]) (by linarith [h_step_32630 w])
    have b := mul_le_mul a (hw w).1 (by positivity) (by linarith [h_step_32630 w])
    rw [mul_left_comm, ← Real.exp_add, add_sub_cancel] at b
    rw [hx, map_mul]
    linarith [Real.one_le_exp (add_nonneg hh h_step_52631)]
  have hx0 : x ≠ 0 := fun h0 => by
    have := hx1 (Classical.arbitrary _)
    rw [h0, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero] at this
    linarith
  have aux_sym_10327 : 10 * (m : ℝ) * Y = 10 * (m * Y) := mul_assoc _ _ _
  rw [aux_sym_10327]
  clear hw aux_sym_10764 h_step_52631
  generalize (m : ℝ) * Y = Z at h_step_50965 h_step_47125 hnorm ⊢
  generalize aux_sym_4157.ht t = h at hh h_step_47125 hnorm h_step_45524 ⊢
  have hwx : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp (h + 2 * Z) := fun w => by
    have a : w t ≤ Real.exp (Real.log (max 1 (w t))) := by
      rw [Real.exp_log (by positivity)]; exact le_max_right _ _
    have b := mul_le_mul a (h_step_47125 w) (w.1.nonneg _) (Real.exp_pos _).le
    rwa [← Real.exp_add, add_sub_cancel, ← map_mul, ← hx] at b
  have hwu : ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp ((h + 2 * Z) / m) := fun w => by
    refine (pow_le_pow_iff_left₀ (w.1.nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 ?_
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]
    refine le_trans (map_pow w _ _).ge ((h_step_47125 w).trans (Real.exp_le_exp.2 ?_))
    linarith [Real.log_nonneg (le_max_left 1 (w t))]
  have hI : Ideal.span {x, u ^ m} ≠ ⊥ := fun h0 => hx0 (Ideal.span_eq_bot.1 h0 x (by simp))
  obtain ⟨m0, hmem, h_step_16760, hmw⟩ := aux_lem_28653 hI (fun _ => 2 * Z) (by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, ← Real.log_le_iff_le_exp
      (by exact_mod_cast Nat.pos_of_ne_zero fun h0 => hI (Ideal.absNorm_eq_zero_iff.1 h0))]
    exact hnorm.trans_eq (by ring))
  obtain ⟨c₁, c₂, hc⟩ := Ideal.mem_span_pair.1 hmem
  obtain ⟨c, h_step_19795⟩ := aux_lem_1296 F (c₂ * u ^ (m - 1)) x hx0
  have h_step_20222 : m0 = (c₁ + c * u) * x + (c₂ * u ^ (m - 1) - c * x) * u := by
    rw [← hc, ← pow_sub_one_mul (by omega : m ≠ 0) u]; ring
  generalize c₁ + c * u = u1 at h_step_20222
  generalize c₂ * u ^ (m - 1) - c * x = aux_sym_8753 at h_step_20222 h_step_19795
  have hρ : finrankExpDef F ≤ Real.exp (2 * Z) := by
    linarith [exp_le_lem_241 (F := F), aux_le_lem_6995 (F := F),
      Real.exp_le_exp.2 (show 2 * aux_sym_7889 F ≤ 2 * Z by linarith)]
  have aux_sym_2075 : (h + 2 * Z) / m ≤ h + 2 * Z := div_le_self (by linarith) hm1
  have h_step_3738 : ∀ w : InfinitePlace F, w (m0 : F) ≤ Real.exp (4 * Z) :=
    fun w => (hmw w).2.trans (Real.exp_le_exp.2 (by linarith))
  refine ⟨x, u, u1, aux_sym_8753, m0, hx, hx0, hu0, h_step_16760, h_step_20222, (aux_sym_5167.F.le_of_place_exp_lem_2 x _ (by linarith) hwx).trans (by linarith), ?_,
    aux_sym_5167.F.le_of_place_exp_lem_2 u1 _ (by linarith) fun w => ?_, aux_sym_5167.F.le_of_place_exp_lem_2 aux_sym_8753 _ (by linarith) fun w => ?_,
    (aux_sym_5167.F.le_of_place_exp_lem_2 m0 _ (by linarith) h_step_3738).trans (by linarith), ?_⟩
  · have := mul_le_mul_of_nonneg_left (aux_sym_5167.F.le_of_place_exp_lem_2 u _ (div_nonneg (by linarith) (by linarith)) hwu)
      (by linarith : (0 : ℝ) ≤ m)
    rw [mul_div_cancel₀ _ hm0] at this
    linarith
  · have a : (u1 : F) * x = m0 - aux_sym_8753 * u := by rw [h_step_20222]; push_cast; ring
    have b : w (u1 : F) * w (x : F) ≤ w (m0 : F)    + w (aux_sym_8753 : F) * w (u : F) := by
      rw [← map_mul w, ← map_mul w, a]
      exact w.1.sub_le_add _ _
    have c : w (aux_sym_8753 : F) * w (u : F) ≤ Real.exp (2 * Z) * w (x : F) * Real.exp (h + 2 * Z) :=
      mul_le_mul ((h_step_19795 w).trans (mul_le_mul_of_nonneg_right hρ (w.1.nonneg _)))
        ((hwu w).trans (Real.exp_le_exp.2 aux_sym_2075)) (w.1.nonneg _) (by positivity)
    rw [mul_right_comm, ← Real.exp_add] at c
    have d : w (m0 : F) ≤ Real.exp (2 * Z + (h      + 2 * Z)) * w (x : F) :=
      ((h_step_3738 w).trans (Real.exp_le_exp.2 (by linarith))).trans (le_mul_of_one_le_right (Real.exp_pos _).le (hx1 w))
    have e : w (u1 : F) ≤ 2 * Real.exp (2 * Z +     (h + 2 * Z)) :=
      le_of_mul_le_mul_right (by linarith) (lt_of_lt_of_le one_pos (hx1 w))
    refine e.trans ?_
    rw [show h + 10 * Z = 6 * Z + (2 * Z + (h +     2 * Z)) by ring, Real.exp_add (6 * Z)]
    exact mul_le_mul_of_nonneg_right (by linarith   [Real.add_one_le_exp (6 * Z)]) (Real.exp_pos _).le
  · refine (h_step_19795 w).trans ((mul_le_mul hρ (hwx w) (w.1.nonneg _) (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [aux_sym_10058.aux_sym_4393, le_div_iff₀ aux_sym_6653]
    refine le_trans (by linarith) (h_step_45524.trans (Real.log_le_log ?_ (le_max_right _ _)))
    exact abs_pos.2 (Int.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hx0))

end aux_sym_5167.AuxNs4750.AuxNs3829
