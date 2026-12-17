module
public import Proofs.WittVector.WittNumberFieldPlace5
public import Proofs.NumberField.NumberFieldPlaceFinrankEq7

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open NumberField Module aux_sym_4157 Height aux_sym_5167.V.aux_sym_309
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open Fintype (card)
open aux_sym_5167.V.aux_sym_309.NumberFieldPlaceNs10 aux_sym_5167.V.aux_sym_309.NumberFieldPlaceNs9 aux_sym_5167.V.aux_sym_309.NumberFieldPlaceNs6
  aux_sym_5167.V.aux_sym_309.NumberFieldPlaceNs12

private theorem aux_le_lem_6646 {d k p c A h_step_27274 H N h_step_19782 h_step_26952 h_step_21502 h_step_24890 cg aux_sym_1713 aux_sym_3979 cF : ℝ}
    (aux_sym_6653 : 0 ≤ d) (aux_sym_6142 : 0 ≤ k) (hp0 : 0 ≤ p) (hc0 : 0 ≤ c) (h_step_37854 : 0 ≤ A) (h_step_6656 : 1 ≤ H)
    (h_step_39596 : d ≤ H) (h_step_6777 : k ≤ H) (h_step_27425 : p ≤ H) (h_step_39626 : c ≤ H) (h_step_10372 : A ≤ H) (h_step_8132 : |h_step_27274| ≤ H)
    (hN : 1000 * H ^ 5 ≤ N) (h_step_48294 : h_step_19782 = d * c + d * k * c + 2 * d)
    (h_step_45575 : h_step_26952 = 6 * d + 4 * A * d + 2 * d * c + 2 * p)
    (h_step_27435 : h_step_21502 = d * p * c + p + h_step_26952 + A * h_step_19782 + d * c) (hcU : h_step_24890 = h_step_21502 + 2 * d)
    (hcg : cg = d * h_step_21502 + |h_step_27274|) (h_step_12072 : aux_sym_1713 = 2 * d ^ 2 + 2 * d + cg + (1 + p))
    (hcM : aux_sym_3979 = 2 * d ^ 2) (hcF : cF = 2 * d ^ 2 * (3 + 2 * A + A * p) + d) :
    h_step_19782 ≤ N ∧ h_step_26952 ≤ N ∧ h_step_24890 ≤ N ∧ cg ≤ N ∧ aux_sym_1713 ≤ N ∧ aux_sym_3979 ≤ N ∧ cF ≤ N := by
  have H0 : 0 ≤ H := by linarith
  have hdc := mul_le_mul h_step_39596 h_step_39626 hc0 H0
  have hdk := mul_le_mul h_step_39596 h_step_6777 aux_sym_6142 H0
  have h_step_24386 := mul_le_mul hdk h_step_39626 hc0 (mul_nonneg H0 H0)
  have aux_sym_4142 := mul_le_mul h_step_39596 h_step_27425 hp0 H0
  have h_step_9560 := mul_le_mul aux_sym_4142 h_step_39626 hc0 (mul_nonneg H0 H0)
  have aux_sym_1012 := mul_le_mul h_step_10372 h_step_39596 aux_sym_6653 H0
  have h_step_35244 := mul_le_mul h_step_10372 h_step_27425 hp0 H0
  have h_step_12493 := mul_le_mul h_step_39596 h_step_39596 aux_sym_6653 H0
  have h_step_51268 := mul_nonneg aux_sym_6653 hc0
  have h_step_24117 := mul_nonneg (mul_nonneg aux_sym_6653 aux_sym_6142) hc0
  have h_step_3078 := mul_nonneg (mul_nonneg aux_sym_6653 hp0) hc0
  have h_step_48485 := mul_nonneg h_step_37854 aux_sym_6653
  have h_step_29085 : h_step_19782 ≤ H * H + H * H * H + 2 * H := by rw [h_step_48294]; linarith
  have h_step_8667 : 0 ≤ h_step_19782 := by rw [h_step_48294]; linarith
  have h_step_52997 : 0 ≤ h_step_26952 := by rw [h_step_45575]; linarith
  have h_step_34196 := mul_le_mul h_step_10372 h_step_29085 h_step_8667 H0
  have h_step_25230 : h_step_21502 ≤ H * H * H + H + (8 * H + 6 * (H * H)) + H * (H * H + H * H * H + 2 * H) +
      H * H := by rw [h_step_27435, h_step_45575] at *; linarith
  have h_step_40343 : 0 ≤ h_step_21502 := by rw [h_step_27435]; nlinarith
  have h_step_54083 := mul_le_mul h_step_39596 h_step_25230 h_step_40343 H0
  have hF : 3 + 2 * A + A * p ≤ 3 + 2 * H + H * H := by linarith
  have hdd' : d ^ 2 ≤ H * H := by rw [sq]; exact h_step_12493
  have h_step_23571 := mul_le_mul hdd' hF (by positivity) (mul_nonneg H0 H0)
  have h1 : 1 ≤ H ^ 5 := one_le_pow₀ h_step_6656
  have h2 : H ≤ H ^ 5 := by simpa using pow_le_pow_right₀ h_step_6656 (show 1 ≤ 5 by norm_num)
  have h3 : H ^ 2 ≤ H ^ 5 := pow_le_pow_right₀ h_step_6656 (by norm_num)
  have h4 : H ^ 3 ≤ H ^ 5 := pow_le_pow_right₀ h_step_6656 (by norm_num)
  have h5 : H ^ 4 ≤ H ^ 5 := pow_le_pow_right₀ h_step_6656 (by norm_num)
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcU]; linarith
  · rw [hcg]; linarith
  · rw [h_step_12072, hcg, sq]; linarith
  · rw [hcM, sq]; linarith
  · rw [hcF]; linarith

set_option maxHeartbeats 400000 in
theorem number_field_place_ne_zero_of_card_lem (hH : numberFieldPlaceDef_4) (hP : AuxNs770) (hCD : auxDef_6669)
    {ζ φ : Type} [Fintype ζ] [Fintype φ] (d A N : ℕ) (C h_step_27274 H : ℝ)
    (h_step_49883 : ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : 𝓞 F) (m : ℤ),
      m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ aux_sym_2211 y ≤ aux_sym_17 m + h_step_27274 * aux_sym_7133 F)
    (h_step_6656 : 1 ≤ H) (h_step_39596 : (d : ℝ) ≤ H) (h_step_7743 : (card ζ : ℝ) ≤ H) (h_step_10475 : (card φ : ℝ) ≤ H)
    (h_step_10372 : (A : ℝ) ≤ H) (h_step_34840 : C ≤ H) (h_step_8132 : |h_step_27274| ≤ H) (hN : 1000 * H ^ 5 ≤ N) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    aux_sym_7133 F ≤ J → (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) →
    (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) → (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ aux_sym_2211 (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f i ∧ aux_sym_2211 (w f s i) ≤ ν) ∧
      (∀ f, aux_sym_2211 (y f) ≤ ν' ∧ aux_sym_2211 (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧
      aux_sym_2211 U ≤ N * J ∧ M ≠ 0 ∧ aux_sym_2211 M ≤ N * aux_sym_7133 F ∧ aux_sym_2211 μ ≤ N * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + numberFieldPlaceLogDef_2 β a b ≤ aux_sym_17 (Algebra.norm ℤ U) + N * aux_sym_7133 F := by
  classical
  obtain ⟨k, hk⟩ : ∃ x : ℝ, x = Fintype.card ζ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ x : ℝ, x = Fintype.card φ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  obtain ⟨h_step_19782, h_step_48294⟩ : ∃ x : ℝ, x = d * c + d * k * c + 2 * d := ⟨_, rfl⟩
  obtain ⟨h_step_26952, h_step_45575⟩ : ∃ x : ℝ, x = 6 * d + 4 * A * d + 2 * d * c + 2 * p := ⟨_, rfl⟩
  obtain ⟨h_step_21502, h_step_27435⟩ : ∃ x : ℝ, x = d * p * c + p + h_step_26952 + A * h_step_19782 + d * c := ⟨_, rfl⟩
  obtain ⟨h_step_24890, hcU⟩ : ∃ x : ℝ, x = h_step_21502 + 2 * d := ⟨_, rfl⟩
  obtain ⟨cg, hcg⟩ : ∃ x : ℝ, x = d * h_step_21502 + |h_step_27274| := ⟨_, rfl⟩
  obtain ⟨aux_sym_1713, h_step_12072⟩ : ∃ x : ℝ, x = 2 * d ^ 2 + 2 * d + cg + (1 + p) := ⟨_, rfl⟩
  obtain ⟨aux_sym_3979, hcM⟩ : ∃ x : ℝ, x = 2 * d ^ 2 := ⟨_, rfl⟩
  obtain ⟨cF, hcF⟩ : ∃ x : ℝ, x = 2 * d ^ 2 * (3 + 2 * A + A * p) + d := ⟨_, rfl⟩
  have h_step_8519 : 0 ≤ H := by linarith
  obtain ⟨h_step_14703, h_step_4204, h_step_38269, h_step_43032, h_step_34345, hNM, hNF⟩ := aux_le_lem_6646 (Nat.cast_nonneg d)
    (by rw [hk]; positivity) (by rw [hp]; positivity) (by rw [hc]; exact le_max_right _ _)
    (Nat.cast_nonneg A) h_step_6656 h_step_39596 (hk ▸ h_step_7743) (hp ▸ h_step_10475) (by rw [hc]; exact max_le h_step_34840 h_step_8519) h_step_10372 h_step_8132
    hN h_step_48294 h_step_45575 h_step_27435 hcU hcg h_step_12072 hcM hcF
  clear h_step_6656 h_step_7743 h_step_10475 h_step_10372 h_step_34840 h_step_8132 hN h_step_8519
  intro F _ _ hd J z β a b aux_sym_5952 hz hβ hzb hza
  subst hd
  have aux_sym_1538 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_step_21006 : (0 : ℝ) < finrank ℚ F := by linarith
  have aux_sym_2961 : 1 ≤ aux_sym_7133 F := (hH F).1
  have hJ1 : 1 ≤ J := aux_sym_2961.trans aux_sym_5952
  have h_step_35628 : 0 ≤ J := by linarith
  have hc0 : 0 ≤ c := by rw [hc]; exact le_max_right _ _
  have h_step_10688 : C ≤ c := by rw [hc]; exact le_max_left _ _
  have aux_sym_6142 : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have : Nonempty φ := ⟨a v₀⟩
  have hp1 : 1 ≤ p := by rw [hp]; exact_mod_cast Fintype.card_pos
  have h_step_37854 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = 2 * finrank ℚ F * aux_sym_7133 F := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x : ℝ, x = finrank ℚ F * c * J := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = B + finrank ℚ F * k * c * J := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = 2 * δ + 2 * A * δ + 2 * B + Real.log (2 * Fintype.card φ) :=
    ⟨_, rfl⟩
  have aux_sym_6035 : 0 ≤ δ := by rw [hδ]; exact mul_nonneg (by positivity) (by linarith)
  have h_step_10449 : δ ≤ 2 * finrank ℚ F * J := by
    rw [hδ]; exact mul_le_mul_of_nonneg_left aux_sym_5952 (by positivity)
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (mul_nonneg (by positivity) hc0) h_step_35628
  have h_step_39657 : 0 ≤ T - B := by rw [hT]; ring_nf; positivity
  have h_step_13215 : 0 ≤ Real.log (2 * Fintype.card φ) := Real.log_nonneg (by rw [← hp]; linarith)
  have h_step_26726 : Real.log (2 * Fintype.card φ) ≤ 2 * p * J := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * Fintype.card φ by rw [← hp]; linarith)
    rw [← hp] at h ⊢
    have := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : ℝ) ≤ 2 * p)
    linarith
  have h_step_33655 : 0 ≤ Y := by rw [hY]; positivity
  have h_step_43670 : ∀ x : F, ht x ≤ c * J → ∀ v : InfinitePlace F, v x ≤ Real.exp B ∧ v x⁻¹ ≤ Real.exp B :=
    fun x hx v => by
      have h1 : (finrank ℚ F : ℝ) * ht x ≤ B := by
        rw [hB, mul_assoc]; exact mul_le_mul_of_nonneg_left hx (by positivity)
      exact ⟨(finrank_exp_le_of_place_lem_5 v x).trans (Real.exp_le_exp.mpr h1),
        (finrank_exp_le_of_place_lem v x).trans (Real.exp_le_exp.mpr h1)⟩
  have h_step_54648 : ∀ f, ht (β f) ≤ c * J := fun f => (hβ f).2.trans (mul_le_mul_of_nonneg_right h_step_10688 h_step_35628)
  have aux_sym_1439 : ∀ f i, ht (z f i) ≤ c * J := fun f i =>
    (hz f i).trans (mul_le_mul_of_nonneg_right h_step_10688 h_step_35628)
  have h_step_35148 : ∀ (v : InfinitePlace F) f, v (β f) ≤ Real.exp B := fun v f => (h_step_43670 _ (h_step_54648 f) v).1
  have h_step_30838 : ∀ (v : InfinitePlace F) f, v (β f)⁻¹ ≤ Real.exp B := fun v f => (h_step_43670 _ (h_step_54648 f) v).2
  have h_step_27208 : ∀ (v : InfinitePlace F) f i, v (z f i) ≤ Real.exp B := fun v f i =>
    (h_step_43670 _ (aux_sym_1439 f i) v).1
  have h_step_52677 : ∀ f, ∑ i, ht (z f i) ≤ k * (c * J) := fun f => by
    calc ∑ i, ht (z f i) ≤ ∑ _i : ζ, c * J := Finset.sum_le_sum fun i _ => aux_sym_1439 f i
      _ = k * (c * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
  obtain ⟨E, h_step_43599, h_step_4308, h_step_41817, h_step_52303⟩ := hCD F φ (fun f => (β f)⁻¹)
  have hEF : (E : F) ≠ 0 := by exact_mod_cast h_step_4308.ne'
  have h_step_9738 : ∀ x : F, ht x⁻¹ = ht x := fun x => by unfold ht; rw [logHeight₁_inv]
  have h_step_7720 : Real.log E ≤ finrank ℚ F * (p * (c * J)) := by
    refine h_step_41817.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∑ f, ht (β f)⁻¹ ≤ ∑ _f : φ, c * J :=
          Finset.sum_le_sum fun f _ => by rw [h_step_9738]; exact h_step_54648 f
      _ = p * (c * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  have h_step_9618 : 0 ≤ Real.log E := Real.log_nonneg (by exact_mod_cast h_step_4308)
  choose I hI0 h_step_18943 hIm using fun f => finrank_ideal_le_lem_6 hH hCD (z f)
  have h_step_15488 : ∀ f, (1 : ℝ) ≤ Ideal.absNorm (I f) := fun f => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI0 f)
  have h_step_41527 : ∀ f, Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) :=
    fun f => by
      calc _ ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z f i) := h_step_18943 f
        _ ≤ (finrank ℚ F : ℝ) ^ 2 * (k * (c * J)) :=
            mul_le_mul_of_nonneg_left (h_step_52677 f) (by positivity)
        _ = _ := by ring
  have h_step_8570 : ∀ f, Real.log (Ideal.absNorm (I f)) / finrank ℚ F ≤ T - B := fun f => by
    rw [div_le_iff₀ h_step_21006, hT]; linarith [h_step_41527 f]
  choose n' h_step_45640 h_step_47989 h_step_37733 using fun f => place_finrank_ne_zero_of_ideal_lem hP (I f) (hI0 f)
    (fun _ => Real.log (Ideal.absNorm (I f)) / finrank ℚ F)
    (le_of_eq (by rw [place_sum_lem_2]; field_simp))
  choose m hm0 hm hmN using fun f => hIm f (n' f) (h_step_45640 f)
  choose n hnI aux_sym_1930 hnb using fun f => place_finrank_ne_zero_of_ideal_lem hP (I f) (hI0 f)
    (fun v => if a v = f then T else T - B) (by
      calc Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) := h_step_41527 f
        _ = ∑ v : InfinitePlace F, (v.mult : ℝ) * (T - B) := by rw [place_sum_lem_2, hT]; ring
        _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (if a v = f then T else T - B) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by split_ifs <;> linarith)
            (Nat.cast_nonneg _))
  choose mt h_step_4016 hmt h_step_17004 using fun f => hIm f (n f) (hnI f)
  choose y hyI hy0 hyb using fun f => place_finrank_ne_zero_of_ideal_lem hP (⊤ : Ideal (𝓞 F)) top_ne_bot
    (fun v => if a v = f then Y else 0) (by
      rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
      exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith))
  have h_step_25576 : ∀ v : InfinitePlace F, Real.exp (T - δ) ≤ v (n (a v) : F) := fun v => by
    have h := (hnb (a v) v).1; rw [← hδ] at h; simpa using h
  have h_step_21323 : ∀ (v : InfinitePlace F) f, v (n f : F) ≤ Real.exp (T + δ) := fun v f => by
    have h := (hnb f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    split_ifs <;> linarith
  have h_step_42185 : ∀ (v : InfinitePlace F) f, a v ≠ f → v (n f : F) ≤ Real.exp (T - B + δ) :=
      fun v f hf => by
    have h := (hnb f v).2; rw [← hδ] at h; simpa [hf] using h
  have h_step_32917 : ∀ v : InfinitePlace F, Real.exp (Y - δ) ≤ v (y (a v) : F) := fun v => by
    have h := (hyb (a v) v).1; rw [← hδ] at h; simpa using h
  have h_step_23674 : ∀ (v : InfinitePlace F) f, v (y f : F) ≤ Real.exp (Y + δ) := fun v f => by
    have h := (hyb f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    split_ifs <;> linarith
  have h_step_5338 : ∀ (v : InfinitePlace F) f, f ≠ a v → v (y f : F) ≤ Real.exp δ := fun v f hf => by
    have h := (hyb f v).2; rw [← hδ] at h; simpa [Ne.symm hf] using h
  have h_step_1395 : ∀ (v : InfinitePlace F) f, v (n' f : F) ≤ Real.exp (T - B + δ) := fun v f => by
    have h := (h_step_37733 f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    linarith [h_step_8570 f]
  obtain ⟨Θ, hΘ⟩ : ∃ x : F, x = ∑ f, (y f : F) * (n f : F) ^ A / β f := ⟨_, rfl⟩
  have h_step_31190 : ∀ v : InfinitePlace F, 0 < v Θ ∧
      Y - δ + A * (T - δ) - Real.log 2 ≤ Real.log (v Θ) + Real.log (v (β (a v))) := fun v => by
    rw [hΘ]
    exact log_sum_le_of_place_lem_6 A (fun f => (y f : F)) (fun f => (n f : F)) β v (a v) Y T δ B
      (fun f => (hβ f).1)
      (h_step_32917 v) (h_step_25576 v) (fun f hf => h_step_5338 v f hf) (h_step_21323 v) (fun f => h_step_35148 v f)
      (fun f => h_step_30838 v f) hY
  have h_step_23845 : Θ ≠ 0 := fun h => by
    have h1 := (h_step_31190 v₀).1; rw [h, map_zero] at h1; exact lt_irrefl _ h1
  have hp0 : (0 : ℝ) < p := by linarith
  have h_step_21842 : ∀ v : InfinitePlace F,
      v Θ ≤ Real.exp (Real.log p + (Y + δ) + A * (T + δ) + B) := fun v => by
    rw [hΘ]
    calc v (∑ f, (y f : F) * (n f : F) ^ A / β f) ≤ ∑ f, v ((y f : F) * (n f : F) ^ A / β f) :=
          v.1.sum_le _ _
      _ ≤ ∑ _f : φ, Real.exp (Y + δ) * Real.exp (T + δ) ^ A * Real.exp B :=
          Finset.sum_le_sum fun f _ => by
          rw [map_div₀, map_mul, map_pow, div_eq_mul_inv, ← map_inv₀]
          exact mul_le_mul (mul_le_mul (h_step_23674 v f) (pow_le_pow_left₀ (apply_nonneg _ _) (h_step_21323 v f) A)
            (pow_nonneg (apply_nonneg _ _) _) (Real.exp_pos _).le) (h_step_30838 v f) (apply_nonneg _ _)
            (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hp]
          simp only [Real.exp_add, Real.exp_log hp0, Real.exp_nat_mul]
          ring
  have h_step_21982 : ∀ v : InfinitePlace F,
      Real.exp (Y - δ + A * (T - δ) - Real.log 2 - B) ≤ v Θ := fun v => by
    have h := (h_step_31190 v).2
    have h2 : Real.log (v (β (a v))) ≤ B := by
      rw [Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr (hβ (a v)).1)]; exact h_step_35148 v (a v)
    rw [← Real.exp_log (h_step_31190 v).1]
    exact Real.exp_le_exp.mpr (by linarith)
  have h_step_49963 : ∀ f, (h_step_43599 f : F) = E * (β f)⁻¹ := fun f => (h_step_52303 f).1
  obtain ⟨L₀, h_step_39855⟩ : ∃ x : 𝓞 F, x = ∑ f, y f * n f ^ A * h_step_43599 f := ⟨_, rfl⟩
  have h_step_56014 : (L₀ : F) = E * Θ := by
    rw [h_step_39855, hΘ, Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    linear_combination (y f : F) * (n f : F) ^ A * h_step_49963 f
  obtain ⟨aux_sym_10258, h_step_34942⟩ : ∃ x : φ → 𝓞 F, x = fun f => n' f ^ A * h_step_43599 f := ⟨_, rfl⟩
  have h_step_45725 : ∀ f, (aux_sym_10258 f : F) = E * (n' f : F) ^ A / β f := fun f => by
    rw [h_step_34942]; push_cast
    linear_combination (n' f : F) ^ A * h_step_49963 f
  have h_step_5952 : (L₀ : F) ≠ 0 := by rw [h_step_56014]; exact mul_ne_zero hEF h_step_23845
  have h_step_24858 : L₀ ≠ 0 := fun h => h_step_5952 (by rw [h]; simp)
  obtain ⟨aux_sym_10153, h_step_48008, h_step_51174, h_step_14027⟩ := ideal_option_ne_zero_lem L₀ aux_sym_10258 h_step_24858
  have h_step_9821 : (1 : ℝ) ≤ Ideal.absNorm aux_sym_10153 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact h_step_48008)
  obtain ⟨h_step_23122, htU⟩ : ∃ x : ℝ, x = Real.log (Ideal.absNorm aux_sym_10153) / finrank ℚ F := ⟨_, rfl⟩
  have h_step_39331 : (finrank ℚ F : ℝ) * h_step_23122 = Real.log (Ideal.absNorm aux_sym_10153) := by rw [htU]; field_simp
  have h_step_7275 : 0 ≤ h_step_23122 := by rw [htU]; exact div_nonneg (Real.log_nonneg h_step_9821) h_step_21006.le
  obtain ⟨U, h_step_13261, h_step_23455, h_step_35108⟩ := place_finrank_ne_zero_of_ideal_lem hP aux_sym_10153 h_step_48008 (fun _ => h_step_23122)
    (le_of_eq (by rw [place_sum_lem_2, h_step_39331]))
  obtain ⟨M, g, μ, aux_sym_7333, hMN, hrel⟩ := h_step_14027 U h_step_13261 h_step_23455
  have h_step_55037 : ∀ v : InfinitePlace F, v (U : F) ≤ Real.exp (h_step_23122 + δ) := fun v => by
    have h := (h_step_35108 v).2; rw [← hδ] at h; exact h
  have h_step_6875 : ∀ v : InfinitePlace F, Real.exp (h_step_23122 - δ) ≤ v (U : F) := fun v => by
    have h := (h_step_35108 v).1; rw [← hδ] at h; exact h
  have h_step_41299 : (U : F) ≠ 0 := by exact_mod_cast h_step_23455
  have h_step_17515 : ∀ v : InfinitePlace F, 0 < v (U : F) := fun v => InfinitePlace.pos_iff.mpr h_step_41299
  have h_step_7069 := place_norm_eq_lem_7 hH h_step_23455
  have h_step_52788 : Real.log (Ideal.absNorm aux_sym_10153) - finrank ℚ F * δ ≤ aux_sym_17 (Algebra.norm ℤ U) := by
    rw [h_step_7069]
    calc Real.log (Ideal.absNorm aux_sym_10153) - finrank ℚ F * δ =
          ∑ v : InfinitePlace F, (v.mult : ℝ) * (h_step_23122 - δ) := by
          rw [place_sum_lem_2, mul_sub, h_step_39331]
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          ((Real.le_log_iff_exp_le (h_step_17515 v)).mpr (h_step_6875 v)) (Nat.cast_nonneg _)
  have h_step_18452 : aux_sym_17 (Algebra.norm ℤ U) ≤ Real.log (Ideal.absNorm aux_sym_10153) + finrank ℚ F * δ := by
    rw [h_step_7069]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (h_step_23122 + δ) := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (h_step_17515 v)).mpr (h_step_55037 v))
            (Nat.cast_nonneg _)
      _ = _ := by rw [place_sum_lem_2, mul_add, h_step_39331]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast aux_sym_7333
  have h_step_35611 : ∀ q : ℕ, 0 < q → aux_sym_17 (q : ℤ) = Real.log q := fun q hq => by
    unfold aux_sym_17
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hq)]
  have h_step_14570 : Real.log M ≤ finrank ℚ F * δ := by
    have h1 : Real.log M + Real.log (Ideal.absNorm aux_sym_10153) = aux_sym_17 (Algebra.norm ℤ U) := by
      rw [← Real.log_mul (by linarith) (by linarith), ← ideal_norm_eq_lem_2 h_step_23455]
      congr 1; exact_mod_cast hMN
    linarith
  have h_step_31978 : aux_sym_2211 (M : 𝓞 F) = Real.log M := by
    rw [← Int.cast_natCast, aux_sym_3995 hH, h_step_35611 M aux_sym_7333]
  obtain ⟨m', hm'⟩ : ∃ x : ℤ, x = (Ideal.absNorm (Ideal.span {L₀}) : ℤ) := ⟨_, rfl⟩
  have h_step_49458 : Ideal.absNorm (Ideal.span {L₀}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact h_step_24858
  have h_step_12747 : m' ≠ 0 := by rw [hm']; exact_mod_cast h_step_49458
  choose g' h_step_1683 h_step_35980 using fun f => h_step_49883 F rfl (g f) m' h_step_12747
  choose aux_sym_2730 h_step_3248 using h_step_1683
  obtain ⟨aux_sym_9065, aux_sym_10160⟩ : L₀ ∣ (m' : 𝓞 F) := by
    rw [hm', Int.cast_natCast]; exact Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)
  obtain ⟨μ', hμ'⟩ : ∃ x : 𝓞 F, x = μ + aux_sym_9065 * ∑ f, aux_sym_2730 f * aux_sym_10258 f := ⟨_, rfl⟩
  have h_step_49645 : (M : 𝓞 F) * L₀ = U * (∑ f, g' f * aux_sym_10258 f + μ' * L₀) := by
    have hsum : ∑ f, g f * aux_sym_10258 f = ∑ f, g' f * aux_sym_10258 f + (m' : 𝓞 F) * ∑ f, aux_sym_2730 f * aux_sym_10258 f := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      linear_combination aux_sym_10258 f * h_step_3248 f
    rw [hμ']
    linear_combination hrel + U * hsum + U * (∑ f, aux_sym_2730 f * aux_sym_10258 f) * aux_sym_10160
  have h_step_47668 : (M : F) * L₀ = U * (∑ f, (g' f : F) * aux_sym_10258 f + μ' * L₀) := by exact_mod_cast h_step_49645
  have h_step_45122 : Real.log p ≤ p * J := by
    have h := Real.log_le_sub_one_of_pos hp0
    have := mul_le_mul_of_nonneg_left hJ1 hp0.le
    linarith
  have h_step_12390 : 0 ≤ T + δ := by linarith
  have h_step_48164 : 0 ≤ Y + δ := by linarith
  have h_step_32836 : (A : ℝ) * δ ≤ A * (2 * finrank ℚ F * J) := mul_le_mul_of_nonneg_left h_step_10449 h_step_37854
  have h_step_45962 : T + δ ≤ h_step_19782 * J := by rw [h_step_48294, hT, hB]; linarith [h_step_10449]
  have h_step_10747 : Y + δ ≤ h_step_26952 * J := by rw [h_step_45575, hY, hB]; linarith [h_step_10449, h_step_32836, h_step_26726]
  obtain ⟨aux_sym_1964, h_step_41741⟩ :
      ∃ x : ℝ, x = Real.log E + (Real.log p + (Y + δ) + A * (T + δ) + B) := ⟨_, rfl⟩
  have h_step_14328 : aux_sym_1964 ≤ h_step_21502 * J := by
    have h1 : (A : ℝ) * (T + δ) ≤ A * (h_step_19782 * J) := mul_le_mul_of_nonneg_left h_step_45962 h_step_37854
    rw [h_step_41741, h_step_27435]; linarith [h_step_7720, h_step_45122, h_step_10747, h1, hB]
  have h_step_47610 : 0 ≤ aux_sym_1964 := by
    have := mul_nonneg h_step_37854 h_step_12390; rw [h_step_41741]; linarith [Real.log_nonneg hp1]
  have h_step_54047 : ∀ v : InfinitePlace F, v (E : F) ≤ Real.exp (Real.log E) := fun v => by
    have h := exp_le_of_place_lem_3 hH v ((E : ℤ) : 𝓞 F)
    rw [aux_sym_3995 hH, h_step_35611 E h_step_4308] at h
    simpa using h
  have h_step_43697 : aux_sym_2211 L₀ ≤ aux_sym_1964 := le_of_place_exp_lem_6 hH L₀ h_step_47610 fun v => by
    rw [h_step_56014, map_mul, h_step_41741, Real.exp_add]
    exact mul_le_mul (h_step_54047 v) (h_step_21842 v) (apply_nonneg _ _) (Real.exp_pos _).le
  have h_step_49605 : Real.log (Ideal.absNorm (Ideal.span {L₀})) ≤ finrank ℚ F * aux_sym_1964 := by
    rw [ideal_norm_eq_lem_2 h_step_24858]
    exact (finrank_norm_le_lem hH L₀).trans (mul_le_mul_of_nonneg_left h_step_43697 h_step_21006.le)
  have h_step_1229 : h_step_23122 ≤ aux_sym_1964 := by
    have h1 : Ideal.absNorm aux_sym_10153 ≤ Ideal.absNorm (Ideal.span {L₀}) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero h_step_49458)
        ⟨Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ aux_sym_10258)),
          by rw [← h_step_51174, mul_comm]⟩
    have h2 : Real.log (Ideal.absNorm aux_sym_10153) ≤ Real.log (Ideal.absNorm (Ideal.span {L₀})) :=
      Real.log_le_log (by linarith) (by exact_mod_cast h1)
    rw [htU, div_le_iff₀ h_step_21006]; linarith
  have h_step_46089 : aux_sym_2211 U ≤ h_step_24890 * J := by
    have h := le_of_place_exp_lem_6 hH U (by linarith : 0 ≤ aux_sym_1964 + δ) fun v =>
      (h_step_55037 v).trans (Real.exp_le_exp.mpr (by linarith))
    rw [hcU]; linarith [h_step_14328, h_step_10449]
  have h_step_32286 : aux_sym_17 m' = Real.log (Ideal.absNorm (Ideal.span {L₀})) := by
    rw [hm']; exact h_step_35611 _ (Nat.pos_of_ne_zero h_step_49458)
  have h_step_42799 : ∀ f, aux_sym_2211 (g' f) ≤ cg * J := fun f => by
    have h1 := h_step_35980 f
    have h2 : h_step_27274 * aux_sym_7133 F ≤ |h_step_27274| * J :=
      (mul_le_mul_of_nonneg_right (le_abs_self h_step_27274) (by linarith)).trans
      (mul_le_mul_of_nonneg_left aux_sym_5952 (abs_nonneg _))
    have h3 : (finrank ℚ F : ℝ) * aux_sym_1964 ≤ finrank ℚ F * (h_step_21502 * J) :=
      mul_le_mul_of_nonneg_left h_step_14328 h_step_21006.le
    rw [h_step_32286] at h1; rw [hcg]; linarith [h_step_49605]
  have h_step_13142 : 0 ≤ cg * J := (aux_le_lem_6492 hH (g' (a v₀))).trans (h_step_42799 (a v₀))
  have h_step_28292 : ∀ (v : InfinitePlace F) f, v ((aux_sym_10258 f : F) / L₀) ≤ 1 := fun v f => by
    have h_step_23073 := (hβ f).1
    rw [h_step_45725, h_step_56014]
    have e : E * (n' f : F) ^ A / β f / (E * Θ) = (n' f : F) ^ A * (β f)⁻¹ * Θ⁻¹ := by field_simp
    rw [e, map_mul, map_mul, map_pow, map_inv₀, map_inv₀]
    have h1 : v (n' f : F) ^ A ≤ Real.exp (A * (T - B + δ)) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (apply_nonneg _ _) (h_step_1395 v f) A
    have h2 : (v (β f))⁻¹ ≤ Real.exp B := by rw [← map_inv₀]; exact h_step_30838 v f
    have h3 : (v Θ)⁻¹ ≤ Real.exp (-(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
      rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (h_step_21982 v)
    have h4 : A * (T - B + δ) + B + -(Y - δ + A * (T - δ) - Real.log 2 - B) ≤ 0 := by
      have aux_sym_7560 : Real.log 2 ≤ Real.log (2 * Fintype.card φ) :=
        Real.log_le_log two_pos (by rw [← hp]; linarith)
      have hAB : 0 ≤ (A : ℝ) * B := mul_nonneg h_step_37854 hB0
      rw [hY]; linarith
    calc v (n' f : F) ^ A * (v (β f))⁻¹ * (v Θ)⁻¹ ≤
          Real.exp (A * (T - B + δ)) * Real.exp B *
            Real.exp (-(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
          gcongr
      _ = Real.exp (A * (T - B + δ) + B + -(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr h4
  have h_step_31149 : (μ' : F) = (M : F) / U - ∑ f, (g' f : F) * ((aux_sym_10258 f : F) / L₀) := by
    have e : ∑ f, (g' f : F) * ((aux_sym_10258 f : F) / L₀) = (∑ f, (g' f : F) * aux_sym_10258 f) / L₀ := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun f _ => (mul_div_assoc _ _ _).symm
    rw [e]; field_simp; linear_combination -h_step_47668
  have h_step_12914 : ∀ v : InfinitePlace F, v (M : F) ≤ Real.exp (finrank ℚ F * δ) := fun v => by
    have h := exp_le_of_place_lem_3 hH v (M : 𝓞 F)
    rw [h_step_31978] at h
    have h' : v (M : F) ≤ Real.exp (Real.log M) := by simpa using h
    exact h'.trans (Real.exp_le_exp.mpr h_step_14570)
  have h_step_1717 : (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J + (1 + p) * J =
      aux_sym_1713 * J := by
    rw [h_step_12072]; ring
  have h_step_46916 : ∀ v : InfinitePlace F, v (μ' : F) ≤ Real.exp (aux_sym_1713 * J) := fun v => by
    rw [h_step_31149]
    have hsub : v ((M : F) / U - ∑ f, (g' f : F) * ((aux_sym_10258 f : F) / L₀)) ≤
        v ((M : F) / U) + v (∑ f, (g' f : F) * ((aux_sym_10258 f : F) / L₀)) := by
      calc v ((M : F) / U - ∑ f, (g' f : F) * ((aux_sym_10258 f : F) / L₀)) =
            v.1 ((M : F) / U + -∑ f, (g' f : F) * ((aux_sym_10258 f : F) / L₀)) := by
            rw [InfinitePlace.coe_apply, sub_eq_add_neg]
        _ ≤ v.1 ((M : F) / U) + v.1 (-∑ f, (g' f : F) * ((aux_sym_10258 f : F) / L₀)) := v.1.add_le _ _
        _ = _ := by rw [AbsoluteValue.map_neg]; rfl
    have hMU : v ((M : F) / U) ≤ Real.exp (finrank ℚ F * δ + δ) := by
      rw [map_div₀, div_eq_mul_inv, Real.exp_add]
      have h1 : (v (U : F))⁻¹ ≤ Real.exp δ := by
        calc (v (U : F))⁻¹ ≤ (Real.exp (h_step_23122 - δ))⁻¹ := inv_anti₀ (Real.exp_pos _) (h_step_6875 v)
          _ = Real.exp (δ - h_step_23122) := by rw [← Real.exp_neg]; congr 1; ring
          _ ≤ Real.exp δ := Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul (h_step_12914 v) h1 (inv_nonneg.mpr (apply_nonneg _ _)) (Real.exp_pos _).le
    have hS : v (∑ f, (g' f : F) * ((aux_sym_10258 f : F) / L₀)) ≤ p * Real.exp (cg * J) := by
      calc v (∑ f, (g' f : F) * ((aux_sym_10258 f : F) / L₀)) ≤ ∑ f, v ((g' f : F) * ((aux_sym_10258 f : F) / L₀)) :=
            v.1.sum_le _ _
        _ ≤ ∑ _f : φ, Real.exp (cg * J) := Finset.sum_le_sum fun f _ => by
            rw [map_mul]
            calc v (g' f : F) * v ((aux_sym_10258 f : F) / L₀) ≤ Real.exp (cg * J) * 1 :=
                  mul_le_mul ((exp_le_of_place_lem_3 hH v (g' f)).trans (Real.exp_le_exp.mpr (h_step_42799 f)))
                    (h_step_28292 v f) (apply_nonneg _ _) (Real.exp_pos _).le
              _ = _ := mul_one _
        _ = p * Real.exp (cg * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
    have aux_sym_2439 : 0 ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by positivity
    have ha : (finrank ℚ F : ℝ) * δ + δ ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by
      have := mul_le_mul_of_nonneg_left h_step_10449 h_step_21006.le; linarith
    have e1 : Real.exp (finrank ℚ F * δ + δ) ≤
        Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
      Real.exp_le_exp.mpr (by linarith)
    have e2 : Real.exp (cg * J) ≤
        Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
      Real.exp_le_exp.mpr (by linarith)
    have aux_sym_7858 := mul_le_mul_of_nonneg_left e2 hp0.le
    have hp' : 1 + p ≤ Real.exp ((1 + p) * J) :=
      (by linarith [Real.add_one_le_exp p] : 1 + p ≤ Real.exp p).trans (Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : ℝ) ≤ 1 + p); linarith))
    calc _ ≤ v ((M : F) / U) + v (∑ f, (g' f : F) * ((aux_sym_10258 f : F) / L₀)) := hsub
      _ ≤ Real.exp (finrank ℚ F * δ + δ) + p * Real.exp (cg * J) := add_le_add hMU hS
      _ ≤ (1 + p) * Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) := by
          linarith
      _ ≤ Real.exp ((1 + p) * J) *
            Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
          mul_le_mul_of_nonneg_right hp' (Real.exp_pos _).le
      _ = Real.exp (aux_sym_1713 * J) := by rw [← Real.exp_add, ← h_step_1717]; congr 1; ring
  have h_step_25413 : 0 ≤ aux_sym_1713 * J := by
    rw [← h_step_1717]
    have : 0 ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by positivity
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + p) h_step_35628
    linarith
  have h_step_23570 : ∀ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      finrank ℚ F * δ := fun f => by
    have h_step_45112 : (n' f : F) ≠ 0 := by exact_mod_cast h_step_47989 f
    have h_step_38299 : Ideal.absNorm (Ideal.span {n' f}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact h_step_47989 f
    have h_step_10881 : Ideal.absNorm (Ideal.span (Set.range (m f))) ≠ 0 := fun h =>
      h_step_38299 (by rw [← hmN f, h, zero_mul])
    have h_step_15713 : Ideal.absNorm (I f) ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI0 f
    have h1 : Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) +
        Real.log (Ideal.absNorm (I f)) =
        aux_sym_17 (Algebra.norm ℤ (n' f)) := by
      rw [← Real.log_mul (by exact_mod_cast h_step_10881) (by exact_mod_cast h_step_15713),
        ← ideal_norm_eq_lem_2 (h_step_47989 f)]
      congr 1; exact_mod_cast hmN f
    have h2 : aux_sym_17 (Algebra.norm ℤ (n' f)) ≤ Real.log (Ideal.absNorm (I f)) + finrank ℚ F * δ := by
      rw [place_norm_eq_lem_7 hH (h_step_47989 f)]
      calc _ ≤ ∑ v : InfinitePlace F,
            (v.mult : ℝ) * (Real.log (Ideal.absNorm (I f)) / finrank ℚ F + δ) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
              ((Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr h_step_45112)).mpr
                (by have h := (h_step_37733 f v).2; rw [← hδ] at h; exact h)) (Nat.cast_nonneg _)
        _ = _ := by rw [place_sum_lem_2, mul_add]; congr 1; field_simp
    linarith
  have hfin := place_ideal_le_of_option_lem A z β a b hzb (fun f => (hβ f).1) Θ E h_step_23845 hEF n' h_step_47989 m hm0 hm
    L₀ aux_sym_10258 h_step_56014 h_step_45725 aux_sym_10153 h_step_51174
  have hinf : (finrank ℚ F : ℝ) * (Y - δ + A * (T - δ) - Real.log 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v Θ) + Real.log (v (β (a v)))) := by
    rw [← place_sum_lem_2]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_step_31190 v).2 (Nat.cast_nonneg _)
  have h_step_27702 : (A : ℝ) * ∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      A * (p * (finrank ℚ F * δ)) := by
    apply mul_le_mul_of_nonneg_left _ h_step_37854
    calc _ ≤ ∑ _f : φ, (finrank ℚ F : ℝ) * δ := Finset.sum_le_sum fun f _ => h_step_23570 f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  have h_step_2030 : 3 * (finrank ℚ F : ℝ) * δ + 2 * A * finrank ℚ F * δ + A * (p * (finrank ℚ F * δ)) +
      finrank ℚ F * Real.log 2 ≤ N * aux_sym_7133 F := by
    have h1 : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F * aux_sym_7133 F :=
      mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos two_pos).trans (by linarith))
        h_step_21006.le
    have h2 : cF * aux_sym_7133 F ≤ N * aux_sym_7133 F := mul_le_mul_of_nonneg_right hNF (by linarith)
    rw [hcF] at h2; rw [hδ]; linarith [h1, h2]
  refine ⟨fun f s => cond s (n f) (n' f), fun f s i => cond s (mt f (some i)) (m f (some i)),
    y, g', U,
    (M : 𝓞 F), μ', T + δ, Y + δ, ?_, ?_, h_step_45962.trans (mul_le_mul_of_nonneg_right h_step_14703 h_step_35628),
    h_step_10747.trans (mul_le_mul_of_nonneg_right h_step_4204 h_step_35628), h_step_23455,
    h_step_46089.trans (mul_le_mul_of_nonneg_right h_step_38269 h_step_35628),
    ?_, ?_, (le_of_place_exp_lem_6 hH μ' h_step_25413 h_step_46916).trans (mul_le_mul_of_nonneg_right h_step_34345 h_step_35628),
    ?_, ?_, ?_⟩
  · intro f s
    cases s <;> simp only [Bool.cond_false, Bool.cond_true]
    · refine ⟨h_step_47989 f, ?_, fun i => ⟨hm f i, ?_⟩⟩
      · exact le_of_place_exp_lem_6 hH _ h_step_12390 fun v =>
          (h_step_1395 v f).trans (Real.exp_le_exp.mpr (by linarith))
      · exact le_of_place_exp_lem_6 hH _ h_step_12390 fun v => by
          rw [hm f i, map_mul]
          calc v (n' f : F) * v (z f i) ≤ Real.exp (T - B + δ) * Real.exp B :=
                mul_le_mul (h_step_1395 v f) (h_step_27208 v f i) (apply_nonneg _ _) (Real.exp_pos _).le
            _ = Real.exp (T + δ) := by rw [← Real.exp_add]; congr 1; ring
    · refine ⟨aux_sym_1930 f, ?_, fun i => ⟨hmt f i, ?_⟩⟩
      · exact le_of_place_exp_lem_6 hH _ h_step_12390 fun v => h_step_21323 v f
      · exact le_of_place_exp_lem_6 hH _ h_step_12390 fun v => by
          rw [hmt f i, map_mul]
          by_cases hav : a v = f
          · calc v (n f : F) * v (z f i) ≤ Real.exp (T + δ) * 1 :=
                  mul_le_mul (h_step_21323 v f) (by rw [← hav]; exact hza v i) (apply_nonneg _ _)
                    (Real.exp_pos _).le
              _ = _ := mul_one _
          · calc v (n f : F) * v (z f i) ≤ Real.exp (T - B + δ) * Real.exp B :=
                  mul_le_mul (h_step_42185 v f hav) (h_step_27208 v f i) (apply_nonneg _ _) (Real.exp_pos _).le
              _ = Real.exp (T + δ) := by rw [← Real.exp_add]; congr 1; ring
  · intro f
    exact ⟨le_of_place_exp_lem_6 hH _ h_step_48164 fun v => h_step_23674 v f,
      (h_step_42799 f).trans (mul_le_mul_of_nonneg_right h_step_43032 h_step_35628)⟩
  · intro h
    have h' : ((M : 𝓞 F) : F) = 0 := by rw [h]; simp
    have : (M : F) = 0 := by simpa using h'
    exact absurd this (by exact_mod_cast aux_sym_7333.ne')
  · rw [h_step_31978]
    calc Real.log M ≤ finrank ℚ F * δ := h_step_14570
      _ = aux_sym_3979 * aux_sym_7133 F := by rw [hcM, hδ]; ring
      _ ≤ N * aux_sym_7133 F := mul_le_mul_of_nonneg_right hNM (by linarith)
  · simp only [Bool.cond_true]; rw [← hΘ]; exact h_step_23845
  · simp only [Bool.cond_true, Bool.cond_false]
    rw [← hΘ]
    have h := h_step_47668
    rw [h_step_56014] at h
    simp only [h_step_45725] at h
    have hs : ∑ f, (g' f : F) * (E * (n' f : F) ^ A / β f) =
        E * ∑ f, (g' f : F) * (n' f : F) ^ A / β f := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
    rw [hs] at h
    push_cast
    apply mul_left_cancel₀ hEF
    linear_combination h
  · linarith [hfin, hinf, h_step_27702, h_step_52788, h_step_2030]


end aux_sym_5167.V.aux_sym_7037.AuxNs207
