import Proofs.NumberField.NumberFieldMvpolyLog5
import Proofs.WittVector.WittMvpolyRingHomEq15
import Proofs.NumberField.NumberFieldFinrankNormEq3
import Proofs.WittVector.WittMvpolyPrimeEq2

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain

set_option maxHeartbeats 1600000 in
theorem aux_lem_8635 : AuxNs5151 := by
  intro h_step_34117 h_step_14043 h_step_22260 h_step_41450 E n a B hn ha h_step_9538
  intro F _ _ ι κ Φ Ψ _ _ _ _ k c M0 hι hκ hΦ hΨ hak aux_sym_7333 h_step_33712 hθ
  have aux_sym_9068 : 3 ≤ k := ha.trans hak
  have h_step_547 : Fintype.card Φ ≤ k := hΦ.trans hak
  obtain ⟨H⟩ := h_step_34117 F ι κ Φ Ψ n k c hn h_step_547
  have h_step_48183 := aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_3630 F
  obtain ⟨h_step_36501, h_step_23455, h_step_37377, h_step_23845⟩ := H.ne
  obtain ⟨-, h_step_48275, h_step_31978, h_step_46089, h_step_20581⟩ := H.small
  obtain ⟨-, h_step_50858⟩ := H.place
  have h_step_54337 : 0 ≤ c.θ := by linarith
  have aux_sym_6640 : (3 : ℝ) ≤ k := by exact_mod_cast aux_sym_9068
  have h_step_3248 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have aux_sym_969 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_54209 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_54622 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have h_step_34815 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_1706 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  set k' : ℕ := aux_sym_5667 k with hk'
  have h_step_36978 : (k' : ℝ) = 1000 * (k : ℝ) ^ 4 := by simp [hk', aux_sym_5667]
  have h_step_35622 : (81000 : ℝ) ≤ k' := by rw [h_step_36978]; nlinarith
  have h_step_37228 : (0 : ℝ) < k' := by linarith
  set J : ℝ := (k' : ℝ) * c.θ with aux_sym_5952
  have h_step_15765 : 0 < J := mul_pos h_step_37228 (by linarith)
  set t : ℝ := c.θ / J with ht
  have htJ : t * J = c.θ := div_mul_cancel₀ _ h_step_15765.ne'
  have ht' : t = 1 / k' := by rw [ht, aux_sym_5952]; field_simp
  have aux_sym_9449 : 0 ≤ t := by rw [ht']; positivity
  have aux_sym_1538 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hX1 : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E := one_le_pow₀ (by linarith [Real.log_nonneg aux_sym_1538])
  have h_step_1672 : ((auxDef_13794 B k : ℕ) : ℝ) ≤ c.θ :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hX1) hθ
  have h_step_35973 : B k' ≤ auxDef_13794 B k := by
    have h1 : B k' + 1 ≤ 100 * k' * (B k' + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (by exact_mod_cast h_step_37228))
    exact (Nat.le_succ _).trans (h1.trans (Nat.le_self_pow (by norm_num) _))
  have h_step_44740 : (B k' : ℝ) ≤ c.θ := le_trans (by exact_mod_cast h_step_35973) h_step_1672
  have h_step_3080 : (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E ≤ J :=
    calc (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E
        ≤ (auxDef_13794 B k : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_35973) (le_trans zero_le_one hX1)
      _ ≤ c.θ := hθ
      _ ≤ J := by rw [aux_sym_5952]; nlinarith
  have h_step_34580 : Fintype.card (Ext ι Φ Ψ) ≤ 5 * a ^ 2 := by
    simp only [Ext, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul hΦ hΨ]
  have h_step_55273 : Fintype.card (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul hΦ hΨ]
  have h5 : 5 * a ^ 2 ≤ k' := by
    have : a ^ 2 ≤ k ^ 4 := (Nat.pow_le_pow_left hak 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    simp only [hk', aux_sym_5667]; linarith
  have h1s : 1 ≤ 5 * a ^ 2 := by nlinarith
  let N : Φ → Ψ → ℕ := fun f ψ => 10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)
  have h_step_10543 : ∀ f ψ, 1 ≤ N f ψ ∧ 4 * N f ψ ≤ k' ∧ c.E + c.lam f ≤ 10 * k ^ 3 := by
    intro f ψ
    have hE := c.size.2.1
    have hl := (c.lead f).1.2.2.2
    have hm := min_le_right (c.mu f ψ) (k ^ 2)
    simp only [N, hk', aux_sym_5667]
    generalize min (c.mu f ψ) (k ^ 2) = m at *
    generalize k ^ 2 = K2 at *
    generalize k ^ 3 = aux_sym_5953 at *
    generalize k ^ 4 = aux_sym_10644 at *
    omega
  let τ : Ext ι Φ Ψ → ℝ := Sum.elim (fun l => c.w l * t) (Sum.elim (fun j : Fin 4 => if j = 1 then t else 1 / 4)
    (Sum.elim (fun _ => 1 / 4) (fun x : Φ × Ψ × Bool => bif x.2.2 then 1 / 4 else (N x.1 x.2.1 : ℝ) * t)))
  let γ : ℕ → ℝ := fun _ => (((10 * k ^ 3 : ℕ) : ℝ) + 1) * t
  set Θ : 𝓞 F := ∑ f, H.y f * aeval c.z (c.Λ f) with hΘ
  set M' : 𝓞 F := M0 * H.M * Θ * H.U with hM'
  have aux_sym_6822 : numberFieldFinrankLogDef_47 n F ≤ c.θ := c.size.1
  have h_step_17186 : 4 * numberFieldFinrankLogDef_47 n F ≤ J := by rw [aux_sym_5952]; nlinarith
  have hq4 : numberFieldFinrankLogDef_47 n F ≤ 1 / 4 * J := by linarith
  have h_step_28334 : t * k' = 1 := by rw [ht']; field_simp
  have aux_sym_3163 : ∀ x : ℝ, 4 * x ≤ k' → x * t ≤ 1 / 4 := fun x hx => by
    nlinarith [mul_le_mul_of_nonneg_right hx aux_sym_9449]
  have aux_sym_4785 : t ≤ 1 / 4 := by simpa using aux_sym_3163 1 (by linarith)
  have hτ : ∀ l, numberFieldFinrankLogDef_47 n F ≤ τ l * J ∧ τ l ≤ 1 / 4 := by
    rintro (l | j | x | ⟨f, ψ, _ | _⟩)
    · have hw := c.size.2.2 l
      have hw1 : (1 : ℝ) ≤ c.w l := by exact_mod_cast hw.1
      have hwk : (c.w l : ℝ) ≤ k := by exact_mod_cast hw.2.1
      show numberFieldFinrankLogDef_47 n F ≤ c.w l * t * J ∧ (c.w l : ℝ) * t ≤ 1 / 4
      refine ⟨by rw [mul_assoc, htJ]; nlinarith, aux_sym_3163 _ (by rw [h_step_36978]; nlinarith)⟩
    · show numberFieldFinrankLogDef_47 n F ≤ (if j = 1 then t else 1 / 4) * J ∧ (if j = 1 then t else 1 / 4) ≤ 1 / 4
      split_ifs
      · exact ⟨by rw [htJ]; exact aux_sym_6822, aux_sym_4785⟩
      · exact ⟨hq4, le_rfl⟩
    · exact ⟨hq4, le_rfl⟩
    · obtain ⟨h1, h2, -⟩ := h_step_10543 f ψ
      show numberFieldFinrankLogDef_47 n F ≤ (N f ψ : ℝ) * t * J ∧ (N f ψ : ℝ) * t ≤ 1 / 4
      have h_step_48525 : (1 : ℝ) ≤ N f ψ := by exact_mod_cast h1
      have h2' : 4 * (N f ψ : ℝ) ≤ k' := by exact_mod_cast h2
      refine ⟨by rw [mul_assoc, htJ]; nlinarith, aux_sym_3163 _ h2'⟩
    · exact ⟨hq4, le_rfl⟩
  have h_step_55362 : aux_sym_4393 H.U ≤ aux_sym_2211 H.U := (h_step_48183 H.U H.U h_step_23455 h_step_23455).2.1
  have h_step_25017 : ∀ j < 1, (1 : ℕ) ≤ k' ∧ H.U ∣ M' ∧ aux_sym_4393 H.U ≤ J / 4 ∧ 0 ≤ γ j ∧
      γ j + 1 / (k' : ℝ) ≤ ((1 : ℕ) : ℝ) * (aux_sym_4393 H.U / J) := by
    intro j _
    refine ⟨Nat.succ_le_of_lt (by exact_mod_cast h_step_37228), dvd_mul_left _ _, ?_, by positivity, ?_⟩
    · rw [aux_sym_5952, h_step_36978]; nlinarith [mul_le_mul_of_nonneg_right h_step_54209 h_step_54337]
    · have : (10 * (k : ℝ) ^ 3 + 3) * t ≤ aux_sym_4393 H.U / J := by
        rw [le_div_iff₀ h_step_15765, mul_assoc, htJ]; exact h_step_50858
      simp only [γ, Nat.cast_one, one_mul, ← ht']; push_cast; linarith
  have h_step_42814 : M' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero aux_sym_7333 h_step_37377) h_step_23845) h_step_23455
  have h_step_9724 : aux_sym_4393 M' ≤ (k' : ℝ) * J := by
    rw [hM', (h_step_48183 _ _ (mul_ne_zero (mul_ne_zero aux_sym_7333 h_step_37377) h_step_23845) h_step_23455).2.2.1,
      (h_step_48183 _ _ (mul_ne_zero aux_sym_7333 h_step_37377) h_step_23845).2.2.1, (h_step_48183 _ _ aux_sym_7333 h_step_37377).2.2.1]
    have h_step_35219 := (h_step_48183 H.M H.M h_step_37377 h_step_37377).2.1
    rw [aux_sym_5952, h_step_36978]
    nlinarith [mul_le_mul_of_nonneg_right h_step_54209 h_step_54337, mul_le_mul_of_nonneg_right aux_sym_969 h_step_54337,
      mul_le_mul_of_nonneg_right h_step_3248 h_step_54337]
  have h_step_31614 := h_step_9538 F (Ext ι Φ Ψ) (κ ⊕ Unit ⊕ Φ × Ψ × Bool) 1 k' J h_step_34580 h_step_55273 h1s h5 h_step_3080
  obtain ⟨q, hq, h_step_43330, hq'⟩ := h_step_31614 (fun _ => .inr (.inl 0)) (fun _ => H.U) (fun _ => 1) τ γ M' h_step_17186 hτ h_step_25017 h_step_42814 h_step_9724
  have hlq := AuxNs5151.log_le_lem_570 k (B k') c.θ aux_sym_9068 h_step_1672 q hq.two_le h_step_43330
  have h_step_4637 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  set i : ℕ := ⌊c.θ / Real.log q⌋₊ with hi
  have hi1 : (i : ℝ) * Real.log q ≤ c.θ := by
    have := Nat.floor_le (div_nonneg h_step_54337 h_step_4637.le); rwa [le_div_iff₀ h_step_4637] at this
  have aux_sym_3241 : c.θ ≤ ((i : ℝ) + 1) * Real.log q := by
    have := Nat.lt_floor_add_one (c.θ / Real.log q); rw [div_lt_iff₀ h_step_4637] at this; exact this.le
  have aux_sym_8999 : 0 < i := Nat.floor_pos.mpr (by rw [le_div_iff₀ h_step_4637, one_mul]; exact hlq.1)
  obtain ⟨Y, e, h_step_55096, h_step_711, h_step_9368, h_step_29685, h_step_32276, h_step_43639, h_step_37043⟩ :=
    h_step_14043 F ι κ Φ Ψ n k c H q i aux_sym_9068 h_step_547 hq.two_le hi1 aux_sym_3241 aux_sym_8999
  have h_step_39318 : 200 * (k : ℝ) ^ 4 * c.θ ≤ 1 / 4 * J := by rw [aux_sym_5952, h_step_36978]; nlinarith
  have hsize : ∀ l, auxDef_11231 n (Y l) ∧ e l * Real.log q ≤ τ l * J ∧
      (B k' : ℝ) * (aux_sym_2211 (Y l) - e l * Real.log q) ≤ J := by
    intro l
    obtain ⟨hfl, h_step_16680, h_step_1806⟩ := h_step_43639 l
    refine ⟨hfl, ?_, (mul_le_mul_of_nonneg_left h_step_1806 (Nat.cast_nonneg _)).trans hlq.2⟩
    rcases l with l | j | x | ⟨f, ψ, _ | _⟩
    · rw [(h_step_55096 l).2]
      show ((c.w l * i : ℕ) : ℝ) * Real.log q ≤ c.w l * t * J
      rw [mul_assoc (c.w l : ℝ), htJ, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg _)
    · show _ ≤ (if j = 1 then t else 1 / 4) * J
      split_ifs with hj
      · subst hj; rw [h_step_29685, htJ]; exact hi1
      · exact h_step_16680.trans h_step_39318
    · exact h_step_16680.trans h_step_39318
    · rw [(h_step_32276 f ψ).1]
      show ((N f ψ * i : ℕ) : ℝ) * Real.log q ≤ (N f ψ : ℝ) * t * J
      rw [mul_assoc (N f ψ : ℝ), htJ, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg _)
    · exact h_step_16680.trans h_step_39318
  have aux_sym_7773 : ∀ j, AuxNs5151.AuxNs2886 (mvpolyFinsetSumDef_13 c.ρ c.Λ c.μ c.use j) ((2 * Fintype.card Φ + 3) * 2 ^ k) :=
    AuxNs5151.card_of_mvpoly_finset_lem_3 k _ _ _ _
      (fun i' m => by obtain ⟨⟨D, hD⟩, -⟩ := c.rel i'; exact_mod_cast hD.2.1 m)
      (fun f m => by exact_mod_cast (c.lead f).1.2.1 m)
      (fun f ψ hψ m => by exact_mod_cast (c.term f ψ hψ).1.2.1 m)
  have h_step_28045 : ∀ j, (mvpolyFinsetSumDef_13 c.ρ c.Λ c.μ c.use j).totalDegree ≤ k + 3 :=
    AuxNs5151.mvpoly_le_of_finset_lem k _ _ _ _
      (fun i' => by obtain ⟨⟨D, hD⟩, -⟩ := c.rel i'; exact hD.1)
      (fun f => (c.lead f).1.1) (fun f ψ hψ => (c.term f ψ hψ).1.1)
  have h_step_26573 : k + 3 ≤ k' := by simp only [hk', aux_sym_5667]; nlinarith
  have h_step_45845 : (4 : ℝ) * k ≤ 1000 * (k : ℝ) ^ 4 := by nlinarith
  have h_step_26619 : ∀ j, AuxNs296 k' (B k') J (mvpolyFinsetSumDef_13 c.ρ c.Λ c.μ c.use j) := fun j => by
    refine ⟨(h_step_28045 j).trans h_step_26573, fun m => ?_⟩
    have hb : |(mvpolyFinsetSumDef_13 c.ρ c.Λ c.μ c.use j).coeff m| ≤ (((2 * k + 3) * 2 ^ k : ℕ) : ℤ) :=
      (aux_sym_7773 j m).trans (by exact_mod_cast Nat.mul_le_mul_right _ (by omega))
    have aux_sym_2101 := (AuxNs5151.log_le_lem_758 (Nat.succ_le_of_lt (by positivity)) hb).trans
      (AuxNs5151.log_le_lem_220 k aux_sym_9068)
    have h_step_27787 : 0 ≤ aux_sym_5167.aux_sym_17 ((mvpolyFinsetSumDef_13 c.ρ c.Λ c.μ c.use j).coeff m) := by
      unfold aux_sym_5167.aux_sym_17; exact Real.log_nonneg (le_max_left _ _)
    calc (B k' : ℝ) * aux_sym_5167.aux_sym_17 ((mvpolyFinsetSumDef_13 c.ρ c.Λ c.μ c.use j).coeff m) ≤ c.θ * (4 * k) :=
          mul_le_mul h_step_44740 aux_sym_2101 h_step_27787 h_step_54337
      _ ≤ J := by rw [aux_sym_5952, h_step_36978]; nlinarith [mul_le_mul_of_nonneg_left h_step_45845 h_step_54337]
  obtain ⟨p, hp, σ, hpq, h_step_32357, hkp, h_step_12634⟩ := hq' Y e (mvpolyFinsetSumDef_13 c.ρ c.Λ c.μ c.use) hsize
    (fun j => ⟨h_step_26619 j, h_step_37043 j⟩) (fun _ _ => h_step_711)
  obtain ⟨aux_sym_2212, h_step_42409⟩ := (AuxNs5151.witt_of_prime_lem_9 (K := aux_sym_1256.aux_sym_7932 p) hq hpq).exists_right_inv
  let z' : Ext ι Φ Ψ → AuxNs265 p := fun l => aux_sym_2212 ^ e l * σ (Y l)
  have h_step_34876 : ∀ l, z' l = aux_sym_2212 ^ e l * σ (Y l) := fun _ => rfl
  have hz' : ∀ l, (q : AuxNs265 p) ^ e l * z' l = σ (Y l) := fun l => by
    rw [h_step_34876, ← mul_assoc, ← mul_pow, h_step_42409, one_pow, one_mul]
  have hK := h_step_12634 z' hz'
  have h_step_24183 : IsUnit aux_sym_2212 := ⟨⟨aux_sym_2212, q, by rw [mul_comm]; exact h_step_42409, h_step_42409⟩, rfl⟩
  have hσ' : IsUnit (σ M0 * σ H.M * σ Θ * σ H.U) := by simpa only [hM', map_mul] using h_step_32357
  have h_step_33370 : IsUnit (σ M0) :=
    isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hσ'))
  have h_step_48280 : IsUnit (σ H.M) :=
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hσ'))
  have h_step_40464 : IsUnit (σ Θ) := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hσ')
  have hkk' : k < k' := by simp only [hk', aux_sym_5667]; nlinarith
  have h_step_4305 : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by
    have := c.size.2.1; have := (c.lead f).1.2.2.2; linarith
  have h_step_2499 : ∀ f, 10 * k ^ 3 - c.E - c.lam f + c.lam f = 10 * k ^ 3 - c.E := fun f =>
    Nat.sub_add_cancel (Nat.le_sub_of_add_le (by linarith [h_step_4305 f]))
  have h_step_6416 : ∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤
      (((10 * k ^ 3 : ℕ) : ℝ) - c.E - c.lam f + c.mu f ψ) * t := by
    intro f ψ
    show (N f ψ : ℝ) * t ≤ _
    refine mul_le_mul_of_nonneg_right ?_ aux_sym_9449
    have hm : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) ≤ c.mu f ψ := by exact_mod_cast min_le_left _ _
    show ((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.sub_sub, Nat.cast_sub (h_step_4305 f), Nat.cast_add]
    linarith
  have h_step_34731 : τ (.inr (.inl 1)) = t := by
    show (if (1 : Fin 4) = 1 then t else 1 / 4) = t
    rw [if_pos rfl]
  refine ⟨p, hp, σ, aux_sym_2212 ^ i, h_step_24183.pow i, h_step_33370, hkk'.trans hkp, ?_⟩
  intro P hP
  obtain ⟨R, h_step_36432, h_step_8248⟩ := h_step_22260 p n k k' (10 * k ^ 3) c.E ι κ Φ Ψ c.w c.ρ c.Λ c.lam c.μ c.mu c.use τ t P hn
    h_step_26573 aux_sym_9449 (fun l => rfl) h_step_34731 h_step_6416 hP.1 hP.2
  have h0 := hK _ h_step_36432
  set aux_sym_5578 : ι → AuxNs265 p := fun l => (aux_sym_2212 ^ i) ^ c.w l * σ (c.z l) with h_step_45611
  have h_step_21779 : (fun l => z' (.inl l)) = aux_sym_5578 := funext fun l => by
    show aux_sym_2212 ^ e (.inl l) * σ (Y (.inl l)) = (aux_sym_2212 ^ i) ^ c.w l * σ (c.z l)
    rw [(h_step_55096 l).1, (h_step_55096 l).2, ← pow_mul, mul_comm (c.w l) i]
  obtain ⟨hb1, -, h_step_52102, h_step_34045⟩ := h_step_41450 p n k ι κ c.ρ aux_sym_5578 hn
  obtain ⟨hB1, -, -, -⟩ := h_step_41450 p n k (Ext ι Φ Ψ) κ (fun j => rename Sum.inl (c.ρ j)) z' hn
  have aux_sym_9549 : ∀ R' : AuxNs1114 p n ι, ev (aux_sym_1256.aux_sym_7932 p) (fun _ => n) z' (aux_sym_383 p n R') =
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) aux_sym_5578 R' := fun R' => by rw [h_step_34045, h_step_21779]
  have hw : ∀ (f : MvPolynomial ι ℤ) (D : ℕ), f.IsWeightedHomogeneous c.w D →
      aeval aux_sym_5578 f = (aux_sym_2212 ^ i) ^ D * σ (aeval c.z f) := fun f D hf => by
    rw [AuxNs5151.aeval_of_mvpoly_lem_11]
    exact AuxNs5151.aeval_eq_of_mvpoly_lem_46 c.w (aux_sym_2212 ^ i) (fun l => σ (c.z l)) f D hf
  have h_step_22640 : ∀ j, aeval aux_sym_5578 (c.ρ j) = 0 := fun j => by
    obtain ⟨⟨D, hD⟩, hz⟩ := c.rel j
    rw [hw _ D hD.2.2.1, hz, map_zero, mul_zero]
  have h_step_53302 : ∀ f, ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) aux_sym_5578 (aux_sym_9980 p n (c.Λ f)) =
      ((aux_sym_2212 ^ i) ^ c.lam f * σ (aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) := fun f => by
    rw [hb1, hw _ _ (c.lead f).1.2.2.1]
  have h_step_23268 : ∀ f, ∀ ψ ∈ c.use f, ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) aux_sym_5578 (aux_sym_9980 p n (c.μ f ψ)) =
      ((aux_sym_2212 ^ i) ^ c.mu f ψ * σ (aeval c.z (c.μ f ψ))).coeff 0 ^ p ^ (n - 1) := fun f ψ hψ => by
    rw [hb1, hw _ _ (c.term f ψ hψ).1.2.2.1]
  have hrel : ∀ f, ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) aux_sym_5578 (aux_sym_9980 p n (c.Λ f)) *
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) aux_sym_5578 P = ∑ ψ ∈ c.use f,
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) aux_sym_5578 (aux_sym_9980 p n (c.μ f ψ)) *
          ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) aux_sym_5578 (R f ψ) := fun f => by
    have := h_step_52102 h_step_22640 _ (h_step_8248 f)
    rw [map_sub, sub_eq_zero, map_mul, map_sum] at this
    simpa only [map_mul] using this
  rw [map_mul, map_sum] at h0
  simp only [map_sum, map_mul, hB1, aeval_X, aux_sym_9549] at h0
  have h_step_33273 : IsUnit (z' (.inr (.inl 1))) := by rw [h_step_34876, h_step_9368]; exact (h_step_24183.pow _).mul h_step_48280
  have hsum : ∑ f, ∑ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) *
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) aux_sym_5578 (R f ψ) = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (pow_ne_zero _ (aux_sym_5167.aux_sym_10058.AuxNs781.AuxNs4888.coeff_ne_zero_of_witt_lem h_step_33273))
    · exact h
  have h_step_12338 : ∀ f, ∑ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) *
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) aux_sym_5578 (R f ψ) = (aux_sym_2212 ^ ((10 * k ^ 3 - c.E) * i) *
        σ (H.y f * aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) * ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) aux_sym_5578 P := by
    intro f
    have hsplit : ∀ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) =
        (aux_sym_2212 ^ ((10 * k ^ 3 - c.E - c.lam f) * i) * σ (H.y f)).coeff 0 ^ p ^ (n - 1) *
          ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) aux_sym_5578 (aux_sym_9980 p n (c.μ f ψ)) := by
      intro ψ hψ
      rw [h_step_23268 f ψ hψ, ← mul_pow, ← WittVector.mul_coeff_zero, h_step_34876, (h_step_32276 f ψ).1, (h_step_32276 f ψ).2 hψ,
        min_eq_left (c.term f ψ hψ).1.2.2.2, add_mul, pow_add, ← pow_mul, map_mul, mul_comm (c.mu f ψ) i]
      congr 2
      ring
    have heq : aux_sym_2212 ^ ((10 * k ^ 3 - c.E) * i) = aux_sym_2212 ^ ((10 * k ^ 3 - c.E - c.lam f) * i) * (aux_sym_2212 ^ i) ^ c.lam f := by
      rw [← pow_mul, ← pow_add, mul_comm i, ← add_mul, h_step_2499 f]
    rw [Finset.sum_congr rfl fun ψ hψ => by rw [hsplit ψ hψ, mul_assoc], ← Finset.mul_sum, ← hrel f, h_step_53302 f,
      ← mul_assoc, ← mul_pow, ← WittVector.mul_coeff_zero, heq, map_mul]
    congr 3
    ring
  rw [Finset.sum_congr rfl fun f _ => h_step_12338 f, ← Finset.sum_mul] at hsum
  have h_step_34589 : ∑ f, (aux_sym_2212 ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) =
      ((aux_sym_2212 ^ ((10 * k ^ 3 - c.E) * i) * σ Θ).coeff 0) ^ p ^ (n - 1) := by
    rw [hΘ, map_sum, Finset.mul_sum]
    rw [show ((∑ f, aux_sym_2212 ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0) =
      ∑ f, (aux_sym_2212 ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0 from
        map_sum (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p)) _ _]
    rw [sum_pow_char_pow]
  rw [h_step_34589] at hsum
  rcases mul_eq_zero.mp hsum with h | h
  · exact absurd h (pow_ne_zero _ (aux_sym_5167.aux_sym_10058.AuxNs781.AuxNs4888.coeff_ne_zero_of_witt_lem ((h_step_24183.pow _).mul h_step_40464)))
  · exact h

end aux_sym_5167.Flat
