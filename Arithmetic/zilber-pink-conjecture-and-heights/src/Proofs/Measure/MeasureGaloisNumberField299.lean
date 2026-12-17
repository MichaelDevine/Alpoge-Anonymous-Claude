module
public import Proofs.Measure.MeasureGaloisNumberField320
public import Proofs.Measure.MeasureGaloisNumberField310
public import Proofs.Measure.MeasureGaloisNumberField381
public import Proofs.General.AuxLeLemmas176
public import Proofs.General.AuxLemmas1444
public import Proofs.General.LogLe73
public import Proofs.Measure.MeasureGaloisNumberField327
public import Proofs.General.ExpLogSqrtLe3
public import Proofs.General.AuxLeLemmas187

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.AuxNs3445

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem of_nnreal_lem_482 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : Unit → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.AuxNs346 ω S n a β q B e) (hB : B ≤ B')
    (he : e ≤ e') : w.AuxNs346 ω S n a β q B' e' := fun X hX => (h X hX).mono hB he

private theorem of_nnreal_lem_378 {w : AuxNs1686 L} {ω : AuxNs26} {S₁ S : ℝ} {n : ℕ} {a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : Unit → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.AuxNs346 ω S₁ n a β q B e) (h₁ : 1 ≤ S₁)
    (h₂ : S₁ ≤ S) : w.AuxNs346 ω S n a β q B e := fun X hX => AuxNs1686.AuxNs3528.aux_sym_226 h₁ h₂ (h X hX)

theorem aux_lem_22505 (h : logSqrtDef_2 L) : expLogDef_3 L := by
  obtain ⟨c, hc⟩ := h
  refine ⟨3000 * (c + 1) ^ 2 + 60000, ?_⟩
  intro w ω β S G T lo hi Y n j q _ hreg h_step_45000 hT hTS h_step_12496 h_step_55190 hj hjn hlo hX hlh hY hΛ hq h_step_38262
  set C : ℕ := 3000 * (c + 1) ^ 2 + 60000 with h_step_29206
  have hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C := le_rfl
  clear_value C
  have aux_sym_9197 : 1 ≤ C := by omega
  have h_step_43568 : c ≤ C := by
    have : c + 1 ≤ (c + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have h_step_54627 : (0 : ℝ) < lo := by linarith
  have hhi : (1 : ℝ) ≤ hi := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h_step_53920 : (Fintype.card w.D : ℝ) ≤ T := w.fld_2853.aux_sym_2988.trans h_step_45000
  have h_step_52855 : ∀ x : ℝ, 0 ≤ x → x ≤ T ^ 12 → (Fintype.card w.D : ℝ) * x ≤ T ^ 24 := fun x hx0 hx =>
    calc (Fintype.card w.D : ℝ) * x ≤ T * T ^ 12 := mul_le_mul h_step_53920 hx hx0 aux_sym_4786.le
      _ = T ^ 13 := by ring
      _ ≤ T ^ 24 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_49661 : w.aux_sym_9065 ^ 10 ≤ T ^ 24 :=
    (pow_le_pow_left₀ (by linarith [w.fld_2853.hundred]) h_step_45000 10).trans (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
  have h_step_4401 : w.aux_sym_9065 ≤ T ^ 2 := h_step_45000.trans (le_self_pow₀ aux_sym_9572 (by norm_num))
  obtain ⟨h_step_20556, h_step_29166, h_step_27748, h_step_2988, h_step_44299⟩ := aux_le_lem_450 aux_sym_9197 hS hhi (hj.trans hjn) h_step_55190 hY hq h_step_38262
  have h_step_23378 : (j : ℝ) ≤ T := le_trans (by exact_mod_cast hjn) h_step_29166
  obtain ⟨h_step_5785, h_step_53884, h_step_28964, h_step_52592, h_step_36512, h_step_16513, h_step_15909, h12⟩ := log_le_lem_575 hC hT h_step_20556 hTS hhi h_step_44299 hS
  have h_step_49076 : w.AuxNs6363 ω (T ^ 24) ((hi * (T ^ 24) ^ (c + 20)) ^ 3) :=
    ⟨⟨h_step_5785, h_step_53884, h_step_28964, h_step_52592.trans hΛ⟩, hreg.2.1, h_step_49661⟩
  obtain ⟨aux_sym_5204, aux_sym_4104, h_step_27390, h_step_54661, h_step_27993, aux_sym_7719⟩ := aux_le_lem_2067 hT h_step_23378
  set N : ℕ := (4 * j + 2) ^ 3 with h_step_50861
  set B : ℕ := ⌈300 * (N : ℝ) * T ^ 3⌉₊ with h_step_18648
  set n' : ℕ := 2 * B + 5 with h_step_52835
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hsq : Real.sqrt (T ^ 24) = T ^ 12 := by
    rw [show T ^ 24 = (T ^ 12) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have h_step_55854 : (n' : ℝ) ≤ Real.sqrt (T ^ 24) := hsq ▸ h_step_27390.trans (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
  have h_step_11155 : (N : ℝ) ≤ Real.sqrt (T ^ 24) := hsq ▸ aux_sym_5204.trans (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
  have h_step_18999 : w.AuxNs1736 ω Y ((T ^ 24) ^ c)⁻¹ := AuxNs1686.AuxNs1736.mono w (by
    apply inv_anti₀ (by positivity)
    calc (T ^ 24) ^ c ≤ S ^ c := pow_le_pow_left₀ (by positivity) h_step_36512 c
      _ ≤ S ^ C := pow_le_pow_right₀ (by linarith) h_step_43568) h_step_12496
  have h_step_25022 : (n : ℝ) * (S ^ C)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    calc (n : ℝ) ≤ T := h_step_29166
      _ ≤ T ^ C := le_self_pow₀ aux_sym_9572 (by omega)
      _ ≤ S := hTS
      _ ≤ S ^ C := le_self_pow₀ (by linarith) (by omega)
  have hP : ∀ P ∈ ω.S, (P : ℝ) ≤ 2 * Y ∧ (P : ℝ) ^ n ≤ 3 * (Y : ℝ) ^ n := fun P hP =>
    aux_le_lem_5277 (hj.trans hjn) (by positivity) (by positivity) h_step_25022 (by positivity) (h_step_12496.1 P hP).2
  have h_step_40752 : 1 ≤ Y := by exact_mod_cast (by linarith : (1 : ℝ) ≤ Y)
  set s : ℕ := ⌈T ^ 24⌉₊ with h_step_2211
  have hs0 : 0 < s := Nat.ceil_pos.mpr (by positivity)
  have h_step_1447 : T ^ 24 ≤ (s : ℝ) := Nat.le_ceil _
  set q₀ : ℕ := max q (8 * (2 * Y) ^ n') * s ^ 20 with h_step_56010
  set q₁ : ℕ := q₀ * s ^ 40 with h_step_23356
  have h_step_31928 : 0 < q₀ :=
    Nat.mul_pos (lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos (by omega) _)) (le_max_right _ _)) (pow_pos hs0 _)
  have h_step_38559 : 0 < q₁ := Nat.mul_pos h_step_31928 (pow_pos hs0 _)
  have : NeZero q₀ := ⟨h_step_31928.ne'⟩
  have : NeZero q₁ := ⟨h_step_38559.ne'⟩
  have h_step_2728 : (q₀ : ℝ) = max (q : ℝ) (8 * (2 * Y) ^ n') * (s : ℝ) ^ 20 := by
    simp only [h_step_56010]; push_cast; rfl
  have h_step_37686 : (q₁ : ℝ) = (q₀ : ℝ) * (s : ℝ) ^ 40 := by simp only [h_step_23356]; push_cast; rfl
  have h_step_14672 : Real.log q₁ ≤ T ^ 12 := log_le_lem_143 hT h_step_38262 (by linarith) h_step_27748 h_step_27390
  have h_step_52033 : (q₀ : ℝ) ≤ q₁ := by
    rw [h_step_37686]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hs0))
  have h_step_40633 : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * (T ^ 24) ^ 20 ≤ q₀ := by
    intro P hP'
    rw [h_step_2728]
    calc 8 * (P : ℝ) ^ n' * (T ^ 24) ^ 20 ≤ 8 * (2 * Y) ^ n' * (s : ℝ) ^ 20 := by
          gcongr; exact (hP P hP').1
      _ ≤ max (q : ℝ) (8 * (2 * Y) ^ n') * (s : ℝ) ^ 20 := by gcongr; exact le_max_right _ _
  have h_step_13234 : w.AuxNs2627 ω (T ^ 24) n (fun _ : Unit => q) := by
    intro _
    refine ⟨?_, fun P hP' => ?_⟩
    · have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      exact h_step_52855 _ (Real.log_natCast_nonneg q)
        (((Real.log_le_iff_le_exp aux_sym_2439).mpr h_step_38262).trans (le_self_pow₀ aux_sym_9572 (by norm_num)))
    · calc 4 * (P : ℝ) ^ n * (T ^ 24) ^ 20 ≤ 4 * (3 * (Y : ℝ) ^ n) * (T ^ 24) ^ 20 := by
            gcongr; exact (hP P hP').2
        _ = (Y : ℝ) ^ n * (12 * (T ^ 24) ^ 20) := by ring
        _ ≤ (Y : ℝ) ^ n * (hi * S) ^ C := by gcongr
        _ ≤ q := hq
  have h_step_12537 : w.AuxNs2627 ω (T ^ 24) n' (fun _ : Unit => q₀) := fun _ =>
    ⟨h_step_52855 _ (Real.log_natCast_nonneg q₀)
      ((Real.log_le_log (by exact_mod_cast h_step_31928) h_step_52033).trans h_step_14672), fun P hP' => le_trans (by gcongr; norm_num) (h_step_40633 P hP')⟩
  have h_step_21293 : w.AuxNs2627 ω (T ^ 24) n' (fun _ : Unit => q₁) := fun _ =>
    ⟨h_step_52855 _ (Real.log_natCast_nonneg q₁) h_step_14672, fun P hP' => ((h_step_12537 ()).2 P hP').trans h_step_52033⟩
  have h_step_33720 : (q : ℝ) * (T ^ 24) ^ 20 ≤ q₀ := by
    rw [h_step_2728]; gcongr; exact le_max_left _ _
  have h_step_32838 : (q₀ : ℝ) * (⌈T ^ 24⌉₊ : ℝ) ^ 40 ≤ q₁ := h_step_37686.symm.le
  have h_step_44003 : Real.log Y ≤ T ^ 2 := by
    calc Real.log Y ≤ Real.log (2 * Y) := Real.log_le_log (by positivity) (by linarith)
      _ ≤ T := h_step_27748
      _ ≤ T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have hL2 : (2 : ℝ) ≤ T ^ 2 := (by linarith : (2 : ℝ) ≤ T).trans (le_self_pow₀ aux_sym_9572 (by norm_num))
  have h_step_6099 : 2 * B + 5 ≤ n' := h_step_52835.ge
  have one : ∀ (lam : ℝ) (k : ℕ), 0 < lam → 1 ≤ k → (T ^ 24) ^ c ≤ k → ((k : ℝ) * T ^ 24) ^ c ≤ lam / k →
      lam ^ c ≤ Y → lam ≤ hi * (T ^ 24) ^ (c + 2) →
      w.AuxNs346 ω (T ^ 24) n' (fun _ (_ : Unit) => aux_sym_338 (aux_sym_7357.aux_sym_5421 (lam / k) lam) (1 / (2 * (B : ℝ))) N)
        β (fun _ : Unit => q₁) (N * (hi * (T ^ 24) ^ (c + 2)) * T ^ 12 * (T ^ 2) ^ c) (10 * N / T ^ 24) := by
    intro lam k aux_sym_6910 hk aux_sym_6640 aux_sym_969 aux_sym_2961 aux_sym_7560
    have h_step_27671 : lam ^ 3 ≤ (hi * (T ^ 24) ^ (c + 20)) ^ 3 := by
      gcongr
      exact aux_sym_7560.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by linarith))
    have h_step_51110 := hc w ω β (T ^ 24) ((hi * (T ^ 24) ^ (c + 20)) ^ 3) (T ^ 2) (T ^ 12) lam Y n' B N k q₁ h_step_49076 h_step_4401 h_step_18999
      hL2 h_step_15909 h_step_16513 h_step_44003 aux_sym_4104 h_step_6099 h_step_55854 h_step_11155 aux_sym_6640 aux_sym_969 aux_sym_2961 h_step_27671 h_step_21293 (one_le_pow₀ aux_sym_9572) h_step_14672 hsq.ge
    have heq : auxDef_1231 k lam = aux_sym_7357.aux_sym_5421 (lam / k) lam :=
      funext fun μ => (aux_sym_7357.aux_eq_lem_16629 aux_sym_6910 (by omega) μ).symm
    rw [heq] at h_step_51110
    exact of_nnreal_lem_482 h_step_51110 (by gcongr) le_rfl
  set m : ℕ := ⌈(T ^ 24) ^ c⌉₊ with h_step_20199
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have h_step_36727 : (1 : ℝ) ≤ (T ^ 24) ^ c := one_le_pow₀ (by linarith)
  have h_step_35070 : ∀ x : ℝ, x ≤ 8 * T ^ 5 * hi → x ≤ 66 * hi * (T ^ 24) ^ (c + 1) := by
    intro x hx
    have h5 : T ^ 5 ≤ (T ^ 24) ^ (c + 1) :=
      (pow_le_pow_right₀ aux_sym_9572 (by norm_num : 5 ≤ 24)).trans (le_self_pow₀ (by linarith) (by omega))
    calc x ≤ 8 * T ^ 5 * hi := hx
      _ = hi * (8 * T ^ 5) := by ring
      _ ≤ hi * (66 * (T ^ 24) ^ (c + 1)) := by gcongr; linarith
      _ = 66 * hi * (T ^ 24) ^ (c + 1) := by ring
  have aux_sym_6640 : ∀ k : ℕ, (T ^ 24) ^ c ≤ k → 1 ≤ k := fun k hk => by exact_mod_cast h_step_36727.trans hk
  have hlH : lo ≤ 8 * N * hi := hlh.le.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  have h_step_28734 : 8 * (N : ℝ) * hi ≤ 8 * T ^ 5 * hi := by gcongr
  obtain ⟨h_step_6656, h_step_43708, h_step_2822⟩ := aux_le_lem_1877 (c := c) hT h_step_54627 hlH h_step_28734
  obtain ⟨h_step_29017, h_step_2424, h_step_17610⟩ := aux_le_lem_8067 hC hT h_step_36512 hlo hlh hX hY (by positivity) h_step_43708 h_step_2822 (h_step_35070 _ h_step_28734)
  have h_step_5067 := one _ _ (by positivity) (aux_sym_6640 _ h_step_6656) h_step_6656 h_step_29017 h_step_2424 h_step_17610
  have hH := aux_sym_7357.aux_le_lem_8805 h_step_54627 (by positivity : (0 : ℝ) < 8 * N * hi) hm1 rfl
  have h_step_50655 : lo ≤ 2 * hi := by linarith
  have h_step_24542 : 2 * hi ≤ 8 * T ^ 5 * hi := by
    have : (1 : ℝ) ≤ T ^ 5 := one_le_pow₀ aux_sym_9572
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  obtain ⟨aux_sym_8118, aux_sym_3777, h_step_832⟩ := aux_le_lem_1877 (c := c) hT h_step_54627 h_step_50655 h_step_24542
  obtain ⟨h_step_40038, h_step_26946, h_step_15796⟩ := aux_le_lem_8067 hC hT h_step_36512 hlo hlh hX hY (by positivity) aux_sym_3777 h_step_832 (h_step_35070 _ h_step_24542)
  have h_step_7080 := one _ _ (by positivity) (aux_sym_6640 _ aux_sym_8118) aux_sym_8118 h_step_40038 h_step_26946 h_step_15796
  have hU := aux_sym_7357.aux_le_lem_8805 h_step_54627 (by positivity : (0 : ℝ) < 2 * hi) hm1 rfl
  obtain ⟨aux_sym_9303, h_step_27117, aux_sym_7299, aux_sym_2854, aux_sym_3885⟩ := aux_le_lem_4974 (c := c) hT h_step_54627 hlh
  set h_step_24209 : ℕ := 8 * ⌈hi / lo⌉₊ * m + 1 with h_step_2227
  have h_step_42883 : (h_step_24209 : ℝ) ≠ 0 := by positivity
  have hLc := aux_sym_7357.aux_le_lem_8295 h_step_54627 hlh aux_sym_9303
  set h_step_53533 : ℝ := 2 * lo * (1 - 1 / (h_step_24209 : ℝ)) with h_step_12759
  have h_step_14728 : (h_step_24209 : ℝ) * h_step_53533 / h_step_24209 = h_step_53533 := mul_div_cancel_left₀ _ h_step_42883
  have h_step_44441 : lo / (4 * (T ^ 24) ^ c) ≤ (h_step_24209 : ℝ) * h_step_53533 / h_step_24209 := by
    rw [h_step_14728]; exact (div_le_self h_step_54627.le (by linarith)).trans aux_sym_2854
  obtain ⟨h_step_18879, h_step_4401, h_step_54946⟩ := aux_le_lem_8067 hC hT h_step_36512 hlo hlh hX hY (hLc.1.trans hLc.2.1) aux_sym_7299 h_step_44441 aux_sym_3885
  have hLr := one _ _ (hLc.1.trans hLc.2.1) (aux_sym_6640 _ h_step_27117) h_step_27117 h_step_18879 h_step_4401 h_step_54946
  rw [h_step_14728] at hLr
  have aux_sym_6647 : ∀ {t lam : ℝ}, 0 < t → t ≤ lam → ∀ i, n' ≤ i → ∀ μ,
      aux_sym_338 (aux_sym_7357.aux_sym_5421 t lam) (1 / (2 * (B : ℝ))) N i μ = 0 := by
    intro t lam ht aux_sym_3877 i hi μ
    show (AuxNs5789.aux_sym_338 (aux_sym_7357.aux_sym_5421 t lam μ) (1 / (2 * (B : ℝ))) N i).toNNReal = 0
    rw [AuxNs5789.aux_eq_zero_lem_238 (aux_sym_7357.aux_le_lem_1594 ht aux_sym_3877 μ) (by omega : 1 ≤ B) N (by omega : B ≤ i)]
    simp
  have aux_sym_2075 : ∀ {lam : ℝ} {k : ℕ}, 0 < lam → 1 ≤ k → lam / k ≤ lam := fun hl hk =>
    div_le_self hl.le (by exact_mod_cast hk)
  have hz : ∀ i, n' ≤ i → ∀ μ, aux_sym_338 (aux_sym_7357.aux_sym_5421 (8 * N * hi / _) (8 * N * hi)) (1 / (2 * (B : ℝ))) N i μ = 0 ∧
      aux_sym_338 (aux_sym_7357.aux_sym_5421 (2 * hi / _) (2 * hi)) (1 / (2 * (B : ℝ))) N i μ = 0 ∧
      aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 (h_step_24209 * h_step_53533)) (1 / (2 * (B : ℝ))) N i μ = 0 := fun i hi μ =>
    ⟨aux_sym_6647 hH.1 (aux_sym_2075 (by positivity) (aux_sym_6640 _ h_step_6656)) i hi μ, aux_sym_6647 hU.1 (aux_sym_2075 (by positivity) (aux_sym_6640 _ aux_sym_8118)) i hi μ,
      aux_sym_6647 hLc.1 hLc.2.1.le i hi μ⟩
  obtain ⟨hfG, h_step_48527, hf1, hfe⟩ := aux_le_lem_7952 (N := N) hC hT hhi aux_sym_5204 h_step_23378
  have hde : (0 : ℝ) < 1 / (12 * T ^ 3) := by positivity
  have h_step_35206 : 1 / (12 * T ^ 3) ≤ (1 : ℝ) / 10 := by
    have : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ aux_sym_9572
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h_step_8435 := w.sqrt_lem_4 h_step_49076 hj hjn h_step_54661 h_step_54627 hlh hde h_step_35206 h_step_27993 (by positivity) aux_sym_7719
    ⟨hH.1, hH.2, le_rfl⟩ ⟨hU.1, hU.2, rfl⟩ hLc hz h_step_21293 h_step_12537 h_step_13234 h_step_32838 h_step_33720 h_step_40633 (by positivity) hfG
    (by positivity) hf1 h_step_5067 h_step_7080 hLr
  exact of_nnreal_lem_482 (of_nnreal_lem_378 h_step_8435 (by linarith) h_step_36512) h_step_48527 hfe

end aux_sym_9833.Field.AuxNs305
