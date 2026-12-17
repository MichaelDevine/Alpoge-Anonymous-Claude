module
public import Proofs.Measure.MeasureGaloisNumberField355
public import Proofs.Measure.MeasureGaloisNumberField320
public import Proofs.Measure.MeasurableMeasureGalois15
public import Proofs.Measure.MeasureGaloisNumberField366
public import Proofs.Measure.MeasurableMeasureGaloisLe13
public import Proofs.Measure.MeasureGaloisNumberField313
public import Proofs.Measure.MeasureGaloisNumberField327
public import Proofs.General.AuxLemmas1444
public import Proofs.General.LogLe73
public import Proofs.Measure.MeasurableMeasureLogLe7
public import Proofs.General.LogSqrtLe3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem aux_lem_14465 (h : logSqrtDef_12 L) : logSqrtDef_2 L := by
  obtain ⟨c₀, hc₀⟩ := h
  refine ⟨c₀ + 45, ?_⟩
  intro w ω β S G aux_sym_899 z lam Y n B N k q _ hreg aux_sym_10160 h_step_12496 hL2 h_step_8232 h_step_22934 h_step_22339 aux_sym_4104 h_step_6099 hnS h_step_44574 h_step_55572 aux_sym_8910 h_step_5984 h_step_40934 h_step_34073 aux_sym_10234 hqz
    h_step_3067
  have h_step_11378 := hreg.1
  have h_step_4953 : (100 : ℝ) ≤ S := h_step_11378.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have he0 : (0 : ℝ) ≤ 1 / (2 * (B : ℝ)) := by positivity
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · intro X hX
    have h0 : (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_338 (auxDef_1231 k lam) (1 / (2 * (B : ℝ))) 0) = 0 := by
      funext P u
      exact MeasurableMeasureNs4.aux_sym_7464 _ _
    rw [h0]
    exact (w.aux_lem_6942 ω hS0.le n _).mono (by simp) (by simp)
  have h_step_28082 : (1 : ℝ) ≤ S ^ (c₀ + 45) := one_le_pow₀ hS1
  have aux_sym_6640 : (1 : ℝ) ≤ k := h_step_28082.trans h_step_55572
  have aux_sym_6142 : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have h_step_16911 : S ^ (c₀ + 45) ≤ ((k : ℝ) * S) ^ (c₀ + 45) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left hS0.le aux_sym_6640) _
  have ht : S ^ (c₀ + 45) ≤ lam / k := h_step_16911.trans aux_sym_8910
  have h_step_41741 : 0 < lam := by
    by_contra hneg
    push Not at hneg
    have : lam / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg (by linarith)
    linarith [pow_pos hS0 (c₀ + 45)]
  have h_step_18254 : lam / k ≤ lam := div_le_self h_step_41741.le aux_sym_6640
  have h_step_14018 : S ^ (c₀ + 45) ≤ lam := ht.trans h_step_18254
  have h_step_32984 : (1 : ℝ) ≤ lam := h_step_28082.trans h_step_14018
  have h_step_54933 : lam ≤ Y := (le_self_pow₀ h_step_32984 (by omega)).trans h_step_5984
  have h_step_13787 : S ^ (c₀ + 45) ≤ Y := h_step_14018.trans h_step_54933
  have h_step_40752 : (1 : ℝ) ≤ Y := h_step_32984.trans h_step_54933
  have h_step_33655 : (0 : ℝ) < Y := by linarith
  have aux_sym_7550 : (k : ℝ) * (lam / k) = lam := mul_div_cancel₀ lam (by linarith)
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra aux_sym_8036
    rw [Finset.not_nonempty_iff_eq_empty] at aux_sym_8036
    have := ω.aux_sym_7409
    rw [aux_sym_8036, Finset.sum_empty] at this
    norm_num at this
  have hfq : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := (h_step_34073 ()).2
  have h_step_14798 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
  have h_step_43576 : ∀ P ∈ ω.S, (P : ℝ) ^ n ≤ q := by
    intro P hP
    have h1 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
    have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 * S ^ 20 by linarith) h1
    linarith [hfq P hP]
  have aux_sym_1386 : (1 : ℝ) ≤ q := by
    have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.aux_sym_9979 P₀ hP₀
    exact (one_le_pow₀ (by linarith)).trans (h_step_43576 P₀ hP₀)
  have aux_sym_2439 : (0 : ℝ) < q := by linarith
  have h_step_36126 : S ^ 20 ≤ (q : ℝ) := by
    have h1 : (1 : ℝ) ≤ 4 * (P₀ : ℝ) ^ n := by
      have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.aux_sym_9979 P₀ hP₀
      linarith [one_le_pow₀ (show (1 : ℝ) ≤ (P₀ : ℕ) by linarith) (n := n)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ S ^ 20)
    linarith [hfq P₀ hP₀]
  have h_step_19367 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ z := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℕ) := by exact_mod_cast (P.2.pos)
    rw [← Real.log_pow]
    exact (Real.log_le_log (by positivity) (h_step_43576 P hP)).trans hqz
  have h_step_41701 : 20 * Real.log S ≤ z := by
    rw [show (20 : ℝ) * Real.log S = Real.log (S ^ 20) by rw [Real.log_pow]; norm_num]
    exact (Real.log_le_log (by positivity) h_step_36126).trans hqz
  have h_step_5550 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.aux_sym_9979 P₀ hP₀
  have h_step_21756 : 1 ≤ Real.log (P₀ : ℕ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h_step_39578 : 1 ≤ Real.log S := by
    rw [Real.le_log_iff_exp_le hS0]
    linarith [Real.exp_one_lt_d9]
  have h_step_28053 : (Y : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast (AuxNs1686.AuxNs1736.aux_decl_403 w h_step_12496 P₀ hP₀).1.le
  have h_step_8188 : Real.log Y ≤ Real.log (P₀ : ℕ) := Real.log_le_log h_step_33655 h_step_28053
  have h_step_55190 : (n : ℝ) * Real.log Y ≤ z :=
    (mul_le_mul_of_nonneg_left h_step_8188 (Nat.cast_nonneg _)).trans (h_step_19367 P₀ hP₀)
  have hnz : (n : ℝ) ≤ z := by
    have h1 := h_step_19367 P₀ hP₀
    have h2 := mul_le_mul_of_nonneg_left h_step_21756 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have h_step_53358 : 9 ≤ n := by omega
  have h_step_22349 : (9 : ℝ) ≤ n := by exact_mod_cast h_step_53358
  have h_step_52527 : ((c₀ + 45 : ℕ) : ℝ) * Real.log S ≤ Real.log Y := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h_step_13787
  have h_step_7835 : (360 : ℝ) ≤ z := by
    have h_step_31637 : (40 : ℝ) ≤ ((c₀ + 45 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) c₀]
    have h1 := mul_le_mul h_step_31637 h_step_39578 (by norm_num) (by positivity)
    have h2 : (40 : ℝ) ≤ Real.log Y := by linarith
    have h3 := mul_le_mul h_step_22349 h2 (by norm_num) (Nat.cast_nonneg _)
    linarith
  have hsq : (360 : ℝ) ≤ Real.sqrt S := by linarith
  have h_step_53323 : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have h_step_37110 : Real.sqrt S ≤ S := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.sqrt S by linarith) (Real.sqrt_nonneg S)
    linarith
  have h_step_23939 : 360 * Real.sqrt S ≤ S := by
    have := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg S)
    linarith
  have h_step_45306 : Real.log Y ≤ z := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) (Real.log_nonneg h_step_40752)
    linarith
  have h_step_33477 : 2 ≤ Y := by
    have : (2 : ℝ) ≤ Y := le_trans (le_trans (by linarith) (le_self_pow₀ hS1 (show c₀ + 45 ≠ 0 by omega))) h_step_13787
    exact_mod_cast this
  set aux_sym_9563 : ℕ := max q ((2 * Y) ^ (n + 6)) * ⌈S ^ 20⌉₊ with h_step_45970
  have hceil : 1 ≤ ⌈S ^ 20⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have hmax : (2 * Y) ^ (n + 6) ≤ max q ((2 * Y) ^ (n + 6)) := le_max_right _ _
  have hpow2 : 2 ≤ (2 * Y) ^ (n + 6) := by
    calc 2 ≤ 2 * Y := by omega
      _ ≤ (2 * Y) ^ (n + 6) := Nat.le_self_pow (by omega) _
  have h_step_39313 : 2 ≤ aux_sym_9563 := by
    calc 2 ≤ max q ((2 * Y) ^ (n + 6)) := hpow2.trans hmax
      _ ≤ aux_sym_9563 := Nat.le_mul_of_pos_right _ hceil
  have : NeZero (Y * aux_sym_9563) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have h_step_35885 : (2 * Y) ^ (n + 6) ≤ Y * aux_sym_9563 := by
    calc (2 * Y) ^ (n + 6) ≤ max q ((2 * Y) ^ (n + 6)) := hmax
      _ ≤ aux_sym_9563 := Nat.le_mul_of_pos_right _ hceil
      _ ≤ Y * aux_sym_9563 := Nat.le_mul_of_pos_left _ (by omega)
  have h_step_22311 : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * aux_sym_9563 : ℕ) : ℝ) := by exact_mod_cast h_step_35885
  have h_step_12126 : Real.log ((Y * aux_sym_9563 : ℕ) : ℝ) ≤ 7 * z :=
    MeasurableMeasureNs4.log_le_lem_686 hS1 (by omega) (by exact_mod_cast aux_sym_1386) (by omega) hnz h_step_55190 hqz h_step_41701
  have h_step_32051 : (1 : ℝ) ≤ ((Y * aux_sym_9563 : ℕ) : ℝ) := by
    have : 1 ≤ Y * aux_sym_9563 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact_mod_cast this
  have h_step_49308 : 0 ≤ Real.log ((Y * aux_sym_9563 : ℕ) : ℝ) := Real.log_nonneg h_step_32051
  have h_step_52855 : (Fintype.card w.D : ℝ) * Real.log ((Y * aux_sym_9563 : ℕ) : ℝ) ≤ S / 2 :=
    LogSqrtNs5.log_le_lem_699 (Nat.cast_nonneg _) w.fld_2853.aux_sym_2988 w.fld_2853.hundred hreg.2.2 h_step_49308 h_step_12126 h_step_3067
  have h_step_55426 : (q : ℝ) * S ^ 20 ≤ ((Y * aux_sym_9563 : ℕ) : ℝ) := by
    have h1 : (q : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have h2 : S ^ 20 ≤ ((⌈S ^ 20⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h3 : (1 : ℝ) ≤ Y := h_step_40752
    rw [h_step_45970]
    push_cast
    have h4 : (0 : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (q : ℝ) * S ^ 20 ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) * ((⌈S ^ 20⌉₊ : ℕ) : ℝ) :=
          mul_le_mul h1 h2 (by positivity) h4
      _ ≤ (Y : ℝ) * (((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) * ((⌈S ^ 20⌉₊ : ℕ) : ℝ)) :=
          le_mul_of_one_le_left (by positivity) h3
      _ = _ := by push_cast; ring
  have h_step_22484 : w.AuxNs2627 ω S n (fun _ : Unit => Y * aux_sym_9563) := by
    intro _
    refine ⟨by linarith, fun P hP => ?_⟩
    calc 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := hfq P hP
      _ ≤ q * S ^ 20 := le_mul_of_one_le_right aux_sym_2439.le h_step_14798
      _ ≤ _ := h_step_55426
  have hinv : (S ^ (c₀ + 45))⁻¹ ≤ (S ^ c₀)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))
  have h_step_22907 : w.AuxNs1736 ω Y (S ^ c₀)⁻¹ := AuxNs1686.AuxNs1736.mono w hinv h_step_12496
  have h_step_40146 : S ^ c₀ ≤ S ^ (c₀ + 45) := pow_le_pow_right₀ hS1 (by omega)
  have h_step_27601 : (B : ℝ) ≤ n := by exact_mod_cast (show B ≤ n by omega)
  have hBS : (B : ℝ) ≤ S := by linarith
  have h_step_11194 : ((k : ℝ) * (lam / k)) ^ c₀ ≤ Y := by
    rw [aux_sym_7550]; exact (pow_le_pow_right₀ h_step_32984 (by omega)).trans h_step_5984
  have h_step_46359 : S ^ c₀ ≤ (Y : ℝ) := h_step_40146.trans h_step_13787
  obtain ⟨V, hR, h_step_23428⟩ := hc₀ w β ω S G hreg Y n aux_sym_9563 h_step_22907 h_step_22311 h_step_52855 h_step_46359
  have h_step_49494 := h_step_23428 (lam / k) k B B (h_step_40146.trans ht) (h_step_40146.trans h_step_55572) h_step_11194 aux_sym_4104 hBS (by omega)
  have h_step_24571 : (0 : ℝ) < lam / k := lt_of_lt_of_le (by positivity) ht
  have h_step_23577 : Measurable (auxDef_8876 (lam / k) ((k : ℝ) * (lam / k))) := MeasurableMeasureNs4.measurable_lem_64 _ _
  have h_step_33313 : ∀ μ, auxDef_8876 (lam / k) ((k : ℝ) * (lam / k)) μ ≤ 1 := fun μ =>
    MeasurableMeasureNs4.aux_le_lem_6437 (by rw [aux_sym_7550]; exact h_step_41741) μ
  have he1 : 1 / (2 * (B : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (2 : ℝ) ≤ B := by exact_mod_cast aux_sym_4104
    linarith
  have hB1 : 1 ≤ B := by omega
  have h_step_38524 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := fun P hP => (h_step_19367 P hP).trans (h_step_3067.trans h_step_37110)
  have hswap := of_log_lem_17 w (G := G) hreg hR h_step_38524
  have h_step_20195 := of_log_lem_19 w (G := G) hreg hR h_step_38524
  have aux_sym_3331 : (N : ℝ) ≤ Real.sqrt S := h_step_44574
  have h_step_35174 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have aux_sym_9796 : 4 * (N : ℝ) + 2 ≤ S := by linarith
  have hz : ∀ r < N, ∀ i, B ≤ i → ∀ μ, aux_sym_338 (auxDef_8876 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ = 0 := by
    intro r _ i hi μ
    show (AuxNs5789.aux_sym_338 _ _ r i).toNNReal = 0
    rw [AuxNs5789.aux_eq_zero_lem_238 (h_step_33313 μ) hB1 r hi]
    simp
  have h_step_43260 : ∀ r < N, ∀ i μ,
      (aux_sym_338 (auxDef_8876 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ : ℝ) ≤ S - 1 := by
    intro r hr i μ
    have h1 := MeasurableMeasureNs4.aux_le_lem_4545 h_step_33313 he0 r i μ
    have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
    linarith
  have hlip : ∀ r < N, ∀ i μ μ', 0 < μ → 0 < μ' →
      |(aux_sym_338 (auxDef_8876 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ : ℝ) -
        aux_sym_338 (auxDef_8876 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ'| ≤
        S * |Real.log μ - Real.log μ'| := by
    intro r hr i μ μ' hμ hμ'
    have h1 := MeasurableMeasureNs4.log_le_lem_436 (lam := (k : ℝ) * (lam / k)) h_step_24571 (by rw [aux_sym_7550]; exact h_step_18254) he0 r i hμ hμ'
    have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
    have h3 : (r : ℝ) / 2 ≤ S := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
  have h_step_6903 : ∀ r < N, w.AuxNs5212 ω S n
      (fun _ => ![aux_sym_338 (auxDef_8876 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r,
        aux_sym_338 (auxDef_8876 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r]) V := by
    intro r hr
    refine ⟨?_, ?_, fun P hP => ⟨?_, ?_, h_step_38524 P hP, ?_⟩⟩
    · exact fun α => hR.1 α
    · simp; linarith
    · intro α
      fin_cases α <;> exact MeasurableMeasureNs4.of_measurable_lem_21 h_step_23577 h_step_33313 hB1 r (by omega)
    · intro α m μ
      fin_cases α <;> (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [h_step_43260 r hr m μ])
    · obtain ⟨E, hE, -⟩ := hR.2.2.2 P hP
      exact ⟨E, hE⟩
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_step_27451 : 0 ≤ (Fintype.card w.D : ℝ) * Real.log ((Y * aux_sym_9563 : ℕ) : ℝ) := mul_nonneg aux_sym_6653 h_step_49308
  obtain ⟨hc, h_step_12036⟩ : ∃ x : ℝ, x = S ^ 30 + 4 * w.aux_sym_9065 * lam * (40 * Real.sqrt (2 * (Fintype.card w.D : ℝ) *
      Real.log ((Y * aux_sym_9563 : ℕ) : ℝ) + 2) * (1 + Real.log (Real.sqrt (2 * (Fintype.card w.D : ℝ) *
      Real.log ((Y * aux_sym_9563 : ℕ) : ℝ) + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * (Y : ℝ) ^ 2) := ⟨_, rfl⟩
  have hσ1 : 1 ≤ Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * aux_sym_9563 : ℕ) : ℝ) + 2) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_step_23319 : Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * aux_sym_9563 : ℕ) : ℝ) + 2) ≤ S := by
    rw [Real.sqrt_le_iff]
    have := mul_le_mul_of_nonneg_right h_step_4953 hS0.le
    exact ⟨hS0.le, by rw [sq]; linarith⟩
  have h_step_21815 : (100 : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.hundred
  have h_step_35407 : (0 : ℝ) ≤ w.aux_sym_9065 := by linarith
  have aux_sym_8602 : 0 ≤ hc := by
    rw [h_step_12036]
    have h_step_48780 : (1 : ℝ) ≤ (Y : ℝ) ^ 2 := one_le_pow₀ h_step_40752
    have : 0 ≤ Real.log (2 * (Y : ℝ) ^ 2) := Real.log_nonneg (by linarith)
    positivity
  have h_step_51548 : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) h_step_11378.2.1
  have h_step_14537 : S ^ 40 ≤ lam := (pow_le_pow_right₀ hS1 (by omega)).trans h_step_14018
  have h_step_13127 : w.aux_sym_9065 ≤ S := by
    have : w.aux_sym_9065 ≤ w.aux_sym_9065 ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    linarith [hreg.2.2]
  have h_step_8873 : (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * S ^ 5 := by
    rw [h_step_12036]
    exact LogSqrtNs5.aux_sym_33 h_step_35174 h_step_4953 h_step_51548 (by linarith) (by linarith [Real.log_le_sub_one_of_pos hS0])
      h_step_11378.2.2.1 (by linarith) h_step_40752 aux_sym_10234 h_step_3067 h_step_32051 h_step_12126 h_step_14537 aux_sym_6653 w.fld_2853.aux_sym_2988 (by linarith) h_step_13127
  have hHL : (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * aux_sym_899 ^ 5 := by
    rw [h_step_12036]
    exact LogSqrtNs5.aux_sym_33 h_step_35174 h_step_4953 h_step_51548 hL2 h_step_8232 h_step_22934 h_step_22339 h_step_40752 aux_sym_10234 h_step_3067 h_step_32051 h_step_12126 h_step_14537 aux_sym_6653
      w.fld_2853.aux_sym_2988 (by linarith) aux_sym_10160
  have h_step_45717 : (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ G := by
    refine h_step_8873.trans (le_trans ?_ h_step_40934)
    have h_step_55697 : (N : ℝ) * z ≤ S := by
      have := mul_le_mul aux_sym_3331 h_step_3067 (by linarith) (Real.sqrt_nonneg _)
      linarith
    have aux_sym_7560 : 10 ^ 7 * S ^ 6 ≤ lam ^ 2 := by
      have h1 : S ^ 80 ≤ lam ^ 2 := by
        calc S ^ 80 = (S ^ 40) ^ 2 := by ring
          _ ≤ lam ^ 2 := pow_le_pow_left₀ (by positivity) h_step_14537 2
      have h3 : (10 : ℝ) ^ 8 ≤ S ^ 4 := by
        calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
          _ ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) h_step_4953 4
      have h4 : S ^ 4 * S ^ 6 ≤ S ^ 80 := by
        rw [← pow_add]; exact pow_le_pow_right₀ hS1 (by norm_num)
      have h5 := mul_le_mul_of_nonneg_right h3 (pow_pos hS0 6).le
      have aux_sym_10106 := pow_pos hS0 6
      linarith
    calc 10 ^ 7 * (N : ℝ) * lam * z * S ^ 5 = 10 ^ 7 * ((N : ℝ) * z) * lam * S ^ 5 := by ring
      _ ≤ 10 ^ 7 * S * lam * S ^ 5 := by gcongr
      _ = (10 ^ 7 * S ^ 6) * lam := by ring
      _ ≤ lam ^ 2 * lam := by gcongr
      _ = lam ^ 3 := by ring
  have aux_sym_4939 : (N : ℝ) * (hc + S ^ 30) ≤ G := by linarith [pow_pos hS0 30]
  have h_step_12495 : (k : ℝ) * (lam / k) ≤ G := by
    rw [aux_sym_7550]; linarith [le_self_pow₀ h_step_32984 (show 3 ≠ 0 by norm_num)]
  have h_step_38948 : Real.log (((Y ^ 2 : ℕ) : ℝ)) ≤ S := by
    push_cast
    rw [Real.log_pow]
    push_cast
    linarith [Real.sqrt_nonneg S]
  have h_step_25189 : S ^ 4 ≤ lam / k := (pow_le_pow_right₀ hS1 (by omega)).trans ht
  have h_step_35784 : ∀ r < N, ∀ B' e', 0 ≤ B' → B' ≤ G → e' ≤ 4 * r / S →
      w.AuxNs3528 ω S n (fun _ => ![aux_sym_338 (auxDef_8876 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r,
        aux_sym_338 (auxDef_8876 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r]) V B' e' →
      w.AuxNs3528 ω S n (fun _ => ![auxDef_4841 (auxDef_8876 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ)))
          (aux_sym_338 (auxDef_8876 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r),
        auxDef_2225 (1 / (2 * (B : ℝ))) (aux_sym_338 (auxDef_8876 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r)])
        V (B' + hc) (e' + 2 / S) := by
    intro r hr B' e' hB0 h_step_27561 aux_sym_7719 hH
    have h_step_31732 : e' ≤ 3 / 2 := by
      have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
      have : 4 * (r : ℝ) / S ≤ 3 / 2 := by rw [div_le_iff₀ hS0]; linarith
      linarith
    have hst := w.log_of_measurable_nnreal_lem hreg h_step_49494 le_rfl h_step_25189 (by rw [aux_sym_7550]; exact h_step_18254) h_step_12495 hσ1 h_step_23319 h_step_38948 h_step_23577 h_step_33313 he0
      he1 (by omega) (MeasurableMeasureNs4.of_measurable_lem_21 h_step_23577 h_step_33313 hB1 r le_rfl) (h_step_43260 r hr)
      (fun i μ => MeasurableMeasureNs4.aux_le_lem_8003 _ he0 r i μ) (hlip r hr) (h_step_6903 r hr) hB0 h_step_27561 h_step_31732 hH
    refine hst.mono (le_of_eq ?_) le_rfl
    rw [h_step_12036, aux_sym_7550]
    push_cast
    ring
  have h_step_41563 := w.of_measurable_lem_41 hreg h_step_23577 h_step_33313 he0 he1 (by omega) hz aux_sym_9796 aux_sym_8602 aux_sym_4939 hswap h_step_20195 h_step_35784
  have h_step_9603 : AuxNs2219 ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
      aux_sym_338 (auxDef_8876 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) N) := by
    refine ⟨fun P _ => ⟨fun _ => MeasurableMeasureNs4.of_measurable_lem_21 h_step_23577 h_step_33313 hB1 N (by omega), fun _ m μ => ?_⟩, by simp; linarith, h_step_38524⟩
    have h1 := MeasurableMeasureNs4.aux_le_lem_4545 h_step_33313 he0 N m μ
    linarith
  have h_step_45126 := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs346.aux_sym_50 hreg h_step_9603 (by simp; linarith) h_step_22484 h_step_34073 (fun _ => h_step_55426)
    (by linarith) (by rw [div_le_one hS0]; linarith) h_step_41563
  rw [MeasurableMeasureNs4.aux_eq_lem_15751 aux_sym_6142 h_step_41741 he0 N]
  intro X hX
  refine (h_step_45126 X hX).mono ?_ ?_
  · have hLc : (10 : ℝ) ^ 7 ≤ aux_sym_899 ^ (c₀ + 40) := by
      calc (10 : ℝ) ^ 7 ≤ 2 ^ 24 := by norm_num
        _ ≤ 2 ^ (c₀ + 40) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ aux_sym_899 ^ (c₀ + 40) := pow_le_pow_left₀ (by norm_num) hL2 _
    have aux_sym_5406 : aux_sym_899 ^ (c₀ + 45) = aux_sym_899 ^ 5 * aux_sym_899 ^ (c₀ + 40) := by rw [← pow_add]; ring_nf
    have hpos : 0 ≤ (N : ℝ) * lam * z * aux_sym_899 ^ 5 := by positivity
    calc (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * aux_sym_899 ^ 5 := hHL
      _ = (N * lam * z * aux_sym_899 ^ 5) * 10 ^ 7 := by ring
      _ ≤ (N * lam * z * aux_sym_899 ^ 5) * aux_sym_899 ^ (c₀ + 40) := mul_le_mul_of_nonneg_left hLc hpos
      _ = N * lam * z * aux_sym_899 ^ (c₀ + 45) := by rw [aux_sym_5406]; ring
  · rw [← add_div, div_le_div_iff_of_pos_right hS0]
    linarith

end aux_sym_9833.Field.AuxNs305
