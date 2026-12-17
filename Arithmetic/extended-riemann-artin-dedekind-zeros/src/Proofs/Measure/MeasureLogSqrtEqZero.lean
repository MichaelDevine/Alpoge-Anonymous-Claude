module
public import Proofs.Measure.MeasureLogSqrt5
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Topology.FilterExpLogLe15
public import Proofs.General.ExpLogSqrtLe17

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs4777
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

set_option maxHeartbeats 800000 in
theorem log_card_eq_zero_lem : ∀ (C₃ c₂ : ℝ) (cG cS : ℕ), logSqrtCardDef (max C₃ 0) c₂ cG →
    ∀ (CP ϑ A' aux_sym_905 h₀ : ℝ) (aux_sym_5078 : ℕ), 0 < ϑ → 12 ≤ aux_sym_905 → 2 * A' + 60 ≤ h₀ →
    1000 * (⌈A'⌉₊ + ⌈aux_sym_905⌉₊ + cG + cS + 20) ≤ aux_sym_5078 → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : AuxNs1686) (sc : AuxStruct286) (h : ℝ), sc.n = n → x ^ aux_sym_5078 ≤ sc.T → 0 < Real.log sc.Y →
      Real.log sc.T ≤ Real.log sc.Y → Real.log sc.Y ≤ B * Real.log x → logDef_103 w sc h η cS →
    ∀ (m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (f : Λ → ℤ → ℕ) (G e₀ side : ℕ),
      m ≤ n → AuxNs6111 η f → (∀ ℓ k, f ℓ k ≤ m) → (Fintype.card Λ : ℝ) ≤ x ^ aux_sym_905 →
      4 * c₂ / Real.log 2 * Real.log n ≤ G → (G : ℝ) ≤ 2 * (4 * c₂ / Real.log 2) * Real.log n + 2 →
      (e₀ : ℝ) ≤ CP * n * Real.log n →
      (m + 1) * Real.log 5 + ((cG + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (n : ℝ) * Real.log x ^ 3 / Real.log 2 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 / Real.log 2 →
      aux_sym_6649 cG ((n : ℝ) ^ 4) sc h η (Fintype.card Λ * (m + 1)) →
      auxDef_14228 w sc h η m f (fun s => e₀ + (G + 1) * s) (CP * n ^ 2 * Real.log n) n (sc.T ^ (-(3 / 4 : ℝ)))
        ((n : ℝ) ^ (-(4 * c₂))) (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3) (x ^ (-(A' + 1))) →
      ∃ E ρ o ε U δ : ℝ, 0 ≤ E ∧ E ≤ max CP 0 * n ^ 2 * Real.log n + 1 ∧ E ≤ (n : ℝ) ^ 3 ∧ ρ ≤ x ^ aux_sym_905 ∧
        sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U ∧ ε ≤ (n : ℝ) ^ (-C₃) ∧ o ≤ sc.T ^ (-(7 / 10 : ℝ)) ∧ δ ≤ x ^ (-A') ∧
        auxDef_14228 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ := by
  intro C₃ c₂ cG cS hG CP ϑ A' aux_sym_905 h₀ aux_sym_5078 aux_sym_4395 aux_sym_10452 hh₀ h_step_36346 B
  obtain ⟨x₁, hx₁⟩ := ExpLogNs16.log_sqrt_le_lem_16 CP ϑ aux_sym_905 A' h₀ B cG cS aux_sym_5078 aux_sym_4395 aux_sym_10452 hh₀ h_step_36346
  obtain ⟨x₂, hx₂⟩ := FilterExpNs6.aux_le_lem_7412 c₂ CP ϑ aux_sym_4395
  refine ⟨max x₁ x₂, ?_⟩
  intro x hx η hη h_step_49168 n hxn hnx w sc h hn hT h_step_33655 hTY h_step_49671 hSup m Λ _ _ _ f G e₀ side hmn hW hfm hcard aux_sym_4939 aux_sym_7803 he₀
    hz hs1 aux_sym_4074 h_step_31412 h_step_37007
  obtain ⟨hx1, h_step_13788, hn1, h_step_40561, h_step_256, hb, hc, hB, hcs, aux_sym_4786, h5, ho, he, aux_sym_8118, aux_sym_3777, h_step_832, hUT, hM, hρ, h_step_49727, hδ⟩ :=
    hx₁ x (le_trans (le_max_left _ _) hx) n hxn hnx sc.T hT
  have aux_sym_3024 := hx₂ x (le_trans (le_max_right _ _) hx) n hxn hnx m G e₀ hmn aux_sym_7803 he₀
  have aux_sym_1930 : (0 : ℝ) ≤ n := by linarith
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_18308 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_step_10141 : 0 ≤ Real.log sc.T := le_trans (Real.log_nonneg (by norm_num)) h5
  have h_step_20083 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have h_step_5984 : 0 ≤ Real.log sc.Y := h_step_33655.le
  have h_step_40189 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h_step_28176 : Real.log n ≤ Real.log x := Real.log_le_log (by linarith) h_step_40561
  have aux_sym_8602 : 0 ≤ h := le_trans (pow_nonneg aux_sym_4786.le _) h_step_31412.aux_sym_10381
  have h_step_43390 : (n : ℝ) * Real.log x ^ 2 ≤ side := by
    refine le_trans ?_ hs1
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ aux_sym_1930
    refine le_trans (pow_le_pow_right₀ h_step_13788 (by norm_num : 2 ≤ 3)) ?_
    exact le_div_self (by positivity) aux_sym_7560 h_step_18308
  have h_step_31052 : ((e₀ + (G + 1) * m : ℕ) : ℝ) ≤ side := le_trans aux_sym_3024 h_step_43390
  have h_step_662 : e₀ + (G + 1) * m ≤ side := by exact_mod_cast h_step_31052
  have hsn : (side : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc (side : ℝ) ≤ 2 * n * Real.log x ^ 3 / Real.log 2 := aux_sym_4074
      _ = n * (2 * Real.log x ^ 3 / Real.log 2) := by ring
      _ ≤ n * n := mul_le_mul_of_nonneg_left hb aux_sym_1930
      _ = (n : ℝ) ^ 2 := by ring
  have h_step_28532 : ∀ s, ((if s = 0 then e₀ else side : ℕ) : ℝ) ≤ side := by
    intro s
    split_ifs
    · exact le_trans (by exact_mod_cast Nat.le_add_right e₀ ((G + 1) * m)) h_step_31052
    · exact le_rfl
  obtain ⟨E₁, h_step_20940⟩ : ∃ E₁ : ℝ, E₁ = max CP 0 * n ^ 2 * Real.log n := ⟨_, rfl⟩
  have h_step_39827 : 0 ≤ E₁ := by rw [h_step_20940]; exact mul_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _)) h_step_40189
  have hq : max CP 0 * Real.log n ≤ n - 1 := by
    have := mul_le_mul_of_nonneg_left h_step_28176 (le_max_right CP 0); linarith
  have h_step_2949 : E₁ ≤ (n : ℝ) ^ 2 * (n - 1) := by
    rw [h_step_20940]; have := mul_le_mul_of_nonneg_left hq (sq_nonneg (n : ℝ)); linarith
  have h_step_36865 : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hn1 (by norm_num)
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have h_step_29335 : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos (by linarith) 4
  have hinv : 1 / (n : ℝ) ^ 4 ≤ 1 := by rw [div_le_one h_step_29335]; exact one_le_pow₀ hn1
  have hD : logCardSumDef_2 h η m f (fun s => e₀ + (G + 1) * s) (CP * n ^ 2 * Real.log n) ≤
      logCardSumDef_2 h η m f (fun s => e₀ + (G + 1) * s) E₁ := by
    have hE : CP * n ^ 2 * Real.log n ≤ E₁ := by
      rw [h_step_20940]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) h_step_40189
    simp only [logCardSumDef_2]
    have := mul_le_mul_of_nonneg_left hE (mul_nonneg aux_sym_8602 (Nat.cast_nonneg (Fintype.card (Λ × Fin (m + 1)))))
    linarith
  obtain ⟨S, hS⟩ := h_step_37007
  obtain ⟨S₁, hS₁⟩ := AuxStruct23.mono hD le_rfl le_rfl le_rfl S
  have h_step_40959 : aux_sym_7357.AuxNs6750 sc (nnrealDef_224 h η m f) S₁.y (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3)
      (x ^ (-(A' + 1))) := by rw [hS₁]; exact hS
  have a1 : m ≤ sc.n := by rw [hn]; exact hmn
  have aux_sym_6438 : ∀ s ≤ m, (fun s => e₀ + (G + 1) * s) s ≤ (fun s => if s = 0 then e₀ else side) s := by
    intro s hs
    dsimp only
    split_ifs with h0
    · subst h0; simp
    · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (G + 1) hs) e₀) h_step_662
  have aux_sym_6135 : (fun s => if s = 0 then e₀ else side) 0 = (fun s => e₀ + (G + 1) * s) 0 := by simp
  have aux_sym_1912 : ((n : ℝ) ^ 4) ^ c₂ ≤ (2 : ℝ) ^ G := by
    have hnpos : (0 : ℝ) < n := by linarith
    have h' : 4 * c₂ * Real.log n ≤ G * Real.log 2 := by
      rw [← div_le_iff₀ aux_sym_7560, ← div_mul_eq_mul_div]; exact aux_sym_4939
    rw [← Real.rpow_natCast_mul aux_sym_1930, ← Real.rpow_natCast (2 : ℝ) G, Real.rpow_def_of_pos hnpos,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have a7 : ∀ s < m, (fun s => e₀ + (G + 1) * s) s + G + 1 ≤ (fun s => e₀ + (G + 1) * s) (s + 1) := by
    intro s _
    exact le_of_eq (by ring)
  have aux_sym_10581 : ((m : ℝ) + 1) * Real.log 5 + cG * Real.log sc.T ≤
      ((((fun s => e₀ + (G + 1) * s) 0 : ℕ) : ℝ) - 1) * Real.log 2 := by
    dsimp only
    simp only [mul_zero, add_zero]
    push_cast at hz
    linarith [mul_nonneg (Nat.cast_nonneg cS : (0 : ℝ) ≤ cS) h_step_10141]
  have aux_sym_6807 : ∀ s ≤ m, (m : ℝ) ^ 2 * (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) ≤ (n : ℝ) ^ 4 := by
    intro s _
    calc (m : ℝ) ^ 2 * (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hmn' 2) ((h_step_28532 s).trans hsn) (Nat.cast_nonneg _)
            (sq_nonneg _)
      _ = (n : ℝ) ^ 4 := by ring
  have h_step_28555 : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ hn1 (by norm_num)
  have h_step_1329 : E₁ ≤ (n : ℝ) ^ 4 := by
    have := mul_le_mul_of_nonneg_left (show (n : ℝ) - 1 ≤ (n : ℝ) ^ 2 by linarith) (sq_nonneg (n : ℝ))
    linarith
  have h_step_6252 : (n : ℝ) ^ (-(4 * c₂)) ≤ ((n : ℝ) ^ 4) ^ (-c₂) := by
    rw [← Real.rpow_natCast_mul aux_sym_1930]; push_cast; exact le_of_eq (by congr 1; ring)
  have h_step_31891 : 0 ≤ sc.T ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_11512 : ∀ s ≤ m, Real.log ((2 : ℝ) ^ (fun s => if s = 0 then e₀ else side) s) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    intro s _
    rw [Real.log_pow]
    calc (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) * Real.log 2 ≤ side * Real.log 2 :=
          mul_le_mul_of_nonneg_right (h_step_28532 s) aux_sym_7560.le
      _ ≤ 2 * n * Real.log x ^ 3 / Real.log 2 * Real.log 2 := mul_le_mul_of_nonneg_right aux_sym_4074 aux_sym_7560.le
      _ = 2 * n * Real.log x ^ 3 := div_mul_cancel₀ _ aux_sym_7560.ne'
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := he
  have h_step_41667 : ∀ s ≤ m, (m : ℝ) * Real.log 5 + cS * Real.log sc.T + cG * Real.log sc.T + Real.log 2 ≤
      Real.log ((2 : ℝ) ^ (fun s => e₀ + (G + 1) * s) s) := by
    intro s _
    rw [Real.log_pow]
    have h1 : (e₀ : ℝ) ≤ (((fun s => e₀ + (G + 1) * s) s : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 aux_sym_7560.le
    push_cast at hz
    linarith
  have h_step_16117 : 2 * sc.n * Real.log sc.Y + cG * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    rw [hn]
    have aux_sym_4071 : (cG : ℝ) ≤ n := by linarith [(Nat.cast_nonneg cS : (0 : ℝ) ≤ cS)]
    have := mul_le_mul aux_sym_4071 hTY h_step_10141 aux_sym_1930
    linarith
  have h_step_29079 : Real.log sc.Y ≤ (n : ℝ) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith : (0 : ℝ) ≤ Real.log x)
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ hn1 (by norm_num)
    linarith
  have h_step_41790 : 3 * sc.n * Real.log sc.Y ≤ 3 * (n : ℝ) ^ 4 := by
    rw [hn]
    have := mul_le_mul_of_nonneg_left h_step_29079 aux_sym_1930
    have aux_sym_755 : (n : ℝ) * (n : ℝ) ^ 3 = (n : ℝ) ^ 4 := by ring
    linarith
  have h_step_2729 : 0 ≤ x ^ (-(A' + 1)) := Real.rpow_nonneg (by linarith) _
  have h_step_48503 : 0 ≤ (m : ℝ) * Real.log 5 + cS * Real.log sc.T :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) h_step_20083) (mul_nonneg (Nat.cast_nonneg _) h_step_10141)
  have h_step_177 : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    rw [hn]
    have p1 : (m : ℝ) * Real.log 5 ≤ n * Real.log sc.Y := mul_le_mul hmn' (h5.trans hTY) h_step_20083 aux_sym_1930
    have p2 : (cS : ℝ) * Real.log sc.T ≤ n * Real.log sc.Y :=
      mul_le_mul (by linarith [(Nat.cast_nonneg cG : (0 : ℝ) ≤ cG)]) hTY h_step_10141 aux_sym_1930
    have aux_sym_838 : 0 ≤ (n : ℝ) * Real.log sc.Y := mul_nonneg aux_sym_1930 h_step_5984
    linarith
  have h_step_4028 : AuxNs2680 w sc h η m 0 (logDef_54 η) (3 * sc.n * Real.log sc.Y)
      (sc.T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log sc.T) ((m : ℝ) * Real.log 5 + cS * Real.log sc.T) := by
    refine hSup m a1 _ _ ?_ hUT
    rw [hn]
    have aux_sym_1323 : (cS : ℝ) * Real.log sc.T ≤ cS * Real.log sc.Y := mul_le_mul_of_nonneg_left hTY (Nat.cast_nonneg _)
    have aux_sym_1492 : ((cS : ℝ) + 2) * Real.log sc.Y ≤ 2 * n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg cG : (0 : ℝ) ≤ cG)]) h_step_5984
    linarith
  have h_step_9276 : (Fintype.card Λ * (m + 1) : ℝ) * (4 * (n : ℝ) ^ 4) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hM
    have hxa : 0 ≤ x ^ aux_sym_905 := Real.rpow_nonneg (by linarith) _
    refine mul_le_mul_of_nonneg_right (mul_le_mul hcard (by linarith) (by positivity) hxa) (by positivity)
  have key := hG ((n : ℝ) ^ 4) h_step_256 w sc h η m Λ f (fun s => e₀ + (G + 1) * s) (fun s => if s = 0 then e₀ else side)
    G E₁ n (sc.T ^ (-(3 / 4 : ℝ))) ((n : ℝ) ^ (-(4 * c₂))) (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3)
    (x ^ (-(A' + 1))) ((m : ℝ) * Real.log 5 + cS * Real.log sc.T) a1 hW hfm aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 aux_sym_10581 aux_sym_6807 h_step_28555 h_step_39827 h_step_1329 h_step_6252 h_step_31891
    ho h_step_11512 h_step_41667 h_step_16117 h_step_41790 aux_sym_8118 h_step_2729 aux_sym_3777 h_step_48503 h_step_177 h_step_4028 h_step_31412 h_step_9276 S₁
  obtain ⟨S', hS'⟩ := key
  refine ⟨E₁ + 1 / (n : ℝ) ^ 4, ((n : ℝ) ^ 4) ^ 3, 2 * sc.T ^ (-(3 / 4 : ℝ)) + sc.T⁻¹, ((n : ℝ) ^ 4) ^ (-(max C₃ 0)),
    sc.T ^ (1 / 1000 : ℝ) / 3 - ((n : ℝ) ^ 4) ^ 3,
    2 * x ^ (-(A' + 1)) + ((n : ℝ) ^ 4) ^ 6 * (sc.T ^ (-(3 / 4 : ℝ)) + o₁ sc + Real.sqrt η),
    add_nonneg h_step_39827 (by positivity), ?_, ?_, hρ, ?_, ?_, h_step_49727, hδ η hη h_step_49168, S', hS' h_step_40959⟩
  · rw [h_step_20940] at h_step_39827 ⊢; linarith
  · linarith
  · linarith
  · rw [← Real.rpow_natCast_mul aux_sym_1930]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith [le_max_left C₃ 0, le_max_right C₃ 0])

theorem log_le_lem_397 : ∀ (c₂ CP ϑ : ℝ), 0 < ϑ → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m G e₀ : ℕ, m ≤ n →
      (G : ℝ) ≤ 2 * (4 * c₂ / Real.log 2) * Real.log n + 2 → (e₀ : ℝ) ≤ CP * n * Real.log n →
      ((e₀ + (G + 1) * m : ℕ) : ℝ) ≤ n * Real.log x ^ 2 :=
  fun c₂ CP ϑ aux_sym_4395 => FilterExpNs6.aux_le_lem_7412 c₂ CP ϑ aux_sym_4395

end aux_sym_10207.AuxNs4777
