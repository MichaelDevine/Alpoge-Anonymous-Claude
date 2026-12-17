module

public import Proofs.General.Nnreal33
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.NnrealCard5
public import Proofs.Measure.MeasurePrimeExpLe2
public import Proofs.Measure.MeasureZmodExpMem
public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureZmodDist52

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1388

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259

open Classical

open aux_sym_10207.AuxNs259.AuxNs1388.NnrealCardNs

set_option maxHeartbeats 800000 in
theorem aux_eq_zero_lem_553 (hH : expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N : ℕ) (E ρ o ε U δ : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → sc.n = n → LogStruct c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → r < m → m ≤ n → AuxNs6111 η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ E → N * logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U →
    U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    auxDef_14228 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ s : AuxStruct23 w sc h η (fun α => aux_sym_2427.aux_decl_583 (aux_sym_2046 f α)) (fun _ : AuxNs5398 m r Λ ⊕ auxDef_13032 m r Λ => 2 ^ side)
        (logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) (Θ ^ 2)
        (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + aux_sym_7357.aux_decl_302 sc 5),
      aux_sym_7357.AuxNs6750 sc (fun α => (aux_sym_2427.aux_decl_583 (aux_sym_2046 f α)).aux_sym_3831 h η) s.y (3 * sc.n * Real.log sc.Y)
        (U - 10 * Real.log sc.T) (2 * δ + aux_sym_7357.aux_decl_302 sc 5) := by
  obtain ⟨h_step_47002, h_step_399⟩ := aux_sym_5838.exp_log_le_lem_124 hH
  refine ⟨max h_step_47002 20, fun ce hce => ?_⟩
  obtain ⟨cS, h_step_13127⟩ := h_step_399 ce (le_trans (le_max_left _ _) hce)
  clear h_step_399
  have h_step_12304 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  refine ⟨max cS (3000 + 2000 * (30 + 20000 * (cS + 30))), fun c hc => ?_⟩
  have aux_sym_7610 : 3000 + 2000 * (30 + 20000 * (cS + 30)) ≤ c := le_trans (le_max_right _ _) hc
  have h_step_18985 : cS ≤ c := le_trans (le_max_left _ _) hc
  have h_step_55273 : 2000 * (30 + 20000 * (cS + 30)) ≤ c := le_trans (Nat.le_add_left _ _) aux_sym_7610
  have h_step_38224 : 3000 ≤ c := le_trans (Nat.le_add_right _ _) aux_sym_7610
  clear hc aux_sym_7610
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N E ρ o ε U δ h_step_55044 _hn h_step_49494 h_step_38721 hrm h_step_886 h_step_25336 hfm hN h_step_38920
    he₀ h_step_51285 h_step_15175 h_step_25340 h_step_45093 hD hρ hε0 h_step_10357 h_step_36457 h_step_3471 hδ aux_sym_8118 aux_sym_3777 h_step_37007
  obtain ⟨S, hA⟩ := h_step_37007
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_10141 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have hΘ : (100 : ℝ) ≤ Θ := h_step_49494.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_41210 : Θ ^ c ≤ sc.T := h_step_49494.pow_le
  have aux_sym_7601 : Θ ≤ sc.T := (le_self_pow₀ h_step_36657 (ne_of_gt (lt_of_lt_of_le (by norm_num) h_step_38224))).trans h_step_41210
  have h_step_13744 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_step_36657 (le_trans (by norm_num) h_step_38224)).trans h_step_41210
  have h_step_36546 : ∀ k : ℕ, k ≤ c → (100 : ℝ) ^ k ≤ sc.T := fun k hk =>
    ((pow_le_pow_left₀ (by norm_num) hΘ k).trans (pow_le_pow_right₀ h_step_36657 hk)).trans h_step_41210
  have h_step_5649 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (by norm_num) (h_step_36546 5 (le_trans (by norm_num) h_step_38224))
  have h_step_44386 : (2 : ℝ) ^ 20 ≤ sc.T := le_trans (by norm_num) (h_step_36546 5 (le_trans (by norm_num) h_step_38224))
  have h_step_962 : (10 : ℝ) ^ 5000 ≤ sc.T := by
    have h5 := h_step_36546 2500 (le_trans (by norm_num) h_step_38224)
    rwa [show (100 : ℝ) ^ 2500 = 10 ^ 5000 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]] at h5
  have hh : sc.T ^ 9 ≤ h := (pow_le_pow_right₀ aux_sym_9572 (le_trans (by norm_num) h_step_38224)).trans h_step_55044.fld_2143
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans hh
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ h_step_36657) hN
  have h_step_14382 : (N : ℝ) ≤ sc.T := by
    refine h_step_38920.trans ?_
    calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_35424 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  obtain ⟨hKu, h_step_32386⟩ := aux_le_lem_924 (K := 30 + 20000 * (cS + 30)) hΘ h_step_41210 h_step_55273 (le_trans (by norm_num) (Nat.le_add_right 30 _))
  clear h_step_55273
  have hK' : 30 + 20000 * ((cS : ℝ) + 30) ≤ sc.T ^ (1 / 2000 : ℝ) := by exact_mod_cast hKu
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 2000 : ℝ) := ⟨_, rfl⟩
  rw [← hu] at hK' h_step_32386
  have hu1 : (1 : ℝ) ≤ u := h_step_36657.trans h_step_32386
  have hu0 : (0 : ℝ) < u := by linarith
  have hu2 : sc.T ^ (1 / 1000 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h_step_8625 : Real.log sc.T ≤ 2000 * u := by
    have e : Real.log u = 1 / 2000 * Real.log sc.T := by rw [hu, Real.log_rpow aux_sym_4786]
    have := Real.log_le_sub_one_of_pos hu0
    linarith
  have h_step_73 : 2 * u ^ 2 ≤ sc.T := by
    have e : u ^ 2000 = sc.T := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
      norm_num
    calc 2 * u ^ 2 ≤ u ^ 1998 * u ^ 2 := by
          gcongr
          exact (show (2 : ℝ) ≤ u by linarith).trans (le_self_pow₀ hu1 (by norm_num))
      _ = u ^ 2000 := by rw [← pow_add]
      _ = sc.T := e
  have h_step_55190 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := h_step_49494.aux_sym_4386
  have hW : 3 * Θ + ((cS : ℝ) + 30) * Real.log sc.T ≤ U := by
    have h1 : ((cS : ℝ) + 30) * Real.log sc.T ≤ ((cS : ℝ) + 30) * (2000 * u) :=
      mul_le_mul_of_nonneg_left h_step_8625 (by linarith)
    have h2 : u * (30 + 20000 * ((cS : ℝ) + 30)) ≤ u * u := mul_le_mul_of_nonneg_left hK' hu0.le
    rw [hu2] at aux_sym_8118
    linarith
  have hUT : U ≤ sc.T / 4 := by
    rw [hu2] at aux_sym_3777
    linarith
  have h_step_50137 : aux_sym_7357.auxDef_12108 sc := by
    unfold aux_sym_7357.auxDef_12108
    refine ⟨h_step_962, ?_, ?_⟩
    · rw [hu2]
      linarith [h_step_55190, h_step_32386, mul_le_mul_of_nonneg_left hu1 hu0.le]
    · rw [h_step_55044.aux_sym_3761]
      have e : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
        rw [Real.rpow_neg aux_sym_4786.le]
        norm_cast
      rw [e]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 h_step_12304)
  clear h_step_962
  have hSup := h_step_13127 c h_step_18985 B x w sc h η 0 0 0
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) h_step_55044 h_step_50137 h_step_49494.aux_sym_10092
    (by linarith [h_step_49494.aux_sym_6187]) le_rfl
    (by simp only [Int.cast_zero, sub_self, zero_mul, Real.exp_zero]; norm_num)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; exact aux_sym_9572)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact h_step_55044.fld_2017)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero]; exact aux_sym_9572)
    (by simp only [sub_self, Int.cast_zero]; exact aux_sym_4786.le) (Nat.zero_le _) le_rfl le_rfl
  clear h_step_13127
  have aux_sym_6647 : ∀ b : Λ, auxDef_4878 m f (auxDef_9915 hrm (Sum.inr b)) = fun _ _ => 0 := by
    intro b
    funext j k
    simp only [auxDef_4878, aux_sym_2427.aux_decl_583, auxDef_13315, auxDef_9915, Equiv.coe_fn_mk, Sum.elim_inr, Fin.val_zero]
    have h0 : f b k - m = 0 := Nat.sub_eq_zero_of_le (hfm b k)
    simp [h0]
  have h_step_1921 : ∀ b : Λ, (auxDef_4878 m f (auxDef_9915 hrm (Sum.inr b))).AuxNs149 0 0 0 := by
    intro b
    rw [aux_sym_6647 b]
    exact ⟨fun _ _ _ _ => le_rfl, fun _ _ => zero_le_one, fun _ _ _ => rfl, fun _ _ h0 => absurd rfl h0⟩
  have hK := card_eq_lem_29 (Λ := Λ) hrm
  have h_step_25591 : (1 : ℝ) ≤ Fintype.card Λ := by exact_mod_cast Fintype.card_pos (α := Λ)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have h_step_2206 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h_step_10211 : (Fintype.card (AuxNs5398 m r Λ ⊕ auxDef_13032 m r Λ) : ℝ) = Fintype.card Λ * m := by
    rw [hK, Nat.cast_mul]
  have h_step_28292 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) / Fintype.card (AuxNs5398 m r Λ ⊕ auxDef_13032 m r Λ) ≤ 4 := by
    rw [h_step_2206, h_step_10211, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    have := mul_le_mul_of_nonneg_left (show (m : ℝ) + 1 ≤ 4 * m by linarith) (show (0 : ℝ) ≤ Fintype.card Λ by linarith)
    linarith
  have h_step_20054 : Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) / Fintype.card (AuxNs5398 m r Λ ⊕ auxDef_13032 m r Λ)) ≤ 2 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [h_step_28292]⟩
  have h_step_30460 : Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤
      2 * Real.sqrt (Fintype.card (AuxNs5398 m r Λ ⊕ auxDef_13032 m r Λ)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), h_step_2206, h_step_10211]
    have := mul_le_mul_of_nonneg_left (show (m : ℝ) + 1 ≤ 4 * m by linarith) (show (0 : ℝ) ≤ Fintype.card Λ by linarith)
    linarith
  have hM : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ Θ := h_step_49494.names
  have h_step_13124 : Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ / 10 :=
    Real.sqrt_le_iff.2 ⟨by linarith, by
      have := mul_le_mul_of_nonneg_left hΘ (show (0 : ℝ) ≤ Θ by linarith)
      linarith⟩
  have h_step_12408 : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ ^ 2 / 10 := by
    have h0 := Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ)
    linarith [mul_nonneg (sub_nonneg.2 hρ) h0, mul_le_mul_of_nonneg_left h_step_13124 (show (0 : ℝ) ≤ Θ by linarith)]
  have hS0 : (0 : ℝ) < 10 ^ 9 * h * sc.T ^ 8 := by positivity
  have h_step_44833 : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ aux_sym_9572
  have h_step_49971 : 10 ^ 9 * h * sc.T ^ 8 ≤ (h * sc.T) ^ 9 := by
    have h1 : 10 ^ 9 * h * sc.T ^ 8 ≤ h * sc.T ^ 9 := by
      have : (0 : ℝ) ≤ h * sc.T ^ 8 := by positivity
      linarith [mul_nonneg this (sub_nonneg.2 h_step_5649)]
    have h2 : h * sc.T ^ 9 ≤ h ^ 9 * sc.T ^ 9 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_23650 (by norm_num)) (by positivity)
    rw [mul_pow]
    linarith
  have h_step_17128 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have h_step_37094 : (1 : ℝ) ≤ h * sc.T ^ 8 := one_le_mul_of_one_le_of_one_le h_step_23650 h_step_44833
  have h_step_4520 : AuxNs207.AuxStruct74 (10 ^ 9 * h * sc.T ^ 8) sc.T (1 / sc.T) := by
    refine ⟨by linarith, h_step_5649, ?_, ?_, le_rfl, by rw [div_le_one aux_sym_4786]; exact aux_sym_9572, ⟨sc.ω, ?_⟩⟩
    · have : sc.T ≤ sc.T ^ 8 := le_self_pow₀ aux_sym_9572 (by norm_num)
      linarith [mul_nonneg (show (0 : ℝ) ≤ 10 ^ 9 * h - 1 by linarith) (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)]
    · linarith [mul_nonneg (show (0 : ℝ) ≤ 10 ^ 9 * h - 1 by linarith) (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)]
    · calc (10 ^ 9 * h * sc.T ^ 8) ^ 140 ≤ ((h * sc.T) ^ 9) ^ 140 := pow_le_pow_left₀ hS0.le h_step_49971 140
        _ = (h * sc.T) ^ 1260 := by rw [← pow_mul]
        _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_step_17128 (le_trans (by norm_num) h_step_38224)
        _ ≤ sc.ω.Λ := h_step_55044.fld_1990
  have h_step_8808 : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ sc.T := by
    have h_step_42554 : Θ ^ 2 / 10 ≤ sc.T := (div_le_self (sq_nonneg Θ) (by norm_num)).trans h_step_13744
    exact h_step_12408.trans h_step_42554
  have h_step_51985 : (logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E) ≤ h * sc.T := by
    by_cases h0 : (logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E) ≤ 0
    · linarith
    · push_neg at h0
      linarith [mul_le_mul_of_nonneg_right hN1 h0.le]
  have h_step_19628 : (logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E) ≤ 10 ^ 9 * h * sc.T ^ 8 / 10 ^ 9 := by
    have e : 10 ^ 9 * h * sc.T ^ 8 / 10 ^ 9 = h * sc.T ^ 8 := by ring
    rw [e]
    have : sc.T ≤ sc.T ^ 8 := le_self_pow₀ aux_sym_9572 (by norm_num)
    linarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ h by linarith)]
  have h_step_7159 : sc.T ^ 6 * Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ h / N := by
    have hl : Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ 9 * Θ := by
      calc Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ Real.log ((h * sc.T) ^ 9) := Real.log_le_log hS0 h_step_49971
        _ = 9 * Real.log (h * sc.T) := by rw [Real.log_pow]; norm_num
        _ ≤ 9 * Θ := by linarith [h_step_49494.hT]
    have h_step_256 : 9 * Θ ≤ sc.T ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right ((by norm_num : (9 : ℝ) ≤ 100).trans sc.aux_sym_5686) aux_sym_4786.le]
    have aux_sym_6804 : (0 : ℝ) < N := by linarith
    rw [le_div_iff₀ aux_sym_6804]
    calc sc.T ^ 6 * Real.log (10 ^ 9 * h * sc.T ^ 8) * N ≤ sc.T ^ 6 * (9 * Θ) * sc.T :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) h_step_14382 (by linarith)
            (mul_nonneg (by positivity) (by linarith))
      _ ≤ sc.T ^ 6 * sc.T ^ 2 * sc.T := by gcongr
      _ = sc.T ^ 9 := by ring
      _ ≤ h := hh
  have aux_sym_2439 : ∀ b : Λ, aux_sym_7643 m (fun s => if s = 0 then e₀ else side) (auxDef_9915 hrm (Sum.inr b)) = 2 ^ e₀ := by
    intro b
    simp [aux_sym_7643, auxDef_9915]
  have h_step_7959 : ∀ b : Λ,
      Real.log (aux_sym_7643 m (fun s => if s = 0 then e₀ else side) (auxDef_9915 hrm (Sum.inr b)) : ℝ) ≤ Θ := by
    intro b
    rw [aux_sym_2439 b]
    push_cast
    rw [Real.log_pow]
    have : (e₀ : ℝ) ≤ side := by exact_mod_cast he₀
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [mul_le_mul_of_nonneg_right this h2]
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast h_step_49494.fld_2754
  have h_step_16543 : max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) +
      30 * Real.log sc.T ≤ U := by
    have hb : ((sc.n : ℝ) + 2) * Real.log sc.Y ≤ 2 * Θ := by
      rcases le_total 0 (Real.log sc.Y) with hY | hY
      · linarith [mul_le_mul_of_nonneg_right hn2 hY]
      · linarith [mul_le_mul_of_nonneg_left hY (show (0 : ℝ) ≤ (sc.n : ℝ) + 2 by linarith)]
    have : max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) ≤
        U - 30 * Real.log sc.T :=
      max_le (by linarith [mul_nonneg h_step_35424 h_step_10141]) (by linarith [mul_nonneg h_step_35424 h_step_10141])
    linarith
  have hQ : ∀ b : Λ, ∃ Q : ℕ, 0 < Q ∧
      (aux_sym_7643 m (fun s => if s = 0 then e₀ else side) (auxDef_9915 hrm (Sum.inr b)) : ℝ) * sc.T ^ 10 ≤ Q ∧
      max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) ≤
        Real.log Q ∧ Real.log Q ≤ U := fun b =>
    aux_sym_5838.log_le_lem_127 (Nat.one_le_iff_ne_zero.2 (NeZero.ne _)) sc.aux_sym_5686
      (by linarith [h_step_7959 b, hW, mul_nonneg h_step_35424 h_step_10141]) h_step_16543
  choose Q₀ h_step_17208 hQq h_step_18382 h_step_7095 using hQ
  haveI : ∀ b, NeZero (Q₀ b) := fun b => ⟨(h_step_17208 b).ne'⟩
  have J₀ : ∀ b : Λ, w.AuxNs3805 sc (Q₀ b) (nnrealDef_224 h η m f (auxDef_9915 hrm (Sum.inr b))) := fun b =>
    ((hSup _ (h_step_1921 b)).1 (Q₀ b) ((le_max_right _ _).trans (h_step_18382 b)) ((h_step_7095 b).trans hUT)).some
  have hA' := aux_sym_7357.card_of_zmod_log_lem_5 (e := (auxDef_9915 hrm).symm) S.y hQq
    (fun b => ⟨(le_max_left _ _).trans (h_step_18382 b), h_step_7095 b⟩) J₀ hA
  rw [← aux_sym_5838.aux_eq_lem_15971] at hA'
  have h_step_1806 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_49142 : aux_sym_7357.AuxNs6750 sc (fun i => nnrealDef_224 h η m f (auxDef_9915 hrm (Sum.inl i))) (aux_sym_5838.auxDef_7435 (auxDef_9915 hrm) S.y)
      (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (2 * δ + aux_sym_7357.aux_decl_302 sc 5) := by
    intro Q _ hQ' hQl J
    obtain ⟨hb, hd⟩ := hA' Q hQ' (fun α => ⟨(hQl α).1, (hQl α).2.trans (by linarith)⟩) J
    refine ⟨hb, fun A X h_step_34477 => (hd A X h_step_34477).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))⟩
    linarith [mul_le_mul_of_nonneg_left h_step_20054 hδ]
  have aux_sym_8683 : AuxNs207.AuxNs243 (aux_sym_5838.auxDef_7435 (auxDef_9915 hrm) S.y) (Θ ^ 2) ((logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E) + h / N) (o + sc.T ^ (-(19 / 20 : ℝ))) := by
    have hp := log_lem_6 h_step_4520 h_step_8808 h_step_19628 (aux_lem_9576 (aux_sym_5838.aux_lem_8170 (auxDef_9915 hrm)) S.rat)
    refine aux_lem_32701 hp ?_ ?_ ?_
    · have : 1 / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; exact aux_sym_9572
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 2]
    · gcongr
    · have h2 := aux_le_lem_3839 h_step_44386
      rw [show o + 2 * (1 / sc.T) = o + 2 / sc.T by ring]
      exact add_le_add le_rfl h2
  have h_step_42453 : AuxNs207.aux_sym_7087 (aux_sym_5838.auxDef_7435 (auxDef_9915 hrm) S.y) (AuxStruct302.aux_decl_151 fun a => (S.ζ (auxDef_9915 hrm (Sum.inl a))).toAuxStruct302)
      ((2 * ε + aux_sym_7357.aux_decl_302 sc 5) * Real.sqrt (Fintype.card (AuxNs5398 m r Λ ⊕ auxDef_13032 m r Λ))) := by
    have hn := aux_sym_7087.push (aux_sym_7087.aux_sym_254 (aux_sym_5838.aux_lem_8170 (auxDef_9915 hrm)) S.aux_sym_3679)
    intro X hX
    calc dist ((aux_sym_5838.auxDef_7435 (auxDef_9915 hrm) S.y).Y X)
          ((AuxStruct302.aux_decl_151 fun a => (S.ζ (auxDef_9915 hrm (Sum.inl a))).toAuxStruct302).Y X)
        = dist ((aux_sym_5838.auxDef_7435 (auxDef_9915 hrm) S.y).Y X)
          ((aux_sym_5838.auxDef_7435 (auxDef_9915 hrm) (AuxStruct302.aux_decl_151 fun α => (S.ζ α).toAuxStruct302)).Y X) := by
          rw [aux_sym_5838.eq_of_zmod_lem_100 (auxDef_9915 hrm) _ X hX]
      _ ≤ ε * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) := hn X hX
      _ ≤ (2 * ε + aux_sym_7357.aux_decl_302 sc 5) * Real.sqrt (Fintype.card (AuxNs5398 m r Λ ⊕ auxDef_13032 m r Λ)) := by
          have h1 := mul_le_mul_of_nonneg_left h_step_30460 hε0
          have h2 := mul_nonneg h_step_1806 (Real.sqrt_nonneg (Fintype.card (AuxNs5398 m r Λ ⊕ auxDef_13032 m r Λ) : ℝ))
          linarith
  let s' : AuxStruct23 w sc h η (fun a => auxDef_4878 m f (auxDef_9915 hrm (Sum.inl a)))
      (fun a => aux_sym_7643 m (fun s => if s = 0 then e₀ else side) (auxDef_9915 hrm (Sum.inl a)))
      ((logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E) + h / N) (Θ ^ 2) (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + aux_sym_7357.aux_decl_302 sc 5) :=
    ⟨fun a => S.ζ (auxDef_9915 hrm (Sum.inl a)), fun a => S.good (auxDef_9915 hrm (Sum.inl a)),
      aux_sym_5838.auxDef_7435 (auxDef_9915 hrm) S.y, aux_sym_8683, h_step_42453⟩
  have hP : (fun a : AuxNs5398 m r Λ ⊕ auxDef_13032 m r Λ => auxDef_4878 m f (auxDef_9915 hrm (Sum.inl a))) =
      fun α => aux_sym_2427.aux_decl_583 (aux_sym_2046 f α) := by
    funext a
    rcases a with k | i <;> rfl
  have hq : (fun a : AuxNs5398 m r Λ ⊕ auxDef_13032 m r Λ =>
      aux_sym_7643 m (fun s => if s = 0 then e₀ else side) (auxDef_9915 hrm (Sum.inl a))) = fun _ => 2 ^ side := by
    funext a
    rcases a with ⟨α, hk⟩ | ⟨α, h1, h2⟩
    · have h0 : (α.2 : ℕ) ≠ 0 := by omega
      simp [aux_sym_7643, auxDef_9915, h0]
    · have h0 : (α.2 : ℕ) ≠ 0 := by omega
      simp [aux_sym_7643, auxDef_9915, h0]
  exact aux_exists_lem_17 hP hq s' h_step_49142

end aux_sym_10207.AuxNs259.AuxNs1388
