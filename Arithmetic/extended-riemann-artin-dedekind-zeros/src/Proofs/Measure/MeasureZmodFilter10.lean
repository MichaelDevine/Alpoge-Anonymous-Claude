module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodFilterLe31
public import Proofs.Measure.MeasurableMeasureZmodNeZero
public import Proofs.Measure.MeasureFilterExpLe
public import Proofs.Measure.MeasurableMeasureZmodEq9
public import Proofs.Measure.MeasureZmodFilter5
public import Proofs.Measure.MeasureMatrixZmodEq16
public import Proofs.Measure.MeasurableMeasureZmod20
public import Proofs.Measure.MeasurableMeasureMatrix12
public import Proofs.Measure.MeasureFilterExp4
public import Proofs.Measure.MeasureZmodPrime150
public import Proofs.Measure.MeasureZmodLogLe12
public import Proofs.Measure.MeasureZmodFilter33
public import Proofs.ZMod.ZmodNnreal9
public import Proofs.Measure.MeasureExpNnreal

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.MeasureZmodNs94
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142

set_option maxHeartbeats 800000 in
theorem order (hTS : AuxNs77.zmodExpLogDef_2) (h_step_8873 : aux_sym_9833.expNnrealDef_4) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ A' c : ℕ,
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c₀ sc g →
    aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → aux_sym_7357.auxDef_12108 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      (sc.ω.AuxNs6603 (Θ ^ (-(A' : ℝ))) fun P =>
        distDef_23 (Θ ^ (-(A' : ℝ))) (zmodDef_54 (w := w) sc.n (aux_sym_305.aux_decl_837 r k (aux_sym_305.aux_sym_3755 r (r - k) k (finsetSumDef_115 g f))) P)
          (fun E => aux_sym_10693 sc.n ϖ (r - k) k g f P (zmodDef_229 k (r - k) E))) →
      sc.ω.AuxNs6603 (Θ ^ (-(A : ℝ))) fun P =>
        distDef_23 (Θ ^ (-(A : ℝ))) (zmodDef_54 (w := w) sc.n (aux_sym_305.aux_decl_837 r k (aux_sym_305.aux_sym_3755 r (r - k) k (finsetSumDef_115 g f))) P)
          (aux_sym_10693 sc.n ϖ r 0 g f P) := by
  obtain ⟨cS, aux_sym_10652⟩ := exp_log_ne_zero_lem_2
  obtain ⟨aux_sym_519, hSB⟩ := exp_log_ne_zero_lem
  obtain ⟨cH, h_step_42678⟩ := exp_log_ne_zero_lem_11
  refine ⟨cS + aux_sym_519 + cH, fun ce _ A => ?_⟩
  obtain ⟨aux_sym_2291, K, -, aux_sym_5952⟩ := MeasureFilterNs26.log_le_lem_170 h_step_8873 ce
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = cS + aux_sym_519 + cH + aux_sym_2291 + 729 * (A + 5) + 1000000 * (K + 2) + 20 * ce + 10000 :=
    ⟨_, rfl⟩
  refine ⟨A + 5, c, ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn h_step_8765 h_step_40367 h_step_41210 h_step_55190 hβ hη ϖ i₀ hK hϖ f hf ht h_step_2684
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hW.2.2.1
  have h_step_45884 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ h_step_45884).trans hG
  have aux_sym_5687 : ∀ c' : ℕ, c' ≤ c → aux_sym_4585 c' sc g sc.T := fun c' h => aux_sym_4585.aux_lem_21635 hW aux_sym_9572 h
  have mG : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' h => (pow_le_pow_right₀ h_step_45884 h).trans hG
  have h_step_23467 : ∀ c' : ℕ, c' ≤ c → sc.G ^ c' ≤ sc.ω.Λ := fun c' h => (pow_le_pow_right₀ aux_sym_4939 h).trans hΛ
  have mΘ : ∀ c' : ℕ, c' ≤ c → Θ ^ c' ≤ sc.T := fun c' h => (pow_le_pow_right₀ h_step_36657 h).trans h_step_41210
  have hRS : AuxNs1240 cS sc g := AuxNs1240.mono (by omega) hR
  have h_step_30675 : AuxNs1240 aux_sym_519 sc g := AuxNs1240.mono (by omega) hR
  have h_step_2868 : AuxNs1240 cH sc g := AuxNs1240.mono (by omega) hR
  have aux_sym_1068 : r - k + k = r := Nat.sub_add_cancel hk
  have aux_sym_7601 : Θ ≤ sc.T := by simpa using mΘ 1 (by omega)
  obtain ⟨q', q, Q', Q, q₀, _, _, _, _, _, h_step_12471, h_step_40849, h_step_52886, hQq, hQQ', hq₀, aux_sym_10714, lq, h_step_35860, h_step_4615, h_step_12810, ⟨J⟩, ⟨J₁⟩,
      ⟨aux_sym_1634⟩, ⟨J'⟩⟩ := aux_sym_5952 w sc g hR.1.2 (aux_sym_5687 aux_sym_2291 (by omega)) (mG aux_sym_2291 (by omega)) hT he Θ r k h1 hk hrn h_step_8765 h_step_40367
    (mΘ aux_sym_2291 (by omega)) h_step_55190 hβ f hf
  have h_step_32399 : (K : ℝ) ≤ Θ ^ K := by
    calc (K : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
      _ ≤ Θ ^ K := pow_le_pow_left₀ (by norm_num) (by linarith) K
  have hK0 : (0 : ℝ) ≤ K * Θ := mul_nonneg (Nat.cast_nonneg K) h_step_23845.le
  obtain ⟨Z, h_step_28647⟩ : ∃ Z : ℝ, Z = Θ ^ (K + 2) := ⟨_, rfl⟩
  have h_step_40535 : 2 * K * Θ ≤ Z := by
    have h2 : (2 : ℝ) * K ≤ Θ * Θ ^ K := mul_le_mul (by linarith) h_step_32399 (Nat.cast_nonneg K) h_step_23845.le
    calc 2 * K * Θ ≤ Θ * Θ ^ K * Θ := mul_le_mul_of_nonneg_right h2 h_step_23845.le
      _ = Z := by rw [h_step_28647]; ring
  have h_step_15155 : Θ ^ 2 ≤ Z := h_step_28647 ▸ pow_le_pow_right₀ h_step_36657 (by omega)
  have h_step_8675 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_step_40367 h_step_23845.le
  have h_step_34391 : 100 ≤ Z := by linarith
  have h_step_45699 : Z ^ 1000000 ≤ sc.T := by rw [h_step_28647, ← pow_mul]; exact mΘ _ (by omega)
  have h_step_15310 : Z ≤ sc.T ^ (1 / 1000 : ℝ) :=
    aux_sym_6058.aux_le_lem_7263 (N := 1000) (by norm_num) (by linarith) aux_sym_9572
      (by rw [h_step_28647, ← pow_mul]; exact mΘ _ (by omega)) (by norm_num)
  have h_step_37881 : ∀ x : ℝ, x ≤ K * Θ → x ≤ Z := fun x hx => by linarith
  have h_step_7959 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_6634 : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_32403 : Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_25315 : (r : ℝ) ≤ Z := by linarith
  have h_step_45546 : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hσ : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = r + 1 := by simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hσ]; linarith
  have h_step_28405 : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ Z := by rw [hσ]; linarith
  have hc' : ((10 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have h_step_36645 : sc.n * Real.log sc.Y ≤ Z := by linarith
  have h_step_53265 : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := h_step_23467 _ (by omega)
  have h_step_41159 : sc.G ^ 100 ≤ sc.ω.Λ := h_step_23467 _ (by omega)
  obtain ⟨h_step_3930, h_step_27148, R, hR1, h_step_2433⟩ := MeasureZmodNs67.le_of_exp_log_lem hW (by omega) hG hK hϖ
  have h_step_29253 := MeasureZmodNs67.aux_lt_lem_296 hW (by omega) (h_step_8765.trans aux_sym_7601)
  let aux_sym_6838 : ∀ P : Nat.Primes, (aux_sym_1797 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F :=
    fun P E => if r < (P : ℕ) then aux_sym_10693 sc.n ϖ (r - k) k g f P (zmodDef_229 k (r - k) E) else 0
  have hyS : ∀ P ∈ sc.ω.S, aux_sym_6838 P = fun E => aux_sym_10693 sc.n ϖ (r - k) k g f P (zmodDef_229 k (r - k) E) := by
    intro P hP
    funext E
    simp only [aux_sym_6838, if_pos (h_step_29253 P hP)]
  have h_step_19463 : ∀ P, Eqv (aux_sym_6838 P) := by
    intro P
    by_cases hP : r < (P : ℕ)
    · have hy : aux_sym_6838 P = fun E => aux_sym_10693 sc.n ϖ (r - k) k g f P (zmodDef_229 k (r - k) E) := by
        funext E
        simp only [aux_sym_6838, if_pos hP]
      rw [hy]
      exact MeasureZmodNs22.zmod_of_nnreal_lem_10 sc.n ϖ aux_sym_1068 g hf P hP
    · have hy : aux_sym_6838 P = fun _ => 0 := by
        funext E
        simp only [aux_sym_6838, if_neg hP]
      rw [hy]
      intro γ E _
      exact aux_sym_9332 γ
  have hτ1 : sc.τ ≤ 1 := by
    have he1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one aux_sym_4786]
      have := sc.aux_sym_2272
      have : 1 / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; exact aux_sym_9572
      linarith
    exact sc.fld_2523.trans (pow_le_one₀ (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) he1)
  have h_step_31128 := sc.aux_sym_3445
  have h_step_52193 : (q' : ℝ) ≤ Q' := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ aux_sym_9572)) h_step_52886
  have h_step_48217 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' := h_step_12471.trans (mul_le_mul_of_nonneg_left h_step_52193 h_step_31128.le)
  have h_step_22243 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀ := by
    have h_step_49029 : (Q' : ℝ) ≤ Q' * sc.T := le_mul_of_one_le_right (by positivity) aux_sym_9572
    have h_step_55097 : sc.τ * Q' ≤ Q' := mul_le_of_le_one_left (by positivity) hτ1
    linarith
  have h_step_53543 : 0 < sc.τ / sc.T := div_pos h_step_31128 aux_sym_4786
  have h_step_52148 : sc.τ / sc.T ≤ sc.τ := div_le_self h_step_31128.le aux_sym_9572
  have aux_sym_2075 : ∀ x y : ℝ, x * sc.T ≤ sc.τ * y → x ≤ sc.τ / sc.T * y := fun x y h => by
    rw [div_mul_eq_mul_div, le_div_iff₀ aux_sym_4786]
    exact h
  have h_step_4308 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 := by unfold aux_sym_7357.aux_decl_302; positivity
  obtain ⟨h_step_13319, h_step_23846⟩ := aux_sym_86.AuxNs4733.of_log_nnreal_lem_2 (Φ := Unit) (r := r) hT q₀ (10 * r) hc'
    (MeasurableMeasureNs121.aux_lem_28600 k g hf) (MeasurableMeasureNs121.aux_le_lem_3516 h1 hk g f) J' hnm h_step_22243
    (fun _ => h_step_32403)
  have h_step_49290 : auxDef_258 sc (sc.τ / sc.T) (AuxStruct302.smul (10 * r : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302))
      (zmodDef_54 (w := w) sc.n (aux_sym_305.aux_decl_837 r k (aux_sym_305.aux_sym_3755 r (r - k) k (finsetSumDef_115 g f)))) (20 * aux_sym_7357.aux_decl_302 sc 6) :=
    MeasureZmodNs67.of_zmod_lem_201 (MeasureZmodNs67.of_zmod_lem_199 h_step_13319 fun P E hE =>
      MeasurableMeasureNs121.nnreal_of_zmod_lem_2 h1 hk g hf P hE) (by linarith)
  have sY := aux_sym_10652 w sc g hRS (mG cS (by omega)) hT (h_step_23467 cS (by omega)) Θ r (r - k) k h1 aux_sym_1068 hrn h_step_8765 h_step_40367
    (mΘ cS (by omega)) h_step_55190 hβ hη ϖ i₀ hK hϖ f hf ht R hR1 h_step_2433 Q Q' hQQ' h_step_6634 h_step_48217 J₁ aux_sym_1634
  have h_step_1402 := MeasureZmodNs67.of_zmod_lem_93 sY hyS
  have aux_sym_4181 := h_step_42678 w sc g h_step_2868 (mG cH (by omega)) hT (h_step_23467 cH (by omega)) Θ r r 0 h1 (by omega) hrn h_step_8765 h_step_40367
    (mΘ cH (by omega)) h_step_55190 hβ hη ϖ i₀ hK hϖ f hf ht R hR1 h_step_2433 q q' h_step_40849 h_step_7959 h_step_12471 J
  obtain ⟨h_step_52891, h_step_29386, h_step_7893⟩ := MeasureZmodNs67.aux_le_lem_6065 hT
  have h_step_10920 := AuxNs207.aux_lem_32701 h_step_23846 (pow_le_pow_right₀ aux_sym_4939 (by norm_num : 4 ≤ 5))
    (pow_le_pow_right₀ aux_sym_4939 (by norm_num : 30 ≤ 31)) h_step_7893
  have aux_sym_10653 := (log_of_nnreal_lem_3 hT hf h_step_45546 J₁ aux_sym_1634 (by linarith [hQQ']) h_step_6634 h_step_48217 h_step_41159 h_step_3930 h_step_27148 hR1 h_step_2433).1
  have aux_sym_6686 := (log_le_of_nnreal_lem_11 hT (m := r) (k := 0) (by rw [Nat.cast_zero, add_zero]; exact h_step_45546)
    (MeasurableMeasureNs121.aux_lem_10314 g hf) (MeasurableMeasureNs121.aux_le_lem_3636 g f) J (by linarith [h_step_40849]) h_step_7959
    h_step_12471 h_step_41159 h_step_3930 h_step_27148 hR1 h_step_2433).1
  have h_step_54047 : aux_sym_7357.aux_decl_302 sc 6 ≤ Θ ^ (-((A + 5 : ℕ) : ℝ)) := MeasureZmodNs67.aux_le_lem_5253 h_step_36657 (mΘ _ (by omega))
  obtain ⟨hvu, hu1⟩ := MeasureZmodNs67.aux_le_lem_4639 h_step_40367 A
  have aux_sym_10642 : 0 ≤ Θ ^ (-((A + 5 : ℕ) : ℝ)) := by positivity
  have hD : sc.ω.AuxNs6603 (1 / 4) fun P => distDef_23 (Θ ^ (-((A + 5 : ℕ) : ℝ)))
      (zmodDef_54 (w := w) sc.n (aux_sym_305.aux_decl_837 r k (aux_sym_305.aux_sym_3755 r (r - k) k (finsetSumDef_115 g f))) P) (aux_sym_6838 P) :=
    AuxNs26.AuxNs6603.mono sc.ω h_step_2684 (by linarith) fun P hP h => by
      rw [hyS P hP]
      exact h
  have hUp := aux_sym_6058.up (σ := Unit × Fin (r + 1)) (Q := fun _ => q₀) (q := fun _ => Q') hT he h_step_53265 h_step_34391 h_step_45699 h_step_36645
    h_step_53543 h_step_52148 h_step_28405 (fun _ => aux_sym_2075 _ _ (by linarith)) (fun _ => h_step_37881 _ h_step_35860) (fun _ => aux_sym_2075 _ _ hq₀)
    (fun _ => h_step_37881 _ h_step_12810) (by linarith) h_step_52891 h_step_10920 aux_sym_10653
    (fun P => MeasurableMeasureNs121.aux_lem_11806 g hf P) h_step_19463 h_step_49290 h_step_1402 hD
  have hSub := hSB w sc g h_step_30675 (mG aux_sym_519 (by omega)) hT (h_step_23467 aux_sym_519 (by omega)) Θ r (r - k) k h1 aux_sym_1068 hrn h_step_8765 h_step_40367
    (mΘ aux_sym_519 (by omega)) h_step_55190 hβ hη ϖ i₀ hK hϖ f hf ht R hR1 h_step_2433 Q Q' q q' h_step_52886 hQq hQQ' h_step_40849 h_step_6634 h_step_7959 h_step_12471
    J₁ aux_sym_1634 J
  have h_step_24630 := MeasureZmodNs41.card_of_zmod_log_lem_4 hT hnm h_step_52886 h_step_32403 J' (10 * r) hUp hSub
  have hsq : √((Fintype.card (Unit × Fin (r + 1)) : ℝ)) ≤ Z := by
    rw [hσ]
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hle : (r : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 2 := by
      have aux_sym_3145 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith
      calc (r : ℝ) + 1 = ((r : ℝ) + 1) * 1 := (mul_one _).symm
        _ ≤ ((r : ℝ) + 1) * ((r : ℝ) + 1) := mul_le_mul_of_nonneg_left aux_sym_3145 (by linarith)
        _ = ((r : ℝ) + 1) ^ 2 := (sq _).symm
    have hs : √((r : ℝ) + 1) ≤ (r : ℝ) + 1 := (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by linarith))
    linarith
  have hchain := MeasureZmodNs67.nnreal_le_lem_68 hT h_step_15310 h_step_25315 (Real.sqrt_nonneg _) hsq
  have h_step_48651 := AuxNs207.aux_lem_29511 h_step_24630 (show _ ≤ 2 * Θ ^ (-((A + 5 : ℕ) : ℝ)) + 300 * aux_sym_7357.aux_decl_302 sc 6 by linarith)
  have h_step_30864 := aux_sym_6058.aux_decl_44 (σ := Unit × Fin (r + 1)) (Q := fun _ => q₀) (q := fun _ => q') hT he h_step_53265 h_step_34391 h_step_45699
    h_step_36645 h_step_53543 h_step_52148 h_step_28405 (fun _ => aux_sym_2075 _ _ (by linarith)) (fun _ => h_step_37881 _ aux_sym_10714)
    (fun _ => aux_sym_2075 _ _ ((mul_le_mul_of_nonneg_right h_step_52193 aux_sym_4786.le).trans hq₀)) (fun _ => h_step_37881 _ h_step_12810) h_step_48651 h_step_52891 h_step_10920 aux_sym_6686
    (fun P => MeasurableMeasureNs121.aux_lem_11806 g hf P) (fun P => AuxNs4769.of_nnreal_lem_228 sc.n ϖ r 0 g hf P) h_step_49290 aux_sym_4181
  refine AuxNs26.AuxNs6603.mono sc.ω h_step_30864 (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

end aux_sym_10207.aux_sym_142.MeasureZmodNs94
