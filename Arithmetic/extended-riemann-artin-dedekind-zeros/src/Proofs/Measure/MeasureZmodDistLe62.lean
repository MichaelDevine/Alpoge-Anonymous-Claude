module

public import Proofs.Measure.MeasureZmodPrime83
public import Proofs.Measure.MeasureExpLog19
public import Proofs.Measure.MeasureDistSqrtLe
public import Proofs.Measure.MeasureZmodPrimeNeZero6
public import Proofs.Measure.MeasureZmodCoprimeLe2
public import Proofs.General.LogLe39
public import Proofs.Measure.MeasureZmodNnrealEq5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4430

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_le_lem_2714 (hS : expNnrealDef_4) (k c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (s : AuxStruct286) (g : aux_sym_6503) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      AuxNs1802 c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.AuxNs3805 s Q a) (B : aux_sym_1797 → ZMod Q) (X : aux_sym_1797 → ZMod q), AuxNs2909 (aux_sym_352 B X) →
        dist (J.Y (aux_sym_76 B (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B)
          (aux_decl_921 X (J.Y (aux_sym_76 B (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) ≤
          2 * ((50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
              20 * aux_sym_2300 (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T))) +
            √(2 * (s.T ^ c₁)⁻¹ + 2 * (50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
              20 * aux_sym_2300 (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T))) * √(Real.log Q))) := by
  obtain ⟨aux_sym_2291, aux_sym_5952⟩ := MeasureExpNs9.aux_lem_5180 hS k
  obtain ⟨cF, hF⟩ := AuxNs204.zmod_prime_ne_zero_lem_5 hS c₁
  refine ⟨aux_sym_2291 + cF + 2, ?_⟩
  intro w s g q₀ l L m a q _ h_step_10179 Q _ hQ h_step_6634 J B X hBX
  obtain ⟨hG', aux_sym_7719, ⟨J', hJ'⟩, Q₂, hQ₂, h_step_45210, h_step_44939, ⟨J₂⟩⟩ :=
    aux_sym_5952 w s g q₀ l L m a q (h_step_10179.mono (by omega)) Q hQ h_step_6634 J
  haveI := hQ₂
  obtain ⟨h_step_47733, h_step_52251, hq₀, h_step_26731, h_step_40477, hL, hm, hst, hle, hon, h_step_3053, h_step_37999, -⟩ :=
    h_step_10179.mono (show cF ≤ aux_sym_2291 + cF + 2 by omega)
  have hip := hF w s g h_step_47733 h_step_52251 q₀ hq₀ h_step_26731 l L h_step_40477 hL a m hm hst hle hon h_step_3053 q h_step_37999 Q hQ h_step_6634 J B X hBX
  obtain ⟨⟨⟨aux_sym_5187, -⟩, -⟩, -⟩ := h_step_10179.mono (show 2 ≤ aux_sym_2291 + cF + 2 by omega)
  have hT := s.aux_sym_5686
  have aux_sym_4786 : 0 < s.T := by linarith
  have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_11263 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h_step_3981 : q ≤ Q := by
    have h1 : (q : ℝ) ≤ q * s.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
    exact_mod_cast h1.trans hQ
  have h_step_342 : s.τ ≤ (s.T ^ 12)⁻¹ := by
    have h1 : s.e / s.T ≤ (s.T ^ 3)⁻¹ := by
      rw [div_le_iff₀ aux_sym_4786]
      have h3 : s.T ^ 3 = s.T ^ 2 * s.T := by ring
      calc s.e ≤ (s.T ^ 2)⁻¹ := aux_sym_5187
        _ = (s.T ^ 3)⁻¹ * s.T := by rw [h3, mul_inv, mul_assoc, inv_mul_cancel₀ aux_sym_4786.ne', mul_one]
    calc s.τ ≤ (s.e / s.T) ^ 4 := s.fld_2523
      _ ≤ ((s.T ^ 3)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg s.aux_sym_1729.le aux_sym_4786.le) h1 4
      _ = (s.T ^ 12)⁻¹ := by rw [inv_pow, ← pow_mul]
  have hτ1 : s.τ ≤ 1 := h_step_342.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have h_step_46730 : Q ≤ Q₂ := by
    have : (Q : ℝ) ≤ Q₂ := by nlinarith [s.aux_sym_3445]
    exact_mod_cast this
  obtain ⟨D, h_step_32482, h_step_44711⟩ := aux_lem_9289 (ZMod Q₂) hBX.1
  have h_step_31241 : Indep B X := (aux_sym_3104.1 hBX).2.2
  have h_step_53770 : AuxNs2909 B := aux_sym_1069.aux_sym_9113 hBX
  have h_step_45997 : AuxNs2909 X := aux_sym_1069.aux_sym_10511 hBX
  have hXD : Indep X D := h_step_44711.symm.mono (aux_sym_1069.aux_sym_2975 B X) (aux_sym_1069.aux_lem_22342 D)
  have h_step_43048 : Indep B (aux_sym_352 X D) := (Indep.aux_lem_58 h_step_44711 h_step_31241).2.mono (aux_sym_1069.aux_lem_22342 B) (fun ω ω' h => by
      simp only [aux_sym_352, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
  have h_step_832 : AuxNs2909 fun ω => (B ω, X ω, D ω) :=
    aux_sym_3104.2 ⟨h_step_53770, aux_sym_3104.2 ⟨h_step_45997, h_step_32482, hXD⟩, h_step_43048⟩
  set V : aux_sym_1797 → ZMod Q := aux_sym_76 B (aux_sym_1850 X) with h_step_49860
  have h_step_11507 : auxDef_10189 V (aux_sym_352 B X) :=
    aux_sym_1069.aux_lem_24822 (aux_sym_352 B X) (fun p : ZMod Q × ZMod q => p.1 + ((p.2.val : ℤ) : ZMod Q))
  have h_step_22935 : AuxNs2909 V := aux_sym_1069.aux_sym_9113 (hBX.aux_lem_5600 (fun x : ZMod q => ((x.val : ℤ) : ZMod Q)))
  have h_step_23407 : Indep V D := h_step_44711.symm.mono h_step_11507 (aux_sym_1069.aux_lem_22342 D)
  set ι : ZMod Q → ZMod Q₂ := fun b => ((b.val : ℕ) : ZMod Q₂) with hι
  set V₃ : aux_sym_1797 → ZMod Q₂ := fun ω => D ω + ι (V ω) with hV₃
  have h_step_9075 : AuxNs2909 V₃ := (Indep.aux_sym_4519 h_step_32482 h_step_23407.symm (fun v => Equiv.addRight (ι v))).1
  set B'' : aux_sym_1797 → ZMod Q₂ := fun ω => D ω + ι (B ω) with h_step_54856
  set V₂ : aux_sym_1797 → ZMod Q₂ := aux_sym_76 B'' (aux_sym_1850 X) with hV₂
  have h_step_47127 : AuxNs2909 V₂ := by
    have h := (Indep.aux_sym_4519 h_step_32482 h_step_44711
      (fun p : ZMod Q × ZMod q => Equiv.addRight (ι p.1 + ((p.2.val : ℤ) : ZMod Q₂)))).1
    have heq : V₂ = fun ω => (Equiv.addRight (ι (B ω) + (((X ω).val : ℤ) : ZMod Q₂))) (D ω) := by
      funext ω
      simp only [hV₂, h_step_54856, aux_sym_76, aux_sym_1850, Equiv.coe_addRight]
      ring
    rw [heq]
    exact h
  have hcast : ∀ n : ℕ, n < Q₂ → ((n : ZMod Q₂)).val = n := fun n hn => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  have hunit := AuxNs204.dist_le_of_zmod_coprime_lem w J₂ J' (aux_sym_9563 := 1) le_rfl (fun P _ => Nat.coprime_one_left P) h_step_32482.1
    (by
      show (Fintype.card (ZMod Q₂) : ℝ) ≤ Real.exp (4 * s.T)
      rw [ZMod.card]
      calc (Q₂ : ℝ) = Real.exp (Real.log Q₂) := (Real.exp_log h_step_11263).symm
        _ ≤ Real.exp (4 * s.T) := Real.exp_le_exp.2 (by linarith))
    h_step_22935 h_step_23407 (fun d : ZMod Q₂ => ((d.val : ℕ) : ℤ)) h_step_9075 (by
      refine (aux_sym_9833.MeasureZmodNs130.aux_le_lem_3112 (B := fun ω => Q₂ - Q ≤ (D ω).val) fun ω h => ?_).trans ?_
      · by_contra hlt
        push_neg at hlt
        apply h
        have hVl : (V ω).val < Q := ZMod.val_lt _
        have h_step_9316 : (ι (V ω)).val = (V ω).val := hcast _ (by omega)
        have aux_sym_1264 : (D ω + ι (V ω)).val = (D ω).val + (V ω).val := by
          rw [ZMod.val_add_of_lt (by rw [h_step_9316]; omega), h_step_9316]
        have key : (((D ω + ι (V ω)).val : ℕ) : ℤ) = (((D ω).val : ℕ) : ℤ) + ((1 : ℕ) : ℤ) * (((V ω).val : ℕ) : ℤ) := by
          rw [aux_sym_1264]; push_cast; ring
        exact key
      · refine (aux_sym_9833.MeasureZmodNs130.le_of_zmod_lem_30 h_step_32482 (Q₂ - Q)).trans ?_
        rw [Nat.sub_sub_self h_step_46730]
        show (Q : ℝ) / Q₂ ≤ s.τ / 4
        rw [div_le_div_iff₀ h_step_11263 (by norm_num)]
        linarith)
  rw [hJ'] at hunit
  have h_step_3873 : aux_sym_297 (fun ω => aux_sym_1850 V₃ ω ≠ aux_sym_1850 V₂ ω) ≤ (q : ℝ) / Q := by
    refine (aux_sym_9833.MeasureZmodNs130.aux_le_lem_3112 (B := fun ω => Q - q ≤ (B ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      have h_step_9377 : (X ω).val < q := ZMod.val_lt _
      have hx : ((((X ω).val : ℤ) : ZMod Q)).val = (X ω).val := by
        rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hV : (V ω).val = (B ω).val + (X ω).val := by
        show (B ω + (((X ω).val : ℤ) : ZMod Q)).val = _
        rw [ZMod.val_add_of_lt (by rw [hx]; omega), hx]
      have h32 : V₃ ω = V₂ ω := by
        show D ω + ι (V ω) = D ω + ι (B ω) + (((X ω).val : ℤ) : ZMod Q₂)
        simp only [hι, hV, Nat.cast_add, Int.cast_natCast]
        ring
      show (((V₃ ω).val : ℕ) : ℤ) = (((V₂ ω).val : ℕ) : ℤ)
      rw [h32]
    · refine (aux_sym_9833.MeasureZmodNs130.le_of_zmod_lem_30 h_step_53770 (Q - q)).trans ?_
      rw [Nat.sub_sub_self h_step_3981]
  have h_step_54686 : (q : ℝ) / Q ≤ (s.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ h_step_17208]
    have h_step_53901 : 0 < s.T ^ 10 := by positivity
    calc (q : ℝ) = (s.T ^ 10)⁻¹ * (q * s.T ^ 10) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ h_step_53901.ne', one_mul]
      _ ≤ (s.T ^ 10)⁻¹ * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have h_step_16148 : (q : ℝ) / Q ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ s.T ^ 10 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    exact h_step_54686.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) h4)
  have h_step_26612 := aux_sym_9833.AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_80 w J₂ J₂ h_step_9075 h_step_47127 h_step_16148 h_step_3873
  have hd : dist (J.Y V ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D) (J₂.Y V₂ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D) ≤
      50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
        20 * aux_sym_2300 (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T)) := by
    have h2 : dist (J₂.Y V₃ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D) (J₂.Y V₂ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D) ≤
        dist (J₂.Y V₃) (J₂.Y V₂) := by
      have := dist_lem_19 (J₂.Y V₃) (aux_sym_9505 w.A.toAuxStruct53 D) (J₂.Y V₂) (aux_sym_9505 w.A.toAuxStruct53 D)
      simpa using this
    calc dist (J.Y V ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D) (J₂.Y V₂ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D)
        ≤ dist (J.Y V ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D) (J₂.Y V₃ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D) +
          dist (J₂.Y V₃ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D) (J₂.Y V₂ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D) := dist_triangle _ _ _
      _ ≤ _ := add_le_add (by rw [dist_comm]; exact hunit) (h2.trans h_step_26612)
  have ha0 : (J.Y V).aux_sym_181 = 0 := J.mean V h_step_22935
  have aux_sym_8343 : aux_sym_34 (aux_sym_352 B X) (J.Y V) := aux_sym_34.mono (J.fix V h_step_22935) h_step_11507
  have h_step_50850 : (J₂.Y V₂).aux_sym_181 = 0 := J₂.mean V₂ h_step_47127
  have h_step_13395 : aux_sym_34 (aux_sym_352 (fun ω => D ω + ι (B ω)) X) (J₂.Y V₂) :=
    aux_sym_34.mono (J₂.fix V₂ h_step_47127)
      (aux_sym_1069.aux_lem_24822 (aux_sym_352 B'' X) (fun p : ZMod Q₂ × ZMod q => p.1 + ((p.2.val : ℤ) : ZMod Q₂)))
  have h_step_34575 := (AuxNs204.dist_sqrt_le_lem w.A h_step_832 ι ha0 aux_sym_8343 h_step_50850 h_step_13395 hd hip).2.2
  have hH : H B = Real.log Q := by rw [h_step_53770.H, ZMod.card]
  rw [hH] at h_step_34575
  exact h_step_34575

theorem zmod_dist_le_lem_26 (hS : expNnrealDef_4) :
    ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (s : AuxStruct286) (g : aux_sym_6503) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      AuxNs1802 c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.AuxNs3805 s Q a) (B : aux_sym_1797 → ZMod Q) (X : aux_sym_1797 → ZMod q), AuxNs2909 (aux_sym_352 B X) →
        dist (J.Y (aux_sym_76 B (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B)
          (aux_decl_921 X (J.Y (aux_sym_76 B (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) ≤ (4 * s.T)⁻¹ := by
  obtain ⟨c, hc⟩ := aux_le_lem_2714 hS 4 5
  refine ⟨c + 2, ?_⟩
  intro w s g q₀ l L m a q _ h_step_10179 Q _ hQ h_step_6634 J B X hBX
  refine (hc w s g q₀ l L m a q (h_step_10179.mono (by omega)) Q hQ h_step_6634 J B X hBX).trans ?_
  obtain ⟨⟨⟨aux_sym_5187, -⟩, -⟩, -⟩ := h_step_10179.mono (show 2 ≤ c + 2 by omega)
  have hT := s.aux_sym_5686
  have aux_sym_4786 : 0 < s.T := by linarith
  have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_342 : s.τ ≤ (s.T ^ 12)⁻¹ := by
    have h1 : s.e / s.T ≤ (s.T ^ 3)⁻¹ := by
      rw [div_le_iff₀ aux_sym_4786]
      have h3 : s.T ^ 3 = s.T ^ 2 * s.T := by ring
      calc s.e ≤ (s.T ^ 2)⁻¹ := aux_sym_5187
        _ = (s.T ^ 3)⁻¹ * s.T := by rw [h3, mul_inv, mul_assoc, inv_mul_cancel₀ aux_sym_4786.ne', mul_one]
    calc s.τ ≤ (s.e / s.T) ^ 4 := s.fld_2523
      _ ≤ ((s.T ^ 3)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg s.aux_sym_1729.le aux_sym_4786.le) h1 4
      _ = (s.T ^ 12)⁻¹ := by rw [inv_pow, ← pow_mul]
  have h_step_54686 : (q : ℝ) / Q ≤ (s.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ h_step_17208]
    have h_step_53901 : 0 < s.T ^ 10 := by positivity
    calc (q : ℝ) = (s.T ^ 10)⁻¹ * (q * s.T ^ 10) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ h_step_53901.ne', one_mul]
      _ ≤ (s.T ^ 10)⁻¹ * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have h_step_8187 : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  exact LogNs9.aux_le_lem_5410 hT (by positivity) h_step_54686 s.aux_sym_3445.le h_step_342 (by positivity) le_rfl le_rfl
    (Real.log_nonneg h_step_8187) (by linarith)

theorem zmod_dist_le_lem_7 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (s : AuxStruct286) (g : aux_sym_6503) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      AuxNs1802 c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ c ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.AuxNs3805 s Q a) (B : aux_sym_1797 → ZMod Q) (X : aux_sym_1797 → ZMod q), AuxNs2909 (aux_sym_352 B X) →
        dist (J.Y (aux_sym_76 B (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B)
          (aux_decl_921 X (J.Y (aux_sym_76 B (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) ≤ (s.T ^ c₁)⁻¹ := by
  obtain ⟨c, hc⟩ := aux_le_lem_2714 hS (2 * c₁ + 2) (2 * c₁ + 2)
  refine ⟨c + 8 * c₁ + 10, ?_⟩
  intro w s g q₀ l L m a q _ h_step_10179 Q _ hQ h_step_6634 J B X hBX
  have hT := s.aux_sym_5686
  have aux_sym_4786 : 0 < s.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ s.T := by linarith
  have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_49126 : (q : ℝ) * s.T ^ (8 * c₁ + 10) ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by omega)) (by positivity)) hQ
  have h_step_33051 : (q : ℝ) * s.T ^ 10 ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by omega)) (by positivity)) hQ
  refine (hc w s g q₀ l L m a q (h_step_10179.mono (by omega)) Q h_step_33051 h_step_6634 J B X hBX).trans ?_
  obtain ⟨⟨⟨heC, -⟩, -⟩, -⟩ := h_step_10179.mono (show 8 * c₁ + 10 ≤ c + 8 * c₁ + 10 by omega)
  have hτ : s.τ ≤ (s.T ^ (8 * c₁ + 10))⁻¹ := by
    have he0 := s.aux_sym_1729
    have h1 : s.e / s.T ≤ s.e := div_le_self he0.le aux_sym_9572
    have he1 : s.e ≤ 1 := s.aux_sym_2272.trans (by rw [div_le_one aux_sym_4786]; exact aux_sym_9572)
    have h2 : (s.e / s.T) ^ 4 ≤ s.e / s.T :=
      pow_le_of_le_one (by positivity) (h1.trans he1) (by norm_num)
    exact s.fld_2523.trans (h2.trans (h1.trans heC))
  have h_step_54686 : (q : ℝ) / Q ≤ (s.T ^ (8 * c₁ + 10))⁻¹ := by
    rw [div_le_iff₀ h_step_17208]
    have h_step_1243 : 0 < s.T ^ (8 * c₁ + 10) := by positivity
    calc (q : ℝ) = (s.T ^ (8 * c₁ + 10))⁻¹ * (q * s.T ^ (8 * c₁ + 10)) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ h_step_1243.ne', one_mul]
      _ ≤ (s.T ^ (8 * c₁ + 10))⁻¹ * Q := mul_le_mul_of_nonneg_left h_step_49126 (by positivity)
  have h_step_8187 : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  exact LogNs9.aux_le_lem_2497 c₁ hT (by positivity) h_step_54686 s.aux_sym_3445.le hτ (by positivity) le_rfl le_rfl
    (Real.log_nonneg h_step_8187) (by linarith)

end aux_sym_10207.AuxNs4430
