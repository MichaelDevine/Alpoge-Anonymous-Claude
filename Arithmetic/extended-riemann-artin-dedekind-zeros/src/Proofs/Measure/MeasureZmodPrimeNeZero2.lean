module

public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasurableExpNnrealLe
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.ZMod.ZmodNnreal9
public import Proofs.ZMod.ZmodExpLogLe
public import Proofs.Measure.MeasureZmodDistEq2
public import Proofs.Measure.MeasureZmodDist17
public import Proofs.Measure.MeasureExpLogLe5
public import Proofs.Measure.MeasureZmodPrimeEq63
public import Proofs.Measure.MeasureZmodNnrealLe12
public import Proofs.Measure.MeasureZmodCoprimeLe2
public import Proofs.Measure.MeasureDistSqrtLe2
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasureMatrixRingHom4

public import Proofs.General.LogSqrtNnrealLe4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204.MeasureZmodNs99

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs204.LogSqrtNs9

set_option maxHeartbeats 800000 in
theorem zmod_prime_ne_zero_lem_4 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (q₀ : ℕ) [NeZero q₀], q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → AuxNs5949 m a → (∀ j μ, a j μ ≤ 1) → g.AuxNs4445 a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.aux_sym_2084 i) →
    ∀ (s Q : ℕ) [NeZero s] [NeZero Q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ Q → q₀ ^ m * s ≤ Q →
      Real.log Q ≤ sc.T / 2 →
    ∀ (J : w.AuxNs3805 sc Q a) (B : aux_sym_1797 → ZMod Q) (X : aux_sym_1797 → ZMod (q₀ ^ m * s)), AuxNs2909 (aux_sym_352 B X) →
      aux_sym_6129 (J.Y (aux_sym_76 B (aux_sym_1850 X))) (aux_sym_9505 w.A.toAuxStruct53 B) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨h_step_10013, h_step_18195⟩ := MeasureZmodNs135.zmod_prime_ne_zero_lem_2 hS
  obtain ⟨aux_sym_2016, hI⟩ := MeasureExpNs11.nnreal_le_lem_55 hS (h_step_10013 + 3) (2 * c₁ + 10) (by omega) (by omega)
  refine ⟨aux_sym_2016 + 4 * (4 * c₁ + 16) + 4, ?_⟩
  intro w sc g hR hG q₀ _ hq₀ h_step_26731 l L h_step_40477 h_step_3053 a m hm hst h_step_22516 hon hsupp s Q _ _ aux_sym_9943 h_step_1917 h_step_6634 J B X hBX
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨⟨he, h_step_37521⟩, hK, h_step_27655, h_step_49283, h_step_38957, h_step_34540, h_step_50465, h_step_12496, h_step_33477⟩ := hR
  have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_49283
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hRI : AuxNs1240 aux_sym_2016 sc g := AuxNs1240.mono (by omega) ⟨⟨he, h_step_37521⟩, hK, h_step_27655, h_step_49283, h_step_38957, h_step_34540, h_step_50465, h_step_12496, h_step_33477⟩
  have h_step_37741 : (g.β * sc.T) ^ aux_sym_2016 ≤ sc.G := le_trans (pow_le_pow_right₀ h_step_17974 (by omega)) hG
  obtain ⟨sc', hω, hn, hlo, hY, hT', aux_sym_7719, hee, hG', hτ', hR', h_step_9610, h_step_31844, h_step_20624⟩ := hI w sc g hRI h_step_37741
  have h_step_33325 : 2 ≤ q₀ := hq₀.two_le
  have h_step_30075 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
  obtain ⟨k, aux_sym_6640, aux_sym_969⟩ := aux_le_lem_447 h_step_33325 (A := Real.exp (3 * sc.T / 2))
    (Real.one_le_exp (by linarith))
  have h_step_35019 : sc.T ≤ Real.exp (sc.T / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := sc.T / 2) (by linarith)
    nlinarith
  have h_step_31740 : ((q₀ ^ k : ℕ) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Nat.cast_pow]
    calc (q₀ : ℝ) ^ k ≤ q₀ * Real.exp (3 * sc.T / 2) := aux_sym_969
      _ ≤ Real.exp (sc.T / 2) * Real.exp (3 * sc.T / 2) :=
          mul_le_mul_of_nonneg_right (h_step_26731.trans h_step_35019) (Real.exp_pos _).le
      _ = Real.exp (2 * sc.T) := by rw [← Real.exp_add]; ring_nf
  have h_step_50756 : Real.exp (3 * sc.T / 2) ≤ ((q₀ ^ k : ℕ) : ℝ) := by rw [Nat.cast_pow]; exact aux_sym_6640
  have h_step_18664 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_49834 : (Q : ℝ) ≤ Real.exp (sc.T / 2) := by
    rw [← Real.log_le_iff_le_exp h_step_18664]; exact h_step_6634
  have h_step_39800 : (1 : ℝ) ≤ sc.T ^ (aux_sym_2016 + 4 * (4 * c₁ + 16) + 4) := one_le_pow₀ aux_sym_9572
  have h_step_13713 : (q₀ : ℝ) ^ m ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) h_step_39800) aux_sym_9943
  have aux_sym_1068 : m ≤ k := by
    by_contra hcon
    have h1 : (q₀ : ℝ) ^ k ≤ (q₀ : ℝ) ^ m := pow_le_pow_right₀ h_step_30075 (by omega)
    have h2 : Real.exp (sc.T / 2) < Real.exp (3 * sc.T / 2) := Real.exp_lt_exp.2 (by linarith)
    linarith
  have hTT' : sc.T ≤ sc'.T := by rw [hT']; exact le_self_pow₀ aux_sym_9572 (by omega)
  have h_step_44630 : 2 * sc.T ≤ sc'.T := by
    rw [hT']
    have h1 : sc.T ^ 2 ≤ sc.T ^ (2 * c₁ + 10) := pow_le_pow_right₀ aux_sym_9572 (by omega)
    nlinarith
  obtain ⟨J', hJ'⟩ := AuxNs1686.AuxNs3805.aux_decl_337 w J hω hn hlo hY hTT' hee hG'.ge hτ'.le
    (by rw [hY, hn, hτ']; exact J.hat)
  obtain ⟨h_step_53770, h_step_45997, hBX⟩ := aux_sym_3104.1 hBX
  haveI : NeZero (q₀ ^ k) := inferInstance
  obtain ⟨B₂, hB₂, h_step_40012⟩ := aux_lem_9289 (ZMod (q₀ ^ k)) (Z := aux_sym_352 B X) (Loc.aux_sym_352 h_step_53770.1 h_step_45997.1)
  have h_step_1081 : AuxNs2909 (aux_sym_76 B (aux_sym_1850 X)) ∧ Indep (aux_sym_76 B (aux_sym_1850 X)) X := by
    have h := Indep.aux_sym_4519 h_step_53770 hBX fun x : ZMod (q₀ ^ m * s) => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
    exact h
  have hL : AuxNs2909 (fun o => B₂ o + (((aux_sym_76 B (aux_sym_1850 X) o).val : ℕ) : ZMod (q₀ ^ k))) ∧
      Indep (fun o => B₂ o + (((aux_sym_76 B (aux_sym_1850 X) o).val : ℕ) : ZMod (q₀ ^ k))) (aux_sym_352 B X) := by
    have h := Indep.aux_sym_4519 hB₂ h_step_40012 fun z : ZMod Q × ZMod (q₀ ^ m * s) =>
      Equiv.addRight ((((z.1 + ((z.2.val : ℤ) : ZMod Q)).val : ℕ) : ZMod (q₀ ^ k)))
    exact h
  have h_step_54537 : 0 < q₀ ^ m := pow_pos hq₀.pos m
  have hU : ∀ o, ((((X o).val / q₀ ^ m : ℕ) : ZMod s)).val = (X o).val / q₀ ^ m := fun o =>
    ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt (X o)))
  have h_step_36059 : ∀ o, ((((X o).val % q₀ ^ m : ℕ) : ZMod (q₀ ^ m))).val = (X o).val % q₀ ^ m := fun o =>
    ZMod.val_natCast_of_lt (Nat.mod_lt _ h_step_54537)
  have hUX : auxDef_10189 (fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) X := fun ω ω' h => by simp only [h]
  have h_step_39383 : AuxNs2909 (aux_sym_352 B X) := aux_sym_3104.2 ⟨h_step_53770, h_step_45997, hBX⟩
  have hu : AuxNs2909 (aux_sym_352 (aux_sym_352 B X) B₂) := aux_sym_3104.2 ⟨h_step_39383, hB₂, h_step_40012.symm⟩
  have h_step_15018 : 2 * q₀ ^ m ≤ Q := by
    have h1 : (2 : ℝ) ≤ sc.T ^ (aux_sym_2016 + 4 * (4 * c₁ + 16) + 4) :=
      le_trans (by linarith) (le_self_pow₀ aux_sym_9572 (by omega))
    have h3 : (2 : ℝ) * q₀ ^ m ≤ Q :=
      calc (2 : ℝ) * q₀ ^ m ≤ sc.T ^ (aux_sym_2016 + 4 * (4 * c₁ + 16) + 4) * q₀ ^ m :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (q₀ : ℝ) ^ m * sc.T ^ (aux_sym_2016 + 4 * (4 * c₁ + 16) + 4) := mul_comm _ _
        _ ≤ Q := aux_sym_9943
    exact_mod_cast h3
  obtain ⟨M, aux_sym_8470, h_step_53199, hW⟩ := MeasureZmodNs102.zmod_sqrt_le_lem w h_step_1917 h_step_15018 hu _ hU _ h_step_36059
  obtain ⟨J₂⟩ := h_step_20624 a (q₀ ^ k) J.aux_sym_3831 hon h_step_22516 h_step_50756 h_step_31740
  have h_step_23239 : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc'.T) := by
    refine h_step_3053.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : 1 / sc'.T ≤ 1 / sc.T := one_div_le_one_div_of_le (by linarith) hTT'
    linarith
  have h_step_44718 : (1 : ℝ) ≤ g.β * sc'.T := one_le_mul_of_one_le_of_one_le h_step_10953 (by linarith)
  have h_step_5097 : sc'.Y ^ sc'.n * (g.β * sc'.T) ^ (h_step_10013 * (sc'.n + 1)) ≤ (q₀ : ℝ) ^ k := by
    rw [hY, hn]
    have h1 : (g.β * sc'.T) ^ (h_step_10013 * (sc.n + 1)) ≤ (g.β * sc'.T) ^ ((h_step_10013 + 3) * (sc.n + 1)) :=
      pow_le_pow_right₀ h_step_44718 (Nat.mul_le_mul_right _ (by omega))
    rcases lt_or_ge (sc.Y ^ sc.n) 0 with h_step_33655 | h_step_33655
    · have : sc.Y ^ sc.n * (g.β * sc'.T) ^ (h_step_10013 * (sc.n + 1)) < 0 :=
        mul_neg_of_neg_of_pos h_step_33655 (by positivity)
      linarith [pow_pos (show (0 : ℝ) < q₀ by positivity) k]
    calc sc.Y ^ sc.n * (g.β * sc'.T) ^ (h_step_10013 * (sc.n + 1))
        ≤ sc.Y ^ sc.n * (g.β * sc'.T) ^ ((h_step_10013 + 3) * (sc.n + 1)) := mul_le_mul_of_nonneg_left h1 h_step_33655
      _ ≤ Real.exp (3 * sc.T / 2) := h_step_9610
      _ ≤ (q₀ : ℝ) ^ k := aux_sym_6640
  have h_step_42454 : (q₀ : ℝ) ^ k ≤ Real.exp sc'.T := by
    have := h_step_31740; rw [Nat.cast_pow] at this
    exact this.trans (Real.exp_le_exp.2 h_step_44630)
  obtain ⟨η, aux_sym_2608, h_step_45079, h_step_7543⟩ := h_step_18195 w sc' g (AuxNs1240.mono (by omega) hR') q₀ hq₀ (h_step_26731.trans hTT') l L h_step_40477 h_step_23239
    a m (by rw [hn]; exact hm) hst h_step_22516 hon hsupp k aux_sym_1068 h_step_5097 h_step_42454
    (fun η h1 h2 h3 => h_step_20624 η (q₀ ^ k) (hn ▸ h1) h2 h3 h_step_50756 h_step_31740)
  have h_step_36020 : (0 : ℝ) < q₀ := by positivity
  have h_step_55430 : 4 * g.β * (Q : ℝ) ≤ (q₀ : ℝ) ^ k :=
    calc 4 * g.β * (Q : ℝ) ≤ 4 * g.β * Real.exp (sc.T / 2) :=
          mul_le_mul_of_nonneg_left h_step_49834 (by linarith)
      _ ≤ Real.exp (3 * sc.T / 2) := h_step_31844
      _ ≤ (q₀ : ℝ) ^ k := aux_sym_6640
  have h_step_45916 : 0 < g.β := by linarith
  have h_step_26672 : 4 * (Q : ℝ) ≤ sc.τ * (q₀ : ℝ) ^ k := by
    calc 4 * (Q : ℝ) = g.β⁻¹ * (4 * g.β * Q) := by field_simp
      _ ≤ g.β⁻¹ * (q₀ : ℝ) ^ k := mul_le_mul_of_nonneg_left h_step_55430 (inv_nonneg.2 h_step_45916.le)
      _ ≤ sc.τ * (q₀ : ℝ) ^ k := mul_le_mul_of_nonneg_right h_step_37521 (by positivity)
  have h_step_18913 : 4 * (q₀ : ℝ) ^ m ≤ sc'.τ * (q₀ : ℝ) ^ k := by
    rw [hτ']; linarith [mul_le_mul_of_nonneg_left h_step_13713 (show (0 : ℝ) ≤ 4 by norm_num)]
  have hN := MeasureZmodNs73.zmod_sqrt_le_of_nnreal_lem w aux_sym_1068 J₂ aux_sym_2608 h_step_45079 h_step_18913 h_step_7543 aux_sym_8470
  have h_step_5667 := funext h_step_53199
  rw [← h_step_5667] at hN
  have h_step_22255 := hW (J₂.Y _) (J₂.fix _ hL.1)
  have h_step_14260 := AuxNs1686.AuxNs3805.aux_sym_9458 w J₂ hL.1
  set p : ℝ := ((q₀ ^ m : ℕ) : ℝ) / (Q : ℝ) with hp
  have aux_sym_8602 : 0 ≤ Real.sqrt (Real.binEntropy p) := Real.sqrt_nonneg _
  have he'0 : 0 ≤ sc'.e := sc'.aux_sym_1729.le
  have h_step_21873 : 0 ≤ sc'.T := by linarith
  have h_step_814 : 0 ≤ 1 / sc'.T + 1000 * sc'.e * sc'.T + 50 * sc'.e * Real.sqrt sc'.T +
      2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) := by positivity
  have h_step_16059 : aux_sym_6129 (J₂.Y fun o => B₂ o + (((aux_sym_76 B (aux_sym_1850 X) o).val : ℕ) : ZMod (q₀ ^ k)))
      (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (aux_sym_352 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) B₂)) ≤
      1 / sc'.T + 1000 * sc'.e * sc'.T + 50 * sc'.e * Real.sqrt sc'.T +
        2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) := by
    have h1 : 2 * aux_sym_2804 (J₂.Y fun o => B₂ o + (((aux_sym_76 B (aux_sym_1850 X) o).val : ℕ) : ZMod (q₀ ^ k))) *
        Real.sqrt (Real.binEntropy p) ≤ 2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) :=
      mul_le_mul_of_nonneg_right (by linarith) aux_sym_8602
    linarith only [h_step_22255, hN, h1]
  have h_step_11166 : auxDef_10189 (aux_sym_76 B (aux_sym_1850 X)) (aux_sym_352 B X) := fun ω ω' h => by
    have h1 : B ω = B ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    simp only [aux_sym_76, aux_sym_1850, h1, h2]
  have h_step_17447 : auxDef_10189 (aux_sym_352 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) (aux_sym_352 B X) := fun ω ω' h => by
    have h1 : B ω = B ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    simp only [aux_sym_352, h1, h2]
  have h_step_37596 : auxDef_10189 (aux_sym_352 (aux_sym_76 B (aux_sym_1850 X)) (aux_sym_352 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))) (aux_sym_352 B X) :=
    fun ω ω' h => by
      have h1 := h_step_11166 ω ω' h
      have h2 := h_step_17447 ω ω' h
      simp only [aux_sym_352] at h1 h2 ⊢
      rw [h1, h2]
  have h_step_34407 : Indep (aux_sym_76 B (aux_sym_1850 X)) B₂ := Indep.mono h_step_40012.symm h_step_11166 (aux_sym_1069.aux_lem_22342 _)
  have hcard : (Fintype.card (ZMod (q₀ ^ k)) : ℝ) ≤ Real.exp sc'.T := by
    rw [ZMod.card]; exact h_step_31740.trans (Real.exp_le_exp.2 h_step_44630)
  have h_step_9247 : (Q : ℝ) / ((q₀ ^ k : ℕ) : ℝ) ≤ sc'.τ / 4 := by
    rw [hτ', div_le_div_iff₀ (by rw [Nat.cast_pow]; positivity) (by norm_num), Nat.cast_pow]
    linarith only [h_step_26672]
  have hO := MeasureZmodNs40.zmod_le_lem_34 hB₂ (V := fun o => (aux_sym_76 B (aux_sym_1850 X) o).val) (Q := Q) (fun o => ZMod.val_lt _)
  have hpr : aux_sym_297 (fun o => aux_sym_1850 (fun o => B₂ o + (((aux_sym_76 B (aux_sym_1850 X) o).val : ℕ) : ZMod (q₀ ^ k))) o ≠
      (fun b : ZMod (q₀ ^ k) => ((b.val : ℕ) : ℤ)) (B₂ o) + ((1 : ℕ) : ℤ) * aux_sym_1850 (aux_sym_76 B (aux_sym_1850 X)) o) ≤ sc'.τ / 4 := by
    refine le_trans (le_of_eq ?_) (hO.trans h_step_9247)
    congr 1
    funext o
    simp only [aux_sym_1850, Nat.cast_one, one_mul]
  have hd := AuxNs204.dist_le_of_zmod_coprime_lem w J₂ J' le_rfl (fun P _ => Nat.coprime_one_left P) hB₂.1 hcard h_step_1081.1 h_step_34407
    (fun b : ZMod (q₀ ^ k) => ((b.val : ℕ) : ℤ)) hL.1 hpr
  have hUV : Indep (aux_sym_352 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) B₂ :=
    Indep.mono h_step_40012.symm h_step_17447 (aux_sym_1069.aux_lem_22342 _)
  have h_step_45647 := Indep.mono h_step_40012.symm h_step_37596 (aux_sym_1069.aux_lem_22342 B₂)
  have h_step_55702 : Indep (fun o => B₂ o + (((aux_sym_76 B (aux_sym_1850 X) o).val : ℕ) : ZMod (q₀ ^ k)))
      (aux_sym_352 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) := Indep.mono hL.2 (aux_sym_1069.aux_lem_22342 _) h_step_17447
  have h_step_54573 := (aux_eq_zero_lem_205 (W := w.A.toAuxStruct53) h_step_55702 (J₂.fix _ hL.1)).2
  have h_step_27239 : Loc (aux_sym_352 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) := Loc.aux_sym_352 h_step_53770.1 (h_step_45997.1.aux_decl_1006 hUX)
  have h_step_5967 : H (aux_sym_352 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) ≤ 2 * sc.T := by
    have h1 := aux_le_lem_268 h_step_53770.1 (h_step_45997.1.aux_decl_1006 hUX)
    have h2 := aux_le_lem_9674 h_step_45997.1 hUX
    have h3 : H B = Real.log Q := by rw [h_step_53770.H, ZMod.card]
    have h4 : H X ≤ Real.log Q := by
      rw [h_step_45997.H, ZMod.card]
      exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) (by exact_mod_cast h_step_1917)
    linarith only [h1, h2, h3, h4, h_step_6634, aux_sym_9572]
  have aux_sym_8532 : H B₂ ≤ 2 * sc.T := by
    rw [hB₂.H, ZMod.card, Real.log_le_iff_le_exp (by rw [Nat.cast_pow]; positivity)]
    exact h_step_31740
  have hΛ : (1 : ℝ) ≤ sc.T ^ (c₁ + 2) := one_le_pow₀ aux_sym_9572
  have h_step_42392 := AuxNs204.AuxNs243.sqrt_le_of_dist_lem_2 w.A h_step_27239 hB₂.1 h_step_1081.1.1 hUV h_step_45647 (J₂.mean _ hL.1) (J'.mean _ h_step_1081.1)
    (J'.fix _ h_step_1081.1) hΛ h_step_814 h_step_5967 aux_sym_8532 hd h_step_16059 (by rw [h_step_54573]; linarith only [h_step_814])
  have hfin : aux_sym_6129 (J.Y (aux_sym_76 B (aux_sym_1850 X))) (aux_sym_9505 w.A.toAuxStruct53 B) ≤
      aux_sym_6129 (J'.Y (aux_sym_76 B (aux_sym_1850 X))) (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))) := by
    rw [hJ']
    have h_step_49234 : Indep B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s) := Indep.mono hBX (aux_sym_1069.aux_lem_22342 _) hUX
    rw [(aux_sym_9780 (W := w.A.toAuxStruct53) h_step_49234).1]
    have h1 := aux_lem_27896 (J.Y (aux_sym_76 B (aux_sym_1850 X))) (aux_sym_9505 w.A.toAuxStruct53 B)
      (aux_sym_9505 w.A.toAuxStruct53 fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))
    have h2 := (aux_eq_zero_lem_205 (W := w.A.toAuxStruct53) (Indep.mono h_step_1081.2 (aux_sym_1069.aux_lem_22342 _) hUX) (J.fix _ h_step_1081.1)).2
    linarith only [h1, h2]
  have hp0 : 0 ≤ p := by positivity
  have h_step_49394 : p ≤ (sc.T ^ (4 * (4 * c₁ + 16)))⁻¹ := by
    have h_step_13241 : sc.T ^ (4 * (4 * c₁ + 16)) ≤ sc.T ^ (aux_sym_2016 + 4 * (4 * c₁ + 16) + 4) :=
      pow_le_pow_right₀ aux_sym_9572 (by omega)
    have hm : (q₀ : ℝ) ^ m * sc.T ^ (4 * (4 * c₁ + 16)) ≤ Q :=
      le_trans (mul_le_mul_of_nonneg_left h_step_13241 (by positivity)) aux_sym_9943
    rw [hp, Nat.cast_pow, div_le_iff₀ h_step_18664, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hm
  have hnum := sqrt_le_lem_89 (cF := h_step_10013) h_step_49552 hT' aux_sym_7719 hp0 h_step_49394
  linarith only [hfin, h_step_42392, hnum]

end aux_sym_10207.AuxNs204.MeasureZmodNs99
