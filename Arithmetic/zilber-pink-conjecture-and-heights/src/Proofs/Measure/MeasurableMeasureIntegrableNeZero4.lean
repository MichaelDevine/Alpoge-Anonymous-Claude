module
public import Proofs.Measure.MeasurableMeasureZmod70
public import Proofs.Measure.MeasurableMeasureIntegralNeZero8
public import Proofs.Measure.MeasureZmodDist64
public import Proofs.Measure.MeasureZmodDistLe73
public import Proofs.Measure.MeasureZmodDist69
public import Proofs.Measure.MeasureZmodDistLe83
public import Proofs.Measure.MeasureZmodNnreal34
public import Proofs.Measure.MeasureZmodNnreal37
public import Proofs.Measure.MeasurableMeasureIntegral110
public import Proofs.General.LogSqrtLe5
public import Proofs.Prime.PrimeLogNnrealEq2
public import Proofs.ZMod.ZmodPrimeNnreal25

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020

set_option maxHeartbeats 800000 in
theorem measurable_integral_ne_zero_lem_2 : ∃ c : ℕ, ∀ (w : AuxNs1686) (ω : AuxNs26) (S G L l B e : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (f : ℝ → ℝ≥0),
    AuxNs6363 ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → e ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => f μ / l.toNNReal) (fun _ => q₀) B e →
    w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => nnreal_aux_2 k f μ / l.toNNReal) (fun _ => q)
      (B + Real.log (Nat.sqrt q) * (2 * (∫ μ, (nnreal_aux_2 k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * L ^ c)
      (e + 10 / S) := by
  obtain ⟨aux_sym_3954, hW⟩ := measurable_integral_ne_zero_lem_3
  refine ⟨aux_sym_3954 + 1, ?_⟩
  intro w ω S G L l B e k b q q₀ _ _ f hreg hL2 hLc h_step_39578 h_step_660 h_step_51715 aux_sym_7560 hfm hfl hfμ aux_sym_6822 hPl aux_sym_9068 h_step_22207 h_step_29513 h_step_37051
    hbq h_step_7959 hB he hq₀ h_step_3908 L' hL'
  set a₀ : ℝ → ℝ≥0 := fun μ => f μ / l.toNNReal with ha₀
  set a₁ : ℝ → ℝ≥0 := fun μ => nnreal_aux_2 k f μ / l.toNNReal with ha₁
  set a₂ : ℝ → ℝ≥0 := fun μ => (f μ - nnreal_aux_2 k f μ) / l.toNNReal with ha₂
  set Q : ℕ := Nat.sqrt q with hQ
  have hS : 100 ≤ S := hreg.1
  have aux_sym_8036 : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.aux_sym_7409
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := aux_sym_8036
  have aux_sym_2961 : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) h_step_51715
  have h_step_5550 : (7 : ℝ) ≤ P₀ := by
    have h1 := hPl P₀ hP₀
    have h2 : (100 : ℝ) ^ 120 ≤ l ^ 2 := by
      calc (100 : ℝ) ^ 120 = ((100 : ℝ) ^ 60) ^ 2 := by ring
        _ ≤ (S ^ 60) ^ 2 := by gcongr
        _ ≤ l ^ 2 := by gcongr
    have h3 : (7 : ℝ) ≤ 100 ^ 120 := by norm_num
    linarith
  have hb2 : 2 ≤ b := by
    have h1 := h_step_29513 P₀ hP₀
    have h2 : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ (by linarith)
    have h3 : (2 : ℝ) ≤ b := by nlinarith
    exact_mod_cast h3
  have aux_sym_1386 : 1 ≤ q := le_trans (Nat.one_le_pow _ _ (by omega)) hbq
  have h_step_25701 : 2 ≤ b ∧ 1 ≤ q / Nat.sqrt q := by
    refine ⟨hb2, ?_⟩
    exact Nat.div_pos (Nat.sqrt_le_self q) (Nat.sqrt_pos.2 (by omega))
  haveI : NeZero (q / Nat.sqrt q) := ⟨by have := h_step_25701.2; omega⟩
  have h_step_8232 : L ≤ S := le_trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero aux_sym_3954)) hLc
  have h_step_7542 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := hPl P hP
    have h2 : (100 : ℝ) ^ 120 ≤ l ^ 2 := by
      calc (100 : ℝ) ^ 120 = ((100 : ℝ) ^ 60) ^ 2 := by ring
        _ ≤ (S ^ 60) ^ 2 := by gcongr
        _ ≤ l ^ 2 := by gcongr
    have h3 : (7 : ℝ) ≤ 100 ^ 120 := by norm_num
    exact_mod_cast (by linarith : (7 : ℝ) ≤ P)
  have h_step_2542 : Measurable a₀ := hfm.div_const _
  have h_step_30512 : ∀ μ, a₀ μ ≤ 1 := fun μ =>
    div_le_one_of_le₀ ((Real.le_toNNReal_iff_coe_le (by linarith)).2 (hfl μ)) bot_le
  set h_step_43083 : aux_sym_1797 → ZMod q := L' ()
  have h_step_14704 : AuxNs2909 h_step_43083 := aux_lem_17925 hL' (Equiv.funUnique Unit (ZMod q))
  obtain ⟨X, Y, hXY, hm⟩ := zmod_sqrt_le_lem_2 (k := k) (q₀ := q₀) (q' := q / Nat.sqrt q) h_step_25701.1 hbq hq₀ rfl h_step_14704
  have h_step_45997 : AuxNs2909 fun o (_ : Unit) => X o := aux_lem_17925 (aux_sym_9113 hXY) (Equiv.funUnique Unit (ZMod q₀)).symm
  have h_step_37984 := h_step_3908 (fun _ => X) h_step_45997
  obtain ⟨y, f₀, hy, hf₀, h_step_31907, h_step_29904⟩ : ∃ (y : w.A.M.F) (f₀ : Nat.Primes → ℝ), IsRat w.d y (100 * L ^ 2) B ∧
      (∀ P, 0 ≤ f₀ P) ∧ ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ 1), AuxNs2068 (aux_sym_358 S) E (aux_sym_1850 X) →
        dist (w.A.auxDef_6224 P y) (w.aux_sym_2265 P a₀ (aux_sym_1611 (P : ℕ) 0 ∘ E)) ≤ f₀ P := by
    have h_step_3109 : AuxNs2219 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 a₀) := by
      refine ⟨fun P _ => ⟨fun _ => of_measurable_nnreal_lem_8 h_step_2542 ⟨1, h_step_30512⟩, fun _ m μ => ?_⟩, ?_, fun P hP => ?_⟩
      · by_cases hm0 : m = 0
        · simp only [aux_sym_8013, hm0, if_true]
          have h1 : (a₀ μ : ℝ) ≤ 1 := by exact_mod_cast h_step_30512 μ
          linarith
        · simp only [aux_sym_8013, hm0, if_false]
          simp; linarith
      · simp; linarith
      · have := h_step_660 P hP
        simp only [Nat.cast_one, one_mul]
        linarith
    have h_step_16128 : AuxNs2627 ω S 1 (fun (_ : Unit) => q₀) := by
      have h_step_52966 : b ≤ q₀ := by
        rw [hq₀]
        exact Nat.le_mul_of_pos_left b (Nat.sqrt_pos.2 (by omega))
      have h_step_33720 : q₀ ≤ q * q := by
        rw [hq₀]
        exact Nat.mul_le_mul (Nat.sqrt_le_self q) (le_trans (Nat.le_self_pow (by norm_num) b) hbq)
      intro _
      refine ⟨?_, fun P hP => ?_⟩
      · have aux_sym_2439 : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
        have h1 : Real.log q₀ ≤ Real.log   ((q : ℝ) * q) :=
          Real.log_le_log aux_sym_2439 (by exact_mod_cast h_step_33720)
        rw [Real.log_mul (by positivity)   (by positivity)] at h1
        have h2 := LogSqrtNs11.aux_le_lem_9977         (S := S) (by linarith)
        linarith
      · have h1 := h_step_29513 P hP
        have h2 : (b : ℝ) ≤ q₀ := by exact_mod_cast h_step_52966
        have h3 : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h4 : (0 : ℝ) ≤ P := by positivity
        simp only [pow_one]
        nlinarith [mul_le_mul_of_nonneg_left h3 h4]
    have aux_sym_4786 := aux_lem_33213 (by linarith) h_step_3109 h_step_16128 h_step_45997
    have aux_sym_446 := AuxNs1686.AuxNs3528.aux_decl_133 hreg aux_sym_4786 (le_trans he (le_trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)) (by norm_num))) h_step_37984 (ν := Real.sqrt L)
      (Real.one_le_sqrt.2 (by linarith))
      ((Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ S) (by norm_num : 1 ≤ 4)]⟩)
      (fun P hP E hE => by
        rw [AuxNs1686.eq_of_zmod_nnreal_lem_38]
        have h_step_4308 : AuxNs2909 (E ()) := aux_lem_17925 hE (Equiv.funUnique Unit _)
        rw [w.eq_of_measurable_zmod_lem_3 (h_step_7542 P hP) h_step_2542 ⟨1, h_step_30512⟩ h_step_4308]
        exact le_trans (w.log_sqrt_le_of_measurable_lem P h_step_2542 h_step_30512 (aux_sym_4366.aux_sym_1928 h_step_4308 Nat.one_pos))
          (Real.sqrt_le_sqrt (h_step_660 P hP)))
    obtain ⟨y, f₀, hy, hf₀, h_step_31907, h_step_29904⟩ := aux_sym_446.mono (LogSqrtNs11.log_le_lem_319 hS hL2 h_step_39578) le_rfl le_rfl
    refine ⟨y, f₀, hy, hf₀, h_step_31907, fun P hP E hE => ?_⟩
    have h := h_step_29904 P hP (fun _ => E) (of_zmod_lem_143 hE)
    rw [AuxNs1686.eq_of_zmod_nnreal_lem_38] at h
    dsimp only at h
    rwa [w.eq_of_measurable_zmod_lem_3 (h_step_7542 P hP) h_step_2542 ⟨1, h_step_30512⟩ hE.1] at h
  have h_step_12206 : ∀ P ∈ ω.S, ∃ E E₀ : aux_sym_1797 → ZMod ((P : ℕ) ^ 1), AuxNs2909 (aux_sym_352 E E₀) ∧
      Indep E₀ (aux_sym_352 (aux_sym_1850 h_step_43083) E) ∧ AuxNs2068 (aux_sym_358 S) E (aux_sym_1850 h_step_43083) ∧ AuxNs2068 (aux_sym_358 S) E₀ (aux_sym_1850 Y) ∧
      ∀ v : ℕ, v < k → AuxNs2068 (aux_sym_358 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (aux_sym_1850 (aux_sym_76 X fun o => -(v : ℤ) * aux_sym_1850 Y o)) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ 1) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hPb := h_step_29513 P hP
    have h_step_52096 : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ (by linarith)
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hmb : (P : ℕ) ^ 1 ≤ b := by
      have : (P : ℝ) ≤ b := by nlinarith
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ b)
    obtain ⟨E, E₀, h1, h2, h3, h4, h5⟩ := hm ((P : ℕ) ^ 1) hmb
    have aux_sym_10693 : (k : ℝ) ≤ P := by
      have h1 := hPl P hP
      have h2 : L ^ 2 ≤ l ^ 2 := by
        have : L ≤ l := le_trans h_step_8232 (le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_step_51715)
        gcongr
      nlinarith [h_step_22207, h1, h2, sq_nonneg l]
    have hqb : (b : ℝ) ≤ q := by exact_mod_cast le_trans (Nat.le_self_pow (by norm_num) b) hbq
    have aux_sym_989 : (0 : ℝ) < b := by linarith [mul_pos (mul_pos (by norm_num : (0:ℝ) < 8) hP0) (by positivity : (0:ℝ) < S ^ 21)]
    have hm1 : ((P : ℕ) ^ 1 : ℕ) = (P : ℕ) := pow_one _
    have h_step_31128 := LogSqrtNs11.aux_le_lem_10164 (S := S) (k := 0) (by linarith) hP0 hPb (by linarith) le_rfl
    have h_step_26672 := LogSqrtNs11.aux_le_lem_10164 (S := S) (by linarith) hP0 hPb aux_sym_10693 (Nat.cast_nonneg k)
    refine ⟨E, E₀, h1, h2, ⟨aux_sym_9113 h1, ?_⟩, ⟨aux_sym_10511 h1, ?_⟩, fun v aux_sym_6589 => ⟨?_, ?_⟩⟩
    · refine le_trans h3 (le_trans ?_ h_step_31128)
      push_cast [hm1]
      rw [div_le_div_iff₀ (by positivity) aux_sym_989]
      nlinarith
    · refine le_trans h4 (le_trans ?_ h_step_31128)
      push_cast [hm1]
      rw [div_le_div_iff_of_pos_right aux_sym_989]
      nlinarith
    · set c : ZMod ((P : ℕ) ^ 1) := ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1))
      let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) :=
        ⟨fun x => (x.1 - c * x.2, x.2), fun x => (x.1 + c * x.2, x.2), fun x => by simp, fun x => by simp⟩
      exact aux_sym_9113 (aux_lem_17925 h1 e)
    · refine le_trans (h5 v aux_sym_6589.le) (le_trans ?_ h_step_26672)
      push_cast [hm1]
      exact le_rfl
  obtain ⟨u, g, hu, hg, aux_sym_1561, hgm⟩ := hW w ω S G L l B (e + 1 / S) (100 * L ^ 2) k q₀ (q / Nat.sqrt q) Q f X Y y f₀
    hreg hL2 (LogSqrtNs11.aux_le_lem_2054 (by linarith) hLc) h_step_39578 h_step_660 h_step_51715 aux_sym_7560 hfm hfl hfμ aux_sym_6822 hPl aux_sym_9068 h_step_22207
    (Nat.sqrt_pos.2 (by omega))
    (le_trans (Real.log_le_log (by exact_mod_cast Nat.sqrt_pos.2 (by omega)) (by exact_mod_cast Nat.sqrt_le_self q)) h_step_7959)
    hB (by have := LogSqrtNs11.aux_le_lem_7070 (S := S) (by linarith); linarith)
    hXY hy le_rfl hf₀ h_step_31907 h_step_29904 (fun P hP => by
      obtain ⟨E, E₀, h1, -, -, -, h5⟩ := h_step_12206 P hP
      exact ⟨E, E₀, h1, h5⟩)
  have h_step_36628 : Loc (aux_sym_1850 h_step_43083) := by
    obtain ⟨I, hI⟩ := h_step_14704.1
    exact ⟨I, fun ω ω' h => by simp only [aux_sym_1850, hI h]⟩
  have h_step_37099 : Loc (aux_sym_1850 Y) := by
    obtain ⟨I, hI⟩ := (aux_sym_10511 hXY).1
    exact ⟨I, fun ω ω' h => by simp only [aux_sym_1850, hI h]⟩
  have h_step_48208 : ∀ μ, nnreal_aux_2 k f μ ≤ f μ := fun μ => max_le tsub_le_self (half_le_self bot_le)
  have aux_sym_8293 : Measurable (nnreal_aux_2 k f) :=
    (hfm.sub (measurable_id.real_toNNReal.div_const _)).max (hfm.div_const _)
  have h_step_13952 : Measurable a₁ := aux_sym_8293.div_const _
  have h_step_7311 : Measurable a₂ := (hfm.sub aux_sym_8293).div_const _
  have h_step_44464 : ∀ μ, a₁ μ ≤ 1 := fun μ => le_trans (div_le_div_of_nonneg_right (h_step_48208 μ) bot_le) (h_step_30512 μ)
  have h_step_11181 : ∀ μ, a₂ μ ≤ 1 := fun μ => le_trans (div_le_div_of_nonneg_right tsub_le_self bot_le) (h_step_30512 μ)
  choose AuxNs6840 h_step_43207 hp1 hp2 hp3 h_step_24319 aux_sym_8215 using h_step_12206
  set aux_sym_5670 : Unit ⊕ Unit → aux_sym_1797 → ℤ := Sum.elim (fun _ => aux_sym_1850 h_step_43083) (fun _ => aux_sym_1850 Y) with hV2
  set E2 : (P : Nat.Primes) → Unit ⊕ Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ 1) := fun P =>
    if hP : P ∈ ω.S then Sum.elim (fun _ => AuxNs6840 P hP) (fun _ => h_step_43207 P hP) else fun _ _ => 0 with aux_sym_2947
  have aux_sym_10464 : AuxNs5212 ω S 1 (fun (P : Nat.Primes) => Sum.elim ((fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 a₁) P)
      ((fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 a₂) P)) aux_sym_5670 := by
    refine ⟨fun α => ?_, ?_, fun P hP => ⟨fun α => ?_, fun α m μ => ?_, ?_, ?_⟩⟩
    · cases α with
      | inl _ => exact h_step_36628
      | inr _ => exact h_step_37099
    · simp; linarith
    · cases α with
      | inl _ => exact of_measurable_nnreal_lem_8 h_step_13952 ⟨1, h_step_44464⟩
      | inr _ => exact of_measurable_nnreal_lem_8 h_step_7311 ⟨1, h_step_11181⟩
    · have h1 : ∀ γ : ℝ → ℝ≥0, (∀ μ, γ μ ≤ 1) → ∀ m μ, (aux_sym_8013 γ m μ : ℝ) ≤ S := fun γ hγ m μ => by
        by_cases hm0 : m = 0
        · simp only [aux_sym_8013, hm0, if_true]
          have : (γ μ : ℝ) ≤ 1 := by exact_mod_cast hγ μ
          linarith
        · simp only [aux_sym_8013, hm0, if_false]
          simp; linarith
      cases α with
      | inl _ => exact h1 a₁ h_step_44464 m μ
      | inr _ => exact h1 a₂ h_step_11181 m μ
    · have := h_step_660 P hP
      simp only [Nat.cast_one, one_mul]
      linarith
    · exact ⟨Sum.elim (fun _ => AuxNs6840 P hP) (fun _ => h_step_43207 P hP), of_zmod_lem_251 (hp3 P hP) (h_step_24319 P hP) (hp1 P hP)⟩
  have aux_sym_9572 : AuxNs5212 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 a₁) (fun _ => aux_sym_1850 h_step_43083) := by
    refine ⟨fun _ => h_step_36628, ?_, fun P hP => ⟨fun _ => of_measurable_nnreal_lem_8 h_step_13952 ⟨1, h_step_44464⟩, fun _ m μ => ?_, ?_,
      ⟨fun _ => AuxNs6840 P hP, of_zmod_lem_143 (hp3 P hP)⟩⟩⟩
    · simp; linarith
    · by_cases hm0 : m = 0
      · simp only [aux_sym_8013, hm0, if_true]
        have : (a₁ μ : ℝ) ≤ 1 := by exact_mod_cast h_step_44464 μ
        linarith
      · simp only [aux_sym_8013, hm0, if_false]
        simp; linarith
    · have := h_step_660 P hP
      simp only [Nat.cast_one, one_mul]
      linarith
  have h_step_7296 : 0 ≤ aux_sym_358 S := by unfold aux_sym_358; positivity
  have aux_sym_2947 : ∀ P ∈ ω.S, AuxNs1163 (4 * aux_sym_358 S) (E2 P) aux_sym_5670 := by
    intro P hP
    have h := of_zmod_lem_251 (hp3 P hP) (h_step_24319 P hP) (hp1 P hP)
    show AuxNs1163 _ (if hP : P ∈ ω.S then Sum.elim (fun _ => AuxNs6840 P hP) (fun _ => h_step_43207 P hP) else fun _ _ => 0) aux_sym_5670
    rw [dif_pos hP]
    exact ⟨h.1, fun α => le_trans (h.2 α) (by linarith)⟩
  have h_step_8237 : ω.AuxNs6603 (S⁻¹ ^ 9) fun P => dist (w.A.auxDef_6224 P u)
      (w.aux_decl_413 P 1 ((fun (P : Nat.Primes) => Sum.elim ((fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 a₁) P)
        ((fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 a₂) P)) P) (E2 P)) ≤ g P + S⁻¹ ^ 2 := by
    refine AuxNs26.AuxNs6603.mono (ω := ω) hgm (by rw [inv_pow]) fun P hP hQ => ?_
    have h := hQ (AuxNs6840 P hP) (h_step_43207 P hP) (hp1 P hP) (aux_sym_8215 P hP)
    show dist _ (w.aux_decl_413 P 1 _ (if hP : P ∈ ω.S then Sum.elim (fun _ => AuxNs6840 P hP) (fun _ => h_step_43207 P hP) else fun _ _ => 0)) ≤ _
    rw [dif_pos hP, AuxNs1686.eq_of_zmod_nnreal_lem_78]
    dsimp only [Sum.elim_inl, Sum.elim_inr]
    rw [w.eq_of_measurable_zmod_lem_3 (h_step_7542 P hP) h_step_13952 ⟨1, h_step_44464⟩ (aux_sym_9113 (hp1 P hP)),
      w.eq_of_measurable_zmod_lem_3 (h_step_7542 P hP) h_step_7311 ⟨1, h_step_11181⟩ (aux_sym_10511 (hp1 P hP)), inv_pow]
    exact h
  have he1 : e ≤ 1 := le_trans he (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have h_step_1022 : 1 / S ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h_step_28605 : 7 / S ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h_step_8187 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.sqrt_pos.2 (by omega)
  have h_step_4010 : 0 ≤ Real.log Q := Real.log_nonneg h_step_8187
  have h_step_6634 : Real.log Q ≤ S ^ (1 / 4 : ℝ) :=
    le_trans (Real.log_le_log (by linarith) (by exact_mod_cast Nat.sqrt_le_self q)) h_step_7959
  have h_step_43288 := LogSqrtNs11.aux_le_lem_9977 (S := S) (by linarith)
  have h_step_53047 : L ^ aux_sym_3954 ≤ S := LogSqrtNs11.aux_le_lem_2054 (by linarith) hLc
  have h_step_6905 : 1 ≤ L ^ aux_sym_3954 := one_le_pow₀ (by linarith)
  have h_step_16026 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_step_51715
  have h_step_45232 : 0 ≤ ∫ μ, (f μ : ℝ) := integral_nonneg fun μ => (f μ).2
  have h_step_50488 : ∫ μ, (nnreal_aux_2 k f μ : ℝ) ≤ 2 * l ^ 2 := by
    have hle : ∀ μ, (nnreal_aux_2 k f μ : ℝ) ≤ Set.indicator (Set.Icc 1 (2 * l)) (fun _ => l) μ := by
      intro μ
      by_cases hμ : μ ∈ Set.Icc 1 (2 * l)
      · rw [Set.indicator_of_mem hμ]
        exact le_trans (by exact_mod_cast h_step_48208 μ) (hfl μ)
      · rw [Set.indicator_of_notMem hμ]
        have h0 : f μ = 0 := by
          by_contra h0
          exact hμ (aux_sym_6822 μ h0)
        have h3 := h_step_48208 μ
        rw [h0] at h3
        have h2 : nnreal_aux_2 k f μ = 0 := le_antisymm h3 bot_le
        simp [h2]
    have hint : Integrable (Set.indicator (Set.Icc 1 (2 * l)) (fun _ : ℝ => l)) :=
      (integrable_indicator_iff measurableSet_Icc).2 continuous_const.integrableOn_Icc
    calc ∫ μ, (nnreal_aux_2 k f μ : ℝ) ≤ ∫ μ, Set.indicator (Set.Icc 1 (2 * l)) (fun _ : ℝ => l) μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (nnreal_aux_2 k f μ).2) hint
            (Filter.Eventually.of_forall hle)
      _ = (2 * l - 1) * l := by
          rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      _ ≤ 2 * l ^ 2 := by nlinarith
  have h_step_42392 : 2 * (∫ μ, (nnreal_aux_2 k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l ≤ 4 * l := by
    rw [div_sub_div_same, div_le_iff₀ (by linarith)]
    nlinarith
  have hT : Real.log Q * (2 * (∫ μ, (nnreal_aux_2 k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) ≤ 2 * l * S := by
    have h1 := mul_le_mul_of_nonneg_left h_step_42392 h_step_4010
    have h2 := mul_le_mul_of_nonneg_right h_step_6634 (by linarith : (0 : ℝ) ≤ 4 * l)
    have h3 := mul_le_mul_of_nonneg_left h_step_43288 (by linarith : (0 : ℝ) ≤ 2 * l)
    nlinarith
  have h_step_53770 : B + Real.log Q * (2 * (∫ μ, (nnreal_aux_2 k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * L ^ aux_sym_3954 ≤ 4 * G := by
    have h2 : l * L ^ aux_sym_3954 ≤ l * S := mul_le_mul_of_nonneg_left h_step_53047 (by linarith)
    have h4 : l * S ≤ l * l := mul_le_mul_of_nonneg_left h_step_16026 (by linarith)
    nlinarith
  have hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ 1)),
      AuxNs1163 (aux_sym_358 S) (Sum.elim E E') (Sum.elim (fun _ => aux_sym_1850 h_step_43083) (fun _ => aux_sym_1850 Y)) ∧
        Indep (fun o α => E' α o) (aux_sym_352 (fun o (_ : Unit) => aux_sym_1850 h_step_43083 o) (fun o α => E α o)) := by
    intro P hP
    refine ⟨fun _ => AuxNs6840 P hP, fun _ => h_step_43207 P hP, of_zmod_lem_251 (hp3 P hP) (h_step_24319 P hP) (hp1 P hP), ?_⟩
    refine (hp2 P hP).mono (fun o o' h => ?_) (fun o o' h => ?_)
    · funext _
      simp only [h]
    · have h1 : aux_sym_1850 h_step_43083 o = aux_sym_1850 h_step_43083 o' := congrArg Prod.fst h
      have h2 : AuxNs6840 P hP o = AuxNs6840 P hP o' := congrArg Prod.snd h
      simp only [aux_sym_352, h1, h2]
  have h_step_18966 := w.of_zmod_dist_lem_12 hreg aux_sym_10464 hu le_rfl E2 aux_sym_2947 hg (e := e + 1 / S + 7 / S) (by linarith)
    (by linarith) h_step_8237
  have h_step_31071 := AuxNs1686.AuxNs3528.drop (a := fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 a₁)
    (a' := fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 a₂) (V := fun _ => aux_sym_1850 h_step_43083) (V' := fun _ => aux_sym_1850 Y)
    hreg aux_sym_10464 aux_sym_9572 hind h_step_53770 (by linarith) h_step_18966
  have hV : (fun α => aux_sym_1850 (L' α)) = fun (_ : Unit) => aux_sym_1850 h_step_43083 := by
    funext α
    rfl
  rw [hV]
  refine h_step_31071.mono ?_ ?_
  · have h_step_52864 : S ^ 30 ≤ l := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num : 30 ≤ 60)) h_step_51715
    have hA : l ≤ l * L ^ aux_sym_3954 := le_mul_of_one_le_right (by linarith) h_step_6905
    have aux_sym_4104 := mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ l * L ^ aux_sym_3954)
    rw [pow_succ L aux_sym_3954]
    have aux_sym_8842 : l * (L ^ aux_sym_3954 * L) = l * L ^ aux_sym_3954 * L := by ring
    rw [aux_sym_8842]
    linarith
  · exact le_of_eq (by ring)

end aux_sym_9833
