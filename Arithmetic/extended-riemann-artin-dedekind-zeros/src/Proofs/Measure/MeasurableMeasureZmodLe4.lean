module
public import Proofs.Measure.MeasureLogNnrealDefs
import Proofs.Measure.MeasurableMeasureIntegrable95
import Proofs.Finset.LogFinsetCardNonempty

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357

namespace AuxNs5561

theorem log_le_lem_189 {T : ℝ} (hT : 100 ≤ T) : 1 ≤ Real.log T := by
  have he : Real.exp 1 ≤ T := le_trans (by linarith [Real.exp_one_lt_d9]) hT
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he

theorem log_le_lem_694 {T : ℝ} (hT : 100 ≤ T)
    (h_step_4520 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  have aux_sym_4786 : 0 < T := by linarith
  set lo : ℝ := T ^ (1 / 2000 : ℝ) with hlo
  have h_step_54627 : 0 ≤ lo := Real.rpow_nonneg aux_sym_4786.le _
  have hL := log_le_lem_189 hT
  have he1 : 1 ≤ Real.exp lo := Real.one_le_exp h_step_54627
  have aux_sym_1386 : Real.exp lo ≤ (⌈Real.exp lo⌉₊ : ℝ) := Nat.le_ceil _
  have aux_sym_5010 : (⌈Real.exp lo⌉₊ : ℝ) < Real.exp lo + 1 := Nat.ceil_lt_add_one (by positivity)
  have aux_sym_2439 : (0 : ℝ) < (⌈Real.exp lo⌉₊ : ℝ) := lt_of_lt_of_le (by norm_num) (he1.trans aux_sym_1386)
  refine ⟨⌈Real.exp lo⌉₊, by exact_mod_cast aux_sym_2439, ?_, ?_⟩
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (⌈Real.exp lo⌉₊ : ℝ) := Real.log_le_log (Real.exp_pos lo) aux_sym_1386
  · have h_step_1831 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hle : (⌈Real.exp lo⌉₊ : ℝ) ≤ Real.exp (lo + 1) := by
      rw [Real.exp_add]; nlinarith [Real.exp_pos lo]
    have h3 : Real.log (⌈Real.exp lo⌉₊ : ℝ)    ≤ lo + 1 :=
      (Real.log_le_log aux_sym_2439 hle).trans (Real.log_exp _).le
    linarith

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

theorem le_of_measurable_zmod_lem_4 (hT : auxDef_12108 sc) {Q r : ℕ} [NeZero Q] [NeZero r]
    {top a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc Q top) (ha : ∀ m, Measurable (a m)) (hle : ∀ m μ, a m μ ≤ top m μ)
    {ζ : ZmodDistLogStruct2 w sc r a} (hζ : ZmodNnrealStruct ζ) {X : aux_sym_1797 → ZMod r} (hX : AuxNs2909 X) :
    aux_sym_2804 (ζ.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have h_step_40752 : 1 ≤ sc.Y := by linarith [sc.aux_le_lem_6323]
  have h1 : ∀ m μ, a m μ ≤ 1 := fun m μ => (hle m μ).trans (J.le_one m μ)
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h => by
    have htop : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hle m μ).trans h0.le) zero_le)
    exact ⟨(J.supp m μ htop).1, lt_of_lt_of_le (J.supp m μ htop).2 sc.aux_le_lem_5434⟩
  have hg : integralNnrealFinsetDef sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := (log_le_of_measurable_nnreal_lem_2 ha h1 h_step_40752 hs).trans hT.2.1
  have hn := (abs_le.mp (hζ.aux_sym_9005 X hX)).2
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h1t : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  linarith

end AuxNs5561

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {aux_sym_8744 : aux_sym_6503} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem le_of_zmod_lem_36 (H : AuxStruct10 w sc aux_sym_8744 q q' p g g' top lam)
    {ζ : ZmodDistLogStruct2 w sc q (p + (1 - lam) • g)} (hζ : aux_sym_7357.ZmodNnrealStruct ζ)
    {Z : aux_sym_1797 → ZMod q} (aux_sym_5944 : AuxNs2909 Z) :
    aux_sym_2804 (ζ.Y Z) ≤ 10 * sc.T ^ (1 / 2000 : ℝ) := by
  have hT := H.aux_sym_4140
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  obtain ⟨Q, h_step_17208, h_step_18382, h_step_6071⟩ := AuxNs5561.log_le_lem_694 h_step_49552 H.aux_sym_7415
  haveI : NeZero Q := ⟨h_step_17208.ne'⟩
  obtain ⟨J⟩ := (H.aux_sym_8401 top H.aux_sym_3831.2.2.2 H.tiles.2.2.2 (fun _ _ => le_rfl)).1 Q h_step_18382 h_step_6071
  have hle : ∀ j μ, (p + (1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    have h := H.le_top j μ
    have hg := H.aux_sym_1786 j μ
    show p j μ + (1 - lam) * g j μ ≤ top j μ
    exact le_trans (by gcongr) h
  have hm : ∀ m, Measurable ((p + (1 - lam) • g) m) := fun m => by
    have h := (H.aux_sym_3831.1.1 m).add ((H.aux_sym_3831.2.1.1 m).const_smul (1 - lam))
    exact h
  have hn := AuxNs5561.le_of_measurable_zmod_lem_4 hT J hm hle hζ aux_sym_5944
  set s : ℝ := sc.T ^ (1 / 2000 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg aux_sym_4786.le _
  have hss : s ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h0 : 0 ≤ aux_sym_2804 (ζ.Y Z) := dist_nonneg
  by_contra hc
  push_neg at hc
  have := mul_self_lt_mul_self (by positivity) hc
  nlinarith

end aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131
