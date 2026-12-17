module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.ZMod.ZmodExpLogLe
public import Proofs.ZMod.ZmodLogSqrtLe
public import Proofs.Measure.MeasureZmodDistLe3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs3855

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem dist_le_of_zmod_log_lem_13 (h_step_37396 : θ ≤ 1) (hT : auxDef_12108 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (h_step_1093 : w.AuxNs3805 sc Q (fun m μ => min (a m μ) θ)) (h_step_6293 : w.AuxNs3805 sc Q (fun m μ => a m μ - θ))
    {h_step_49150 : ZmodDistLogStruct2 w sc q (fun m μ => min (a m μ) θ)} {h_step_44586 : ZmodDistLogStruct2 w sc q' (fun m μ => a m μ - θ)} (h_step_6966 : ZmodNnrealStruct h_step_49150) (h_step_25168 : ZmodNnrealStruct h_step_44586)
    {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    dist (h_step_49150.Y Z ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X') (h_step_44586.Y X') ≤ sc.T ^ (1 / 100 : ℝ) := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have h_step_8739 : ∀ {b : ℕ → ℝ → ℝ≥0} {Q₀ : ℕ} [NeZero Q₀], w.AuxNs3805 sc Q₀ b → integralNnrealFinsetDef sc.n b b ≤ s := by
    intro b Q₀ _ J
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h1 := sc.ω.aux_sym_7409
      rw [h] at h1
      simp at h1
    have hw := sc.aux_sym_7862 P hP
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
    have h_step_40752 : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
    calc integralNnrealFinsetDef sc.n b b ≤ sc.n * Real.log sc.Y :=
          log_le_of_measurable_nnreal_lem_2 J.aux_sym_3831.1 J.le_one h_step_40752
            (fun m μ h => ⟨(J.supp m μ h).1, (J.supp m μ h).2.trans_le (hw.1.trans hw.2)⟩)
      _ ≤ s := hT.2.1
  have hcell : ∀ {b : ℕ → ℝ → ℝ≥0} {q₀ : ℕ} [NeZero q₀] (ζ : ZmodDistLogStruct2 w sc q₀ b), ZmodNnrealStruct ζ →
      integralNnrealFinsetDef sc.n b b ≤ s → ∀ X : aux_sym_1797 → ZMod q₀, AuxNs2909 X → aux_sym_2804 (ζ.Y X) ≤ 2 * s := by
    intro b q₀ _ ζ hζ hg X hX
    have h1 := (abs_le.mp (hζ.aux_sym_9005 X hX)).2
    have h_step_47183 : 1 / sc.T ≤ 1 := (div_le_one aux_sym_4786).2 aux_sym_9572
    have hn := aux_sym_6881 (ζ.Y X)
    nlinarith
  have aux_sym_5944 : AuxNs2909 Z := AuxNs2909.aux_decl_90 (E := Z) (E' := X') h_step_24688
  have hX' : AuxNs2909 X' := AuxNs2909.snd (E := Z) (E' := X') h_step_24688
  have h_step_30448 : Real.log q' ≤ s := by
    have h_step_27720 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have aux_sym_2708 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ aux_sym_9572
    have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
    have h_step_27044 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h1 : (q' : ℝ) ≤ Q := by nlinarith
    exact (Real.log_le_log h_step_27720 h1).trans h_step_49029
  have hF : aux_sym_2804 (θ • aux_sym_9505 w.A.toAuxStruct53 X') ≤ s := by
    rw [aux_eq_lem_14871]
    have h1 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 X') ≤ √s :=
      aux_sym_9833.le_of_zmod_log_lem_13 w.A.toAuxStruct53 hX' id h_step_30448
    have h2 : √s ≤ s := by
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ s by linarith)
      have h4 := Real.sqrt_nonneg s
      nlinarith
    have hθ : (θ : ℝ) ≤ 1 := by exact_mod_cast h_step_37396
    have h5 := aux_sym_6881 (aux_sym_9505 w.A.toAuxStruct53 X')
    have aux_sym_10106 := θ.2
    nlinarith
  have hm := hcell h_step_49150 h_step_6966 (h_step_8739 h_step_1093) Z aux_sym_5944
  have hr := hcell h_step_44586 h_step_25168 (h_step_8739 h_step_6293) X' hX'
  have aux_sym_903 := aux_sym_9833.AuxNs1673.aux_le_lem_1798 (h_step_49150.Y Z) (θ • aux_sym_9505 w.A.toAuxStruct53 X')
  have hd := aux_sym_9833.dist_le_lem_201 (h_step_49150.Y Z ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X') (h_step_44586.Y X')
  have hfin : 5 * s ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hsplit : sc.T ^ (1 / 100 : ℝ) = s * sc.T ^ (9 / 1000 : ℝ) := by
      rw [hs, ← Real.rpow_add aux_sym_4786]
      norm_num
    have h_step_42554 : (10 : ℝ) ^ (45 : ℝ) ≤ sc.T ^ (9 / 1000 : ℝ) := by
      have e1 : (10 : ℝ) ^ (45 : ℝ) = ((10 : ℝ) ^ (5000 : ℝ)) ^ (9 / 1000 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      have e2 : (10 : ℝ) ^ (5000 : ℝ) = (10 : ℝ) ^ (5000 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 5000
      rw [e1, e2]
      exact Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    have h_step_13364 : (5 : ℝ) ≤ (10 : ℝ) ^ (45 : ℝ) := by
      have aux_sym_7858 : (10 : ℝ) ^ (45 : ℝ) = (10 : ℝ) ^ (45 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 45
      rw [aux_sym_7858]
      norm_num
    rw [hsplit]
    nlinarith
  linarith

end aux_sym_10207.aux_sym_7357.AuxNs3855
