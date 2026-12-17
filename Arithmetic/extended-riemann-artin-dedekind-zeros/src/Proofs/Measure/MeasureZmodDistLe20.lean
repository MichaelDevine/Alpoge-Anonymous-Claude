module
public import Proofs.Measure.MeasureLogNnrealDefs
public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasurableMeasureZmod22
public import Proofs.Measure.MeasureZmodDistLe16
public import Proofs.Metric.DistNnrealFinset18
public import Proofs.Metric.ZmodDistLog2
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Measure.MeasureZmodPrime101

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {aux_sym_8744 : aux_sym_6503} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem dist_le_of_zmod_log_lem_5 (hT : aux_sym_7357.auxDef_12108 sc) {a : ℕ → ℝ → ℝ≥0} {Q : ℕ} [NeZero Q] (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : w.AuxNs3805 sc Q a) {B : aux_sym_1797 → ZMod Q} (hB : AuxNs2909 B) :
    dist (J.Y fun o => -B o) (J.Y B) ≤ 100 * sc.e := by
  have hτ : 0 < sc.τ := sc.aux_sym_3445
  have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_6099 : AuxNs2909 fun o => -B o := AuxNs2909.comp hB (aux_sym_1256.aux_lem_18682 (Equiv.neg (ZMod Q)))
  have hB0 : aux_sym_297 (fun o => B o = 0) = 1 / Q := by
    have h := hB.2 0
    rw [ZMod.card] at h
    exact h
  have h_step_50292 : sc.ω.AuxNs6603 (1 / 2) fun P =>
      dist (w.A.auxDef_6224 P (J.Y fun o => -B o)) (w.A.auxDef_6224 P (J.Y B)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.AuxNs6603 sc.e _ := J.names (fun o => -B o) h_step_6099
    have n₂ : sc.ω.AuxNs6603 sc.e _ := J.names B hB
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω n₁ n₂)
      (by linarith [le_trans sc.aux_sym_2272 (one_div_le_one_div_of_le (by norm_num) sc.aux_sym_5686)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
    set m : ℕ := (P : ℕ) ^ sc.n with hm
    have hm1 : (1 : ℝ) ≤ m := by
      have : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
      exact_mod_cast this
    have h_step_40041 : (m : ℝ) / Q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_step_17208, hm]
      push_cast
      have h_step_43576 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_43370 _
      linarith only [h_step_43576, J.hat]
    have h_step_2384 : (1 : ℝ) / Q ≤ sc.τ / 10 := le_trans (div_le_div_of_nonneg_right hm1 h_step_17208.le) h_step_40041
    obtain ⟨E, h_step_50981, h_step_25703⟩ := aux_lem_4050 (m := m) hB
    set c : ZMod m := ((Q : ℤ) : ZMod m) with hc
    have h_step_27798 : AuxNs2909 fun o => c - E o := AuxNs2909.comp h_step_50981 (aux_sym_1256.aux_lem_18682 (Equiv.subLeft c))
    have h_step_29080 : AuxNs2068 sc.τ E (aux_sym_1850 B) := ⟨h_step_50981, by linarith⟩
    have h_step_55779 : AuxNs2068 sc.τ (fun o => c - E o) (aux_sym_1850 fun o => -B o) := by
      refine ⟨h_step_27798, ?_⟩
      have hsum := AuxNs325.aux_le_lem_2945 (B := fun o => E o ≠ aux_sym_4713 m (aux_sym_1850 B) o) (C := fun o => B o = 0)
        (A := fun o => c - E o ≠ aux_sym_4713 m (aux_sym_1850 fun o => -B o) o) ?_
      · rw [hB0] at hsum
        linarith
      · intro o hB' hC hA
        apply hA
        push_neg at hB' hC
        simp only [aux_sym_4713, aux_sym_1850] at hB' ⊢
        rw [ZMod.neg_val, if_neg hC, hB', hc]
        have hle : (B o).val ≤ Q := (ZMod.val_lt (B o)).le
        push_cast [hle]
        ring
    have d₁ := h₁ _ h_step_55779
    have d₂ := h₂ E h_step_29080
    have hcone : w.aux_decl_194 P sc.n a (fun o => c - E o) = w.aux_decl_194 P sc.n a E := by
      simp only [AuxNs1686.aux_decl_194, dif_pos h7]
      congr 1
      have hneg := aux_sym_9833.Cone.aux_eq_lem_3254 (w.sys P h7) J.aux_sym_3831 h_step_27798
      have h_step_13830 : AuxNs2909 fun o => -(c - E o) := AuxNs2909.comp h_step_27798 (aux_sym_1256.aux_lem_18682 (Equiv.neg (ZMod m)))
      have aux_sym_3024 := aux_sym_9833.Cone.dist_le_of_zmod_nnreal_lem_13 (w.sys P h7) J.aux_sym_3831 (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_step_13830 h_step_50981
      have hdiff : (fun o => -(c - E o) - E o) = fun _ => -c := funext fun o => by ring
      have h_step_8519 : H (fun o => -(c - E o) - E o) = 0 := by
        rw [hdiff]
        refine le_antisymm ?_ (aux_le_lem_8290 _)
        have h1 := aux_le_lem_9674 (aux_sym_4249.aux_sym_1256.AuxNs325.aux_lem_10750 ()) (Z' := fun _ : aux_sym_1797 => -c) (fun _ _ _ => rfl)
        have h2 := log_card_le_lem_38 (aux_sym_4249.aux_sym_1256.AuxNs325.aux_lem_10750 ())
        simp only [Fintype.card_unit, Nat.cast_one, Real.log_one] at h2
        linarith
      rw [h_step_8519, Real.sqrt_zero, mul_zero] at aux_sym_3024
      rw [← hneg]
      exact dist_le_zero.mp aux_sym_3024
    calc dist (w.A.auxDef_6224 P (J.Y fun o => -B o)) (w.A.auxDef_6224 P (J.Y B))
        ≤ dist (w.A.auxDef_6224 P (J.Y fun o => -B o)) (w.aux_decl_194 P sc.n a fun o => c - E o) +
          dist (w.aux_decl_194 P sc.n a fun o => c - E o) (w.A.auxDef_6224 P (J.Y B)) := dist_triangle _ _ _
      _ ≤ sc.e + sc.e := by
          refine add_le_add d₁ ?_
          rw [hcone, dist_comm]; exact d₂
      _ = 2 * sc.e := by ring
  have hc : Loc fun _ : aux_sym_1797 => () := aux_sym_4249.aux_sym_1256.AuxNs325.aux_lem_10750 ()
  have hH : H (fun _ : aux_sym_1797 => ()) ≤ sc.G := by
    have h1 := log_card_le_lem_38 hc
    simp only [Fintype.card_unit, Nat.cast_one, Real.log_one] at h1
    linarith [sc.aux_sym_5686, sc.aux_sym_10381]
  have hG : 100 ≤ sc.G := le_trans sc.aux_sym_5686 sc.aux_sym_10381
  have he : 0 < sc.e := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 := le_trans sc.aux_sym_2272 (by rw [div_le_one (by linarith [sc.aux_sym_5686])]; linarith [sc.aux_sym_5686])
  have hF0 : (aux_sym_9505 w.A.toAuxStruct53 fun _ : aux_sym_1797 => ()).aux_sym_181 = 0 := (w.A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_step_51979 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := aux_lem_15272 w hc hsq he he1 (by rw [h_step_51979]; exact hH)
  rw [h_step_51979] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have h_step_12167 : sc.ω.AuxNs6603 (1 / 2) fun P =>
      dist (w.A.auxDef_6224 P (J.Y fun o => -B o) ⊞₂ w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 fun _ : aux_sym_1797 => ()))
        (w.A.auxDef_6224 P (J.Y B) ⊞₂ w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 fun _ : aux_sym_1797 => ())) ≤ 2 * sc.e := by
    refine AuxNs26.AuxNs6603.mono sc.ω h_step_50292 le_rfl ?_
    intro P _ hd
    refine le_trans (dist_lem_19 _ _ _ _) ?_
    rw [dist_self, add_zero]
    exact hd
  have key := w.dist_le_lem_228 sc (J.approx _ h_step_6099) (J.approx B hB) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_step_12167
  rw [aux_eq_zero_lem_579, aux_sym_4274, aux_sym_4274] at key
  linarith

end aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131
