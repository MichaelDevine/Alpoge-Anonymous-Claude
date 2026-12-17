module

public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasureZmodDistLe16
public import Proofs.Metric.ZmodDistLog2
public import Proofs.Measure.MeasureZmodDistLe10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.MeasureZmodNs52

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable (w : aux_sym_9833.AuxNs1686)

theorem dist_le_of_zmod_exp_lem {sc : AuxStruct286} {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc q a) (J' : w.AuxNs3805 sc q' a) {Δ : Type} [Fintype Δ] {c : aux_sym_1797 → Δ} (hc : Loc c)
    (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T) {X' : aux_sym_1797 → ZMod q'} (hX' : AuxNs2909 X')
    (h_step_37113 : Indep X' c) (κ : Δ → ℤ) {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) {τ₀ : ℝ} (h_step_13602 : τ₀ + sc.τ ≤ 1 / 2)
    (hpr : aux_sym_297 (fun o => aux_sym_1850 X o ≠ κ (c o) + aux_sym_1850 X' o) ≤ τ₀) :
    dist (J.Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 c) (J'.Y X' ⊞₂ aux_sym_9505 w.A.toAuxStruct53 c) ≤
      50 * sc.e + 4 * aux_sym_2300 (τ₀ + sc.τ) sc.T := by
  have hτ : 0 < sc.τ := sc.aux_sym_3445
  have h_step_20504 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_step_50292 : sc.ω.AuxNs6603 (1 / 2) fun P =>
      dist (w.A.auxDef_6224 P (J.Y X) ⊞₂ w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 c))
        (w.A.auxDef_6224 P (J'.Y X') ⊞₂ w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 c)) ≤ 2 * sc.e + 4 * aux_sym_2300 (τ₀ + sc.τ) sc.T := by
    have n₁ : sc.ω.AuxNs6603 sc.e _ := J.names X hX
    have n₂ : sc.ω.AuxNs6603 sc.e _ := J'.names X' hX'
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω n₁ n₂)
      (by linarith [le_trans sc.aux_sym_2272 (one_div_le_one_div_of_le (by norm_num) sc.aux_sym_5686)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_step_38524 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_step_43370) (Nat.cast_nonneg _)).trans sc.log_fld_46
    obtain ⟨E', h_step_44198, h_step_13330, h_step_42058, -⟩ := zmod_le_lem_22 hX' h_step_37113 (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    have h_step_5074 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_step_20504]
      push_cast
      have h_step_43576 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_43370 _
      linarith only [h_step_43576, J'.hat]
    obtain ⟨E, h_step_41183⟩ : ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have h_step_45126 := Indep.aux_sym_4519 h_step_44198 h_step_13330 (fun d => Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n)))
    have h_step_50981 : AuxNs2909 E := by rw [h_step_41183]; exact h_step_45126.1
    have h_step_29080 : AuxNs2068 (sc.τ / 10) E (fun o => κ (c o) + aux_sym_1850 X' o) := by
      refine ⟨h_step_50981, ?_⟩
      refine le_trans (AuxNs325.aux_le_lem_3747 (A := fun ω => E ω ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (fun o => κ (c o) + aux_sym_1850 X' o) ω)
        (B := fun ω => E' ω ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 X') ω) fun ω hA hB => hA ?_) (by linarith)
      simp only [aux_sym_4713] at hB ⊢
      rw [h_step_41183]
      beta_reduce
      rw [hB]
      push_cast
      ring
    obtain ⟨E₀, h_step_35869⟩ := J.zmod_exists_of_nnreal_lem_2 w hX P hP
    have h_step_4528 : AuxNs2068 (sc.τ / 10 + τ₀) E₀ (fun o => κ (c o) + aux_sym_1850 X' o) := AuxNs2068.of_zmod_lem_13 h_step_35869 hpr
    have aux_sym_8036 : aux_sym_297 (fun ω => E₀ ω ≠ E ω) ≤ τ₀ + sc.τ := (AuxNs2068.aux_lem_22193 h_step_4528 h_step_29080).trans (by linarith)
    have hcf := w.dist_le_of_zmod_log_lem_10 P J.aux_sym_3831 J.le_one (AuxNs2068.aux_sym_4795 h_step_35869) h_step_50981 aux_sym_8036 h_step_13602 h_step_38524
    have h_step_4168 : AuxNs2068 sc.τ E' (aux_sym_1850 X') := ⟨h_step_44198, by linarith⟩
    have d₁ := h₁ E₀ (AuxNs2068.mono h_step_35869 (by linarith))
    have d₂ := h₂ E' h_step_4168
    have hcone : w.aux_decl_194 P sc.n a E ⊞₂ aux_sym_9505 (w.A.res P) c = w.aux_decl_194 P sc.n a E' ⊞₂ aux_sym_9505 (w.A.res P) c := by
      simp only [AuxNs1686.aux_decl_194, dif_pos h7]
      rw [← (w.core P).aux_eq_lem_12468 hc, ← (w.core P).aux_eq_lem_1073, ← (w.core P).aux_eq_lem_1073]
      congr 1
      have hs := aux_sym_9833.Cone.eq_of_zmod_nnreal_lem_49 (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.aux_sym_3831
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_step_44198 h_step_13330
      simp only [one_smul] at hs
      rw [h_step_41183]
      exact hs
    rw [aux_eq_lem_6944 P hc]
    calc dist (w.A.auxDef_6224 P (J.Y X) ⊞₂ aux_sym_9505 (w.A.res P) c) (w.A.auxDef_6224 P (J'.Y X') ⊞₂ aux_sym_9505 (w.A.res P) c)
        ≤ dist (w.A.auxDef_6224 P (J.Y X) ⊞₂ aux_sym_9505 (w.A.res P) c) (w.aux_decl_194 P sc.n a E₀ ⊞₂ aux_sym_9505 (w.A.res P) c) +
          dist (w.aux_decl_194 P sc.n a E₀ ⊞₂ aux_sym_9505 (w.A.res P) c) (w.aux_decl_194 P sc.n a E ⊞₂ aux_sym_9505 (w.A.res P) c) +
          dist (w.aux_decl_194 P sc.n a E ⊞₂ aux_sym_9505 (w.A.res P) c) (w.A.auxDef_6224 P (J'.Y X') ⊞₂ aux_sym_9505 (w.A.res P) c) :=
          dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * aux_sym_2300 (τ₀ + sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · refine le_trans (dist_lem_19 _ _ _ _) ?_
            rw [dist_self]; exact add_le_add d₁ le_rfl
          · refine le_trans (dist_lem_19 _ _ _ _) ?_
            rw [dist_self]; exact add_le_add hcf le_rfl
          · rw [hcone]
            refine le_trans (dist_lem_19 _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * aux_sym_2300 (τ₀ + sc.τ) sc.T := by ring
  have hH : H c ≤ sc.G := by
    have h1 := log_card_le_lem_38 hc
    have h2 : Real.log (Fintype.card Δ) ≤ sc.T := by
      rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith [sc.aux_sym_5686]
      · calc Real.log (Fintype.card Δ) ≤ Real.log (Real.exp sc.T) :=
              Real.log_le_log (by exact_mod_cast h0) hcard
          _ = sc.T := Real.log_exp _
    linarith [sc.aux_sym_10381]
  have hG : 100 ≤ sc.G := le_trans sc.aux_sym_5686 sc.aux_sym_10381
  have he : 0 < sc.e := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 := le_trans sc.aux_sym_2272 (by rw [div_le_one (by linarith [sc.aux_sym_5686])]; linarith [sc.aux_sym_5686])
  have hF0 : (aux_sym_9505 w.A.toAuxStruct53 c).aux_sym_181 = 0 := (w.A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_step_51979 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := aux_lem_15272 w hc hsq he he1 (by rw [h_step_51979]; exact hH)
  rw [h_step_51979] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.dist_le_lem_228 sc (J.approx X hX) (J'.approx X' hX') hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_step_50292
  linarith

end aux_sym_10207.aux_sym_7357.MeasureZmodNs52
