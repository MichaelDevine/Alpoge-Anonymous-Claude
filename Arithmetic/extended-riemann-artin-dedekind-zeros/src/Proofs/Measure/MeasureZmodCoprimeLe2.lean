module

public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasureZmodDistLe16
public import Proofs.Metric.ZmodDistLog2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable (w : aux_sym_9833.AuxNs1686)

theorem dist_le_of_zmod_coprime_lem {sc : AuxStruct286} {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc q a) (J' : w.AuxNs3805 sc q' a) {aux_sym_9563 : ℕ} (h_step_45970 : 1 ≤ aux_sym_9563)
    (hcop : ∀ P ∈ sc.ω.S, Nat.Coprime aux_sym_9563 P) {Δ : Type} [Fintype Δ] {c : aux_sym_1797 → Δ} (hc : Loc c)
    (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T) {X' : aux_sym_1797 → ZMod q'} (hX' : AuxNs2909 X')
    (h_step_37113 : Indep X' c) (κ : Δ → ℤ) {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X)
    (hpr : aux_sym_297 (fun o => aux_sym_1850 X o ≠ κ (c o) + aux_sym_9563 * aux_sym_1850 X' o) ≤ sc.τ / 4) :
    dist (J.Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 c) (J'.Y X' ⊞₂ aux_sym_9505 w.A.toAuxStruct53 c) ≤ 50 * sc.e := by
  have hτ : 0 < sc.τ := sc.aux_sym_3445
  have h_step_20504 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_step_50292 : sc.ω.AuxNs6603 (1 / 2) fun P =>
      dist (w.A.auxDef_6224 P (J.Y X) ⊞₂ w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 c))
        (w.A.auxDef_6224 P (J'.Y X') ⊞₂ w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 c)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.AuxNs6603 sc.e _ := J.names X hX
    have n₂ : sc.ω.AuxNs6603 sc.e _ := J'.names X' hX'
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω n₁ n₂)
      (by linarith [le_trans sc.aux_sym_2272 (one_div_le_one_div_of_le (by norm_num) sc.aux_sym_5686)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
    obtain ⟨E', h_step_44198, h_step_13330, h_step_42058, -⟩ := zmod_le_lem_22 hX' h_step_37113 (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    have h_step_5074 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_step_20504]
      push_cast
      have h_step_43576 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_43370 _
      linarith only [h_step_43576, J'.hat]
    have h_step_9319 : Nat.Coprime aux_sym_9563 ((P : ℕ) ^ sc.n) := Nat.Coprime.pow_right _ (hcop P hP)
    obtain ⟨β, h_step_54648⟩ : ∃ β : (ZMod ((P : ℕ) ^ sc.n))ˣ, (β : ZMod ((P : ℕ) ^ sc.n)) = (aux_sym_9563 : ZMod _) :=
      ⟨ZMod.unitOfCoprime aux_sym_9563 h_step_9319, ZMod.coe_unitOfCoprime aux_sym_9563 h_step_9319⟩
    have hb := Indep.aux_sym_4519 h_step_44198 h_step_13330 (fun _ => Units.mulLeft β)
    have h_step_29485 : AuxNs2909 (fun ω => (β : ZMod ((P : ℕ) ^ sc.n)) * E' ω) := hb.1
    have h_step_11827 : Indep (fun ω => (β : ZMod ((P : ℕ) ^ sc.n)) * E' ω) c := hb.2
    obtain ⟨E, h_step_41183⟩ : ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => (β : ZMod ((P : ℕ) ^ sc.n)) * E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) :=
      ⟨_, rfl⟩
    have h_step_45126 := Indep.aux_sym_4519 h_step_44198 h_step_13330
      (fun d => (Units.mulLeft β).trans (Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))))
    have h_step_50981 : AuxNs2909 E := by rw [h_step_41183]; exact h_step_45126.1
    have h_step_29080 : AuxNs2068 sc.τ E (aux_sym_1850 X) := by
      refine ⟨h_step_50981, ?_⟩
      have hsum := AuxNs325.aux_le_lem_2945 (B := fun ω => E' ω ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 X') ω)
        (C := fun ω => aux_sym_1850 X ω ≠ κ (c ω) + aux_sym_9563 * aux_sym_1850 X' ω)
        (A := fun ω => E ω ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 X) ω) ?_
      · linarith
      · intro ω hB hC hA
        apply hA
        push_neg at hB hC
        simp only [aux_sym_4713] at hB ⊢
        rw [h_step_41183]
        beta_reduce
        rw [hC, hB, h_step_54648]
        push_cast
        ring
    have h_step_4168 : AuxNs2068 sc.τ E' (aux_sym_1850 X') := ⟨h_step_44198, by linarith⟩
    have d₁ := h₁ E h_step_29080
    have d₂ := h₂ E' h_step_4168
    have hcone : w.aux_decl_194 P sc.n a E ⊞₂ aux_sym_9505 (w.A.res P) c = w.aux_decl_194 P sc.n a E' ⊞₂ aux_sym_9505 (w.A.res P) c := by
      simp only [AuxNs1686.aux_decl_194, dif_pos h7]
      rw [← (w.core P).aux_eq_lem_12468 hc, ← (w.core P).aux_eq_lem_1073, ← (w.core P).aux_eq_lem_1073]
      congr 1
      have hs := aux_sym_9833.Cone.eq_of_zmod_nnreal_lem_49 (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.aux_sym_3831
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_step_29485 h_step_11827
      have hu := aux_sym_9833.Cone.eq_of_zmod_lem_334 (w.sys P h7) J.aux_sym_3831 β h_step_44198
      simp only [one_smul] at hs
      rw [hu] at hs
      rw [h_step_41183]
      exact hs
    rw [aux_eq_lem_6944 P hc]
    calc dist (w.A.auxDef_6224 P (J.Y X) ⊞₂ aux_sym_9505 (w.A.res P) c) (w.A.auxDef_6224 P (J'.Y X') ⊞₂ aux_sym_9505 (w.A.res P) c)
        ≤ dist (w.A.auxDef_6224 P (J.Y X) ⊞₂ aux_sym_9505 (w.A.res P) c) (w.aux_decl_194 P sc.n a E ⊞₂ aux_sym_9505 (w.A.res P) c) +
          dist (w.aux_decl_194 P sc.n a E ⊞₂ aux_sym_9505 (w.A.res P) c) (w.A.auxDef_6224 P (J'.Y X') ⊞₂ aux_sym_9505 (w.A.res P) c) :=
          dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (dist_lem_19 _ _ _ _) ?_) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (dist_lem_19 _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e := by ring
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

end aux_sym_10207.AuxNs204
