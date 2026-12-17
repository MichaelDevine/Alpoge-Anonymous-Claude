module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureZmodDistLe16
public import Proofs.Measure.MeasureZmodDistLe10
public import Proofs.General.LogLe70
public import Proofs.Metric.ZmodDistLog2
public import Proofs.Measure.MeasureZmodNnrealEq5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs2771

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem dist_le_of_zmod_exp_lem_3 {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (J : w.AuxNs3805 sc m₁ a) (J' : w.AuxNs3805 sc m₂ a)
    {Δ : Type} [Fintype Δ] {c : aux_sym_1797 → Δ} (hc : Loc c) (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T)
    {X' : aux_sym_1797 → ZMod m₂} (hX' : AuxNs2909 X') (h_step_37113 : Indep X' c) (κ : Δ → ℤ) {X : aux_sym_1797 → ZMod m₁} (hX : AuxNs2909 X)
    {τ₀ : ℝ} (h_step_13602 : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2) (hpr : aux_sym_297 (fun o => aux_sym_1850 X o ≠ κ (c o) + aux_sym_1850 X' o) ≤ τ₀) :
    dist (J.Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 c) (J'.Y X' ⊞₂ aux_sym_9505 w.A.toAuxStruct53 c) ≤
      22 * sc.e + 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hτ : 0 < sc.τ := sc.aux_sym_3445
  have h_step_9164 : 0 ≤ τ₀ := le_trans (AuxNs325.aux_sym_9130 _) hpr
  have aux_sym_2439 : (0 : ℝ) < m₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m₁)
  have h_step_20504 : (0 : ℝ) < m₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m₂)
  have h_step_50292 : sc.ω.AuxNs6603 (1 / 2) fun P =>
      dist (w.A.auxDef_6224 P (J.Y X) ⊞₂ w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 c))
        (w.A.auxDef_6224 P (J'.Y X') ⊞₂ w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 c)) ≤
          2 * sc.e + 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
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
    have h_step_43576 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) h_step_43370 _
    have aux_sym_1714 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / m₁ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ aux_sym_2439]
      linarith only [h_step_43576, J.hat]
    have h_step_5074 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / m₂ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_step_20504]
      linarith only [h_step_43576, J'.hat]
    obtain ⟨E', h_step_44198, h_step_13330, h_step_42058, -⟩ := zmod_le_lem_22 hX' h_step_37113 (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    obtain ⟨E'', h_step_311⟩ := aux_lem_4050 (m := (P : ℕ) ^ sc.n) hX
    obtain ⟨E, h_step_41183⟩ : ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have h_step_50981 : AuxNs2909 E := by
      rw [h_step_41183]
      exact (Indep.aux_sym_4519 h_step_44198 h_step_13330 fun d => Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1
    have h_step_29080 : aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 X) ω) ≤ sc.τ / 10 + τ₀ := by
      have hsum := AuxNs325.aux_le_lem_2945 (B := fun ω => E' ω ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 X') ω)
        (C := fun ω => aux_sym_1850 X ω ≠ κ (c ω) + aux_sym_1850 X' ω)
        (A := fun ω => E ω ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 X) ω) ?_
      · linarith
      · intro ω hB hC hA
        apply hA
        push_neg at hB hC
        simp only [aux_sym_4713] at hB ⊢
        rw [h_step_41183]
        beta_reduce
        rw [hC, hB]
        push_cast
        ring
    have h_step_43532 : aux_sym_297 (fun ω => E'' ω ≠ E ω) ≤ 2 * τ₀ + 2 * sc.τ := by
      have := AuxNs2068.aux_lem_22193 h_step_311 (⟨h_step_50981, h_step_29080⟩ : AuxNs2068 (sc.τ / 10 + τ₀) E (aux_sym_1850 X))
      linarith
    have d₁ := h₁ E'' ⟨h_step_311.1, by linarith [h_step_311.2]⟩
    have d₂ := h₂ E' ⟨h_step_44198, by linarith⟩
    have aux_sym_7769 := w.dist_le_of_zmod_log_lem_10 P J.aux_sym_3831 J.le_one h_step_311.1 h_step_50981 h_step_43532 h_step_13602 h_step_38524
    have hcone : w.aux_decl_194 P sc.n a E ⊞₂ aux_sym_9505 (w.A.res P) c = w.aux_decl_194 P sc.n a E' ⊞₂ aux_sym_9505 (w.A.res P) c := by
      simp only [AuxNs1686.aux_decl_194, dif_pos h7]
      rw [← (w.core P).aux_eq_lem_12468 hc, ← (w.core P).aux_eq_lem_1073, ← (w.core P).aux_eq_lem_1073]
      congr 1
      rw [h_step_41183]
      have := aux_sym_9833.Cone.eq_of_zmod_nnreal_lem_49 (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.aux_sym_3831
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_step_44198 h_step_13330
      simpa only [one_smul] using this
    rw [aux_eq_lem_6944 P hc]
    have t₁ : dist (w.A.auxDef_6224 P (J.Y X) ⊞₂ aux_sym_9505 (w.A.res P) c) (w.aux_decl_194 P sc.n a E'' ⊞₂ aux_sym_9505 (w.A.res P) c) ≤
        sc.e + 0 := by
      refine le_trans (dist_lem_19 _ _ _ _) ?_
      rw [dist_self]
      exact add_le_add d₁ le_rfl
    have t₂ : dist (w.aux_decl_194 P sc.n a E'' ⊞₂ aux_sym_9505 (w.A.res P) c) (w.aux_decl_194 P sc.n a E ⊞₂ aux_sym_9505 (w.A.res P) c) ≤
        4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T + 0 := by
      refine le_trans (dist_lem_19 _ _ _ _) ?_
      rw [dist_self]
      exact add_le_add aux_sym_7769 le_rfl
    have t₃ : dist (w.aux_decl_194 P sc.n a E ⊞₂ aux_sym_9505 (w.A.res P) c) (w.A.auxDef_6224 P (J'.Y X') ⊞₂ aux_sym_9505 (w.A.res P) c) ≤
        sc.e + 0 := by
      rw [hcone]
      refine le_trans (dist_lem_19 _ _ _ _) ?_
      rw [dist_self, dist_comm]
      exact add_le_add d₂ le_rfl
    have t := dist_triangle4 (w.A.auxDef_6224 P (J.Y X) ⊞₂ aux_sym_9505 (w.A.res P) c) (w.aux_decl_194 P sc.n a E'' ⊞₂ aux_sym_9505 (w.A.res P) c)
      (w.aux_decl_194 P sc.n a E ⊞₂ aux_sym_9505 (w.A.res P) c) (w.A.auxDef_6224 P (J'.Y X') ⊞₂ aux_sym_9505 (w.A.res P) c)
    linarith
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

theorem zmod_dist_le_of_log_lem_11 (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (h_step_50461 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : auxDef_12108 sc) (aux_sym_2264 : w.AuxNs3805 sc Q a) (h_step_27501 : w.AuxNs3805 sc Q' a) {W : aux_sym_1797 → ZMod Q'}
    {B : aux_sym_1797 → ZMod Q} {X : aux_sym_1797 → ZMod q} (h_step_15845 : AuxNs2909 fun o => (W o, (B o, X o))) :
    dist (h_step_27501.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 W)
      (aux_sym_2264.Y (fun o => B o + ((X o).val : ZMod Q)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 W) ≤ 2 / sc.T := by
  classical
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_4788 : (0 : ℝ) < Q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q')
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
  have h_step_3981 : q ≤ Q := by
    have : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (Nat.cast_nonneg q) h_step_53901).trans hQ
    exact_mod_cast this
  have h_step_2166 : Q ≤ Q' := by
    have : (Q : ℝ) ≤ Q' := (le_mul_of_one_le_right (Nat.cast_nonneg Q) h_step_53901).trans hQ'
    exact_mod_cast this
  have hp : AuxNs2909 (aux_sym_352 W (fun o => (B o, X o))) := h_step_15845
  obtain ⟨h_step_29740, h_step_39383, h_step_34015⟩ := aux_sym_3104.1 hp
  have hp₂ : AuxNs2909 (aux_sym_352 B X) := h_step_39383
  obtain ⟨h_step_53770, -, h_step_31241⟩ := aux_sym_3104.1 hp₂
  have h_step_22935 : AuxNs2909 fun o => B o + ((X o).val : ZMod Q) := by
    have := (Indep.aux_sym_4519 h_step_53770 h_step_31241 fun x : ZMod q => Equiv.addRight ((x.val : ℕ) : ZMod Q)).1
    simpa using this
  have h_step_16555 : AuxNs2909 fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') := by
    have := (Indep.aux_sym_4519 h_step_29740 h_step_34015 fun r : ZMod Q × ZMod q =>
      Equiv.addRight (((r.2.val : ℕ) : ZMod Q') + ((r.1.val : ℕ) : ZMod Q'))).1
    simpa [add_assoc] using this
  have hVW : Indep (fun o => B o + ((X o).val : ZMod Q)) W := by
    refine (Indep.mono h_step_34015 (fun ω ω' e => e) ?_).symm
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    simp only [e.1, e.2]
  have hcard : (Fintype.card (ZMod Q') : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _
    calc (Q' : ℝ) = Real.exp (Real.log Q') := (Real.exp_log h_step_4788).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (h_step_50461.trans h1)
  have hpr : aux_sym_297 (fun o => aux_sym_1850 (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) o ≠
      ((W o).val : ℤ) + aux_sym_1850 (fun o => B o + ((X o).val : ZMod Q)) o) ≤ (q : ℝ) / Q + (Q : ℝ) / Q' := by
    have h₁ := MeasureZmodNs130.le_of_zmod_lem_6 h_step_53770 q
    have h₂ := MeasureZmodNs130.le_of_zmod_lem_6 h_step_29740 Q
    refine le_trans (AuxNs325.aux_le_lem_2945 (B := fun o => Q ≤ (B o).val + q) (C := fun o => Q' ≤ (W o).val + Q) ?_)
      (add_le_add h₁ h₂)
    intro o hB hC hA
    apply hA
    push_neg at hB hC
    have hx := (X o).val_lt
    have e₁ : (((X o).val : ℕ) : ZMod Q).val = (X o).val := ZMod.val_natCast_of_lt (by omega)
    have e₂ : (B o + (((X o).val : ℕ) : ZMod Q)).val = (B o).val + (X o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₁]; omega), e₁]
    have e₃ : (((X o).val : ℕ) : ZMod Q').val = (X o).val := ZMod.val_natCast_of_lt (by omega)
    have e₄ : (((B o).val : ℕ) : ZMod Q').val = (B o).val := ZMod.val_natCast_of_lt (by omega)
    have e₅ : (W o + (((X o).val : ℕ) : ZMod Q')).val = (W o).val + (X o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₃]; omega), e₃]
    have e₆ : (W o + (((X o).val : ℕ) : ZMod Q') + (((B o).val : ℕ) : ZMod Q')).val =
        (W o).val + (X o).val + (B o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₅, e₄]; omega), e₅, e₄]
    simp only [aux_sym_1850]
    rw [e₆, e₂]
    push_cast
    ring
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / sc.T := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 / 100 := by rw [hr]; exact one_div_le_one_div_of_le (by norm_num) h_step_49552
  have h_step_16153 : r * sc.T = 1 := by rw [hr]; field_simp
  have aux_sym_5406 : ∀ k : ℕ, (sc.T ^ k)⁻¹ = r ^ k := fun k => by rw [hr, one_div, inv_pow]
  have h_step_1968 : (q : ℝ) / Q ≤ r ^ 10 := by
    rw [← aux_sym_5406, div_le_iff₀ h_step_17208]
    calc (q : ℝ) = q * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
      _ ≤ Q * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = (sc.T ^ 10)⁻¹ * Q := mul_comm _ _
  have h_step_47604 : (Q : ℝ) / Q' ≤ r ^ 10 := by
    rw [← aux_sym_5406, div_le_iff₀ h_step_4788]
    calc (Q : ℝ) = Q * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
      _ ≤ Q' * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hQ' (by positivity)
      _ = (sc.T ^ 10)⁻¹ * Q' := mul_comm _ _
  have h_step_28042 : r ^ 10 ≤ r ^ 8 := pow_le_pow_of_le_one hr0.le (by linarith) (by norm_num)
  have h_step_43089 : r ^ 8 ≤ r ^ 2 / 6 := by
    have aux_sym_10106 : r ^ 6 ≤ r := pow_le_of_le_one hr0.le (by linarith) (by norm_num)
    have : r ^ 8 = r ^ 6 * r ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos hr0 2]
  have he : sc.e ≤ r := by rw [hr]; exact sc.aux_sym_2272
  have h_step_14050 : sc.e / sc.T ≤ r ^ 2 := by
    rw [div_eq_mul_one_div, ← hr, sq]
    exact mul_le_mul_of_nonneg_right he hr0.le
  have h_step_52148 : sc.τ ≤ r ^ 8 := by
    have h1 := sc.fld_2523
    have h2 : (sc.e / sc.T) ^ 4 ≤ (r ^ 2) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) h_step_14050 4
    have h3 : (r ^ 2) ^ 4 = r ^ 8 := by ring
    linarith
  have h_step_8443 : 0 < sc.τ := sc.aux_sym_3445
  set x := 2 * ((q : ℝ) / Q + (Q : ℝ) / Q') + 2 * sc.τ with hx
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h_step_23563 : x ≤ 6 * r ^ 8 := by rw [hx]; linarith
  have hx2 : x ≤ r ^ 2 := by linarith
  have hxh : x ≤ 1 / 2 := by nlinarith [pow_pos hr0 2]
  have hsx : √x ≤ r := by
    calc √x ≤ √(r ^ 2) := Real.sqrt_le_sqrt hx2
      _ = r := Real.sqrt_sq hr0.le
  have h_step_14262 : x * sc.T ≤ √x := by
    have h_step_5776 := Real.sqrt_nonneg x
    calc x * sc.T = √x * (√x * sc.T) := by rw [← mul_assoc, Real.mul_self_sqrt hx0]
      _ ≤ √x * (r * sc.T) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsx aux_sym_4786.le) h_step_5776
      _ = √x := by rw [h_step_16153, mul_one]
  have hf := aux_le_lem_1205 hx0 (u := 2 * r ^ 2) (by positivity) hxh
    (by nlinarith [pow_pos hr0 8]) h_step_14262
  have h_step_50953 : sc.e ≤ r ^ 20 := by
    have h := hT.2.2
    rw [show (-20 : ℝ) = ((-20 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
      show (20 : ℤ) = ((20 : ℕ) : ℤ) by norm_num, zpow_natCast, aux_sym_5406] at h
    exact h
  have aux_sym_5187 : sc.e ≤ r ^ 2 := h_step_50953.trans (pow_le_pow_of_le_one hr0.le (by linarith) (by norm_num))
  have key := dist_le_of_zmod_exp_lem_3 h_step_27501 aux_sym_2264 h_step_29740.1 hcard h_step_22935 hVW (fun d : ZMod Q' => (d.val : ℤ)) h_step_16555
    (τ₀ := (q : ℝ) / Q + (Q : ℝ) / Q') (by rw [← hx]; linarith) hpr
  rw [← hx] at key
  have h_step_44630 : 2 / sc.T = 2 * r := by rw [hr]; ring
  rw [h_step_44630]
  nlinarith [pow_pos hr0 2]

end aux_sym_10207.aux_sym_7357.AuxNs2771

