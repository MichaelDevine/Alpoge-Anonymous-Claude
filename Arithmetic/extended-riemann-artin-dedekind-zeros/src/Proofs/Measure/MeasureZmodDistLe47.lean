module

public import Proofs.Measure.MeasureZmodLog14
import Proofs.Measure.MeasureZmodDistLe16
import Proofs.Measure.MeasureZmodDistLe30
import Proofs.Measure.MeasureDistSqrt
import Proofs.Measure.MeasureMatrixDet16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs3961

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

private theorem dist_le_of_zmod_nnreal_lem_12 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q a)
    {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (hXZ : Indep X Z)
    (hH : H Z ≤ sc.G) (aux_sym_6518 : Δ → ℤ) {τ₀ : ℝ} (h_step_13602 : τ₀ ≤ 1 / 4) (hκ : ∀ c, |(aux_sym_6518 c : ℝ)| ≤ τ₀ * q) {ϱ : ℝ≥0} (h_step_2350 : ϱ ≤ 1) (h_step_50258 : ∀ μ, a 0 μ ≤ ϱ) :
    dist (J.Y (aux_sym_76 X (aux_sym_6518 ∘ Z)) ⊞₂ ϱ • aux_sym_9505 w.A.toAuxStruct53 Z) (J.Y X ⊞₂ ϱ • aux_sym_9505 w.A.toAuxStruct53 Z) ≤
      50 * sc.e + 20 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hX' : AuxNs2909 (aux_sym_76 X (aux_sym_6518 ∘ Z)) :=
    (Indep.aux_sym_4519 hX hXZ fun c => Equiv.addRight ((aux_sym_6518 c : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.aux_sym_3445
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have he : 0 < sc.e := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 := le_trans sc.aux_sym_2272 (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]; linarith only [he1, hT]
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
    linarith [sc.fld_2523]
  have h_step_705 : 0 ≤ aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  by_cases hε : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
  swap
  ·
    push_neg at hε
    have hn₁ := AuxNs1686.AuxNs3805.aux_sym_9458 w J hX'
    have hn₂ := AuxNs1686.AuxNs3805.aux_sym_9458 w J hX
    have hd : dist (J.Y (aux_sym_76 X (aux_sym_6518 ∘ Z)) ⊞₂ ϱ • aux_sym_9505 w.A.toAuxStruct53 Z) (J.Y X ⊞₂ ϱ • aux_sym_9505 w.A.toAuxStruct53 Z) ≤
        4 * √sc.T := by
      refine le_trans (dist_lem_19 _ _ _ _) ?_
      rw [dist_self, add_zero]
      refine le_trans (dist_triangle _ 0 _) ?_
      rw [dist_comm 0]
      change aux_sym_2804 _ + aux_sym_2804 _ ≤ _
      linarith
    have aux_sym_3785 : 2 * τ₀ + 2 * sc.τ ≤ 1 := by linarith
    have h_step_24100 : 0 ≤ Real.binEntropy (2 * τ₀ + 2 * sc.τ) := Real.binEntropy_nonneg (by linarith) aux_sym_3785
    have hs : √(sc.T / 4) ≤ aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T :=
      Real.sqrt_le_sqrt (by nlinarith only [h_step_24100, hε, hT])
    have h_step_6837 : √(sc.T / 4) = √sc.T / 2 := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h_step_53037 : 0 ≤ √sc.T := Real.sqrt_nonneg _
    linarith
  have h_step_50292 : sc.ω.AuxNs6603 (1 / 2) fun P =>
      dist (w.A.auxDef_6224 P (J.Y (aux_sym_76 X (aux_sym_6518 ∘ Z))) ⊞₂ w.A.auxDef_6224 P (ϱ • aux_sym_9505 w.A.toAuxStruct53 Z))
        (w.A.auxDef_6224 P (J.Y X) ⊞₂ w.A.auxDef_6224 P (ϱ • aux_sym_9505 w.A.toAuxStruct53 Z)) ≤
          2 * sc.e + 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.AuxNs6603 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.AuxNs6603 sc.e _ := J.names X hX
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω n₁ n₂)
      (by linarith [le_trans sc.aux_sym_2272 (one_div_le_one_div_of_le (by norm_num) sc.aux_sym_5686)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
    obtain ⟨E, h_step_50981, h_step_26938, hE, h_step_42058⟩ := zmod_le_lem_22 hX hXZ aux_sym_6518 hκ ((P : ℕ) ^ sc.n)
    obtain ⟨E'', h_step_311⟩ := aux_lem_4050 (m := ((P : ℕ) ^ sc.n)) hX'
    have aux_sym_1714 : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ aux_sym_2439]; push_cast
      have h_step_43576 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_43370 _
      linarith only [h_step_43576, J.hat]
    have h_step_40079 : τ₀ * q / q = τ₀ := by field_simp
    rw [h_step_40079] at h_step_42058
    have h_step_44198 : AuxNs2909 (fun ω => E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) :=
      (Indep.aux_sym_4519 h_step_50981 h_step_26938 fun c => Equiv.addRight ((aux_sym_6518 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1
    have d₁ := h₁ E'' ⟨h_step_311.1, by linarith [h_step_311.2]⟩
    have d₂ := h₂ E ⟨h_step_50981, by linarith⟩
    have hcone : w.aux_decl_194 P sc.n a (fun ω => E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        ϱ • aux_sym_9505 (w.A.res P) Z = w.aux_decl_194 P sc.n a E ⊞₂ ϱ • aux_sym_9505 (w.A.res P) Z := by
      simp only [AuxNs1686.aux_decl_194, dif_pos h7]
      rw [← (w.core P).aux_eq_lem_12468 aux_sym_5944, ← (w.core P).eq_of_nnreal_lem_250, ← (w.core P).aux_eq_lem_1073, ← (w.core P).aux_eq_lem_1073]
      congr 1
      have := aux_sym_9833.Cone.eq_of_zmod_nnreal_lem_49 (w.sys P h7) (fun c => ((aux_sym_6518 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.aux_sym_3831
        (ϱ := ϱ) (fun μ _ => h_step_50258 μ) h_step_50981 h_step_26938
      exact this
    have hp : aux_sym_297 (fun ω => E'' ω - (E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have h0 := AuxNs325.aux_sym_9130 (fun ω => E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠
        aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 (aux_sym_76 X (aux_sym_6518 ∘ Z))) ω)
      have : aux_sym_297 (fun ω => E'' ω - (E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
          aux_sym_297 (fun ω => E'' ω ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 (aux_sym_76 X (aux_sym_6518 ∘ Z))) ω) +
            aux_sym_297 (fun ω => E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 (aux_sym_76 X (aux_sym_6518 ∘ Z))) ω) :=
        AuxNs325.aux_le_lem_2945 (fun ω h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [h_step_311.2]
    have h_step_27957 : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have h_step_660 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_step_43370
      have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.log_fld_46, mul_le_mul_of_nonneg_left h_step_660 aux_sym_1930]
    have h_step_7412 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun ω => E'' ω - (E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        Real.binEntropy (aux_sym_297 fun ω => E'' ω - (E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) +
          (aux_sym_297 fun ω => E'' ω - (E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) *
            Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      log_card_le_lem_33 (AuxNs325.aux_sym_9630 h_step_311.1.1 h_step_44198.1 (fun a b => a - b)) 0
    have hp0 := AuxNs325.aux_sym_9130 (fun ω => E'' ω - (E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0)
    have h_step_24100 : Real.binEntropy (aux_sym_297 fun ω => E'' ω - (E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp h_step_27957 h_step_7412 (by linarith)
    have aux_sym_3024 : dist (w.aux_decl_194 P sc.n a E'') (w.aux_decl_194 P sc.n a (fun ω => E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [AuxNs1686.aux_decl_194, dif_pos h7]
      rw [(w.core P).aux_lem_6748.dist_eq]
      refine le_trans (aux_sym_9833.Cone.dist_le_of_zmod_nnreal_lem_13 (w.sys P h7) J.aux_sym_3831 (ϱ := ϱ) (fun μ _ => h_step_50258 μ) h_step_311.1 h_step_44198) ?_
      have hs := Real.sqrt_le_sqrt (show H (fun ω => E'' ω - (E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T by linarith)
      have h_step_11919 : (ϱ : ℝ) ≤ 1 := by exact_mod_cast h_step_2350
      have hs0 := Real.sqrt_nonneg (H fun ω => E'' ω - (E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))))
      have h_step_41078 : (0 : ℝ) ≤ ϱ := ϱ.coe_nonneg
      unfold aux_sym_2300
      nlinarith
    rw [w.A.eq_of_nnreal_lem_449, aux_eq_lem_6944 P aux_sym_5944]
    calc dist (w.A.auxDef_6224 P (J.Y (aux_sym_76 X (aux_sym_6518 ∘ Z))) ⊞₂ ϱ • aux_sym_9505 (w.A.res P) Z) (w.A.auxDef_6224 P (J.Y X) ⊞₂ ϱ • aux_sym_9505 (w.A.res P) Z)
        ≤ dist (w.A.auxDef_6224 P (J.Y (aux_sym_76 X (aux_sym_6518 ∘ Z))) ⊞₂ ϱ • aux_sym_9505 (w.A.res P) Z) (w.aux_decl_194 P sc.n a E'' ⊞₂ ϱ • aux_sym_9505 (w.A.res P) Z) +
          dist (w.aux_decl_194 P sc.n a E'' ⊞₂ ϱ • aux_sym_9505 (w.A.res P) Z)
            (w.aux_decl_194 P sc.n a (fun ω => E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ ϱ • aux_sym_9505 (w.A.res P) Z) +
          dist (w.aux_decl_194 P sc.n a (fun ω => E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ ϱ • aux_sym_9505 (w.A.res P) Z)
            (w.A.auxDef_6224 P (J.Y X) ⊞₂ ϱ • aux_sym_9505 (w.A.res P) Z) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add (le_trans (dist_lem_19 _ _ _ _) ?_) (le_trans (dist_lem_19 _ _ _ _) ?_)) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [dist_self]; exact add_le_add aux_sym_3024 le_rfl
          · rw [hcone]
            refine le_trans (dist_lem_19 _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.aux_sym_5686 sc.aux_sym_10381
  have hF0 : (aux_sym_9505 w.A.toAuxStruct53 Z).aux_sym_181 = 0 := (w.A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 aux_sym_5944)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_step_51979 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := aux_lem_15272 w aux_sym_5944 hsq he he1 (by rw [h_step_51979]; exact hH)
  rw [h_step_51979] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have h_step_11919 : (ϱ : ℝ) ≤ 1 := by exact_mod_cast h_step_2350
  have h_step_11534 := AuxNs1686.aux_sym_49.mono w (AuxNs1686.aux_sym_49.smul w hFa ϱ) (mul_le_of_le_one_left (by positivity) h_step_11919)
    (mul_le_of_le_one_left (by positivity) h_step_11919) (mul_le_of_le_one_left he.le h_step_11919)
  have h_step_21340 : (ϱ • aux_sym_9505 w.A.toAuxStruct53 Z).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hF0, mul_zero]
  have key := w.dist_le_lem_228 sc (J.approx _ hX') (J.approx X hX) h_step_21340 h_step_11534
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_step_50292
  linarith

private theorem aux_le_lem_9878 {x T : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ x) (hx : x ≤ 4 / T ^ 4) :
    aux_sym_2300 x T ≤ 4 / (T * √T) := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_2708 : 0 < T ^ 4 := pow_pos aux_sym_4786 4
  have aux_sym_9278 : 0 < T ^ 3 := pow_pos aux_sym_4786 3
  have hx1 : x ≤ 1 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 4
    exact hx.trans (by rw [div_le_one aux_sym_2708]; norm_num at h; linarith)
  have hb := aux_le_lem_4596 h0 hx1
  have aux_sym_4030 : x ^ ((3 : ℝ) / 4) ≤ 3 / T ^ 3 := by
    have h1 := Real.rpow_le_rpow h0 hx (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [Real.div_rpow (by norm_num) aux_sym_2708.le] at h1
    have h2 : (T ^ 4 : ℝ) ^ ((3 : ℝ) / 4) = T ^ 3 := by
      rw [← Real.rpow_natCast T 4, ← Real.rpow_mul aux_sym_4786.le]
      norm_num
    have h3 : (4 : ℝ) ^ ((3 : ℝ) / 4) ≤ 3 := by
      have h4 : ((4 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = 64 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have h5 : 0 ≤ (4 : ℝ) ^ ((3 : ℝ) / 4) := by positivity
      by_contra hc
      push_neg at hc
      have aux_sym_10106 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)
      rw [h4] at aux_sym_10106
      norm_num at aux_sym_10106
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right h3 aux_sym_9278.le)
  have h_step_14262 : x * T ≤ 4 / T ^ 3 := by
    have h_step_9666 : T ≠ 0 := aux_sym_4786.ne'
    calc x * T ≤ 4 / T ^ 4 * T := mul_le_mul_of_nonneg_right hx aux_sym_4786.le
      _ = 4 / T ^ 3 := by field_simp
  have hs : (4 / (T * √T)) ^ 2 = 16 / T ^ 3 := by
    rw [div_pow, mul_pow, Real.sq_sqrt aux_sym_4786.le]
    ring
  have hsum : Real.binEntropy x + x * T ≤ (4 / (T * √T)) ^ 2 := by
    rw [hs]
    have e1 : 3 * (3 / T ^ 3) = 9 / T ^ 3 := by ring
    have e2 : 9 / T ^ 3 + 4 / T ^ 3 ≤ 16 / T ^ 3 := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) aux_sym_9278.le
    nlinarith
  unfold aux_sym_2300
  calc √(Real.binEntropy x + x * T) ≤ √((4 / (T * √T)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 4 / (T * √T) := Real.sqrt_sq (div_nonneg (by norm_num) (mul_nonneg aux_sym_4786.le (Real.sqrt_nonneg _)))

theorem dist_le_of_zmod_log_lem_6 (hT : auxDef_12108 sc) {Q : ℕ} [NeZero Q] (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc Q a) {θ : ℝ≥0} (h_step_18368 : ∀ m μ, a m μ ≤ θ) {A : aux_sym_1797 → ZMod Q}
    (hA : AuxNs2909 A) {Δ : Type} [Fintype Δ] {β : aux_sym_1797 → Δ} (hβ : Loc β) (h_step_34401 : Indep A β)
    (hH : H β ≤ sc.T ^ (1 / 1000 : ℝ)) (κ : Δ → ℤ) (hκ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ Q) :
    dist (J.Y (aux_sym_76 A (κ ∘ β)) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 β) (J.Y A ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 β) ≤
      aux_decl_302 sc 1 := by
  have aux_sym_4786 : 0 < sc.T := by linarith [sc.aux_sym_5686]
  have h_step_49552 : 100 ≤ sc.T := sc.aux_sym_5686
  have he := sc.aux_sym_1729
  have h_step_12536 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  obtain ⟨s, h_step_18713⟩ : ∃ s : ℝ, s = sc.T ^ ((1 : ℝ) / 6) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [h_step_18713]; exact Real.rpow_nonneg aux_sym_4786.le _
  have h_step_52984 : s ^ 6 = sc.T := by
    rw [h_step_18713, ← Real.rpow_mul_natCast aux_sym_4786.le]
    norm_num
  have h_step_13765 : 100 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have h := pow_lt_pow_left₀ hlt hs0 (by norm_num : (6 : ℕ) ≠ 0)
    rw [h_step_52984] at h
    have : (100 : ℝ) ^ 6 = 10 ^ 12 := by norm_num
    linarith
  have h_step_30092 : 0 < s := by linarith
  have h_step_54948 : √sc.T = s ^ 3 := by
    rw [← h_step_52984, show s ^ 6 = (s ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have h_step_1806 : aux_decl_302 sc 1 = (s ^ 2)⁻¹ := by
    unfold aux_decl_302
    rw [pow_one, Real.rpow_neg aux_sym_4786.le]
    congr 1
    rw [h_step_18713, ← Real.rpow_mul_natCast aux_sym_4786.le]
    norm_num
  have h_step_38540 : sc.e ≤ (s ^ 9)⁻¹ := by
    have h_step_41701 : sc.T ^ (-20 : ℝ) = (s ^ 120)⁻¹ := by
      rw [Real.rpow_neg aux_sym_4786.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← h_step_52984, ← pow_mul]
    have h := hT.2.2
    rw [h_step_41701] at h
    exact h.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num)))
  obtain ⟨τ₀, h_step_13173⟩ : ∃ τ₀ : ℝ, τ₀ = 1 / sc.T ^ 4 := ⟨_, rfl⟩
  have aux_sym_2708 : 0 < sc.T ^ 4 := pow_pos aux_sym_4786 4
  have h_step_36499 : 0 ≤ τ₀ := by rw [h_step_13173]; positivity
  have hκ' : ∀ d, |(κ d : ℝ)| ≤ τ₀ * Q := fun d => by
    have h := hκ d
    rw [h_step_13173, one_div, ← div_eq_inv_mul, le_div_iff₀ aux_sym_2708]
    linarith
  have h_step_13602 : τ₀ ≤ 1 / 4 := by
    rw [h_step_13173]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_step_49552 4
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by norm_num at h; linarith)
  have hx : 2 * τ₀ + 2 * sc.τ ≤ 4 / sc.T ^ 4 := by
    have hτ := sc.fld_2523
    have he1 : sc.e ≤ 1 := le_trans sc.aux_sym_2272 (by rw [div_le_one aux_sym_4786]; linarith)
    have h1 : (sc.e / sc.T) ^ 4 ≤ 1 / sc.T ^ 4 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (pow_le_one₀ he.le he1) aux_sym_2708.le
    have h2 : 2 * (1 / sc.T ^ 4) + 2 * (1 / sc.T ^ 4) = 4 / sc.T ^ 4 := by ring
    rw [h_step_13173]
    linarith
  have hf := aux_le_lem_9878 h_step_49552 (by linarith [sc.aux_sym_3445]) hx
  have h_step_35869 : 50 * sc.e + 20 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T ≤ 130 * (s ^ 9)⁻¹ := by
    have h : 4 / (sc.T * √sc.T) = 4 * (s ^ 9)⁻¹ := by
      rw [h_step_54948, ← h_step_52984, ← pow_add]
      ring
    rw [h] at hf
    linarith
  have h_step_47210 : H β ≤ sc.T := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h
    exact hH.trans h
  have hHG : H β ≤ sc.G := h_step_47210.trans sc.aux_sym_10381
  have hA' : AuxNs2909 (aux_sym_76 A (κ ∘ β)) := (Indep.aux_sym_4519 hA h_step_34401 fun c => Equiv.addRight ((κ c : ℤ) : ZMod Q)).1
  have hinv : ∀ k : ℕ, (s ^ k)⁻¹ = s⁻¹ ^ k := fun k => (inv_pow s k).symm
  have hu0 : 0 < s⁻¹ := inv_pos.2 h_step_30092
  have hu : s⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h_step_13765
  rw [h_step_1806]
  rcases le_or_gt θ 1 with hθ | hθ
  · have h := dist_le_of_zmod_nnreal_lem_12 J hA hβ h_step_34401 hHG κ h_step_13602 hκ' hθ (fun μ => h_step_18368 0 μ)
    have h7 : 130 * s⁻¹ ^ 7 ≤ 1 := by
      have := pow_le_pow_left₀ hu0.le hu 7
      nlinarith
    have key : 130 * (s ^ 9)⁻¹ ≤ (s ^ 2)⁻¹ := by
      rw [hinv, hinv]
      have h2 := pow_pos hu0 2
      calc 130 * s⁻¹ ^ 9 = (130 * s⁻¹ ^ 7) * s⁻¹ ^ 2 := by ring
        _ ≤ 1 * s⁻¹ ^ 2 := mul_le_mul_of_nonneg_right h7 h2.le
        _ = s⁻¹ ^ 2 := one_mul _
    linarith
  · have h1 := AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_54 w J hA hβ h_step_34401 hHG κ h_step_13602 hκ'
    have hn : |aux_sym_2804 (J.Y (aux_sym_76 A (κ ∘ β))) ^ 2 - aux_sym_2804 (J.Y A) ^ 2| ≤ 0 := by
      rw [show aux_sym_2804 (J.Y (aux_sym_76 A (κ ∘ β))) = aux_sym_2804 (J.Y A) from aux_sym_10207.AuxNs207.aux_eq_lem_7095 J.toAuxStruct96.toAuxStruct302 _ _ hA' hA]
      simp
    have hr := aux_sym_10207.AuxNs204.dist_sqrt_le_of_nnreal_lem w.A.toAuxStruct53 hβ hA.1 h_step_34401 (J.mean _ hA') (J.mean _ hA)
      (aux_lem_25551 w.A.prod (J.mean _ hA)) (J.fix _ hA) h_step_47210 (AuxNs1686.AuxNs3805.aux_sym_9458 w J hA')
      (AuxNs1686.AuxNs3805.aux_sym_9458 w J hA) h1 hn hθ.le
    rw [h_step_54948] at hr
    have h_step_4528 : 0 ≤ 50 * sc.e + 20 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
      have := Real.sqrt_nonneg (Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T)
      unfold aux_sym_2300
      linarith
    have h3 : 4 * (50 * sc.e + 20 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) * s ^ 3 ≤ 520 * s⁻¹ ^ 6 := by
      have h := mul_le_mul_of_nonneg_right h_step_35869 (by positivity : (0 : ℝ) ≤ 4 * s ^ 3)
      have e1 : 130 * (s ^ 9)⁻¹ * (4 * s ^ 3) = 520 * s⁻¹ ^ 6 := by
        rw [hinv]
        field_simp
        ring
      nlinarith
    have h4 : 520 * s⁻¹ ^ 6 ≤ (s⁻¹ ^ 2) ^ 2 := by
      have h2 : 520 * s⁻¹ ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ hu0.le hu 2
        nlinarith
      have h5 := pow_pos hu0 4
      calc 520 * s⁻¹ ^ 6 = (520 * s⁻¹ ^ 2) * s⁻¹ ^ 4 := by ring
        _ ≤ 1 * s⁻¹ ^ 4 := mul_le_mul_of_nonneg_right h2 h5.le
        _ = (s⁻¹ ^ 2) ^ 2 := by ring
    rw [hinv]
    have hsq : dist (J.Y (aux_sym_76 A (κ ∘ β)) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 β) (J.Y A ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 β) ^ 2 ≤
        (s⁻¹ ^ 2) ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ dist_nonneg (pow_pos hu0 2).le two_ne_zero).1 hsq

end aux_sym_10207.aux_sym_7357.AuxNs3961
