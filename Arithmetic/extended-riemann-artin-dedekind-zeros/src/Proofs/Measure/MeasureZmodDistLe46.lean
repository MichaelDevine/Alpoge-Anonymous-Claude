module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.General.LogNnrealLe6
public import Proofs.Measure.MeasureZmodDistLe16
public import Proofs.Measure.MeasureZmodDistLe10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.MeasureZmodNs55

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

theorem aux_le_lem_7064 (hT : auxDef_12108 sc) : 32 / sc.T ≤ aux_decl_302 sc 1 := by
  have h_step_47979 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_step_47979
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos h_step_41466 _
  have h_step_42436 : u ≠ 0 := hu0.ne'
  have h_step_73 : sc.T = u ^ 3 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le]; norm_num
  have h_step_1806 : aux_decl_302 sc 1 = u⁻¹ := by
    unfold aux_decl_302; rw [pow_one, Real.rpow_neg h_step_41466.le, ← hu]
  have h_step_6040 : 10 ≤ u := by
    by_contra h
    push_neg at h
    have hlt : u ^ 3 < 10 ^ 3 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    rw [h_step_73] at h_step_47979
    exact (not_le.2 hlt) h_step_47979
  rw [h_step_1806, h_step_73, div_le_iff₀ (by positivity)]
  have h3 : u⁻¹ * u ^ 3 = u ^ 2 := by field_simp
  rw [h3]
  nlinarith

theorem aux_le_lem_6944 {π L x : ℝ} (h0 : 0 ≤ π) (hx : 0 < x) (hx1 : x ≤ 1 / 100) (hπ : π ≤ x ^ 4)
    (hL : π * L ≤ x ^ 2) : Real.binEntropy π + π * L ≤ (2 * x) ^ 2 := by
  have h_step_28230 : x ^ 4 ≤ 1 := pow_le_one₀ hx.le (by linarith)
  have hb := aux_le_lem_4596 h0 (by linarith)
  have hr : π ^ ((3 : ℝ) / 4) ≤ x ^ 3 := by
    calc π ^ ((3 : ℝ) / 4) ≤ (x ^ 4) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hπ (by norm_num)
      _ = x ^ 3 := by rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx.le]; norm_num
  have hx3 : x ^ 3 ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : x ≤ 1) (sq_nonneg x)
    nlinarith
  nlinarith

theorem dist_le_of_zmod_nnreal_lem_19 (hT : auxDef_12108 sc) {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc q a) (J' : w.AuxNs3805 sc q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : aux_sym_1797 → ZMod q}
    {Y' : aux_sym_1797 → ZMod q'} (hXY : AuxNs2909 (aux_sym_352 X Y')) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) :
    dist (J.Y (aux_sym_76 X (aux_sym_1850 Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ aux_decl_302 sc 1 := by
  obtain ⟨hX, hY, h_step_103⟩ := aux_sym_3104.1 hXY
  have hX' : AuxNs2909 (aux_sym_76 X (aux_sym_1850 Y')) :=
    (Indep.aux_sym_4519 hX h_step_103 fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.aux_sym_3445
  have h_step_47979 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have he : 0 < sc.e := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 / 100 := sc.aux_le_lem_4608
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_20504 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have aux_sym_2708 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have h_step_55426 : (q' : ℝ) / q ≤ (sc.T ^ 4)⁻¹ := by
    rw [div_le_iff₀ aux_sym_2439, inv_mul_eq_div, le_div_iff₀ aux_sym_2708]; exact hq
  have h_step_54625 : sc.τ ≤ (sc.T ^ 4)⁻¹ := by
    have h1 : sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := by rw [← div_pow]; exact sc.fld_2523
    have h2 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le (by linarith)
    calc sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := h1
      _ ≤ 1 / sc.T ^ 4 := by gcongr
      _ = (sc.T ^ 4)⁻¹ := one_div _
  have h_step_6343 : 0 ≤ (sc.T ^ 4)⁻¹ := inv_nonneg.2 aux_sym_2708.le
  obtain ⟨τ₀, h_step_13602⟩ : ∃ τ₀ : ℝ, τ₀ = sc.τ / 10 + (sc.τ / 10 + sc.τ / 10 + (sc.T ^ 4)⁻¹) := ⟨_, rfl⟩
  have h_step_36499 : 0 ≤ τ₀ := by rw [h_step_13602]; positivity
  have h_step_17700 : τ₀ ≤ 2 * (sc.T ^ 4)⁻¹ := by rw [h_step_13602]; linarith
  have h_step_7495 : (sc.T ^ 4)⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (le_trans h_step_49552 (le_self_pow₀ (by linarith) (by norm_num)))
  have h_step_892 : τ₀ ≤ 1 / 2 := by linarith
  have h_step_26612 : aux_sym_2300 τ₀ sc.T ≤ 4 / sc.T := by
    have hx : (0 : ℝ) < 2 / sc.T := by positivity
    have hx1 : 2 / sc.T ≤ 1 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h_step_28230 : (2 / sc.T) ^ 4 = 16 * (sc.T ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
    have h4 : τ₀ * sc.T ^ 4 ≤ 2 := by
      have := mul_le_mul_of_nonneg_right h_step_17700 aux_sym_2708.le
      rwa [mul_assoc, inv_mul_cancel₀ aux_sym_2708.ne', mul_one] at this
    have hL : τ₀ * sc.T ≤ (2 / sc.T) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have h5 : τ₀ * sc.T ^ 3 ≤ τ₀ * sc.T ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) h_step_36499
      have e1 : τ₀ * sc.T * sc.T ^ 2 = τ₀ * sc.T ^ 3 := by ring
      rw [e1]; linarith
    have hb := aux_le_lem_6944 h_step_36499 hx hx1 (by rw [h_step_28230]; linarith) hL
    unfold aux_sym_2300
    rw [show 4 / sc.T = √((2 * (2 / sc.T)) ^ 2) by rw [Real.sqrt_sq (by positivity)]; ring]
    exact Real.sqrt_le_sqrt hb
  have h_step_50292 : sc.ω.AuxNs6603 (1 / 2) fun P =>
      dist (w.A.auxDef_6224 P (J.Y (aux_sym_76 X (aux_sym_1850 Y'))) ⊞₂ w.A.auxDef_6224 P (J'.Y Y'))
        (w.A.auxDef_6224 P (J.Y X) ⊞₂ w.A.auxDef_6224 P (J'.Y Y')) ≤ 4 * sc.e + 4 * aux_sym_2300 τ₀ sc.T := by
    have n₁ : sc.ω.AuxNs6603 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.AuxNs6603 sc.e _ := J.names X hX
    have n₃ : sc.ω.AuxNs6603 sc.e _ := J'.names Y' hY
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω n₁ n₂) n₃)
      (by linarith) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
    have h_step_43576 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_43370 _
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_step_38524 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_step_43370) (Nat.cast_nonneg _)).trans sc.log_fld_46
    obtain ⟨E, h_step_34624, h_step_266, hE, h_step_38122, hsum⟩ := zmod_le_lem_9 hXY ((P : ℕ) ^ sc.n)
    obtain ⟨h_step_50981, h_step_30030, h_step_53596⟩ := aux_sym_3104.1 h_step_266
    have aux_sym_1714 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ aux_sym_2439]; push_cast; linarith only [h_step_43576, J.hat]
    have h_step_5074 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_step_20504]; push_cast; linarith only [h_step_43576, J'.hat]
    have h_step_7603 : AuxNs2909 fun ω => E ω + h_step_34624 ω := (Indep.aux_sym_4519 h_step_30030 h_step_53596.symm fun c => Equiv.addLeft c).1
    obtain ⟨E₁, h_step_20940⟩ := J.zmod_exists_of_nnreal_lem_2 w hX' P hP
    have hpr := AuxNs2068.aux_lem_22193 h_step_20940 (⟨h_step_7603, hsum⟩ : AuxNs2068 _ (fun ω => E ω + h_step_34624 ω) (aux_sym_1850 (aux_sym_76 X (aux_sym_1850 Y'))))
    have hc := w.dist_le_of_zmod_log_lem_10 P J.aux_sym_3831 J.le_one h_step_20940.aux_sym_4795 h_step_7603 (τ₀ := τ₀)
      (hpr.trans (by rw [h_step_13602]; linarith)) h_step_892 h_step_38524
    have d₁ := h₁ E₁ (AuxNs2068.mono h_step_20940 (by linarith))
    have d₂ := h₂ E ⟨h_step_50981, by linarith⟩
    have d₃ := h₃ h_step_34624 ⟨h_step_30030, by linarith⟩
    have hcone : w.aux_decl_194 P sc.n a (fun ω => E ω + h_step_34624 ω) ⊞₂ w.aux_decl_194 P sc.n a' h_step_34624 =
        w.aux_decl_194 P sc.n a E ⊞₂ w.aux_decl_194 P sc.n a' h_step_34624 := by
      simp only [AuxNs1686.aux_decl_194, dif_pos h7]
      rw [← (w.core P).aux_eq_lem_1073, ← (w.core P).aux_eq_lem_1073]
      congr 1
      have := aux_sym_9833.Cone.zmod_lem_72 (w.sys P h7) J.aux_sym_3831 J'.aux_sym_3831 0 (fun m μ _ => by simpa using ha m μ) 1 1 h_step_266
      simpa using this
    have d₁' : dist (w.A.auxDef_6224 P (J.Y (aux_sym_76 X (aux_sym_1850 Y')))) (w.aux_decl_194 P sc.n a fun ω => E ω + h_step_34624 ω) ≤
        sc.e + 4 * aux_sym_2300 τ₀ sc.T := (dist_triangle _ _ _).trans (add_le_add d₁ hc)
    calc dist (w.A.auxDef_6224 P (J.Y (aux_sym_76 X (aux_sym_1850 Y'))) ⊞₂ w.A.auxDef_6224 P (J'.Y Y'))
          (w.A.auxDef_6224 P (J.Y X) ⊞₂ w.A.auxDef_6224 P (J'.Y Y'))
        ≤ dist (w.A.auxDef_6224 P (J.Y (aux_sym_76 X (aux_sym_1850 Y'))) ⊞₂ w.A.auxDef_6224 P (J'.Y Y'))
            (w.aux_decl_194 P sc.n a (fun ω => E ω + h_step_34624 ω) ⊞₂ w.aux_decl_194 P sc.n a' h_step_34624) +
          dist (w.aux_decl_194 P sc.n a (fun ω => E ω + h_step_34624 ω) ⊞₂ w.aux_decl_194 P sc.n a' h_step_34624)
            (w.A.auxDef_6224 P (J.Y X) ⊞₂ w.A.auxDef_6224 P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ ((sc.e + 4 * aux_sym_2300 τ₀ sc.T) + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (dist_lem_19 _ _ _ _) (add_le_add d₁' d₃)) ?_
          rw [hcone]
          refine le_trans (dist_lem_19 _ _ _ _) ?_
          rw [dist_comm (w.aux_decl_194 P sc.n a E), dist_comm (w.aux_decl_194 P sc.n a' h_step_34624)]
          exact add_le_add d₂ d₃
      _ = 4 * sc.e + 4 * aux_sym_2300 τ₀ sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.aux_sym_5686 sc.aux_sym_10381
  have h_step_38886 : sc.e ≤ 1 := by linarith
  have h_step_23409 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [h_step_38886, hG, he]
  have key := w.dist_le_lem_228 sc (J.approx _ hX') (J.approx X hX) (J'.mean Y' hY) (J'.approx Y' hY)
    (by linarith) (by linarith) (by linarith) (by linarith) h_step_50292
  have h32 := aux_le_lem_7064 hT
  have h_step_1013 := LogNnrealNs4.aux_le_lem_9221 hT
  have h_step_39840 : 48 * sc.e ≤ 1000 * sc.T * sc.e := by nlinarith
  have h_step_17156 : 16 / sc.T = (32 / sc.T) / 2 := by ring
  have h_step_53732 : 4 * aux_sym_2300 τ₀ sc.T ≤ 16 / sc.T := by
    have : 4 * (4 / sc.T) = 16 / sc.T := by ring
    linarith
  linarith

theorem of_nnreal_lem_64 {a b : ℕ → ℝ → ℝ≥0} (hab : ∀ m μ, a m μ ≤ b m μ) {Q Q' : ℕ} [NeZero Q]
    [NeZero Q'] (J : w.AuxNs3805 sc Q a) (J' : w.AuxNs3805 sc Q' b) (hQ : (Q' : ℝ) * sc.T ^ 4 ≤ Q) (hT : auxDef_12108 sc) :
    Le (zmodDef_178 Q Q') J.toAuxStruct96.toAuxStruct302 J'.toAuxStruct96.toAuxStruct302 (aux_decl_302 sc 1) := by
  refine ⟨fun d => (Equiv.addRight (((d.val : ℕ) : ZMod Q))).bijective, fun A X h_step_34477 => ?_⟩
  have h_step_45126 : (fun o => zmodDef_178 Q Q' (A o) (X o)) = aux_sym_76 A (aux_sym_1850 X) := by
    funext o; simp [zmodDef_178, aux_sym_76, aux_sym_1850]
  show dist (J.Y A ⊞₂ J'.Y X) (J.Y (fun o => zmodDef_178 Q Q' (A o) (X o)) ⊞₂ J'.Y X) ≤ aux_decl_302 sc 1
  rw [h_step_45126, dist_comm]
  exact dist_le_of_zmod_nnreal_lem_19 hT J J' hab h_step_34477 hQ

end aux_sym_10207.aux_sym_7357.MeasureZmodNs55
