module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureZmodDistLe46
public import Proofs.Measure.MeasureDistLogLe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasureZmodNs32

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_7357

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {a b : ℕ → ℝ → ℝ≥0}

theorem aux_le_lem_10390 (hT : auxDef_12108 sc) : 1000 / sc.T ≤ aux_decl_302 sc 1 := by
  have aux_sym_10106 : (10 : ℝ) ^ 6 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) aux_sym_10106
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos h_step_41466 _
  have h_step_73 : sc.T = u ^ 3 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le]; norm_num
  have h_step_1806 : aux_decl_302 sc 1 = u⁻¹ := by
    unfold aux_decl_302; rw [pow_one, Real.rpow_neg h_step_41466.le, ← hu]
  have h_step_47965 : 100 ≤ u := by
    by_contra h
    rw [not_le] at h
    have hlt : u ^ 3 < 100 ^ 3 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    rw [h_step_73] at aux_sym_10106
    norm_num at hlt aux_sym_10106
    linarith
  rw [h_step_1806, h_step_73, div_le_iff₀ (by positivity)]
  have h3 : u⁻¹ * u ^ 3 = u ^ 2 := by field_simp
  rw [h3]
  nlinarith

theorem aux_le_lem_1682 (hT : auxDef_12108 sc) {τ₀ : ℝ} (h_step_36499 : 0 ≤ τ₀) (h_step_17700 : τ₀ ≤ 2 * (sc.T ^ 4)⁻¹) :
    aux_sym_2300 τ₀ sc.T ≤ 4 / sc.T := by
  have h_step_47979 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have aux_sym_2708 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hx : (0 : ℝ) < 2 / sc.T := by positivity
  have hx1 : 2 / sc.T ≤ 1 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h_step_28230 : (2 / sc.T) ^ 4 = 16 * (sc.T ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
  have h_step_6343 : 0 ≤ (sc.T ^ 4)⁻¹ := inv_nonneg.2 aux_sym_2708.le
  have h4 : τ₀ * sc.T ^ 4 ≤ 2 := by
    have := mul_le_mul_of_nonneg_right h_step_17700 aux_sym_2708.le
    rwa [mul_assoc, inv_mul_cancel₀ aux_sym_2708.ne', mul_one] at this
  have hL : τ₀ * sc.T ≤ (2 / sc.T) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h5 : τ₀ * sc.T ^ 3 ≤ τ₀ * sc.T ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) h_step_36499
    have e1 : τ₀ * sc.T * sc.T ^ 2 = τ₀ * sc.T ^ 3 := by ring
    rw [e1]; linarith
  have hb := MeasureZmodNs55.aux_le_lem_6944 h_step_36499 hx hx1 (by rw [h_step_28230]; linarith) hL
  unfold aux_sym_2300
  rw [show 4 / sc.T = √((2 * (2 / sc.T)) ^ 2) by rw [Real.sqrt_sq (by positivity)]; ring]
  exact Real.sqrt_le_sqrt hb

theorem dist_le_of_zmod_nnreal_lem_15 (hT : auxDef_12108 sc) {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc q a) (J' : w.AuxNs3805 sc q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : aux_sym_1797 → ZMod q}
    {Y' : aux_sym_1797 → ZMod q'} (hXY : AuxNs2909 (aux_sym_352 X Y')) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) :
    dist (J.Y (aux_sym_76 X (aux_sym_1850 Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ 24 * sc.e + 16 / sc.T := by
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
    have hb := MeasureZmodNs55.aux_le_lem_6944 h_step_36499 hx hx1 (by rw [h_step_28230]; linarith) hL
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
  have h_step_53732 : 4 * aux_sym_2300 τ₀ sc.T ≤ 16 / sc.T := by
    have : 4 * (4 / sc.T) = 16 / sc.T := by ring
    linarith
  linarith


theorem aux_le_lem_8075 {q Q : ℕ} [NeZero q] [NeZero Q] (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) :
    (q : ℝ) / Q ≤ 1 / 4 ∧ 0 ≤ 2 * ((q : ℝ) / Q) + 2 * sc.τ ∧
      2 * ((q : ℝ) / Q) + 2 * sc.τ ≤ 2 * (sc.T ^ 4)⁻¹ := by
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have aux_sym_2708 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have aux_sym_2979 : (0 : ℝ) < sc.T ^ 6 := by positivity
  have h_step_53901 : (0 : ℝ) < sc.T ^ 10 := by positivity
  have h_step_28292 : (q : ℝ) / Q ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ h_step_17208, inv_mul_eq_div, le_div_iff₀ h_step_53901]; exact hQ
  have aux_sym_10106 : (4 : ℝ) ≤ sc.T ^ 6 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_49552 6)
  have h4 : (1 : ℝ) ≤ sc.T ^ 4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_49552 4)
  have hsplit : (sc.T ^ 10)⁻¹ = (sc.T ^ 4)⁻¹ * (sc.T ^ 6)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  have h_step_23783 : (sc.T ^ 6)⁻¹ ≤ 1 / 4 := by
    rw [one_div]; exact (inv_le_inv₀ aux_sym_2979 (by norm_num)).2 aux_sym_10106
  have h_step_28542 : (sc.T ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h4
  have h_step_9916 : 0 ≤ (sc.T ^ 4)⁻¹ := inv_nonneg.2 aux_sym_2708.le
  have aux_sym_8200 : (sc.T ^ 4)⁻¹ * (sc.T ^ 6)⁻¹ ≤ (sc.T ^ 4)⁻¹ * (1 / 4) :=
    mul_le_mul_of_nonneg_left h_step_23783 h_step_9916
  have h_step_31128 : 0 < sc.τ := sc.aux_sym_3445
  have he0 : 0 < sc.e := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 / 100 := sc.aux_le_lem_4608
  have hτ : sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := by rw [← div_pow]; exact sc.fld_2523
  have h_step_51153 : sc.e ^ 4 ≤ 1 / 4 := by
    have : sc.e ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ he0.le he1 4
    linarith [show ((1 : ℝ) / 100) ^ 4 ≤ 1 / 4 by norm_num]
  have hτ' : sc.τ ≤ (sc.T ^ 4)⁻¹ * (1 / 4) := by
    calc sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := hτ
      _ = sc.e ^ 4 * (sc.T ^ 4)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (1 / 4) * (sc.T ^ 4)⁻¹ := mul_le_mul_of_nonneg_right h_step_51153 h_step_9916
      _ = (sc.T ^ 4)⁻¹ * (1 / 4) := mul_comm _ _
  have hr0 : 0 ≤ (q : ℝ) / Q := by positivity
  refine ⟨by linarith, by linarith, by linarith⟩

theorem aux_eq_lem_14063 {Γ Δ : Type} {L : aux_sym_1797 → Γ} {L' : aux_sym_1797 → Δ} (h_step_41376 : Indep L L')
    {x y y' : w.A.M.F} (hx : x.aux_sym_181 = 0) (hxL : aux_sym_34 L x) (hy : aux_sym_34 L' y) (hy' : aux_sym_34 L' y') :
    (x ⊞₂ y) ⊞₂ y' = x ⊞₂ (y ⊞₂ y') := by
  have i0 : AuxNs3846 (0 : w.A.M.F) := aux_lem_17726 (by rw [aux_sym_6440.aux_sym_8397])
  have h_step_29683 : AuxNs3846 (x ⊞₂ 0) := by rw [aux_sym_4274]; exact aux_lem_17726 hx
  have h := (dist_eq_lem_155 (W := w.A.toAuxStruct53) h_step_41376 (aux_lem_17726 hx) i0 h_step_29683 hxL (AuxNs423.aux_sym_10174 L) hy hy').2.2
  simpa only [aux_sym_3680, aux_sym_4274] using h

theorem aux_eq_lem_7826 {Γ Δ : Type} {L : aux_sym_1797 → Γ} {L' : aux_sym_1797 → Δ} (h_step_41376 : Indep L L')
    {x x' y : w.A.M.F} (hx : x.aux_sym_181 = 0) (hx' : x'.aux_sym_181 = 0) (hxL : aux_sym_34 L x) (h_step_10201 : aux_sym_34 L x') (hy : aux_sym_34 L' y) :
    (x ⊞₂ y) ⊞₂ x' = (x ⊞₂ x') ⊞₂ y := by
  have h_step_6941 : AuxNs3846 (x ⊞₂ x') := aux_lem_17726 (by rw [aux_sym_6440.aux_eq_lem_2289, hx, hx']; ring)
  have h := (dist_eq_lem_155 (W := w.A.toAuxStruct53) h_step_41376 (aux_lem_17726 hx) (aux_lem_17726 hx') h_step_6941 hxL h_step_10201 hy
    (AuxNs423.aux_sym_10174 L')).2.2
  simpa only [aux_sym_4274] using h

theorem dist_eq_lem_20 {Γ Δ : Type} {L : aux_sym_1797 → Γ} {L' : aux_sym_1797 → Δ} (h_step_41376 : Indep L L')
    {x x' y : w.A.M.F} (hx : x.aux_sym_181 = 0) (hx' : x'.aux_sym_181 = 0) (hxL : aux_sym_34 L x) (h_step_10201 : aux_sym_34 L x') (hy : aux_sym_34 L' y) :
    dist (x ⊞₂ y) (x' ⊞₂ y) = dist x x' := by
  have h_step_6941 : AuxNs3846 (x ⊞₂ x') := aux_lem_17726 (by rw [aux_sym_6440.aux_eq_lem_2289, hx, hx']; ring)
  have h := (dist_eq_lem_155 (W := w.A.toAuxStruct53) h_step_41376 (aux_lem_17726 hx) (aux_lem_17726 hx') h_step_6941 hxL h_step_10201 hy hy).1
  rw [dist_self] at h
  have h2 : dist (x ⊞₂ y) (x' ⊞₂ y) ^ 2 = dist x x' ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2

end aux_sym_10207.MeasureZmodNs32
