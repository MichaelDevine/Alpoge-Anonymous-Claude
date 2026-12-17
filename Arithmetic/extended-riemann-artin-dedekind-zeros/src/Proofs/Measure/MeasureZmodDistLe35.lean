module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureZmodDistLe16
public import Proofs.General.LogLe70

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs2771

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem dist_le_of_zmod_nnreal_lem_7 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] {a₁ a₂ : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q₁ a₁)
    (J' : w.AuxNs3805 sc q₂ a₂) (ha : ∀ m μ, a₁ m μ ≤ a₂ m μ) {X : aux_sym_1797 → ZMod q₁} {Y' : aux_sym_1797 → ZMod q₂}
    (hXY : AuxNs2909 (aux_sym_352 X Y')) {τ₀ : ℝ} (h_step_13602 : τ₀ ≤ 1 / 8) (hq : (q₂ : ℝ) ≤ τ₀ * q₁) :
    dist (J.Y (aux_sym_76 X (aux_sym_1850 Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤
      24 * sc.e + 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
  obtain ⟨hX, hY, h_step_103⟩ := aux_sym_3104.1 hXY
  have hX' : AuxNs2909 (aux_sym_76 X (aux_sym_1850 Y')) :=
    (Indep.aux_sym_4519 hX h_step_103 fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q₁)).1
  have hτ : 0 < sc.τ := sc.aux_sym_3445
  have aux_sym_2439 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  have h_step_20504 : (0 : ℝ) < q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₂)
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have he : 0 < sc.e := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 / 100 := sc.aux_le_lem_4608
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ 1 / 100 := (div_le_self he.le (by linarith)).trans he1
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.fld_2523
      _ ≤ (sc.e / sc.T) ^ 1 := pow_le_pow_of_le_one h0 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by simpa using h1
  have h_step_36499 : 0 ≤ τ₀ := by
    by_contra hn
    push_neg at hn
    nlinarith only [hn, aux_sym_2439, h_step_20504, hq]
  have aux_sym_706 : 0 ≤ aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have h_step_50292 : sc.ω.AuxNs6603 (1 / 2) fun P =>
      dist (w.A.auxDef_6224 P (J.Y (aux_sym_76 X (aux_sym_1850 Y'))) ⊞₂ w.A.auxDef_6224 P (J'.Y Y'))
        (w.A.auxDef_6224 P (J.Y X) ⊞₂ w.A.auxDef_6224 P (J'.Y Y')) ≤ 4 * sc.e + 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.AuxNs6603 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.AuxNs6603 sc.e _ := J.names X hX
    have n₃ : sc.ω.AuxNs6603 sc.e _ := J'.names Y' hY
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.aux_sym_2272 (one_div_le_one_div_of_le (by norm_num) sc.aux_sym_5686)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
    have h_step_43576 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_43370 _
    obtain ⟨E, h_step_34624, h_step_266, hE, h_step_38122, hsum⟩ := zmod_le_lem_9 hXY ((P : ℕ) ^ sc.n)
    obtain ⟨h_step_50981, h_step_30030, h_step_53596⟩ := aux_sym_3104.1 h_step_266
    obtain ⟨E'', h_step_311⟩ := aux_lem_4050 (m := ((P : ℕ) ^ sc.n)) hX'
    have aux_sym_1714 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q₁ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ aux_sym_2439]; push_cast; linarith only [h_step_43576, J.hat]
    have h_step_5074 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q₂ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_step_20504]; push_cast; linarith only [h_step_43576, J'.hat]
    have h_step_55426 : (q₂ : ℝ) / q₁ ≤ τ₀ := by rw [div_le_iff₀ aux_sym_2439]; linarith
    have h_step_13458 : AuxNs2909 (fun ω => E ω + h_step_34624 ω) := (Indep.aux_sym_4519 h_step_30030 h_step_53596.symm fun c => Equiv.addLeft c).1
    have d₁ := h₁ E'' ⟨h_step_311.1, by linarith [h_step_311.2]⟩
    have d₂ := h₂ E ⟨h_step_50981, by linarith⟩
    have d₃ := h₃ h_step_34624 ⟨h_step_30030, by linarith⟩
    have hcone : w.aux_decl_194 P sc.n a₁ (fun ω => E ω + h_step_34624 ω) ⊞₂ w.aux_decl_194 P sc.n a₂ h_step_34624 =
        w.aux_decl_194 P sc.n a₁ E ⊞₂ w.aux_decl_194 P sc.n a₂ h_step_34624 := by
      simp only [AuxNs1686.aux_decl_194, dif_pos h7]
      rw [← (w.core P).aux_eq_lem_1073, ← (w.core P).aux_eq_lem_1073]
      congr 1
      have := aux_sym_9833.Cone.zmod_lem_72 (w.sys P h7) J.aux_sym_3831 J'.aux_sym_3831 0 (fun m μ _ => by simpa using ha m μ) 1 1 h_step_266
      simpa using this
    have hp : aux_sym_297 (fun ω => E'' ω - (E ω + h_step_34624 ω) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have : aux_sym_297 (fun ω => E'' ω - (E ω + h_step_34624 ω) ≠ 0) ≤
          aux_sym_297 (fun ω => E'' ω ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 (aux_sym_76 X (aux_sym_1850 Y'))) ω) +
            aux_sym_297 (fun ω => E ω + h_step_34624 ω ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 (aux_sym_76 X (aux_sym_1850 Y'))) ω) :=
        AuxNs325.aux_le_lem_2945 (fun ω h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [h_step_311.2]
    have h_step_27957 : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have h_step_660 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_step_43370
      have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.log_fld_46, mul_le_mul_of_nonneg_left h_step_660 aux_sym_1930]
    have h_step_7412 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun ω => E'' ω - (E ω + h_step_34624 ω)) ≤
        Real.binEntropy (aux_sym_297 fun ω => E'' ω - (E ω + h_step_34624 ω) ≠ 0) +
          (aux_sym_297 fun ω => E'' ω - (E ω + h_step_34624 ω) ≠ 0) * Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      log_card_le_lem_33 (AuxNs325.aux_sym_9630 h_step_311.1.1 h_step_13458.1 (fun a b => a - b)) 0
    have hp0 := AuxNs325.aux_sym_9130 (fun ω => E'' ω - (E ω + h_step_34624 ω) ≠ 0)
    have h_step_24100 : Real.binEntropy (aux_sym_297 fun ω => E'' ω - (E ω + h_step_34624 ω) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp h_step_27957 h_step_7412 (by linarith)
    have aux_sym_3024 : dist (w.aux_decl_194 P sc.n a₁ E'') (w.aux_decl_194 P sc.n a₁ (fun ω => E ω + h_step_34624 ω)) ≤
        4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [AuxNs1686.aux_decl_194, dif_pos h7]
      rw [(w.core P).aux_lem_6748.dist_eq]
      refine le_trans (aux_sym_9833.Cone.dist_le_of_zmod_nnreal_lem_13 (w.sys P h7) J.aux_sym_3831 (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_step_311.1 h_step_13458) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    calc dist (w.A.auxDef_6224 P (J.Y (aux_sym_76 X (aux_sym_1850 Y'))) ⊞₂ w.A.auxDef_6224 P (J'.Y Y'))
          (w.A.auxDef_6224 P (J.Y X) ⊞₂ w.A.auxDef_6224 P (J'.Y Y'))
        ≤ dist (w.A.auxDef_6224 P (J.Y (aux_sym_76 X (aux_sym_1850 Y'))) ⊞₂ w.A.auxDef_6224 P (J'.Y Y'))
            (w.aux_decl_194 P sc.n a₁ E'' ⊞₂ w.aux_decl_194 P sc.n a₂ h_step_34624) +
          dist (w.aux_decl_194 P sc.n a₁ E'' ⊞₂ w.aux_decl_194 P sc.n a₂ h_step_34624)
            (w.aux_decl_194 P sc.n a₁ (fun ω => E ω + h_step_34624 ω) ⊞₂ w.aux_decl_194 P sc.n a₂ h_step_34624) +
          dist (w.aux_decl_194 P sc.n a₁ (fun ω => E ω + h_step_34624 ω) ⊞₂ w.aux_decl_194 P sc.n a₂ h_step_34624)
            (w.A.auxDef_6224 P (J.Y X) ⊞₂ w.A.auxDef_6224 P (J'.Y Y')) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + sc.e) + (4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + sc.e) := by
          refine add_le_add (add_le_add (le_trans (dist_lem_19 _ _ _ _) (add_le_add d₁ d₃))
            (le_trans (dist_lem_19 _ _ _ _) ?_)) ?_
          · rw [dist_self]; exact add_le_add aux_sym_3024 le_rfl
          · rw [hcone]
            refine le_trans (dist_lem_19 _ _ _ _) ?_
            rw [dist_comm (w.aux_decl_194 P sc.n a₁ E), dist_comm (w.aux_decl_194 P sc.n a₂ h_step_34624)]
            exact add_le_add d₂ d₃
      _ = 4 * sc.e + 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.aux_sym_5686 sc.aux_sym_10381
  have h_step_38886 : sc.e ≤ 1 := by linarith
  have h_step_23409 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [h_step_38886, hG, he]
  have key := w.dist_le_lem_228 sc (J.approx _ hX') (J.approx X hX) (J'.mean Y' hY) (J'.approx Y' hY)
    (by linarith) (by linarith) (by linarith) (by linarith) h_step_50292
  linarith

theorem aux_le_lem_429 {T e τ : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he1 : e ≤ 1 / T) (h_step_31128 : 0 ≤ τ)
    (hτ : τ ≤ (e / T) ^ 4) : 24 * e + 4 * aux_sym_2300 (2 * ((T ^ 4)⁻¹ / 2) + 2 * τ) T ≤ 100 / T := by
  have aux_sym_4786 : 0 < T := by linarith
  have hu0 : 0 < T⁻¹ := inv_pos.2 aux_sym_4786
  have h_step_3958 : T⁻¹ * T = 1 := inv_mul_cancel₀ aux_sym_4786.ne'
  have hu1 : T⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  have he : e ≤ T⁻¹ := by rw [inv_eq_one_div]; exact he1
  have h4 : (T ^ 4)⁻¹ = T⁻¹ ^ 4 := by rw [inv_pow]
  have h_step_14050 : e / T = e * T⁻¹ := div_eq_mul_inv e T
  rw [h_step_14050] at hτ
  rw [h4, div_eq_mul_inv 100 T]
  have hτ' : τ ≤ T⁻¹ ^ 8 :=
    calc τ ≤ (e * T⁻¹) ^ 4 := hτ
      _ ≤ (T⁻¹ * T⁻¹) ^ 4 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right he hu0.le) 4
      _ = T⁻¹ ^ 8 := by ring
  have h_step_14865 : T⁻¹ ^ 4 ≤ 1 / 100 := by
    have : T⁻¹ ^ 4 ≤ T⁻¹ := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have hu2 : 2 * T⁻¹ ^ 2 ≤ 1 := by
    have : T⁻¹ ^ 2 ≤ T⁻¹ := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have h_step_35297 : T⁻¹ ^ 8 = T⁻¹ ^ 4 * T⁻¹ ^ 4 := by ring
  have h_step_31511 : 0 ≤ T⁻¹ ^ 4 := by positivity
  have hx0 : 0 ≤ 2 * (T⁻¹ ^ 4 / 2) + 2 * τ := by positivity
  have hx1 : 2 * (T⁻¹ ^ 4 / 2) + 2 * τ ≤ 2 * T⁻¹ ^ 4 := by nlinarith only [hτ', h_step_35297, h_step_14865, h_step_31511]
  have hx12 : 2 * (T⁻¹ ^ 4 / 2) + 2 * τ ≤ 1 / 2 := by nlinarith only [hx1, h_step_14865]
  have h_step_14262 : (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ≤ √(2 * (T⁻¹ ^ 4 / 2) + 2 * τ) := by
    refine (Real.le_sqrt (by positivity) hx0).2 ?_
    have h_step_11526 : (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2 ≤ 1 := by
      calc (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2 ≤ 2 * T⁻¹ ^ 4 * T ^ 2 :=
            mul_le_mul_of_nonneg_right hx1 (by positivity)
        _ = 2 * T⁻¹ ^ 2 * (T⁻¹ * T) ^ 2 := by ring
        _ ≤ 1 := by rw [h_step_3958, one_pow, mul_one]; exact hu2
    calc ((2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T) ^ 2
        = (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * ((2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2) := by ring
      _ ≤ (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * 1 := mul_le_mul_of_nonneg_left h_step_11526 hx0
      _ = 2 * (T⁻¹ ^ 4 / 2) + 2 * τ := mul_one _
  have hf := aux_le_lem_1205 hx0 hu0.le hx12 hx1 h_step_14262
  linarith

theorem zmod_dist_le_lem_31 (h_step_30175 : ∀ m μ, a m μ ≤ g m μ) (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q')
    (hT : auxDef_12108 sc) (h_step_27501 : w.AuxNs3805 sc Q' a) (aux_sym_8064 : w.AuxNs3805 sc Q g) {W : aux_sym_1797 → ZMod Q'}
    {B : aux_sym_1797 → ZMod Q} {X : aux_sym_1797 → ZMod q} (h_step_15845 : AuxNs2909 fun o => (W o, (B o, X o))) :
    dist (h_step_27501.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) ⊞₂ aux_sym_8064.Y B)
      (h_step_27501.Y (fun o => W o + ((X o).val : ZMod Q')) ⊞₂ aux_sym_8064.Y B) ≤ 100 / sc.T := by
  have aux_sym_9572 : 100 ≤ sc.T := sc.aux_sym_5686
  have hp : AuxNs2909 (aux_sym_352 W (aux_sym_352 B X)) := h_step_15845
  obtain ⟨hW, hBX, h_step_34015⟩ := aux_sym_3104.1 hp
  have hs := Indep.aux_sym_4519 hW h_step_34015 fun r : ZMod Q × ZMod q => Equiv.addRight ((r.2.val : ZMod Q'))
  have hA : AuxNs2909 fun o => W o + ((X o).val : ZMod Q') := hs.1
  have h_step_51209 : Indep (fun o => W o + ((X o).val : ZMod Q')) B :=
    AuxNs325.aux_lem_22720 (Y := B) hs.2 (fun ω ω' h => congrArg Prod.fst h)
  have hAB : AuxNs2909 (aux_sym_352 (fun o => W o + ((X o).val : ZMod Q')) B) :=
    aux_sym_3104.2 ⟨hA, (aux_sym_3104.1 hBX).1, h_step_51209⟩
  have aux_sym_2708 : 0 < sc.T ^ 4 := by positivity
  have h_step_13602 : (sc.T ^ 4)⁻¹ / 2 ≤ 1 / 8 := by
    have h_step_8061 : 4 ≤ sc.T ^ 4 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num) : sc.T ≤ sc.T ^ 4)
    have : (sc.T ^ 4)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h_step_8061
    linarith
  have hq : (Q : ℝ) ≤ (sc.T ^ 4)⁻¹ / 2 * Q' := by
    have h_step_17208 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have aux_sym_2979 : sc.T ≤ sc.T ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have h_step_42554 : (sc.T ^ 4)⁻¹ / 2 * ((Q : ℝ) * sc.T ^ 10) = Q * sc.T ^ 6 / 2 := by
      field_simp
    calc (Q : ℝ) ≤ Q * sc.T ^ 6 / 2 := by nlinarith only [h_step_17208, aux_sym_2979, aux_sym_9572]
      _ = (sc.T ^ 4)⁻¹ / 2 * ((Q : ℝ) * sc.T ^ 10) := h_step_42554.symm
      _ ≤ (sc.T ^ 4)⁻¹ / 2 * Q' := mul_le_mul_of_nonneg_left hQ' (by positivity)
  have key := dist_le_of_zmod_nnreal_lem_7 h_step_27501 aux_sym_8064 h_step_30175 hAB h_step_13602 hq
  have h_step_45126 : aux_sym_76 (fun o => W o + ((X o).val : ZMod Q')) (aux_sym_1850 B) =
      fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') := by
    funext o
    simp only [aux_sym_76, aux_sym_1850, Int.cast_natCast]
  rw [h_step_45126] at key
  exact key.trans (aux_le_lem_429 aux_sym_9572 sc.aux_sym_1729.le sc.aux_sym_2272 sc.aux_sym_3445.le sc.fld_2523)

end aux_sym_10207.aux_sym_7357.AuxNs2771
