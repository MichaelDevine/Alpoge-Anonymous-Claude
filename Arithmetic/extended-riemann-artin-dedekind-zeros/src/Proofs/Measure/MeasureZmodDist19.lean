module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodDistLe4
public import Proofs.Measure.MeasureLogNnreal11
public import Proofs.Measure.MeasureZmodDistLe47
public import Proofs.Measure.MeasureZmodDistLe21
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasureMatrixRingHom4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem aux_lem_1631 {Γ Δ' : Type} [Fintype Γ] [Fintype Δ'] {act : Γ → Δ' → Γ} {ξ : AuxStruct302 w Γ} {y y' : AuxStruct302 w Δ'}
    {δ : ℝ} (h : Le act ξ y δ) (hy : ∀ V, y.Y V = y'.Y V) : Le act ξ y' δ :=
  ⟨h.1, fun A V h_step_1720 => by rw [← hy V]; exact h.2 A V h_step_1720⟩

theorem aux_le_lem_9675 {Q' : ℕ} [NeZero Q'] (J : w.AuxNs3805 sc Q' a) (hX : ∃ X : aux_sym_1797 → ZMod Q', AuxNs2909 X) :
    integralNnrealFinsetDef sc.n a a ≤ sc.n * Real.log sc.Y := by
  obtain ⟨X, hX⟩ := hX
  obtain ⟨P, h_step_32314, _⟩ := AuxNs26.AuxNs6603.exists sc.ω (J.names X hX) sc.aux_lt_lem_115
  have h7 := sc.ω.aux_sym_9979 P h_step_32314
  have hlo : sc.lo ≤ (P : ℝ) := (sc.aux_sym_7862 P h_step_32314).1
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P h_step_32314).2
  have h_step_40752 : 1 ≤ sc.Y := by
    have : (7 : ℝ) ≤ P := by exact_mod_cast h7
    linarith
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, by linarith [(J.supp m μ h).2]⟩
  exact log_le_of_measurable_nnreal_lem_2 J.aux_sym_3831.1 J.le_one h_step_40752 hs

theorem zmod_lem_114 {Δ : Type} [Fintype Δ] (κ : Δ → ℤ) :
    AuxNs234 fun v : ZMod q × Δ => v.1 + ((κ v.2 : ℤ) : ZMod q) := by
  intro c
  have e : {v : ZMod q × Δ // v.1 + ((κ v.2 : ℤ) : ZMod q) = c} ≃ Δ :=
    { toFun := fun v => v.1.2
      invFun := fun d => ⟨(c - ((κ d : ℤ) : ZMod q), d), by simp⟩
      left_inv := fun v => by
        obtain ⟨⟨x, d⟩, aux_sym_6589⟩ := v
        ext <;> simp [← aux_sym_6589]
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, mul_comm]

theorem aux_eq_lem_3771 {T : ℝ} (hT : 0 < T) (r : ℝ) : (T ^ r) ^ 2 = T ^ (2 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
  ring_nf

theorem le_of_nnreal_lem_98 {X' : Type*} [MetricSpace X'] [aux_sym_10020 X'] [AuxNs355 X'] {x F : X'} {θ : ℝ≥0}
    (h_step_37396 : θ ≤ 1) (hip : aux_sym_6129 x F = 0) {N T : ℝ} (hT : 0 < T) (hx : aux_sym_2804 x ^ 2 ≤ N) (hF : aux_sym_2804 F ^ 2 ≤ N)
    (hN : 2 * N ≤ T) : aux_sym_2804 (x ⊞₂ θ • F) ≤ T ^ (1 / 2 : ℝ) := by
  have h_step_54337 : (0 : ℝ) ≤ θ := θ.2
  have h_step_19380 : (θ : ℝ) ≤ 1 := by exact_mod_cast h_step_37396
  have h_step_14488 : (θ : ℝ) ^ 2 ≤ 1 := by nlinarith
  have h_step_46592 := mul_le_mul h_step_14488 hF (sq_nonneg _) zero_le_one
  have hs0 : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hT.le _
  have aux_sym_4074 : (T ^ (1 / 2 : ℝ)) ^ 2 = T := by rw [aux_eq_lem_3771 hT]; norm_num
  have hsq : aux_sym_2804 (x ⊞₂ θ • F) ^ 2 ≤ (T ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [aux_sym_4074, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, hip, mul_zero, mul_zero, add_zero, mul_pow]
    nlinarith
  exact (pow_le_pow_iff_left₀ (aux_sym_6881 _) hs0 two_ne_zero).1 hsq

theorem aux_le_lem_7174 (hT : auxDef_12108 sc) :
    2 / sc.T + 2 * aux_decl_302 sc 1 + 80 * (aux_decl_302 sc 1 * sc.T ^ (1 / 2000 : ℝ)) ≤ aux_decl_302 sc 2 ^ 2 := by
  have aux_sym_4786 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_4786
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have he1 : aux_decl_302 sc 1 = sc.T ^ (-(1 / 3) : ℝ) := by simp only [aux_decl_302]; norm_num
  have aux_sym_5187 : aux_decl_302 sc 2 = sc.T ^ (-(1 / 9) : ℝ) := by simp only [aux_decl_302]; norm_num
  have hE : aux_decl_302 sc 1 * sc.T ^ (1 / 2000 : ℝ) = sc.T ^ (-(1 / 3) + 1 / 2000 : ℝ) := by
    rw [he1, ← Real.rpow_add h_step_41466]
  have h_step_43695 : 1 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have h_step_1955 : 1 / sc.T ≤ aux_decl_302 sc 1 * sc.T ^ (1 / 2000 : ℝ) := by
    rw [hE, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_20174 : aux_decl_302 sc 1 ≤ aux_decl_302 sc 1 * sc.T ^ (1 / 2000 : ℝ) :=
    le_mul_of_one_le_right (by rw [he1]; exact Real.rpow_nonneg h_step_41466.le _) h_step_43695
  have h_step_35297 : (84 : ℝ) ≤ sc.T ^ (1991 / 18000 : ℝ) := by
    have hb : (84 : ℝ) ^ 10 ≤ sc.T := by
      have h1 : (84 : ℝ) ^ 10 ≤ 10 ^ 20 := by norm_num
      have h2 : (10 : ℝ) ^ 20 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact h1.trans (h2.trans aux_sym_4786)
    have hr := Real.rpow_le_rpow (by positivity) hb (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have h_step_26925 : ((84 : ℝ) ^ 10) ^ ((1 : ℝ) / 10) = 84 := by
      rw [show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [h_step_26925] at hr
    exact hr.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
  have hsplit : aux_decl_302 sc 2 ^ 2 = sc.T ^ (1991 / 18000 : ℝ) * (aux_decl_302 sc 1 * sc.T ^ (1 / 2000 : ℝ)) := by
    rw [hE, ← Real.rpow_add h_step_41466, aux_sym_5187, aux_eq_lem_3771 h_step_41466]; norm_num
  have hEpos : 0 ≤ aux_decl_302 sc 1 * sc.T ^ (1 / 2000 : ℝ) := by rw [hE]; exact Real.rpow_nonneg h_step_41466.le _
  rw [hsplit]
  have h_step_44630 : 2 / sc.T = 2 * (1 / sc.T) := by ring
  linarith only [h_step_44630, h_step_1955, h_step_20174, mul_le_mul_of_nonneg_right h_step_35297 hEpos]

theorem dist_le_of_zmod_log_lem_8 {θ : ℝ≥0} (h_step_18368 : ∀ m μ, a m μ ≤ θ) (h_step_37396 : θ ≤ 1) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : auxDef_12108 sc) (_J : w.AuxNs3805 sc Q a)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_step_24580 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_11747 : w.AuxNs3805 sc Q₂ a) {ζ : ZmodDistLogStruct2 w sc q a} (hζ : ZmodNnrealStruct ζ)
    {Δ : Type} [Fintype Δ] {β : aux_sym_1797 → Δ} (hβ : Loc β) (h_step_30177 : AuxNs2909 β) (hH : H β ≤ sc.T ^ (1 / 1000 : ℝ)) {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X)
    (h_step_14973 : Indep X β) (κ : Δ → ℤ) (hκ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ q) :
    dist (ζ.Y (aux_sym_76 X (κ ∘ β)) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 β) (ζ.Y X ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 β) ≤
      aux_decl_302 sc 2 := by
  have aux_sym_4786 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_4786
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_53901 : 1 ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have aux_sym_2439 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h_step_3981 : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right aux_sym_2439 h_step_53901) hQ
  have h_step_47608 : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ Q := fun d => (hκ d).trans h_step_3981
  have h_step_15321 := Indep.aux_sym_4519 hX h_step_14973 fun d => Equiv.addRight ((κ d : ℤ) : ZMod q)
  have h_step_13705 : AuxNs2909 (aux_sym_76 X (κ ∘ β)) := h_step_15321.1
  have h_step_48466 : Indep (aux_sym_76 X (κ ∘ β)) β := h_step_15321.2
  set F := aux_sym_9505 w.A.toAuxStruct53 β with h_step_29193
  set u := ζ.Y X with h_step_37092
  set u' := ζ.Y (aux_sym_76 X (κ ∘ β)) with h_step_52376
  let y : AuxStruct302 w (ZMod q × Δ) :=
    add (aux_sym_254 Prod.fst aux_lem_22755 ζ.toAuxStruct302) (nnreal_aux θ Prod.snd (aux_sym_256 : AuxStruct302 w (ZMod q × Δ)))
  have h_step_17675 : ∀ V : aux_sym_1797 → ZMod q × Δ,
      y.Y V = ζ.Y (fun o => (V o).1) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2) := by
    intro V
    show ζ.Y (fun o => (V o).1) ⊞₂ ((0 : w.A.M.F) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2)) = _
    rw [aux_sym_7494 (0 : w.A.M.F), aux_sym_4274]
  have L1 : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => zmodDef_178 Q q b v.1) _J.toAuxStruct96.toAuxStruct302 y (aux_decl_302 sc 1) :=
    aux_lem_278 (aux_lem_28672 (of_log_lem_28 (fun m μ => le_refl (a m μ)) _J _J hQ₂ h_step_24580 h_step_11747 hζ hQ h_step_49029 hT)
      (aux_lem_22755 (Γ := ZMod q) (Φ := Δ))) _
  have h_step_825 : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + ((κ v.2 : ℤ) : ZMod Q)) _J.toAuxStruct96.toAuxStruct302
      (nnreal_aux θ Prod.snd (aux_sym_256 : AuxStruct302 w (ZMod q × Δ))) (aux_decl_302 sc 1) := by
    refine ⟨fun v => (Equiv.addRight _).bijective, fun A V h_step_1720 => ?_⟩
    obtain ⟨hA, hV, h_step_17505⟩ := (aux_sym_3104 (E := A) (E' := V)).1 h_step_1720
    obtain ⟨hV1, hV2, -⟩ := (aux_sym_3104 (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    have h_step_13746 : Indep A (fun o => (V o).2) := h_step_17505.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
    have h_step_43708 : H (fun o => (V o).2) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [AuxNs2909.H hV2]; rw [AuxNs2909.H h_step_30177] at hH; exact hH
    have h := AuxNs3961.dist_le_of_zmod_log_lem_6 hT h_step_49029 _J h_step_18368 hA hV2.1 h_step_13746 h_step_43708 κ h_step_47608
    show dist (_J.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2)))
      (_J.Y (fun o => A o + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂
        ((0 : w.A.M.F) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2))) ≤ aux_decl_302 sc 1
    rw [aux_sym_7494 (0 : w.A.M.F), aux_sym_4274, dist_comm]
    exact h
  have L2 : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + ((κ v.2 : ℤ) : ZMod Q)) _J.toAuxStruct96.toAuxStruct302 y
      (aux_decl_302 sc 1) :=
    aux_lem_1631 (aux_lem_278 h_step_825 (aux_sym_254 Prod.fst aux_lem_22755 ζ.toAuxStruct302))
      (fun V => aux_sym_7494 _ _)
  have aux_sym_9593 := aux_lem_6171 L1 L2
  let χ : ZMod q × Δ → ZMod q := fun v => v.1 + ((κ v.2 : ℤ) : ZMod q)
  have L : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + (((χ v).val : ℕ) : ZMod Q)) _J.toAuxStruct96.toAuxStruct302 y
      (4 * aux_decl_302 sc 1) := by
    refine ⟨fun v => (Equiv.addRight _).bijective, fun A V h_step_1720 => ?_⟩
    obtain ⟨hA, hV, h_step_17505⟩ := (aux_sym_3104 (E := A) (E' := V)).1 h_step_1720
    obtain ⟨hV1, hV2, h_step_13742⟩ := (aux_sym_3104 (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    have h1 := aux_sym_9593.2 A V h_step_1720
    have h2 := AuxNs3961.zmod_dist_le_of_log_lem_14 hT h_step_49029 hQ _J hA hV1 hV2.1 h_step_17505 h_step_13742 κ hκ
    calc dist (_J.Y A ⊞₂ y.Y V) (_J.Y (fun o => A o + (((χ (V o)).val : ℕ) : ZMod Q)) ⊞₂ y.Y V)
        ≤ dist (_J.Y A ⊞₂ y.Y V)
            (_J.Y (fun o => A o + (((V o).1.val : ℕ) : ZMod Q) + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂ y.Y V) +
          dist (_J.Y (fun o => A o + (((V o).1.val : ℕ) : ZMod Q) + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂ y.Y V)
            (_J.Y (fun o => A o + (((χ (V o)).val : ℕ) : ZMod Q)) ⊞₂ y.Y V) := dist_triangle _ _ _
      _ ≤ (aux_decl_302 sc 1 + aux_decl_302 sc 1) + (2 * aux_decl_302 sc 1 + 0) := by
          refine add_le_add h1 (le_trans (dist_lem_19 _ _ _ _) ?_)
          rw [dist_self]
          exact add_le_add h2 le_rfl
      _ = 4 * aux_decl_302 sc 1 := by ring
  have hG : integralNnrealFinsetDef sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (aux_le_lem_9675 _J ⟨_, (aux_sym_1256.aux_lem_9289 (ZMod Q) hX.1).choose_spec.1⟩).trans hT.2.1
  set aux_sym_2733 : ℝ := sc.T ^ (1 / 2000 : ℝ) with h_step_44550
  have h_step_43695 : 1 ≤ aux_sym_2733 := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have h_step_38455 : aux_sym_2733 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_12593 : aux_sym_2733 ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_step_44550, ← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le]; norm_num
  have hga : integralNnrealFinsetDef sc.n a a ≤ aux_sym_2733 ^ 2 := h_step_12593 ▸ hG
  have h_step_22935 : AuxNs2909 (aux_sym_352 X β) := aux_sym_3104.2 ⟨hX, h_step_30177, h_step_14973⟩
  have h_step_16070 : ∀ V : aux_sym_1797 → ZMod q × Δ, AuxNs2909 V → aux_sym_2804 (y.Y V) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro V hV
    obtain ⟨hV1, hV2, h_step_13742⟩ := (aux_sym_3104 (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    rw [h_step_17675]
    have h_step_43524 : aux_sym_6129 (ζ.Y fun o => (V o).1) (aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).2) = 0 :=
      (aux_eq_zero_lem_205 (W := w.A.toAuxStruct53) h_step_13742 (ζ.fix _ hV1)).2
    have h_step_27243 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).2) ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [aux_eq_lem_12804 hV2.1, AuxNs2909.H hV2]; rw [AuxNs2909.H h_step_30177] at hH; exact hH
    have hnx := abs_le.1 (hζ.aux_sym_9005 _ hV1)
    have h_step_50869 : 1 / sc.T ≤ 1 := by rw [div_le_one h_step_41466]; exact aux_sym_9572
    have aux_sym_1270 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have aux_sym_4074 : (sc.T ^ (1 / 2 : ℝ)) ^ 2 = sc.T := by rw [aux_eq_lem_3771 h_step_41466]; norm_num
    have hs0 : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg h_step_41466.le _
    have h_step_5649 : (9 : ℝ) ≤ sc.T :=
      le_trans (le_trans (by norm_num : (9 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) aux_sym_4786
    have h_step_49251 : 3 ≤ sc.T ^ (1 / 2 : ℝ) := by nlinarith only [aux_sym_4074, h_step_5649, hs0]
    refine le_of_nnreal_lem_98 h_step_37396 h_step_43524 h_step_41466 (N := sc.T ^ (1 / 1000 : ℝ) + 1)
      (by linarith only [hnx.2, hG, h_step_50869]) (by linarith only [h_step_27243]) ?_
    nlinarith only [aux_sym_1270, aux_sym_4074, h_step_49251, hs0]
  have hip := le_of_zmod_log_lem_8 hT h_step_43695 h_step_38455 hga hga χ (zmod_lem_114 κ) _J y h_step_16070 L hQ h_step_49029 _J hζ h_step_22935
  rw [h_step_17675] at hip
  change integralNnrealFinsetDef sc.n a a - aux_decl_302 sc 1 - 10 * (4 * aux_decl_302 sc 1) * aux_sym_2733 ≤ aux_sym_6129 (u ⊞₂ θ • F) u' at hip
  have h_step_13830 := abs_le.1 (hζ.aux_sym_9005 X hX)
  have h_step_27217 := abs_le.1 (hζ.aux_sym_9005 _ h_step_13705)
  have h0 : aux_sym_6129 u F = 0 := (aux_eq_zero_lem_205 (W := w.A.toAuxStruct53) h_step_14973 (ζ.fix X hX)).2
  have h_step_51736 : aux_sym_6129 u' F = 0 := (aux_eq_zero_lem_205 (W := w.A.toAuxStruct53) h_step_48466 (ζ.fix _ h_step_13705)).2
  set f := θ • F with h_step_21895
  have aux_sym_706 : aux_sym_6129 u f = 0 := by rw [h_step_21895, eq_of_nnreal_lem_359, h0, mul_zero]
  have h_step_14599 : aux_sym_6129 u' f = 0 := by rw [h_step_21895, eq_of_nnreal_lem_359, h_step_51736, mul_zero]
  have hn1 : aux_sym_2804 (u ⊞₂ f) ^ 2 = aux_sym_2804 u ^ 2 + aux_sym_2804 f ^ 2 := by rw [aux_eq_lem_15214, aux_sym_706]; ring
  have hn2 : aux_sym_2804 (u' ⊞₂ f) ^ 2 = aux_sym_2804 u' ^ 2 + aux_sym_2804 f ^ 2 := by rw [aux_eq_lem_15214, h_step_14599]; ring
  have hsup : aux_sym_6129 (u ⊞₂ f) u' + aux_sym_6129 (u ⊞₂ f) f ≤ aux_sym_6129 (u ⊞₂ f) (u' ⊞₂ f) := aux_lem_27896 _ _ _
  have hff : aux_sym_2804 f ^ 2 ≤ aux_sym_6129 (u ⊞₂ f) f := by
    have h := aux_lem_27896 f u f
    rw [aux_sym_876 f u, aux_sym_706, aux_sym_2604, zero_add] at h
    rwa [aux_sym_876]
  have aux_sym_5488 : dist (u' ⊞₂ f) (u ⊞₂ f) ^ 2 ≤ 2 / sc.T + 2 * aux_decl_302 sc 1 + 80 * (aux_decl_302 sc 1 * aux_sym_2733) := by
    rw [dist_lem, hn1, hn2, aux_sym_876 (u' ⊞₂ f)]
    have h_step_44630 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith only [hsup, hff, hip, h_step_13830.2, h_step_27217.2, h_step_44630]
  have h_step_31838 : 0 ≤ aux_decl_302 sc 2 := Real.rpow_nonneg h_step_41466.le _
  exact (pow_le_pow_iff_left₀ dist_nonneg h_step_31838 two_ne_zero).1 (aux_sym_5488.trans (h_step_44550 ▸ aux_le_lem_7174 hT))

end aux_sym_10207.aux_sym_7357
