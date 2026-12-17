module
public import Proofs.Measure.MeasureZmodFilter4
public import Proofs.Measure.MeasureZmodDist14
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixZmodEq17
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodDist50
public import Proofs.Measure.MeasureZmodDistEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.ZmodFilterNs5

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

section AuxNs5072

def zmodDef_228 (σ : Type) (Q : ℕ) : (σ → ZMod Q) ≃ (σ × Fin 1 → ZMod Q) where
  toFun B p := B p.1
  invFun C α := C (α, 0)
  left_inv _ := rfl
  right_inv C := funext fun p => by
    obtain ⟨α, l⟩ := p
    rw [Fin.fin_one_eq_zero l]

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_lem_5170 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ}
    {y y' : AuxStruct302 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hact : act = act') (hy : ∀ X, y.Y X = y'.Y X)
    (hδ : δ ≤ δ') : Le act' ξ y' δ' := by
  subst hact
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun A X h_step_34477 => ?_⟩
  rw [← hy X]
  exact (h2 A X h_step_34477).trans hδ

theorem aux_eq_lem_12594 {Γ Δ Δ' : Type} (X : aux_sym_1797 → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    aux_sym_9505 w.A.toAuxStruct53 (fun o => f (X o)) = aux_sym_9505 w.A.toAuxStruct53 (fun o => f' (X o)) := by
  unfold aux_sym_9505
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem aux_eq_lem_2669 {Γ Γ' : Type} {f : Γ → Γ'} (hf : Function.Injective f) (X : aux_sym_1797 → Γ) :
    aux_sym_9505 w.A.toAuxStruct53 (fun o => f (X o)) = aux_sym_9505 w.A.toAuxStruct53 X :=
  aux_eq_lem_12594 X f id fun _ _ => hf.eq_iff

theorem aux_eq_lem_406 {Γ Γ' : Type} {f : Γ → Γ'} (hf : Function.Injective f) (X : aux_sym_1797 → Γ)
    (u : w.A.M.F) : aux_decl_921 (fun o => f (X o)) u = aux_decl_921 X u := by
  unfold aux_decl_921
  congr 1
  ext y
  simp only [Set.mem_setOf_eq, aux_sym_4249.aux_sym_1256.aux_sym_34]
  refine forall_congr' fun g => imp_congr_left ⟨fun h => funext fun o => hf ?_, fun h => funext fun o => ?_⟩
  · have := congrFun h o
    simpa [aux_decl_574] using this
  · have := congrFun h o
    simp only [aux_decl_574, Function.comp_apply] at this ⊢
    rw [this]

theorem finset_eq_zero_lem_11 (u : ℕ → w.A.M.F) : aux_sym_4518 (Finset.range 0) u = 0 := by
  simp [aux_sym_4518]

theorem eq_zero_of_zmod_lem_28 {σ : Type} [Fintype σ] [DecidableEq σ] {Q Q' : ℕ} [NeZero Q] [NeZero Q']
    (y : AuxStruct302 w (σ → ZMod Q')) (X : aux_sym_1797 → (σ → ZMod Q)) :
    (AuxNs207.aux_sym_254 (zmodDef_228 σ Q) (AuxNs207.aux_lem_18682 (zmodDef_228 σ Q))
        (aux_sym_86.aux_sym_201 (r := 0) (q := fun _ : σ × Fin 1 => Q') (fun _ : σ × Fin 1 => Q) none 1
          (AuxNs207.aux_sym_254 (zmodDef_228 σ Q').symm (AuxNs207.aux_lem_18682 (zmodDef_228 σ Q').symm) y))).Y X =
      (AuxNs207.aux_decl_105 1 (fun _ : σ => Q) y).Y X := by
  dsimp only [AuxNs207.aux_sym_254, AuxStruct302.aux_sym_254, aux_sym_86.aux_sym_201, AuxNs207.aux_decl_105]
  by_cases hU : ∃ U' : aux_sym_1797 → (σ → ZMod Q'), AuxNs2909 (aux_sym_352 X U')
  · obtain ⟨U', hU'⟩ := hU
    have aux_sym_3777 : AuxNs2909 (aux_sym_352 (fun o => zmodDef_228 σ Q (X o)) (fun o => zmodDef_228 σ Q' (U' o))) :=
      AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 ((zmodDef_228 σ Q).prodCongr (zmodDef_228 σ Q'))) _ hU'
    rw [AuxNs207.aux_eq_lem_14559 _ _ _ aux_sym_3777, AuxNs207.aux_eq_lem_14559 _ _ _ hU', aux_eq_lem_406 (zmodDef_228 σ Q).injective]
    congr 1
    dsimp only [aux_sym_86.zmodNnrealDef_32, aux_sym_86.zmodNnrealFinsetDef_17, AuxNs207.zmodNnrealDef_24, AuxNs207.aux_sym_254, AuxStruct302.aux_sym_254, aux_sym_352]
    rw [finset_eq_zero_lem_11, aux_sym_3680, aux_eq_lem_2669 (zmodDef_228 σ Q').injective U']
    congr 2
    funext o α
    simp [zmodDef_228, aux_sym_86.zmodDef_66, aux_sym_86.aux_decl_980, aux_sym_10207.Filter.auxDef_22, aux_sym_86.lift, zmodDef_292]
  · have aux_sym_3777 : ¬ ∃ U : aux_sym_1797 → (σ × Fin 1 → ZMod Q'), AuxNs2909 (aux_sym_352 (fun o => zmodDef_228 σ Q (X o)) U) := by
      rintro ⟨U, h_step_832⟩
      exact hU ⟨fun o => (zmodDef_228 σ Q').symm (U o),
        AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 ((zmodDef_228 σ Q).prodCongr (zmodDef_228 σ Q')).symm) _ h_step_832⟩
    change AuxNs207.auxDef_1542 _ (fun o => zmodDef_228 σ Q (X o)) = AuxNs207.auxDef_1542 _ X
    unfold AuxNs207.auxDef_1542
    rw [dif_neg aux_sym_3777, dif_neg hU]

theorem aux_le_lem_7030 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {x : ℝ} (hx : 1 ≤ 5000 * x) : (10 : ℝ) ≤ sc.T ^ x := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : (10 : ℝ) ^ (5000 * x) = ((10 : ℝ) ^ (5000 : ℕ)) ^ x := by
    rw [Real.rpow_mul (by norm_num)]
    norm_cast
  calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 10).symm
    _ ≤ (10 : ℝ) ^ (5000 * x) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
    _ = ((10 : ℝ) ^ (5000 : ℕ)) ^ x := h1
    _ ≤ sc.T ^ x := Real.rpow_le_rpow (by positivity) hT.1 hx0

theorem aux_le_lem_9954 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ sc.T ^ (1 / 1000 : ℝ)) :
    aux_sym_7357.aux_decl_302 sc 5 + 2 * (aux_sym_7357.aux_decl_302 sc 1 * √s) ≤ aux_sym_7357.aux_decl_302 sc 6 := by
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (by norm_num) (aux_le_lem_7030 hT (x := 1) (by norm_num) |>.trans_eq (Real.rpow_one _))
  have aux_sym_6595 : aux_sym_7357.aux_decl_302 sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by unfold aux_sym_7357.aux_decl_302; norm_num
  have aux_sym_8197 : aux_sym_7357.aux_decl_302 sc 6 = sc.T ^ (2 / 729 : ℝ) * sc.T ^ (-(1 / 243 : ℝ)) := by
    unfold aux_sym_7357.aux_decl_302; rw [← Real.rpow_add h_step_41466]; norm_num
  have e1 : aux_sym_7357.aux_decl_302 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold aux_sym_7357.aux_decl_302; norm_num
  have hsq : √s ≤ sc.T ^ (1 / 2000 : ℝ) := by
    calc √s ≤ √(sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hs
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h_step_41466.le]; norm_num
  have h13 : sc.T ^ (-(1 / 3 : ℝ)) * √s ≤ sc.T ^ (-(1 / 243 : ℝ)) := by
    calc sc.T ^ (-(1 / 3 : ℝ)) * √s ≤ sc.T ^ (-(1 / 3 : ℝ)) * sc.T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = sc.T ^ (-(1 / 3 : ℝ) + 1 / 2000) := (Real.rpow_add h_step_41466 _ _).symm
      _ ≤ sc.T ^ (-(1 / 243 : ℝ)) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h3 : (3 : ℝ) ≤ sc.T ^ (2 / 729 : ℝ) := le_trans (by norm_num) (aux_le_lem_7030 hT (by norm_num))
  have hp : 0 ≤ sc.T ^ (-(1 / 243 : ℝ)) := by positivity
  rw [aux_sym_6595, aux_sym_8197, e1]
  nlinarith


theorem zmod_of_log_nnreal_lem {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p : σ → ℕ → ℝ → ℝ≥0} (Q Q' : ℕ) [NeZero Q]
    [NeZero Q'] (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2) (h_step_2166 : (Q : ℝ) * sc.T ^ 10 ≤ Q')
    (h_step_19643 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (J' : ∀ α, w.AuxNs3805 sc Q' (p α))
    (J : ∀ α, w.AuxNs3805 sc Q (p α)) (t : Γ → σ → ℤ) (ht : ∀ γ α, (|t γ α| : ℝ) * sc.T ^ 4 ≤ Q)
    (ρ : ℝ≥0) (hρ : 1 ≤ ρ) :
    Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q)) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)
      (aux_sym_86.nnrealDef_222 (w := w) ρ t) (aux_sym_7357.aux_decl_302 sc 6) := by
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (by norm_num) (aux_le_lem_7030 hT (x := 1) (by norm_num) |>.trans_eq (Real.rpow_one _))
  have ha0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have h_step_4010 : 0 ≤ Real.log (Q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have h_step_37645 : 0 ≤ Real.log (Q' : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q'))
  have h_step_12739 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcell := fun α => aux_sym_7357.eq_of_log_nnreal_lem_2 hT h_step_12739 (J α)
  choose ζ h_step_5183 h_step_35787 using hcell
  have h_step_934 : (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) = AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302 := by
    congr 1
    funext α
    exact h_step_5183 α
  have hN1 := aux_sym_7357.card_of_log_nnreal_lem_5 (w := w) (sc := sc) (qs := fun _ : σ => Q) (Qs := fun _ : σ => Q')
    (fun _ => h_step_2166) (fun _ => h_step_19643) hT hσ J' h_step_35787
  rw [h_step_934] at hN1
  have hq : Real.log (∏ _α : σ × Fin (0 + 1), (Q' : ℝ)) + Real.log (∏ _α : σ × Fin (0 + 1), (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_one,
      Real.log_pow]
    have hsq : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add h_step_41466]; norm_num
    have hsplit : sc.T ^ (1 / 100 : ℝ) = sc.T ^ (1 / 125 : ℝ) * sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add h_step_41466]; norm_num
    have h_step_42554 : (10 : ℝ) ≤ sc.T ^ (1 / 125 : ℝ) := aux_le_lem_7030 hT (by norm_num)
    have aux_sym_989 : 0 ≤ sc.T ^ (1 / 500 : ℝ) := by positivity
    have h_step_41279 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    have e1 : (Fintype.card σ : ℝ) * Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul hσ h_step_19643 h_step_37645 ha0
    have e2 : (Fintype.card σ : ℝ) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul hσ h_step_12739 h_step_4010 ha0
    rw [hsplit]
    push_cast
    nlinarith
  have h_step_55945 : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hΓ.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
  have hnm : (Fintype.card (σ × Fin (0 + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simpa [Fintype.card_prod] using hσ
  have hE := aux_sym_86.nnreal_of_zmod_log_lem_2 (w := w) (Φ := σ) (r := 0) (q := fun _ : σ × Fin (0 + 1) => Q')
    (q' := fun _ : σ × Fin (0 + 1) => Q) (Γ := Γ) hT none 1 (by push_cast; linarith)
    (AuxNs207.aux_sym_254 (zmodDef_228 σ Q').symm (AuxNs207.aux_lem_18682 (zmodDef_228 σ Q').symm)
      (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302))
    (fun γ p => t γ p.1) (fun γ p => ht γ p.1) hq h_step_55945 hnm
  have hL := AuxNs207.aux_lem_17874 hE (zmodDef_228 σ Q)
  have hN2 : AuxNs207.aux_sym_7087 (AuxNs207.aux_sym_254 (zmodDef_228 σ Q) (AuxNs207.aux_lem_18682 (zmodDef_228 σ Q))
        (aux_sym_86.aux_sym_201 (r := 0) (q := fun _ : σ × Fin 1 => Q') (fun _ : σ × Fin 1 => Q) none 1
          (AuxNs207.aux_sym_254 (zmodDef_228 σ Q').symm (AuxNs207.aux_lem_18682 (zmodDef_228 σ Q').symm)
            (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302))))
      (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) (aux_sym_7357.aux_decl_302 sc 1 * √(Fintype.card σ)) := by
    intro X hX
    rw [eq_zero_of_zmod_lem_28]
    exact hN1 X hX
  have hL2 := AuxNs207.aux_lem_9056 hL hN2
  have aux_sym_7299 : Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q))
      (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) (aux_sym_86.nnrealDef_222 (w := w) 1 t) (aux_sym_7357.aux_decl_302 sc 6) := by
    refine aux_lem_5170 hL2 ?_ ?_ ?_
    · funext B γ
      funext α
      rfl
    · intro X
      show ((((0 : ℕ) : ℝ≥0) + 1) • aux_sym_9505 w.A.toAuxStruct53 fun o => (fun p : σ × Fin (0 + 1) => t (X o) p.1)) =
        (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => t (X o)
      rw [aux_eq_lem_12594 X (fun γ (p : σ × Fin (0 + 1)) => t γ p.1) t fun a a' =>
        ⟨fun h => funext fun α => congrFun h (α, 0), fun h => by rw [h]⟩]
      simp
    · exact aux_le_lem_9954 hT (Nat.cast_nonneg _) hσ
  have aux_sym_2854 := AuxNs207.aux_lem_278 aux_sym_7299 (aux_sym_86.nnrealDef_222 (w := w) (ρ - 1) t)
  refine aux_lem_5170 aux_sym_2854 rfl (fun X => ?_) le_rfl
  show (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => t (X o)) ⊞₂ (ρ - 1) • aux_sym_9505 w.A.toAuxStruct53 (fun o => t (X o)) =
    ρ • aux_sym_9505 w.A.toAuxStruct53 (fun o => t (X o))
  rw [aux_sym_2792, add_tsub_cancel_of_le hρ]

end AuxNs5072

theorem zmod_of_log_nnreal_lem_3 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p : σ → ℕ → ℝ → ℝ≥0} (Q : ℕ) [NeZero Q]
    (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
    (h_step_4604 : Real.log Q + 11 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hex : ∀ (Q' : ℕ) [NeZero Q'], Q ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
      ∀ α, Nonempty (w.AuxNs3805 sc Q' (p α)))
    (J : ∀ α, w.AuxNs3805 sc Q (p α)) (t : Γ → σ → ℤ) (ht : ∀ γ α, (|t γ α| : ℝ) * sc.T ^ 4 ≤ Q)
    (ρ : ℝ≥0) (hρ : 1 ≤ ρ) :
    Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q)) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)
      (aux_sym_86.nnrealDef_222 (w := w) ρ t) (aux_sym_7357.aux_decl_302 sc 6) := by
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have h_step_9663 : (1024 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (1024 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have h_step_7190 : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr h_step_41466
  haveI : NeZero (Q * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero (NeZero.ne Q) (pow_ne_zero _ h_step_7190.ne')⟩
  have h_step_2166 : (Q : ℝ) * sc.T ^ 10 ≤ ((Q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
    push_cast
    gcongr
    exact Nat.le_ceil _
  have hQQ' : Q ≤ Q * ⌈sc.T⌉₊ ^ 10 := Nat.le_mul_of_pos_right _ (pow_pos h_step_7190 _)
  have aux_sym_5417 : Real.log ((Q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_step_18664 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
    have aux_sym_3331 : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := Nat.cast_pos.mpr h_step_7190
    have hN2 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
      rw [← Real.log_mul (by norm_num) h_step_41466.ne']
      apply Real.log_le_log aux_sym_3331
      have := Nat.ceil_lt_add_one h_step_41466.le
      linarith
    have aux_sym_7560 : 10 * Real.log 2 ≤ Real.log sc.T := by
      have h_step_50205 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
        rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
      rw [← h_step_50205]
      exact Real.log_le_log (by norm_num) h_step_9663
    push_cast
    rw [Real.log_mul h_step_18664.ne' (by positivity), Real.log_pow]
    push_cast
    linarith
  exact zmod_of_log_nnreal_lem hT hσ hΓ Q (Q * ⌈sc.T⌉₊ ^ 10) hQ h_step_2166 aux_sym_5417
    (fun α => Classical.choice (hex _ hQQ' aux_sym_5417 α)) J t ht ρ hρ

end aux_sym_10207.Base.ZmodFilterNs5
