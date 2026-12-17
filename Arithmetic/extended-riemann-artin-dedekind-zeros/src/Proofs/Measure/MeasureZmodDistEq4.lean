module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureZmodLog4
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodDistEq5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs1747

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem zmod_eq_lem_60 {q aux_sym_9049 q' : ℕ} [NeZero q] [NeZero aux_sym_9049] [NeZero q'] (h_step_11372 : q' ≤ aux_sym_9049) (a : ZMod q)
    (x : ZMod q') (d : ZMod aux_sym_9049) (hxd : x.val ≤ d.val) :
    a - (((d - ((x.val : ℕ) : ZMod aux_sym_9049)).val : ℕ) : ZMod q) = a + ((x.val : ℕ) : ZMod q) - ((d.val : ℕ) : ZMod q) := by
  have h_step_39617 : x.val < aux_sym_9049 := lt_of_lt_of_le (ZMod.val_lt x) h_step_11372
  have aux_sym_6589 : (((x.val : ℕ) : ZMod aux_sym_9049)).val = x.val := ZMod.val_natCast_of_lt h_step_39617
  have hle : (((x.val : ℕ) : ZMod aux_sym_9049)).val ≤ d.val := by rw [aux_sym_6589]; exact hxd
  rw [ZMod.val_sub hle, aux_sym_6589, Nat.cast_sub hxd]
  ring

private theorem le_of_zmod_lem_14 {aux_sym_9049 : ℕ} [NeZero aux_sym_9049] (b : ℕ) {E : aux_sym_1797 → ZMod aux_sym_9049} (hE : AuxNs2909 E) :
    aux_sym_297 (fun o => (E o).val < b) ≤ (b : ℝ) / aux_sym_9049 := by
  rw [aux_eq_lem_2616 hE (fun d : ZMod aux_sym_9049 => d.val < b)]
  unfold aux_sym_10343.aux_sym_297
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hinj : Set.InjOn (fun d : ZMod aux_sym_9049 => d.val) (Finset.univ.filter fun d : ZMod aux_sym_9049 => d.val < b) :=
    fun x _ y _ h => ZMod.val_injective aux_sym_9049 h
  have h := Finset.card_le_card_of_injOn (fun d : ZMod aux_sym_9049 => d.val) (t := Finset.range b)
    (fun d hd => by simpa using (Finset.mem_filter.1 hd).2) hinj
  have h' : (Finset.univ.filter fun d : ZMod aux_sym_9049 => d.val < b).card ≤ b := by simpa using h
  have h'' := (Nat.cast_le (α := ℝ)).2 h'
  convert h'' using 3
  ext d
  simp

private theorem aux_le_lem_8058 {sc : AuxStruct286} (hT : auxDef_12108 sc) {G n x : ℝ} (hn : 0 ≤ n)
    (hx : x ^ 2 ≤ G + n * (1 / sc.T)) : x ≤ √G + auxDef_10536 sc / 2 * √n := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hc0 : 0 ≤ auxDef_10536 sc := by
    unfold auxDef_10536 aux_decl_302
    exact Real.rpow_nonneg aux_sym_4786.le _
  have aux_sym_10146 : auxDef_10536 sc ^ 2 = sc.T ^ (-(2 / 27 : ℝ)) := by
    unfold auxDef_10536 aux_decl_302
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h_step_35297 : (84 : ℝ) ≤ sc.T ^ (1 / 5 : ℝ) := by
    have h5 : (84 : ℝ) ^ (5 : ℕ) ≤ sc.T :=
      le_trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
        (by norm_num : (10 : ℕ) ≤ 5000))) hT.1
    have h := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((5 : ℕ) : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one] at h
  have hb : sc.T ^ (1 / 5 : ℝ) ≤ sc.T ^ (25 / 27 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hsplit : sc.T ^ (-(2 / 27 : ℝ)) = sc.T ^ (-1 : ℝ) * sc.T ^ (25 / 27 : ℝ) := by
    rw [← Real.rpow_add aux_sym_4786]; norm_num
  have hinv : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  have h_step_10087 : 0 ≤ sc.T ^ (-1 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_14040 : 1 / sc.T ≤ (auxDef_10536 sc / 2) ^ 2 := by
    rw [div_pow, aux_sym_10146, hsplit, hinv]
    have h := mul_le_mul_of_nonneg_left (h_step_35297.trans hb) h_step_10087
    linarith
  set c := auxDef_10536 sc / 2 with hc
  have h_step_39290 : 0 ≤ c := by rw [hc]; positivity
  have hsn := Real.sq_sqrt hn
  have h_step_30169 := Real.sqrt_nonneg n
  have h_step_34641 := Real.sqrt_nonneg G
  have h_step_51441 : G ≤ √G ^ 2 := by
    rcases le_or_gt 0 G with h_step_41509 | h_step_41509
    · rw [Real.sq_sqrt h_step_41509]
    · rw [Real.sqrt_eq_zero_of_nonpos h_step_41509.le]; nlinarith
  have h1 : n * (1 / sc.T) ≤ n * c ^ 2 := mul_le_mul_of_nonneg_left h_step_14040 hn
  have h2 : 0 ≤ √G * (c * √n) := mul_nonneg h_step_34641 (mul_nonneg h_step_39290 h_step_30169)
  have aux_sym_4200 : (√G + c * √n) ^ 2 = √G ^ 2 + 2 * (√G * (c * √n)) + c ^ 2 * √n ^ 2 := by ring
  have h_step_2030 : x ^ 2 ≤ (√G + c * √n) ^ 2 := by
    rw [aux_sym_4200, hsn]
    nlinarith
  exact abs_le_of_sq_le_sq' h_step_2030 (by positivity) |>.2

private theorem card_sum_le_of_zmod_lem_10 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {aux_sym_9049 : σ → ℕ} [∀ α, NeZero (aux_sym_9049 α)]
    {p' : σ → ℕ → ℝ → ℝ≥0} {ζ : ∀ α, ZmodDistLogStruct2 w sc (aux_sym_9049 α) (p' α)} (hζ : ∀ α, ZmodNnrealStruct (ζ α))
    {E : aux_sym_1797 → ∀ α, ZMod (aux_sym_9049 α)} (hE : AuxNs2909 E) :
    aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y E) ^ 2 ≤
      ∑ α, integralNnrealFinsetDef sc.n (p' α) (p' α) + Fintype.card σ * (1 / sc.T) := by
  have hDs := (aux_iff_lem_1763 (E := fun α o => E o α)).1 hE
  have mZ : ∀ α, (ζ α).Y (fun o => E o α) ∈ auxDef_11741 w.A (fun o => E o α) :=
    fun α => ⟨(ζ α).toAuxStruct302.fix _ (hDs.1 α), (ζ α).toAuxStruct302.mean _ (hDs.1 α)⟩
  have hZ2 : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y E) ^ 2 = ∑ α, aux_sym_2804 ((ζ α).Y fun o => E o α) ^ 2 := by
    rw [← aux_sym_2604]
    simp only [← aux_sym_2604]
    exact aux_sym_7504.finset_sum_eq_lem_75 hDs.2 mZ mZ
  have h_step_23105 : ∀ α, aux_sym_2804 ((ζ α).Y fun o => E o α) ^ 2 ≤ integralNnrealFinsetDef sc.n (p' α) (p' α) + 1 / sc.T := fun α => by
    have h := (hζ α).aux_sym_9005 _ (hDs.1 α)
    rw [abs_le] at h
    linarith [h.2]
  rw [hZ2]
  refine (Finset.sum_le_sum fun α _ => h_step_23105 α).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem card_sum_le_of_zmod_lem_7 (hT : auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {aux_sym_2733 : ℝ} (h_step_16038 : 1 ≤ aux_sym_2733)
    (h_step_38455 : aux_sym_2733 ≤ sc.T ^ (1 / 1000 : ℝ)) {q D q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (D α)]
    [∀ α, NeZero (q' α)] {p' : σ → ℕ → ℝ → ℝ≥0} {δ' S Λ e₀ : ℝ}
    (h_step_33319 : ∀ α, integralNnrealFinsetDef sc.n (p' α) (p' α) ≤ aux_sym_2733 ^ 2)
    (h_step_11372 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ D α) (h_step_12366 : ∀ α, (D α : ℝ) * sc.T ^ 4 ≤ q α)
    (v : AuxStruct302 w (∀ α, ZMod (q α)))
    (h_step_48820 : ∀ X : aux_sym_1797 → ∀ α, ZMod (q α), AuxNs2909 X → aux_sym_2804 (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {h_step_44609 : ∀ α, ZmodDistLogStruct2 w sc (D α) (p' α)} (h_step_24907 : ∀ α, ZmodNnrealStruct (h_step_44609 α))
    (hle : Le zmodDef_292 v (AuxStruct302.aux_decl_151 fun α => (h_step_44609 α).toAuxStruct302) (δ' * √(Fintype.card σ))) (aux_sym_3024 : AuxNs462 v S Λ e₀)
    {X : aux_sym_1797 → ∀ α, ZMod (q' α)} (hX : AuxNs2909 X) :
    aux_sym_2804 ((aux_decl_105 1 q' v).Y X) ≤ √(∑ α, integralNnrealFinsetDef sc.n (p' α) (p' α)) +
      ((δ' + auxDef_10536 sc / 2) * √(Fintype.card σ) + e₀ + Λ * aux_sym_406 (Fintype.card σ * (sc.T ^ 4)⁻¹) S) := by
  classical
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_2708 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ aux_sym_9572
  have h_step_37465 : ∀ α, q' α ≤ D α := fun α => by
    have h1 := h_step_11372 α
    have h3 : (q' α : ℝ) ≤ q' α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) aux_sym_2708
    exact_mod_cast h3.trans h1
  obtain ⟨aux_sym_4569, h_step_32482, hDX⟩ := aux_lem_9289 (∀ α, ZMod (D α)) hX.1
  obtain ⟨A₁, hA₁, h_step_21033⟩ := aux_lem_9289 (∀ α, ZMod (q α)) (Loc.aux_sym_352 hX.1 h_step_32482.1)
  have h_step_27813 : AuxNs2909 (aux_sym_352 X A₁) :=
    aux_sym_3104.2 ⟨hX, hA₁, (Indep.mono h_step_21033 (aux_lem_22342 A₁) (aux_sym_10186 X aux_sym_4569)).symm⟩
  have h_step_19379 : AuxNs2909 (aux_sym_352 A₁ (aux_sym_352 X aux_sym_4569)) := aux_sym_3104.2 ⟨hA₁, aux_sym_3104.2 ⟨hX, h_step_32482, hDX.symm⟩, h_step_21033⟩
  set aux_sym_3372 : aux_sym_1797 → ∀ α, ZMod (q α) := fun o => zmodDef_292 (A₁ o) (X o) with h_step_47072
  have h_step_11468 := Indep.aux_sym_4519 hA₁ h_step_21033
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) => Equiv.addRight fun α => (((p.1 α).val : ℕ) : ZMod (q α)))
  have hAa : AuxNs2909 aux_sym_3372 := h_step_11468.1
  have h_step_55254 : Indep aux_sym_3372 aux_sym_4569 := Indep.mono h_step_11468.2 (aux_lem_22342 _) (aux_sym_2975 X aux_sym_4569)
  have h_step_55919 : AuxNs2909 (fun o => (aux_sym_3372 o, aux_sym_4569 o)) := aux_sym_3104.2 ⟨hAa, h_step_32482, h_step_55254⟩
  set F' : w.A.M.F := (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 A₁ with hF'
  set u : w.A.M.F := (aux_decl_105 1 q' v).Y X with h_step_24134
  have aux_sym_6589 : u = aux_decl_921 X (v.Y aux_sym_3372 ⊞₂ F') := by
    show (push (zmodNnrealDef_24 1 q' v)).Y X = _
    rw [aux_eq_lem_14559 _ X A₁ h_step_27813]
    rfl
  have h_step_28530 : AuxNs3846 u := aux_lem_17726 ((aux_decl_105 1 q' v).mean X hX)
  have huF : aux_sym_34 X u := (aux_decl_105 1 q' v).fix X hX
  have hcone := aux_lem_5172 (X := w.A.M.F) X
  have hsq : aux_sym_6129 (v.Y aux_sym_3372 ⊞₂ F') u = aux_sym_2804 u ^ 2 := by
    rw [aux_sym_6589]
    exact (le_of_nnreal_lem_60 (AuxNs5943.aux_sym_571 hcone.1 hcone.2) hcone.1.smul _).1
  set h_step_37226 : w.A.M.F := (AuxStruct302.aux_decl_151 fun α => (h_step_44609 α).toAuxStruct302).Y aux_sym_4569 with h_step_5722
  have h_step_20572 : AuxNs3846 h_step_37226 := aux_lem_17726 ((AuxStruct302.aux_decl_151 fun α => (h_step_44609 α).toAuxStruct302).mean aux_sym_4569 h_step_32482)
  have h_step_6134 : aux_sym_34 aux_sym_4569 h_step_37226 := (AuxStruct302.aux_decl_151 fun α => (h_step_44609 α).toAuxStruct302).fix aux_sym_4569 h_step_32482
  have h_step_43524 : aux_sym_6129 u h_step_37226 = 0 := aux_eq_zero_lem_338 hDX.symm h_step_28530 huF h_step_6134
  have h_step_31760 : aux_sym_2804 u ^ 2 ≤ aux_sym_6129 u ((v.Y aux_sym_3372 ⊞₂ F') ⊞₂ h_step_37226) := by
    have h := aux_lem_27896 u (v.Y aux_sym_3372 ⊞₂ F') h_step_37226
    rw [h_step_43524, aux_sym_876, hsq] at h
    linarith
  have h_step_18212 : Indep aux_sym_4569 (aux_sym_352 A₁ X) :=
    ((Indep.aux_lem_58 h_step_21033 hDX.symm).1).symm
  have h_step_5114 : aux_sym_34 (aux_sym_352 A₁ X) (v.Y aux_sym_3372) :=
    (v.fix aux_sym_3372 hAa).mono (aux_lem_24822 (aux_sym_352 A₁ X) fun p => zmodDef_292 p.1 p.2)
  have h_step_49647 : aux_sym_34 (aux_sym_352 A₁ X) F' :=
    AuxNs5947.of_nnreal_lem_478 ((aux_sym_9660 hA₁.1).mono (aux_sym_10186 A₁ X)) 1
  have h_step_56174 : (v.Y aux_sym_3372 ⊞₂ F') ⊞₂ h_step_37226 = (v.Y aux_sym_3372 ⊞₂ h_step_37226) ⊞₂ F' := by
    have h := (dist_eq_lem_62 h_step_18212 h_step_20572 h_step_6134 h_step_5114 h_step_49647).2
    rw [aux_sym_7494, h, aux_sym_7494 h_step_37226]
  set act' : (∀ α, ZMod (q α)) → (∀ α, ZMod (D α)) → ∀ α, ZMod (q α) :=
    fun a d α => a α - (((d α).val : ℕ) : ZMod (q α)) with h_step_36100
  have hle' : Le act' v (AuxStruct302.aux_decl_151 fun α => (h_step_44609 α).toAuxStruct302) (δ' * √(Fintype.card σ)) :=
    aux_lem_28291 hle (fun a d => by funext α; simp [act', zmodDef_292]) (fun a d => by funext α; simp [act', zmodDef_292])
  set X₁ : aux_sym_1797 → ∀ α, ZMod (q α) := fun o => act' (aux_sym_3372 o) (aux_sym_4569 o) with h_step_8543
  have aux_sym_1538 : dist (v.Y aux_sym_3372 ⊞₂ h_step_37226) (v.Y X₁ ⊞₂ h_step_37226) ≤ δ' * √(Fintype.card σ) := hle'.2 aux_sym_3372 aux_sym_4569 h_step_55919
  have h_step_30149 : AuxNs2909 X₁ := by
    have h := (Indep.aux_sym_4519 hA₁ h_step_21033 (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      Equiv.addRight fun α => (((p.1 α).val : ℕ) : ZMod (q α)) - (((p.2 α).val : ℕ) : ZMod (q α)))).1
    have he : X₁ = fun o => (Equiv.addRight fun α => (((X o α).val : ℕ) : ZMod (q α)) -
        (((aux_sym_4569 o α).val : ℕ) : ZMod (q α))) (A₁ o) := by
      funext o α
      simp only [X₁, act', aux_sym_3372, zmodDef_292, Equiv.coe_addRight, Pi.add_apply]
      ring
    rw [he]
    exact h
  set h_step_43667 : aux_sym_1797 → ∀ α, ZMod (D α) := fun o α => aux_sym_4569 o α - (((X o α).val : ℕ) : ZMod (D α)) with h_step_47595
  have h_step_16253 : AuxNs2909 (aux_sym_352 h_step_43667 X) :=
    AuxNs2909.aux_sym_4519 (aux_sym_3104.2 ⟨h_step_32482, hX, hDX⟩) (fun x : ∀ α, ZMod (q' α) =>
      Equiv.subRight fun α => (((x α).val : ℕ) : ZMod (D α)))
  have h_step_40462 : Indep X h_step_43667 := (aux_sym_3104.1 h_step_16253).2.2.symm
  have h_step_45650 : Indep A₁ (aux_sym_352 X h_step_43667) :=
    Indep.mono h_step_21033 (aux_lem_22342 A₁) (aux_lem_24822 (aux_sym_352 X aux_sym_4569) fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      (p.1, fun α => p.2 α - (((p.1 α).val : ℕ) : ZMod (D α))))
  have h_step_39074 : Indep X (aux_sym_352 A₁ h_step_43667) := (Indep.aux_lem_58 h_step_45650 h_step_40462).2
  set X₂ : aux_sym_1797 → ∀ α, ZMod (q α) := fun o => act' (A₁ o) (h_step_43667 o) with h_step_20333
  have h_step_48574 : AuxNs2909 X₂ :=
    (Indep.aux_sym_4519 hA₁ h_step_45650 (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      Equiv.subRight fun α => (((p.2 α).val : ℕ) : ZMod (q α)))).1
  have h_step_11354 : ∀ α, AuxNs2909 fun o => aux_sym_4569 o α := ((aux_iff_lem_1763 (E := fun α o => aux_sym_4569 o α)).1 h_step_32482).1
  have hsub : {o | X₁ o ≠ X₂ o} ⊆ ⋃ α, {o | (aux_sym_4569 o α).val < q' α} := by
    intro o ho
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hno
    apply ho
    funext α
    have hxd : (X o α).val ≤ (aux_sym_4569 o α).val := ((ZMod.val_lt (X o α)).le).trans (hno α)
    simp only [X₁, X₂, act', aux_sym_3372, h_step_43667, zmodDef_292]
    rw [zmod_eq_lem_60 (h_step_37465 α) (A₁ o α) (X o α) (aux_sym_4569 o α) hxd]
  have hτ : ∀ α, (q' α : ℝ) / D α ≤ (sc.T ^ 4)⁻¹ := fun α => by
    have hD0 : (0 : ℝ) < D α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    rw [div_le_iff₀ hD0, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact h_step_11372 α
  have hpr : aux_sym_297 (fun o => X₁ o ≠ X₂ o) ≤ Fintype.card σ * (sc.T ^ 4)⁻¹ := by
    calc aux_sym_297 (fun o => X₁ o ≠ X₂ o) ≤ aux_sym_7730.real (⋃ α, {o | (aux_sym_4569 o α).val < q' α}) :=
          measureReal_mono hsub
      _ ≤ ∑ α, aux_sym_7730.real {o | (aux_sym_4569 o α).val < q' α} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _α : σ, (sc.T ^ 4)⁻¹ := Finset.sum_le_sum fun α _ =>
          (le_of_zmod_lem_14 (q' α) (h_step_11354 α)).trans (hτ α)
      _ = Fintype.card σ * (sc.T ^ 4)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h4 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact hσ.trans h4
  have h_step_43319 := aux_sym_3024 X₁ X₂ h_step_30149 h_step_48574 _ (by positivity) hτ1 hpr
  have h_step_54624 : aux_sym_34 (aux_sym_352 A₁ h_step_43667) (v.Y X₂) :=
    (v.fix X₂ h_step_48574).mono (aux_lem_24822 (aux_sym_352 A₁ h_step_43667) fun p => act' p.1 p.2)
  have h_step_54016 : aux_sym_34 (aux_sym_352 A₁ h_step_43667) F' :=
    AuxNs5947.of_nnreal_lem_478 ((aux_sym_9660 hA₁.1).mono (aux_sym_10186 A₁ h_step_43667)) 1
  have h_step_25854 : aux_sym_6129 u (v.Y X₂ ⊞₂ F') = 0 := aux_eq_zero_lem_338 h_step_39074 h_step_28530 huF (AuxNs5947.aux_sym_459 h_step_54624 h_step_54016)
  have h_step_8017 : dist ((v.Y aux_sym_3372 ⊞₂ h_step_37226) ⊞₂ F') ((v.Y X₁ ⊞₂ h_step_37226) ⊞₂ F') ≤ δ' * √(Fintype.card σ) := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact aux_sym_1538
  have h_step_33835 : dist ((v.Y X₁ ⊞₂ h_step_37226) ⊞₂ F') ((v.Y X₂ ⊞₂ h_step_37226) ⊞₂ F') ≤
      e₀ + Λ * aux_sym_406 (Fintype.card σ * (sc.T ^ 4)⁻¹) S := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h_step_43319
  have h_step_21744 : dist ((v.Y X₂ ⊞₂ h_step_37226) ⊞₂ F') (v.Y X₂ ⊞₂ F') ≤ aux_sym_2804 h_step_37226 := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm, dist_eq_lem_127]
  have hdist : dist ((v.Y aux_sym_3372 ⊞₂ h_step_37226) ⊞₂ F') (v.Y X₂ ⊞₂ F') ≤ δ' * √(Fintype.card σ) +
      (e₀ + Λ * aux_sym_406 (Fintype.card σ * (sc.T ^ 4)⁻¹) S) + aux_sym_2804 h_step_37226 :=
    (dist_triangle _ _ _).trans (add_le_add ((dist_triangle _ _ _).trans (add_le_add h_step_8017 h_step_33835)) h_step_21744)
  have hlip := dist_le_lem_5 u ((v.Y aux_sym_3372 ⊞₂ h_step_37226) ⊞₂ F') (v.Y X₂ ⊞₂ F')
  rw [h_step_25854, sub_zero] at hlip
  rw [h_step_56174] at h_step_31760
  have h_step_20110 : aux_sym_2804 h_step_37226 ≤ √(∑ α, integralNnrealFinsetDef sc.n (p' α) (p' α)) + auxDef_10536 sc / 2 * √(Fintype.card σ) := by
    exact aux_le_lem_8058 hT (Nat.cast_nonneg _) (card_sum_le_of_zmod_lem_10 h_step_24907 h_step_32482)
  set R := δ' * √(Fintype.card σ) + (e₀ + Λ * aux_sym_406 (Fintype.card σ * (sc.T ^ 4)⁻¹) S) + aux_sym_2804 h_step_37226 with hR
  have h_step_12408 : 0 ≤ R := dist_nonneg.trans hdist
  have hu0 := aux_sym_6881 u
  have h_step_7688 : aux_sym_2804 u ≤ R := by
    have h2 : aux_sym_2804 u ^ 2 ≤ aux_sym_2804 u * R :=
      h_step_31760.trans (hlip.trans (mul_le_mul_of_nonneg_left hdist hu0))
    nlinarith
  have hfin : R ≤ √(∑ α, integralNnrealFinsetDef sc.n (p' α) (p' α)) +
      ((δ' + auxDef_10536 sc / 2) * √(Fintype.card σ) + e₀ + Λ * aux_sym_406 (Fintype.card σ * (sc.T ^ 4)⁻¹) S) := by
    rw [hR]
    nlinarith [h_step_20110]
  exact h_step_7688.trans hfin

end aux_sym_10207.aux_sym_7357.AuxNs1747
