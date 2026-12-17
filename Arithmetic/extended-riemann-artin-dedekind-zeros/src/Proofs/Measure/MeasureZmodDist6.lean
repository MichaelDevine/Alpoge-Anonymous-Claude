module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureZmodDistLe46
public import Proofs.Measure.MeasureZmodDistLe5
public import Proofs.Measure.MeasureZmodDistLe61
public import Proofs.Measure.MeasureDistNnreal3
public import Proofs.Measure.MeasureFilterDistEq13

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.MeasureZmodNs12

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

private theorem aux_lem_32070 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ}
    {y : AuxStruct302 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') : Le act ξ y δ' :=
  ⟨h.1, fun A X h_step_34477 => (h.2 A X h_step_34477).trans hδ⟩

private theorem of_log_nnreal_lem_5 (hT : auxDef_12108 sc) {Q : ℕ} [NeZero Q] (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc Q a) : AuxNs207.AuxNs462 J.toAuxStruct96.toAuxStruct302 (Real.log Q) 8 (aux_decl_302 sc 1) := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    Real.one_le_rpow (by linarith [sc.aux_sym_5686]) (by norm_num)
  have hpi := card_of_log_nnreal_lem_13 (σ := Unit) hT (by simpa using aux_sym_9572) (Q := fun _ => Q) (fun _ => h_step_49029)
    (a := fun _ => a) (fun _ => J) (S := Real.log Q) (by simp)
  intro X X' hX hX' τ h0 h1 hpr
  let f := (Equiv.funUnique Unit (ZMod Q)).symm
  have hu : ∀ Z : aux_sym_1797 → ZMod Q, AuxNs2909 Z → AuxNs2909 (f ∘ Z) := fun Z aux_sym_5944 => aux_sym_5944.comp (aux_lem_18682 f)
  have h_step_40243 : aux_sym_297 (fun o => (f ∘ X) o ≠ (f ∘ X') o) ≤ τ := by
    have he : (fun o => (f ∘ X) o ≠ (f ∘ X') o) = fun o => X o ≠ X' o := by
      funext o; simp only [Function.comp, ne_eq, f.injective.eq_iff]
    rw [he]; exact hpr
  have h := hpi (f ∘ X) (f ∘ X') (hu X hX) (hu X' hX') τ h0 h1 h_step_40243
  have hY : ∀ Z : aux_sym_1797 → ZMod Q,
      (AuxStruct302.aux_decl_151 fun _ : Unit => J.toAuxStruct96.toAuxStruct302).Y (f ∘ Z) = J.toAuxStruct96.toAuxStruct302.Y Z := by
    intro Z
    show aux_sym_4518 Finset.univ (fun α : Unit => J.toAuxStruct96.toAuxStruct302.Y fun o => (f ∘ Z) o α) = _
    rw [AuxNs2796.aux_eq_lem_3505 (Finset.mem_univ ()) (fun i _ hi => absurd (Subsingleton.elim i ()) hi)]
    congr 1
  rw [hY, hY] at h
  simpa using h

private theorem zmod_lem_135 (Q q : ℕ) [NeZero Q] [NeZero q] :
    AuxNs234 (fun p : ZMod Q × ZMod q => zmodDef_178 Q q p.1 p.2) := by
  intro c
  let e : {p : ZMod Q × ZMod q // zmodDef_178 Q q p.1 p.2 = c} ≃ ZMod q :=
    { toFun := fun p => p.1.2
      invFun := fun A => ⟨(c - ((A.val : ℕ) : ZMod Q), A), by simp [zmodDef_178]⟩
      left_inv := by
        rintro ⟨⟨B, A⟩, h⟩
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        rw [← h]; simp [zmodDef_178]
      right_inv := fun A => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private theorem finset_card_le_lem_15 {Q q q' : ℕ} [NeZero Q] [NeZero q] [NeZero q'] (h_step_55426 : q' ≤ q) :
    ((Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        zmodDef_178 Q q' (zmodDef_178 Q q p.1 p.2.1) p.2.2 ≠ zmodDef_178 Q q p.1 (zmodDef_178 q q' p.2.1 p.2.2)).card : ℝ) ≤
      ((q' : ℝ) / q) * (Fintype.card (ZMod Q) * Fintype.card (ZMod q) * Fintype.card (ZMod q')) := by
  have hsub : (Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        zmodDef_178 Q q' (zmodDef_178 Q q p.1 p.2.1) p.2.2 ≠ zmodDef_178 Q q p.1 (zmodDef_178 q q' p.2.1 p.2.2)) ⊆
      (Finset.univ : Finset (ZMod Q)) ×ˢ ((Finset.univ.filter fun A : ZMod q => q ≤ A.val + q') ×ˢ
        (Finset.univ : Finset (ZMod q'))) := by
    rintro ⟨B, A, d⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, and_true]
    by_contra hlt
    apply hp
    have hd : d.val < q' := ZMod.val_lt d
    have h_step_49406 : (((d.val : ℕ) : ZMod q)).val = d.val := by
      rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
    have hsum : (A + ((d.val : ℕ) : ZMod q)).val = A.val + d.val := by
      rw [ZMod.val_add_of_lt (by rw [h_step_49406]; omega), h_step_49406]
    simp only [zmodDef_178, hsum]
    push_cast; ring
  have hA : (Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card ≤ q' := by
    calc (Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card ≤ (Finset.Ico (q - q') q).card := by
          refine Finset.card_le_card_of_injOn (fun A => A.val) ?_ ?_
          · intro A hA
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA
            simp only [Finset.mem_coe, Finset.mem_Ico]
            have := ZMod.val_lt A
            omega
          · intro A _ A' _ h; exact ZMod.val_injective q h
      _ = q' := by simp only [Nat.card_Ico]; omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ] at hc
  simp only [ZMod.card] at hc ⊢
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hc' : ((Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        zmodDef_178 Q q' (zmodDef_178 Q q p.1 p.2.1) p.2.2 ≠ zmodDef_178 Q q p.1 (zmodDef_178 q q' p.2.1 p.2.2)).card : ℝ) ≤
      (Q : ℝ) * (q' * q') := by
    have h2 : Q * ((Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card * q') ≤ Q * (q' * q') :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA)
    exact_mod_cast hc.trans h2
  calc _ ≤ (Q : ℝ) * (q' * q') := hc'
    _ = (q' : ℝ) / q * (Q * q * q') := by field_simp

private theorem aux_le_lem_8173 (hT : auxDef_12108 sc) {τ S : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ sc.T ^ (-20 : ℝ))
    (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    aux_decl_302 sc 1 + 2 * (1 / sc.T) + aux_decl_302 sc 1 + 8 * aux_sym_406 τ S ≤ aux_decl_302 sc 2 := by
  have h_step_256 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_step_256
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_256
  have aux_sym_4030 : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-3 : ℝ) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-20 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hτ (by norm_num)
      _ = sc.T ^ (-15 : ℝ) := by rw [← Real.rpow_mul h_step_41466.le]; norm_num
      _ ≤ sc.T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_24743 : τ * S ≤ sc.T ^ (-3 : ℝ) := by
    calc τ * S ≤ sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul hτ hS hS0 (Real.rpow_nonneg h_step_41466.le _)
      _ = sc.T ^ (-19 : ℝ) := by rw [← Real.rpow_add_one h_step_41466.ne']; norm_num
      _ ≤ sc.T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have aux_sym_7858 : sc.T ^ (-3 : ℝ) = 1 / sc.T ^ 3 := by
    rw [Real.rpow_neg h_step_41466.le, one_div]; norm_num
  have hk : aux_sym_406 τ S ≤ 1 / sc.T := by
    unfold aux_sym_406
    rw [show 1 / sc.T = √((1 / sc.T) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [aux_sym_7858] at aux_sym_4030 h_step_24743
    have h4 : 4 * (1 / sc.T ^ 3) ≤ (1 / sc.T) ^ 2 := by
      have aux_sym_10464 : 0 < sc.T ^ 2 := by positivity
      have aux_sym_9278 : sc.T ^ 3 = sc.T * sc.T ^ 2 := by ring
      rw [div_pow, one_pow, aux_sym_9278, mul_one_div, div_le_div_iff₀ (by positivity) aux_sym_10464]
      nlinarith
    linarith
  have h32 := MeasureZmodNs55.aux_le_lem_7064 hT
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 9 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos h_step_41466 _
  have h_step_73 : sc.T = u ^ 9 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le]; norm_num
  have h_step_2075 : aux_decl_302 sc 1 = (u ^ 3)⁻¹ := by
    unfold aux_decl_302
    rw [pow_one, Real.rpow_neg h_step_41466.le, hu, ← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le]; norm_num
  have h_step_7756 : aux_decl_302 sc 2 = u⁻¹ := by
    unfold aux_decl_302
    rw [Real.rpow_neg h_step_41466.le, hu]; norm_num
  have h_step_6040 : 10 ≤ u := by
    by_contra h
    rw [not_le] at h
    have hlt : u ^ 9 < 10 ^ 9 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    rw [h_step_73] at h_step_256
    exact (not_le.2 hlt) h_step_256
  have h3 : 3 * aux_decl_302 sc 1 ≤ aux_decl_302 sc 2 := by
    have hu2 : (3 : ℝ) ≤ u ^ 2 := by nlinarith
    have hu3 : 3 * u ≤ u ^ 3 := by nlinarith
    rw [h_step_2075, h_step_7756, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ hu0]
    linarith
  have h_step_45179 : 0 ≤ aux_decl_302 sc 1 := by rw [h_step_2075]; positivity
  have h_step_42554 : 2 * (1 / sc.T) + 8 * (1 / sc.T) ≤ aux_decl_302 sc 1 := by
    have : 2 * (1 / sc.T) + 8 * (1 / sc.T) ≤ 32 / sc.T := by
      rw [div_eq_mul_one_div 32]; nlinarith [one_div_pos.2 h_step_41466]
    linarith
  nlinarith

theorem log_nnreal_le_lem_9 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {a b : ℕ → ℝ → ℝ≥0},
    (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.AuxNs3805 sc Q a)
    (_J' : w.AuxNs3805 sc Q b) {Q₂ : ℕ} [NeZero Q₂] (h_step_11747 : w.AuxNs3805 sc Q₂ a) {ζ : ZmodDistLogStruct2 w sc q a} {ζ' : ZmodDistLogStruct2 w sc q' b}, ZmodNnrealStruct ζ → ZmodNnrealStruct ζ' →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → auxDef_12108 sc →
    Le (zmodDef_178 q q') ζ.toAuxStruct302 ζ'.toAuxStruct302 (aux_decl_302 sc 2) := by
  refine ⟨20, ?_⟩
  intro w sc a b hab q q' Q _ _ _ J J' Q₂ _ J₂ ζ ζ' hζ hζ' h_step_55426 h_step_3981 h_step_46730 h_step_24580 h_step_49029 hT
  have h_step_256 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_256
  have h_step_41466 : 0 < sc.T := by linarith
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_53183 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_step_44386 : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ aux_sym_9572
  have h_step_53901 : sc.T ^ 10 ≤ sc.T ^ 20 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_36679 : (q' : ℝ) ≤ q := le_trans (le_mul_of_one_le_right h_step_53183.le h_step_44386) h_step_55426
  have h_step_34331 : q' ≤ q := by exact_mod_cast h_step_36679
  have h_step_46539 : (q' : ℝ) * sc.T ^ 10 ≤ Q := by
    have h1 : (q' : ℝ) * sc.T ^ 10 ≤ q' * sc.T ^ 20 := mul_le_mul_of_nonneg_left h_step_53901 h_step_53183.le
    have h2 : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right aux_sym_2439.le (one_le_pow₀ aux_sym_9572)
    linarith
  have h_step_22520 := LogNnrealNs4.aux_le_lem_3718 hT
  have hr0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_step_41466.le _
  have h_step_21935 : Real.log Q ≤ sc.T / 2 := by linarith
  have hle : Le (zmodDef_178 Q q') J.toAuxStruct96.toAuxStruct302 ζ'.toAuxStruct302 (aux_decl_302 sc 1) :=
    MeasureZmodNs109.of_log_lem_31 hab J J' h_step_46730 h_step_24580 J₂ hζ' h_step_46539 h_step_49029 hT
  have h_step_36100 : ∀ d : ZMod q', Function.Bijective fun A : ZMod q => zmodDef_178 q q' A d :=
    fun d => (Equiv.addRight (((d.val : ℕ) : ZMod q))).bijective
  have h_step_42453 : AuxNs207.aux_sym_7087 (AuxNs207.nnreal_aux 1 Prod.fst
      (AuxNs207.aux_sym_254 (fun p : ZMod Q × ZMod q => zmodDef_178 Q q p.1 p.2) (zmod_lem_135 Q q) J.toAuxStruct96.toAuxStruct302))
      (AuxNs207.nnreal_aux 1 Prod.fst (AuxNs207.aux_sym_254 Prod.snd AuxNs207.aux_lem_22134 ζ.toAuxStruct302)) (1 / sc.T) := by
    intro P hP
    have hP' : AuxNs2909 fun o => ((P o).1, (P o).2) := hP
    have h := ζ.cell Q h_step_3981 h_step_21935 J (fun o => (P o).1) (fun o => (P o).2) hP'
    have h_step_45126 : aux_sym_76 (fun o => (P o).1) (aux_sym_1850 fun o => (P o).2) = fun o => zmodDef_178 Q q (P o).1 (P o).2 := by
      funext o; simp [zmodDef_178, aux_sym_76, aux_sym_1850]
    rw [h_step_45126] at h
    show dist (J.toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_178 Q q (P o).1 (P o).2) ⊞₂
        (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => (P o).1))
      (ζ.toAuxStruct302.Y (fun o => (P o).2) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => (P o).1) ≤ 1 / sc.T
    rw [one_smul]
    exact h
  have aux_sym_3024 := of_log_nnreal_lem_5 hT h_step_49029 J
  have h_step_40890 := finset_card_le_lem_15 (Q := Q) h_step_34331
  have hτ1 : (q' : ℝ) / q ≤ 1 := by rw [div_le_one aux_sym_2439]; exact h_step_36679
  have hd := AuxNs207.aux_lem_32676 h_step_36100 (zmod_lem_135 Q q) 1 h_step_42453 aux_sym_3024 (div_nonneg h_step_53183.le aux_sym_2439.le) hτ1
    (by convert h_step_40890 using 3; ext p; simp) hle
  refine aux_lem_32070 hd (aux_le_lem_8173 hT (div_nonneg h_step_53183.le aux_sym_2439.le) ?_ ?_ ?_)
  · rw [show sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ by rw [Real.rpow_neg h_step_41466.le]; norm_cast]
    rw [div_le_iff₀ aux_sym_2439, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
  · linarith

end aux_sym_10207.aux_sym_7357.MeasureZmodNs12
