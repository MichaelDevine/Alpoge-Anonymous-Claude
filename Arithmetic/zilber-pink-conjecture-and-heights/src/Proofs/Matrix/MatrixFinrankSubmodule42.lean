import Proofs.Padic.PadicMatrixDetEqZero3
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix
open L (aux_sym_10576)
section h_step_42723
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K]
variable [CharZero K]
end h_step_42723
section h_step_37005
variable {R : Type} [Ring R]
end h_step_37005
section h_step_28008
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)
end h_step_28008
section h_step_1373
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {v : Val K}
end h_step_1373
section h_step_19243
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)
end h_step_19243
section h_step_49197
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K]
end h_step_49197
section h_step_3782
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)
end h_step_3782
section h_step_9017
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)
end h_step_9017
section h_step_39944
variable {R : Type} [Ring R]
end h_step_39944
section h_step_44641
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)
end h_step_44641
section h_step_18748
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)
end h_step_18748
section h_step_42891
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)
end h_step_42891
theorem aux_lem_32954 [aux_sym_4729.T.Sc] (h_step_43326 : aux_sym_6671.aux_sym_6929.T.aux_sym_10213) (hU : aux_sym_6671.aux_sym_6929.T.auxDef_14023) (hE : aux_sym_6671.aux_sym_6929.T.auxDef_9297) (hG : aux_sym_6671.aux_sym_6929.T.auxDef_9884) : aux_sym_6671.aux_sym_6929.T.auxDef_650 := by
  intro c
  obtain ⟨aux_sym_10302, hCF⟩ := h_step_43326 c
  obtain ⟨aux_sym_7765, h_step_43362⟩ := hU c
  obtain ⟨aux_sym_1549, hCE⟩ := hE c
  obtain ⟨aux_sym_7491, h_step_48981⟩ := hG c
  refine ⟨2 * (aux_sym_1549 + aux_sym_7491 + aux_sym_10302 + aux_sym_7765 + 4), fun C hC => ⟨0, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hF := hCF n L ℚ_[l] (aux_sym_10744 l) _ d.ok.1
  have hU' := h_step_43362 n L ℚ_[l] (aux_sym_10744 l) _ d.ok.1
  have h_step_42058 := hCE n L ℚ_[l] (aux_sym_10744 l) _ d.ok.1
  have hg : primeDef_91 L l β aux_sym_7491 c := h_step_48981 n L ℚ_[l] (aux_sym_10744 l) _ d.ok.1
  intro k hk
  have h_step_17229 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have h_step_33329 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := aux_le_lem_691 β
  have aux_sym_989 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have h_step_55233 : (0 : ℝ) < (l : ℝ) ^ (C * β) := pow_pos h_step_17229 _
  obtain ⟨h_step_20869, h_step_51816, -, h_step_4858, h_step_38431⟩ := aux_mem_lem_2705 d hk
  obtain ⟨h_step_515, aux_sym_6640, hki⟩ := aux_mem_lem_2303 h_step_20869
  obtain ⟨h_step_608, h_step_40554⟩ := aux_lem_29398 h_step_20869
  obtain ⟨⟨h_step_6652, h_step_28375⟩, h_step_48542, h_step_29724⟩ := aux_eq_lem_14268 h_step_515
  have hce := aux_eq_lem_5937 h_step_51816
  have h_step_53919 : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have h_step_20801 : w.1 * k.1 = k.1 * w.1 := hce.1 _ (by simp)
  have h_step_29025 : AuxNs34 (aux_sym_10744 l) ((l : ℝ) ^ β) d.h := d.aux_sym_2926.1 d.h (by simp)
  have h_step_12512 : d.h ∈ LinearMap.range d.e.mulVecLin := (linear_map_iff_lem_9 d).2 d.ty.1.mem.1
  have hz := d.ty.1.aux_sym_1289.1
  have h_step_2550 : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 h_step_55233)
  have hz2 : aux_sym_9732 L c (k⁻¹.1 *ᵥ d.h) := aux_lem_4403 (g := k⁻¹) h_step_28375 hz
  have h_step_33598 : k⁻¹.1 *ᵥ d.h ∈ LinearMap.range d.e.mulVecLin := (linear_map_iff_lem_9 d).2 (by
    rw [mulVec_mulVec, h_step_53919, ← mulVec_mulVec, d.ty.1.mem.1])
  have h_step_3248 : k.1 *ᵥ (k⁻¹.1 *ᵥ d.h) = d.h := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have h_step_55136 : AuxNs34 (aux_sym_10744 l) (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) (k⁻¹.1 *ᵥ d.h - d.h) := by
    have := h_step_40554.aux_sym_317 h_step_29025 (abs_nonneg _) aux_sym_989
    rw [h_step_2550, sub_mulVec, one_mulVec] at this; exact this
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hrs : ((l : ℝ) ^ (a + C * β))⁻¹ ≤ ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β :=
    (inv_anti₀ h_step_55233 (pow_le_pow_right₀ aux_le_lem_10075 (by omega))).trans (le_mul_of_one_le_right (by positivity) hb1)
  have aux_sym_8090 : ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ (l : ℝ) ^ β :=
    mul_le_of_le_one_left aux_sym_989 (inv_le_one_of_one_le₀ (one_le_pow₀ aux_le_lem_10075))
  have h_step_18345 : ((l : ℝ) ^ β) ^ aux_sym_10302 ≤ (l : ℝ) ^ (C * β) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ aux_le_lem_10075 (by rw [mul_comm C β]; exact Nat.mul_le_mul_left β (by omega))
  have h_step_42392 : ((l : ℝ) ^ β) ^ aux_sym_10302 * ((l : ℝ) ^ (a + C * β))⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ (pow_pos h_step_17229 _), one_mul]
    exact h_step_18345.trans_lt (pow_lt_pow_right₀ h_step_33329 (by have := d.ok.2; omega))
  have h_step_55853 : ∀ i, aux_sym_7087 (aux_sym_10744 l) ((l : ℝ) ^ (a + C * β))⁻¹
      (LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) (lo L d.h i) ∧
      Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L d.h i) ≤
        Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) := fun i => by
    refine ⟨fun x hx s hs hxs => ?_, ?_⟩
    · have hkx : k.1 *ᵥ x ∈ lo L d.h i := by
        have := aux_mem_lem_2299 h_step_6652 (Submodule.mem_inf.1 hx).2; rwa [h_step_3248] at this
      obtain ⟨y, hy, aux_sym_3988, h_step_25185⟩ := aux_le_lem_4543 (inv_mem h_step_4858) i _ hkx s hs (by simpa using aux_sym_6640.aux_sym_317 hxs zero_le_one hs)
      refine ⟨y, hy, aux_sym_3988, ?_⟩
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec, abs_of_nonneg hr0] at h_step_25185; exact h_step_25185
    · have hinj : Function.Injective k⁻¹.1.mulVecLin := fun u v huv => by
        have := congrArg k.1.mulVecLin huv
        simpa [mulVec_mulVec] using this
      have hle : (LinearMap.range d.e.mulVecLin ⊓ lo L d.h i).map k⁻¹.1.mulVecLin ≤
          LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
        refine Submodule.mem_inf.2 ⟨(linear_map_iff_lem_9 d).2 ?_, aux_mem_lem_2299 h_step_28375 hx2⟩
        simp only [Matrix.mulVecLin_apply]
        rw [mulVec_mulVec, h_step_53919, ← mulVec_mulVec, (linear_map_iff_lem_9 d).1 hx1]
      rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)]
      exact Submodule.finrank_mono hle
  obtain ⟨u, u', hu, hu', h_step_269⟩ := (hF _ d.h (k⁻¹.1 *ᵥ d.h) _ _ hz h_step_29025 (linear_map_lem_16 d) h_step_12512 hr0 hrs aux_sym_8090).1
    (linear_map_eq_zero_lem_2 d) hz2 h_step_33598 h_step_55136 h_step_42392 h_step_55853

  have h_step_51860 : ((l : ℝ) ^ β) ^ aux_sym_10302 * ((l : ℝ) ^ (a + C * β))⁻¹ ≤ (l : ℝ) ^ β := h_step_42392.le.trans hb1
  have h_step_30219 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ aux_sym_10302 * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have h_step_42213 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ aux_sym_10302 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) := by positivity
  have h_step_17200 : ((l : ℝ) ^ β) ^ aux_sym_10302 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ (l : ℝ) ^ β := by
    rw [← mul_assoc]; exact mul_le_of_le_one_left aux_sym_989 (by rw [mul_inv_le_iff₀ h_step_55233, one_mul]; exact h_step_18345)
  have h_step_4566 : AuxNs34 (aux_sym_10744 l) ((l : ℝ) ^ β) (-d.h) := fun i => by simpa using h_step_29025 i
  have h_step_4437 := (hU' _ d.h _ hz h_step_29025 (linear_map_lem_16 d) h_step_12512 h_step_30219 h_step_51860).2 u hu
  have h_step_12039 := (hU' _ (-d.h) _ (aux_lem_2418 hz) h_step_4566 (linear_map_lem_16 d) (neg_mem h_step_12512) h_step_42213 h_step_17200).2 u' hu'
  have h_step_43928 := (hU' _ d.h _ hz h_step_29025 (linear_map_lem_16 d) h_step_12512 h_step_30219 h_step_51860).2 u⁻¹ h_step_4437.2.2.1
  have h_step_18836 := (hU' _ (-d.h) _ (aux_lem_2418 hz) h_step_4566 (linear_map_lem_16 d) (neg_mem h_step_12512) h_step_42213 h_step_17200).2 u'⁻¹ h_step_12039.2.2.1
  have huG : u ∈ G L ℚ_[l] := h_step_42058.1 h_step_4437.1
  have h_step_51471 : u' ∈ G L ℚ_[l] := h_step_42058.1 h_step_12039.1
  have h_step_47354 : k * u * u' ∈ G L ℚ_[l] := mul_mem (mul_mem h_step_515 huG) h_step_51471
  have hgh : (k * u * u').1 *ᵥ d.h = d.h := by
    rw [mul_assoc, Units.val_mul, ← mulVec_mulVec, ← h_step_269, h_step_3248]
  have hwk : w * k = k * w := Units.ext (by simpa using h_step_20801)
  have e1 : w * (k * u * u') = k * (w * u) * u' := by
    rw [show w * (k * u * u') = (w * k) * u * u' by group, hwk]; group
  have e2 : k * (w * u) * u' = k * u * (w * u') := by rw [eq_of_linear_map_lem_4 d h_step_42058.2.1 hu]; group
  have aux_sym_7858 : k * u * (w * u') = k * u * u' * w := by rw [eq_of_linear_map_lem_4 d h_step_42058.2.1 hu']; group
  have h_step_41195 : w * (k * u * u') = (k * u * u') * w := e1.trans (e2.trans aux_sym_7858)
  have h_step_18803 : ((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    have := norm_le_lem_121 d (aux_sym_7765 + aux_sym_10302 + 2) C (by omega)
    rw [div_eq_mul_inv] at this
    exact le_trans (le_of_eq (by ring)) this
  have hε0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by positivity
  have h_step_53003 : ((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 :=
    (le_mul_of_one_le_right hε0 hb1).trans (h_step_18803.trans (norm_le_lem_260 (l := l)).2)
  have aux_sym_3785 : ((l : ℝ) ^ β) ^ aux_sym_7765 * (((l : ℝ) ^ β) ^ aux_sym_10302 * ((l : ℝ) ^ (a + C * β))⁻¹) ≤
      ((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    calc _ ≤ ((l : ℝ) ^ β) ^ aux_sym_7765 * (((l : ℝ) ^ β) ^ aux_sym_10302 * ((l : ℝ) ^ (C * β))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (inv_anti₀ h_step_55233 (pow_le_pow_right₀ aux_le_lem_10075 (by omega))) (by positivity)) (by positivity)
      _ ≤ _ := by
          rw [show ((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹ =
            ((l : ℝ) ^ β) ^ aux_sym_7765 * (((l : ℝ) ^ β) ^ aux_sym_10302 * ((l : ℝ) ^ (C * β))⁻¹) * (l : ℝ) ^ β by ring]
          exact le_mul_of_one_le_right (by positivity) hb1
  have hε2 : ((l : ℝ) ^ β) ^ aux_sym_7765 * (((l : ℝ) ^ β) ^ aux_sym_10302 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β)) =
      ((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
  have h_step_11661 : |((l : ℝ) ^ (C * β))⁻¹| ≤ ((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [h_step_2550]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb1)
  have hu1 := of_matrix_lem_191 h_step_4437.2.1 aux_sym_3785
  have h_step_46587 : aux_sym_8736 (aux_sym_10744 l) (((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'.1 - 1) := by
    have := h_step_12039.2.1; rw [hε2] at this; exact this
  have h_step_12079 := of_matrix_lem_191 h_step_608 h_step_11661
  have hku : aux_sym_8736 (aux_sym_10744 l) (((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u).1 - 1) := by
    rw [Units.val_mul]; simpa using aux_lem_18680 aux_sym_6640 hu1 h_step_12079 hε0 hε0
  have hg1 : aux_sym_8736 (aux_sym_10744 l) (((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u').1 - 1) := by
    rw [Units.val_mul (k * u) u']; simpa using aux_lem_18680 (aux_lem_29230 hku h_step_53003) h_step_46587 hku hε0 hε0
  have hv1 : aux_sym_8736 (aux_sym_10744 l) (((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'⁻¹.1 - 1) := by
    have := h_step_18836.2.1; rw [hε2] at this; exact this
  have aux_sym_3543 := of_matrix_lem_191 h_step_43928.2.1 aux_sym_3785
  have h_step_38136 := of_matrix_lem_191 h_step_40554 h_step_11661
  have hvu : aux_sym_8736 (aux_sym_10744 l) (((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((u'⁻¹ * u⁻¹).1 - 1) := by
    rw [Units.val_mul]; simpa using aux_lem_18680 (aux_lem_29230 hv1 h_step_53003) aux_sym_3543 hv1 hε0 hε0
  have h_step_17754 : aux_sym_8736 (aux_sym_10744 l) (((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u')⁻¹.1 - 1) := by
    rw [show (k * u * u')⁻¹ = (u'⁻¹ * u⁻¹) * k⁻¹ by group, Units.val_mul]
    simpa using aux_lem_18680 (aux_lem_29230 hvu h_step_53003) h_step_38136 hvu hε0 hε0
  obtain ⟨m₁, hm₁, h_step_50937⟩ := eq_of_norm_lem_8 d h_step_47354 hgh h_step_41195 hε0 hg1 h_step_17754 h_step_18803
  have h_step_52546 : ((l : ℝ) ^ β) ^ aux_sym_10302 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ ((l : ℝ) ^ (C / 2 * β))⁻¹ := by
    have hh : C / 2 + (aux_sym_10302 + 1) ≤ C := by omega
    have key : (l : ℝ) ^ (C / 2 * β) * ((l : ℝ) ^ β) ^ (aux_sym_10302 + 1) ≤ (l : ℝ) ^ (C * β) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ aux_le_lem_10075 (by
        calc C / 2 * β + β * (aux_sym_10302 + 1) = (C / 2 + (aux_sym_10302 + 1)) * β := by ring
          _ ≤ C * β := Nat.mul_le_mul_right β hh)
    calc _ = ((l : ℝ) ^ β) ^ (aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
      _ ≤ _ := by rw [mul_inv_le_iff₀ h_step_55233, le_inv_mul_iff₀ (pow_pos h_step_17229 _)]; exact key
  have h_step_20974 := of_submodule_lem_17 h_step_12039.2.2.1 h_step_52546

  obtain ⟨h_step_25335, -⟩ := aux_eq_lem_906 d
  have aux_sym_8786 := (aux_eq_lem_14268 h_step_47354).2.1
  have h_step_1651 : (1 - d.e₁) * k.1 = k.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, h_step_48542 _ d.cut.1]
  have h_step_33667 : (1 - d.e₁) * k⁻¹.1 = k⁻¹.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, h_step_29724 _ d.cut.1]
  have h_step_50981 := (eq_of_linear_map_lem_75 d hu).2
  have h_step_28441 := eq_of_linear_map_lem_75 d hu'
  have h_step_6029 : (1 - d.e₁) * (k * u * u').1 = (1 - d.e₁) * k.1 := by
    rw [Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, h_step_1651, mul_assoc k.1, h_step_50981, mul_assoc, h_step_28441.2]
  obtain ⟨k₂, h_step_25012, h_step_6646⟩ : ∃ k₂ : aux_sym_9710 n l, k₂.1 = d.e₁ + (1 - d.e₁) * k.1 ∧ k₂⁻¹.1 = d.e₁ + (1 - d.e₁) * k⁻¹.1 :=
    ⟨⟨_, _, aux_eq_lem_1198 (Units.mul_inv k) (h_step_48542 _ d.cut.1) d.cut.2.1, aux_eq_lem_1198 (Units.inv_mul k) (h_step_29724 _ d.cut.1) d.cut.2.1⟩,
      rfl, rfl⟩
  have h_step_14534 : m₁⁻¹ * (k * u * u') = k₂ := Units.ext (by
    rw [Units.val_mul, h_step_50937, h_step_25012]; exact aux_eq_lem_1298 (Units.inv_mul _) (aux_sym_8786 _ d.cut.1) h_step_6029)
  have h_step_18145 : k₂ * u' = u' * k₂ := Units.ext (by
    rw [Units.val_mul, Units.val_mul, h_step_25012]
    exact aux_eq_lem_8733 ((aux_eq_lem_14268 h_step_51471).2.1 _ d.cut.1) h_step_1651 h_step_28441.2 h_step_28441.1)
  have hX : (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = (t⁻¹ * k₂ * t) * (t⁻¹ * u⁻¹ * t) := by
    have h1 : k = (k * u * u') * u'⁻¹ * u⁻¹ := by group
    calc (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = t⁻¹ * (u' * (m₁⁻¹ * (k * u * u')) * u'⁻¹) * u⁻¹ * t := by
          conv_lhs => rw [h1]
          group
      _ = t⁻¹ * k₂ * u⁻¹ * t := by rw [h_step_14534, ← h_step_18145, mul_inv_cancel_right]
      _ = _ := by group
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have aux_sym_5097 := (aux_lem_17060 d (d.cut.1 d.x)).1
  have h_step_42701 := (aux_eq_lem_6188 d).1
  have h_step_25955 : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := ((Commute.one_left _).sub_left aux_sym_5097.symm).eq.trans h_step_42701
  have h_step_30334 : ∀ κ : aux_sym_5046 n ℚ_[l], (1 - d.e₁) * κ = κ * (1 - d.e₁) →
      (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀.1 * (d.t₀⁻¹ * t).1) =
        (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀⁻¹ * t).1 := fun κ h_step_29867 => by
    have l1 : d.t₀.1 * (d.e₁ + (1 - d.e₁) * κ) = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [mul_add, ← mul_assoc, aux_sym_5097.eq, h_step_42701]
    have aux_sym_1247 : (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [add_mul, h_step_29867, mul_assoc, h_step_25955]
    have h_step_41549 : d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ + (1 - d.e₁) * κ := by
      rw [mul_assoc, aux_sym_1247, ← l1, ← mul_assoc, Units.inv_mul, one_mul]
    calc _ = (d.t₀⁻¹ * t)⁻¹.1 * (d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1) * (d.t₀⁻¹ * t).1 := by
          simp only [mul_assoc]
      _ = _ := by rw [h_step_41549]
  have aux_sym_6589 : (t⁻¹ * k₂ * t).1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k.1) * (d.t₀⁻¹ * t).1 := by
    rw [Units.val_mul, Units.val_mul, ht, hti, h_step_25012]; exact h_step_30334 _ h_step_1651
  have h_step_41242 : (t⁻¹ * k₂ * t)⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k⁻¹.1) * (d.t₀⁻¹ * t).1 := by
    rw [show (t⁻¹ * k₂ * t)⁻¹ = t⁻¹ * k₂⁻¹ * t by group, Units.val_mul, Units.val_mul, ht, hti, h_step_6646]
    exact h_step_30334 _ h_step_33667
  have A1 := norm_le_lem_147 d (C := C) (by omega) h_step_38431 h_step_608 aux_sym_6589
  have A2 := norm_le_lem_147 d (C := C) (by omega) (κ := k⁻¹) (inv_mem h_step_38431) h_step_40554 h_step_41242
  have h_step_43131 : m₁ ∈ G L ℚ_[l] := (aux_mem_lem_2303 (Subgroup.mem_inf.1 hm₁).1).1
  have h_step_11750 : k₂ ∈ G L ℚ_[l] := h_step_14534 ▸ mul_mem (inv_mem h_step_43131) h_step_47354
  have hA : t⁻¹ * k₂ * t ∈ d.K' := Subgroup.mem_inf.2
    ⟨show _ ∈ aux_sym_10459 L (aux_sym_10744 l) ‖(3 : ℚ_[l])‖ from
      aux_mem_lem_2179 (mul_mem (mul_mem (inv_mem h_step_25335) h_step_11750) h_step_25335) A1.1 A2.1 (by rw [abs_of_nonneg (norm_nonneg _)] at A1 ⊢; exact A1.2.1)
        (by rw [abs_of_nonneg (norm_nonneg _)] at A2 ⊢; exact A2.2.1),
     aux_mem_lem_163 A1.1 A2.1 A1.2.2 A2.2.2⟩
  have hB : t⁻¹ * u⁻¹ * t ∈ d.K' := by
    obtain ⟨s, -, hs, h_step_49251⟩ := h_step_4437.2.2.1
    rw [hs, prod_eq_of_list_lem_7]
    refine d.K'.list_prod_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy, hyr, hex⟩ := h_step_49251 q hq
    exact mem_of_linear_map_lem_2 d (by omega) hg h_step_42058.1 h_step_42058.2.1 h_step_42058.2.2 (Submodule.mem_inf.1 hy).1 (Submodule.mem_inf.1 hy).2 hyr hex
  refine ⟨m₁, hm₁, u'⁻¹, h_step_20974, ?_⟩
  rw [hX]; exact mul_mem hA hB
end aux_sym_6671.aux_sym_6929
