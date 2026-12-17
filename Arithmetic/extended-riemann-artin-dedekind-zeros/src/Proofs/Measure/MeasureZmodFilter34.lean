module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Measure.MeasureZmodDistLe61
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodFilterLe11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs762

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

private theorem aux_lem_9749 {w : aux_sym_9833.AuxNs1686} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ aux_sym_444 : AuxStruct302 w Γ} {y y' : AuxStruct302 w Δ} {δ : ℝ} (hξ : ∀ X, ξ.Y X = aux_sym_444.Y X) (hy : ∀ X, y.Y X = y'.Y X)
    (h : Le act ξ y δ) : Le act aux_sym_444 y' δ := by
  refine ⟨h.1, fun A X h_step_34477 => ?_⟩
  simp only [← hξ, ← hy]
  exact h.2 A X h_step_34477

private theorem aux_eq_lem_13906 {w : aux_sym_9833.AuxNs1686} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : AuxStruct302 w (Γ × Δ))
    (X : aux_sym_1797 → Δ) :
    (AuxNs207.push (AuxNs207.aux_sym_254 (Equiv.prodComm Δ Γ) (AuxNs207.aux_lem_18682 _) y)).Y X = (AuxStruct302.proj y).Y X := by
  classical
  by_cases h : ∃ U : aux_sym_1797 → Γ, AuxNs2909 (aux_sym_352 X U)
  · obtain ⟨U, hU⟩ := h
    have hU' : AuxNs2909 (aux_sym_352 U X) := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hU (Equiv.prodComm Δ Γ)
    rw [AuxNs207.aux_eq_lem_14559 _ X U hU, AuxStruct302.aux_eq_lem_10801 y U X hU']
    rfl
  · have h' : ¬ ∃ C : aux_sym_1797 → Γ, AuxNs2909 (aux_sym_352 C X) := by
      rintro ⟨C, hC⟩
      exact h ⟨C, aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hC (Equiv.prodComm Γ Δ)⟩
    show AuxNs207.auxDef_1542 _ X = AuxStruct302.aux_sym_7293 y X
    unfold AuxNs207.auxDef_1542 AuxStruct302.aux_sym_7293
    simp [h, h']

private theorem bijective_of_zmod_lem {κ m N N₁ : ℕ} {𝓔 : Finset (AuxStruct196 κ m → ℤ)} (D : AuxStruct196 κ m → ZMod N₁) :
    Function.Bijective fun x : aux_sym_8954 𝓔 N => zmodFinsetDef_5 x D := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun x => (x.1, fun α => x.2 α - ((D α).val : ZMod N)), fun x => ?_, fun x => ?_⟩
  · refine Prod.ext rfl (funext fun α => ?_)
    simp [zmodFinsetDef_5, zmodDef_292]
  · refine Prod.ext rfl (funext fun α => ?_)
    simp [zmodFinsetDef_5, zmodDef_292]


private theorem aux_le_lem_4966 {sc : AuxStruct286} {Θ x S τ : ℝ} (hT : aux_sym_7357.auxDef_12108 sc) (hΘ : 100 ≤ Θ)
    (aux_sym_7601 : Θ ^ 3000 ≤ sc.T) (hx0 : 0 ≤ x) (hx : x ≤ 2 * Θ ^ 2) (h_step_31128 : 0 ≤ τ) (hτ : τ ≤ x * (sc.T ^ 10)⁻¹)
    (hS0 : 0 ≤ S) (hS : S ≤ x * sc.T ^ (1 / 1000 : ℝ)) :
    x ≤ sc.T ^ (1 / 1000 : ℝ) ∧ τ ≤ 1 ∧ aux_sym_7357.aux_decl_302 sc 1 * √x + 8 * aux_sym_406 τ S ≤ aux_sym_7357.aux_decl_302 sc 3 := by
  have aux_sym_9572 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) aux_sym_9572
  set t := sc.T ^ (1 / 27000 : ℝ) with ht
  have aux_sym_9449 : 0 < t := Real.rpow_pos_of_pos h_step_41466 _
  have aux_sym_5406 : ∀ r : ℝ, sc.T ^ r = t ^ (27000 * r) := by
    intro r
    rw [ht, ← Real.rpow_mul h_step_41466.le]
    congr 1
    ring
  have aux_sym_1276 : ∀ k : ℕ, t ^ (k : ℝ) = t ^ k := fun k => Real.rpow_natCast t k
  have h_step_23726 : sc.T = t ^ 27000 := by
    have h1 := aux_sym_5406 1
    rw [Real.rpow_one, mul_one] at h1
    rw [h1]
    exact_mod_cast aux_sym_1276 27000
  have h_step_24618 : 3 / 2 ≤ t := by
    by_contra h
    rw [not_le] at h
    have h1 : t ^ 27000 < (3 / 2 : ℝ) ^ 27000 := pow_lt_pow_left₀ h aux_sym_9449.le (by norm_num)
    have h2 : (3 / 2 : ℝ) ^ 27000 ≤ 10 ^ 5000 := by
      have h3 : (3 / 2 : ℝ) ^ 27 ≤ 10 ^ 5 := by norm_num
      calc (3 / 2 : ℝ) ^ 27000 = ((3 / 2) ^ 27) ^ 1000 := by rw [← pow_mul]
        _ ≤ (10 ^ 5) ^ 1000 := pow_le_pow_left₀ (by norm_num) h3 _
        _ = 10 ^ 5000 := by rw [← pow_mul]
    rw [h_step_23726] at aux_sym_9572
    exact absurd (lt_of_lt_of_le h1 h2) (not_lt.mpr aux_sym_9572)
  have aux_sym_799 : 1 ≤ t := by linarith
  have h_step_52051 : Θ ≤ t ^ 9 := by
    have h1 : Θ ^ 3000 ≤ (t ^ 9) ^ 3000 := by
      calc Θ ^ 3000 ≤ sc.T := aux_sym_7601
        _ = (t ^ 9) ^ 3000 := by rw [h_step_23726, ← pow_mul]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have h_step_51316 : sc.T ^ (1 / 1000 : ℝ) = t ^ 27 := by
    rw [aux_sym_5406, ← aux_sym_1276]
    norm_num
  have h_step_1806 : ∀ k : ℕ, ∀ n : ℕ, (27000 : ℝ) * (1 / 3) ^ k = n → aux_sym_7357.aux_decl_302 sc k = (t ^ n)⁻¹ := by
    intro k n aux_sym_11025
    unfold aux_sym_7357.aux_decl_302
    rw [aux_sym_5406, mul_neg, aux_sym_11025, Real.rpow_neg aux_sym_9449.le, aux_sym_1276]
  have h_step_2075 : aux_sym_7357.aux_decl_302 sc 1 = (t ^ 9000)⁻¹ := h_step_1806 1 9000 (by norm_num)
  have h_step_13672 : aux_sym_7357.aux_decl_302 sc 3 = (t ^ 1000)⁻¹ := h_step_1806 3 1000 (by norm_num)
  have h_step_56085 : 2 ≤ t ^ 9 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_24618 9)
  have hx' : x ≤ t ^ 27 := by
    have h_step_23845 : 0 ≤ Θ := by linarith
    calc x ≤ 2 * Θ ^ 2 := hx
      _ ≤ t ^ 9 * (t ^ 9) ^ 2 := by gcongr
      _ = t ^ 27 := by ring
  have hpos : ∀ n : ℕ, 0 < t ^ n := fun n => pow_pos aux_sym_9449 n
  have hmono : ∀ a b : ℕ, a ≤ b → t ^ a ≤ t ^ b := fun a b h => pow_le_pow_right₀ aux_sym_799 h
  have hτ' : τ ≤ (t ^ 4000)⁻¹ := by
    calc τ ≤ x * (sc.T ^ 10)⁻¹ := hτ
      _ ≤ t ^ 27 * (t ^ 270000)⁻¹ := by
          rw [h_step_23726, ← pow_mul]
          gcongr
      _ = (t ^ 269973)⁻¹ := by
          rw [show (270000 : ℕ) = 27 + 269973 by norm_num, pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (hpos 27).ne', one_mul]
      _ ≤ (t ^ 4000)⁻¹ := (inv_le_inv₀ (hpos _) (hpos _)).mpr (hmono _ _ (by norm_num))
  refine ⟨h_step_51316 ▸ hx', le_trans hτ' (inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_799)), ?_⟩
  have hS' : S ≤ t ^ 54 := by
    calc S ≤ x * sc.T ^ (1 / 1000 : ℝ) := hS
      _ ≤ t ^ 27 * t ^ 27 := by rw [h_step_51316]; gcongr
      _ = t ^ 54 := by ring
  have h_step_46343 : τ ^ (3 / 4 : ℝ) ≤ (t ^ 3000)⁻¹ := by
    calc τ ^ (3 / 4 : ℝ) ≤ ((t ^ 4000)⁻¹) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow h_step_31128 hτ' (by norm_num)
      _ = (t ^ 3000)⁻¹ := by
          rw [Real.inv_rpow (hpos _).le, ← aux_sym_1276, ← aux_sym_1276, ← Real.rpow_mul aux_sym_9449.le]
          norm_num
  have h_step_24743 : τ * S ≤ (t ^ 3000)⁻¹ := by
    calc τ * S ≤ (t ^ 4000)⁻¹ * t ^ 54 := mul_le_mul hτ' hS' hS0 (by positivity)
      _ = (t ^ 3946)⁻¹ := by
          rw [show (4000 : ℕ) = 3946 + 54 by norm_num, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (hpos 54).ne', mul_one]
      _ ≤ (t ^ 3000)⁻¹ := (inv_le_inv₀ (hpos _) (hpos _)).mpr (hmono _ _ (by norm_num))
  have h_step_2560 : 9 ≤ t ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_24618 6)
  have h_step_21215 : 4 ≤ t ^ 800 := by linarith [hmono 6 800 (by norm_num)]
  have hk : aux_sym_406 τ S ≤ (t ^ 1100)⁻¹ := by
    unfold aux_sym_406
    rw [Real.sqrt_le_left (by positivity)]
    calc 3 * τ ^ (3 / 4 : ℝ) + τ * S ≤ 4 * (t ^ 3000)⁻¹ := by linarith
      _ ≤ ((t ^ 1100)⁻¹) ^ 2 := by
          rw [inv_pow, ← pow_mul, show (3000 : ℕ) = 800 + 1100 * 2 by norm_num, pow_add, mul_inv,
            ← mul_assoc]
          have : 4 * (t ^ 800)⁻¹ ≤ 1 := by
            rw [mul_inv_le_iff₀ (hpos _)]
            linarith
          have h0 : 0 ≤ (t ^ (1100 * 2))⁻¹ := by positivity
          nlinarith
  have hsx : √x ≤ t ^ 27 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [hmono 0 27 (by norm_num), pow_zero t]
  have h1 : aux_sym_7357.aux_decl_302 sc 1 * √x ≤ (t ^ 1100)⁻¹ := by
    rw [h_step_2075]
    calc (t ^ 9000)⁻¹ * √x ≤ (t ^ 9000)⁻¹ * t ^ 27 := by gcongr
      _ = (t ^ 8973)⁻¹ := by
          rw [show (9000 : ℕ) = 8973 + 27 by norm_num, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (hpos 27).ne', mul_one]
      _ ≤ (t ^ 1100)⁻¹ := (inv_le_inv₀ (hpos _) (hpos _)).mpr (hmono _ _ (by norm_num))
  have h_step_40367 : 9 ≤ t ^ 100 := by linarith [hmono 6 100 (by norm_num)]
  rw [h_step_13672]
  have h_step_256 : 9 * (t ^ 1100)⁻¹ ≤ (t ^ 1000)⁻¹ := by
    rw [show (1100 : ℕ) = 100 + 1000 by norm_num, pow_add, mul_inv, ← mul_assoc]
    have : 9 * (t ^ 100)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (hpos _)]
      linarith
    have h0 : 0 ≤ (t ^ 1000)⁻¹ := by positivity
    nlinarith
  linarith


theorem shift (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)
        (AuxNs207.nnreal_aux 1 id (AuxNs207.aux_sym_256 : AuxStruct302 w (AuxStruct196 κ m → ZMod N₁))) (aux_sym_7357.aux_decl_302 sc 3) := by
  refine ⟨0, 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS 𝓔 _ aux_sym_2776 _ _ Q _ _ h_step_49029 J N₁ _ hN₁
  classical
  set hat : AuxStruct302 w (aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N) :=
    AuxNs207.aux_sym_254 (fun p : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N => zmodFinsetDef_12 1 p.1 p.2) of_finset_lem_362
      (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)
  let h_step_36240 : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N → (AuxStruct196 κ m → ZMod N₁) → aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N := fun p D =>
    (fun α => p.1 α + ((finsetDef_400 𝓔 N p.2 α - finsetDef_400 𝓔 N (zmodFinsetDef_5 p.2 D) α : ℤ) : ZMod (Q α.2)), zmodFinsetDef_5 p.2 D)
  let act : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N → (AuxStruct196 κ m → ZMod N₁) → aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N := fun p D =>
    (fun α => p.1 α - (((D α).val : ℕ) : ZMod (Q α.2)), zmodFinsetDef_5 p.2 D)
  have aux_sym_10045 : ∀ (x : aux_sym_8954 𝓔 N) (D : AuxStruct196 κ m → ZMod N₁),
      zmodFinsetDef_5 (x.1, fun α => x.2 α - (((D α).val : ℕ) : ZMod N)) D = x := by
    intro x D
    refine Prod.ext rfl (funext fun α => ?_)
    simp [zmodFinsetDef_5, zmodDef_292]
  have hus : ∀ (x : aux_sym_8954 𝓔 N) (D : AuxStruct196 κ m → ZMod N₁),
      ((zmodFinsetDef_5 x D).1, fun α => (zmodFinsetDef_5 x D).2 α - (((D α).val : ℕ) : ZMod N)) = x := by
    intro x D
    refine Prod.ext rfl (funext fun α => ?_)
    simp [zmodFinsetDef_5, zmodDef_292]
  have h_step_44260 : ∀ D, Function.Bijective fun p => h_step_36240 p D := by
    intro D
    refine Function.bijective_iff_has_inverse.mpr ⟨fun q =>
      (fun α => q.1 α - ((finsetDef_400 𝓔 N (q.2.1, fun β => q.2.2 β - (((D β).val : ℕ) : ZMod N)) α -
        finsetDef_400 𝓔 N q.2 α : ℤ) : ZMod (Q α.2)), (q.2.1, fun β => q.2.2 β - (((D β).val : ℕ) : ZMod N))),
      fun p => ?_, fun q => ?_⟩
    · refine Prod.ext (funext fun α => ?_) (hus p.2 D)
      simp only [h_step_36240, hus p.2 D]
      ring
    · refine Prod.ext (funext fun α => ?_) (aux_sym_10045 q.2 D)
      simp only [h_step_36240, aux_sym_10045 q.2 D]
      ring
  have hbij : ∀ D, Function.Bijective fun p => act p D := by
    intro D
    refine Function.bijective_iff_has_inverse.mpr ⟨fun q =>
      (fun α => q.1 α + (((D α).val : ℕ) : ZMod (Q α.2)), (q.2.1, fun β => q.2.2 β - (((D β).val : ℕ) : ZMod N))),
      fun p => ?_, fun q => ?_⟩
    · refine Prod.ext (funext fun α => ?_) (hus p.2 D)
      simp only [act]
      ring
    · refine Prod.ext (funext fun α => ?_) (aux_sym_10045 q.2 D)
      simp only [act]
      ring
  have hA : Le h_step_36240 hat (AuxNs207.aux_sym_256 : AuxStruct302 w (AuxStruct196 κ m → ZMod N₁)) 0 := by
    refine ⟨h_step_44260, fun A X _ => ?_⟩
    have hg : ∀ p D, zmodFinsetDef_12 1 (h_step_36240 p D).1 (h_step_36240 p D).2 = zmodFinsetDef_12 (𝓔 := 𝓔) (N := N) 1 p.1 p.2 := by
      intro p D
      funext α
      simp only [zmodFinsetDef_12, h_step_36240]
      push_cast
      ring
    have e : hat.Y (fun o => h_step_36240 (A o) (X o)) = hat.Y A := by
      show (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_12 1 (h_step_36240 (A o) (X o)).1 (h_step_36240 (A o) (X o)).2) =
        (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_12 1 (A o).1 (A o).2)
      simp only [hg]
    rw [e, dist_self]
  have hoff : ∀ p : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N, ∀ D : AuxStruct196 κ m → ZMod N₁,
      (∀ α, (p.2.2 α).val + (D α).val < N) → act p D = h_step_36240 p D := by
    intro p D hw
    refine Prod.ext (funext fun α => ?_) rfl
    have aux_sym_6589 : (p.2.2 α + (((D α).val : ℕ) : ZMod N)).val = (p.2.2 α).val + (D α).val := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) (hw α)),
        Nat.mod_eq_of_lt (hw α)]
    simp only [act, h_step_36240, zmodFinsetDef_5, zmodDef_292, finsetDef_400, aux_sym_6589]
    push_cast
    ring
  set x : ℝ := ((κ * (m + 1) : ℕ) : ℝ) with hx
  set τ : ℝ := ((κ * (m + 1) * N₁ : ℕ) : ℝ) / N with hτ
  set S : ℝ := ∑ α : AuxStruct196 κ m, Real.log (Q α.2) with h_step_38171
  have aux_sym_6804 : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h_step_41466 : (0 : ℝ) < sc.T := by have := sc.aux_sym_5686; linarith
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have aux_sym_8098 : x ≤ 2 * Θ ^ 2 := by
    have hκ := hS.fld_2473
    have h_step_37784 : (m : ℝ) ≤ r := Nat.cast_le.mpr hS.fld_1062
    have hr := hS.r_le
    have hΘ := hS.aux_sym_1209
    have h_step_18868 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    rw [hx]
    push_cast
    nlinarith
  have h_step_31128 : 0 ≤ τ := by positivity
  have h_step_2274 : τ ≤ x * (sc.T ^ 10)⁻¹ := by
    have h_step_53901 : (0 : ℝ) < sc.T ^ 10 := pow_pos h_step_41466 10
    rw [hτ, div_le_iff₀ aux_sym_6804]
    have e1 : ((κ * (m + 1) * N₁ : ℕ) : ℝ) = x * N₁ := by rw [hx]; push_cast; ring
    rw [e1]
    have h2 : (N₁ : ℝ) ≤ (sc.T ^ 10)⁻¹ * N := by
      rw [inv_mul_eq_div, le_div_iff₀ h_step_53901]; exact hN₁
    calc x * N₁ ≤ x * ((sc.T ^ 10)⁻¹ * N) := mul_le_mul_of_nonneg_left h2 hx0
      _ = x * (sc.T ^ 10)⁻¹ * N := by ring
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have h_step_15048 : S ≤ x * sc.T ^ (1 / 1000 : ℝ) := by
    have hr0 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_step_41466.le _
    calc S ≤ ∑ _α : AuxStruct196 κ m, sc.T ^ (1 / 1000 : ℝ) :=
          Finset.sum_le_sum fun α _ => le_trans (h_step_49029 α.2) (by linarith)
      _ = x * sc.T ^ (1 / 1000 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hx]
          simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨h_step_14262, hτ1, h_step_27145⟩ := aux_le_lem_4966 hE.aux_sym_4140 hS.aux_sym_1209 (by simpa using hS.fld_748) hx0 aux_sym_8098 h_step_31128 h_step_2274 hS0 h_step_15048
  have hM : AuxNs207.AuxNs462 hat S 8 (aux_sym_7357.aux_decl_302 sc 1 * √x) := by
    have hσ : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      simpa [AuxStruct196, Fintype.card_prod, Fintype.card_fin, hx] using h_step_14262
    have h := aux_sym_7357.card_of_log_nnreal_lem_13 hE.aux_sym_4140 hσ (fun α => le_trans (h_step_49029 α.2) (by
      have := Real.rpow_nonneg h_step_41466.le (1 / 1000 : ℝ); linarith)) J (le_refl S)
    have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) = x := by simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin, hx]
    rw [hcard] at h
    exact AuxNs207.aux_lem_29905 of_finset_lem_362 h
  have h_step_40890 : ((Finset.univ.filter fun p : (aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N) × (AuxStruct196 κ m → ZMod N₁) =>
      act p.1 p.2 ≠ h_step_36240 p.1 p.2).card : ℝ) ≤
        τ * (Fintype.card (aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N) * Fintype.card (AuxStruct196 κ m → ZMod N₁)) := by
    refine le_trans ?_ (aux_sym_10207.AuxNs3517.zmod_finset_le_lem_5 𝓔)
    refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    by_contra hn
    push Not at hn
    exact hp (hoff p.1 p.2 hn)
  have hB := AuxNs207.of_finset_card_lem_15 hA hbij h_step_31128 hτ1 (by convert h_step_40890) hM
  have hC : Le act (AuxNs207.nnreal_aux 1 Prod.fst (AuxNs207.aux_sym_256 : AuxStruct302 w (aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N)))
      (AuxNs207.nnreal_aux 1 id (AuxNs207.aux_sym_256 : AuxStruct302 w (AuxStruct196 κ m → ZMod N₁))) 0 :=
    AuxNs207.of_nnreal_lem_229 hbij 1 Prod.fst id (fun D B α => B α - (((D α).val : ℕ) : ZMod (Q α.2)))
      (fun D B B' h => funext fun α => by simpa using congrFun h α) (fun _ _ => rfl)
  have hD := AuxNs207.aux_lem_398 hB hC
  have hE : Le act (AuxNs207.nnreal_aux 1 Prod.fst hat) (AuxNs207.nnreal_aux 1 id (AuxNs207.aux_sym_256 : AuxStruct302 w (AuxStruct196 κ m → ZMod N₁)))
      (0 + aux_sym_7357.aux_decl_302 sc 1 * √x + 8 * aux_sym_406 τ S + 0) := by
    refine aux_lem_9749 (fun X => ?_) (fun X => ?_) hD
    · simp only [AuxNs207.add, AuxStruct302.auxDef_12680, AuxNs207.nnreal_aux, AuxNs207.aux_sym_256, aux_sym_10020.aux_sym_3680]
    · simp only [AuxNs207.add, AuxStruct302.auxDef_12680, AuxNs207.nnreal_aux, AuxNs207.aux_sym_256, aux_sym_10020.aux_sym_3680]
  have hF := AuxNs207.aux_lem_17874 hE (Equiv.prodComm (aux_sym_8954 𝓔 N) (aux_sym_2880 (κ := κ) Q))
  have hG := AuxNs207.aux_lem_14883 (h_step_36240 := fun x D => zmodFinsetDef_5 x D) (fun D => bijective_of_zmod_lem D) (fun p d => rfl) hF
  refine AuxNs207.aux_lem_29511 (aux_lem_9749 (fun X => aux_eq_lem_13906 _ X) (fun _ => rfl) hG) ?_
  linarith
