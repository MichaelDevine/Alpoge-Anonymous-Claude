module

public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Finset.ExpLogNnrealLe10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs3143

open aux_sym_9833 aux_sym_4249 aux_sym_10207.AuxNs207

theorem of_zmod_lem_189 {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
    (ξ : AuxStruct302 w (∀ α, ZMod (Q α))) (y : AuxStruct302 w (∀ α, ZMod (q α))) : Le zmodDef_292 ξ y 0 := by
  refine ⟨fun d => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩,
    fun A X _ => ?_⟩
  have hA : (fun o => zmodDef_292 (A o) (X o)) = A := funext fun o => Subsingleton.elim _ _
  rw [hA, dist_self]

theorem aux_lem_19429 {r : ℕ} {k₀ k₁ : ℤ} {ω P : aux_sym_2427} (hr : 1 ≤ r) (hP : P.AuxNs149 r k₀ k₁)
    (hs : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hle : ∀ j k, ω j k ≤ P j k) :
    ω.AuxNs149 r k₀ k₁ := by
  obtain ⟨_, h1, h2, h3⟩ := hP
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => (hle j k).trans (h1 j k),
    fun j k hj => le_antisymm ((hle j k).trans (h2 j k hj).le) (by positivity), fun j k aux_sym_8036 => h3 j k ?_⟩
  · have h := hs j k
    have h0 : (0 : ℝ) ≤ ω j k := (ω j k).2
    have key : ((ω (j + 1) k : ℝ≥0) : ℝ) ≤ ω j k := by
      by_contra hlt
      push_neg at hlt
      nlinarith [mul_pos (by linarith : (0 : ℝ) < r) (sub_pos.mpr hlt)]
    exact_mod_cast key
  · intro hz
    apply aux_sym_8036
    exact le_antisymm (hz ▸ hle j k) (by positivity)

theorem aux_lem_21213 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y : AuxStruct302 w Γ} {R o o' : ℝ} (h : AuxNs5581 y R o)
    (ho : o ≤ o') : AuxNs5581 y R o' := fun X hX => (h X hX).imp fun _ hu => ⟨hu.1, hu.2.trans ho⟩

theorem aux_le_lem_3757 {sc : AuxStruct286} (hT : 1 ≤ sc.T) {k k' : ℕ} (hk : k ≤ k') : aux_sym_7357.aux_decl_302 sc k ≤ aux_sym_7357.aux_decl_302 sc k' := by
  unfold aux_sym_7357.aux_decl_302
  apply Real.rpow_le_rpow_of_exponent_le hT
  have : ((1 / 3 : ℝ)) ^ k' ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  linarith

theorem aux_le_lem_3070 {sc : AuxStruct286} (hT : 1 ≤ sc.T) : sc.T⁻¹ ≤ aux_sym_7357.aux_decl_302 sc 7 := by
  unfold aux_sym_7357.aux_decl_302
  rw [← Real.rpow_neg_one]
  apply Real.rpow_le_rpow_of_exponent_le hT
  norm_num

theorem aux_lem_11142 {c : ℕ} {Θ : ℝ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {z lo U h_step_38513 US zc δ δ₁ o e Λ : ℝ}
    (hR : AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc δ δ₁ o e Λ) :
    AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 :=
  ⟨hR.env, hR.fld_2346, hR.aux_sym_7790, hR.aux_sym_4968, hR.fld_472, hR.r_le, hR.aux_sym_8401, hR.fld_746, hR.fld_1666,
    hR.log_fld_14, hR.fld_2164, hR.aux_sym_9825, hR.aux_sym_1510, hR.log_fld_60, hR.card_le, hR.fld_2373, le_rfl, le_rfl, le_rfl,
    le_rfl, le_rfl⟩


theorem aux_lem_29263 {s δ e1 aux_sym_6595 aux_sym_8197 h_step_33036 κ u v h_step_27402 aux_sym_10513 o h_step_27043 h_step_2373 C1 : ℝ} (hs : 1 ≤ s) (hδ : 0 ≤ δ)
    (he1 : 0 ≤ e1) (h_step_38886 : e1 ≤ h_step_33036) (h_step_18935 : 0 ≤ aux_sym_6595) (h_step_28215 : aux_sym_6595 ≤ h_step_33036) (h_step_24773 : 0 ≤ aux_sym_8197) (h_step_15564 : aux_sym_8197 ≤ h_step_33036)
    (hκ : κ ≤ 2 * h_step_33036) (hu : u ≤ h_step_33036) (aux_sym_10642 : 0 ≤ v) (aux_sym_6589 : v ≤ h_step_33036) (h_step_49168 : 0 ≤ h_step_27402) (hrx : 0 ≤ aux_sym_10513) (ho : 0 ≤ o)
    (hδr : 0 ≤ h_step_27043) (aux_sym_9197 : 0 ≤ C1) :
    δ * s + e1 * s + 8 * κ + aux_sym_6595 + 20 * (aux_sym_8197 + C1 * (aux_sym_10513 * o + h_step_27043)) + u
        + 2 * ((h_step_2373 * h_step_33036 + h_step_2373 * h_step_27402) * s + h_step_2373 * h_step_33036 + h_step_2373 * v) ≤
      (δ + (100 + 10 * |h_step_2373| + 20 * C1) * h_step_33036 + (100 + 10 * |h_step_2373| + 20 * C1) * h_step_27402
        + (100 + 10 * |h_step_2373| + 20 * C1) * aux_sym_10513 * o + (100 + 10 * |h_step_2373| + 20 * C1) * h_step_27043 - 2 * e1) * s := by
  have hs0 : 0 ≤ s := by linarith
  have h_step_40939 : 0 ≤ h_step_33036 := he1.trans h_step_38886
  have hA := abs_nonneg h_step_2373
  have h_step_19932 := le_abs_self h_step_2373
  have up : ∀ x : ℝ, 0 ≤ x → x ≤ x * s := fun x hx => le_mul_of_one_le_right hx hs
  have f1 : h_step_2373 * h_step_33036 * s ≤ |h_step_2373| * h_step_33036 * s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_19932 h_step_40939) hs0
  have f2 : h_step_2373 * h_step_27402 * s ≤ |h_step_2373| * h_step_27402 * s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_19932 h_step_49168) hs0
  have aux_sym_2616 : h_step_2373 * h_step_33036 ≤ |h_step_2373| * h_step_33036 * s :=
    (mul_le_mul_of_nonneg_right h_step_19932 h_step_40939).trans (up _ (mul_nonneg hA h_step_40939))
  have aux_sym_9157 : h_step_2373 * v ≤ |h_step_2373| * h_step_33036 * s :=
    ((mul_le_mul_of_nonneg_right h_step_19932 aux_sym_10642).trans (mul_le_mul_of_nonneg_left aux_sym_6589 hA)).trans (up _ (mul_nonneg hA h_step_40939))
  have aux_sym_3991 : h_step_33036 ≤ h_step_33036 * s := up _ h_step_40939
  have aux_sym_2362 : C1 * aux_sym_10513 * o ≤ C1 * aux_sym_10513 * o * s := up _ (mul_nonneg (mul_nonneg aux_sym_9197 hrx) ho)
  have aux_sym_6272 : C1 * h_step_27043 ≤ C1 * h_step_27043 * s := up _ (mul_nonneg aux_sym_9197 hδr)
  have aux_sym_1203 : e1 * s ≤ h_step_33036 * s := mul_le_mul_of_nonneg_right h_step_38886 hs0
  have g1 : 0 ≤ C1 * h_step_33036 * s := mul_nonneg (mul_nonneg aux_sym_9197 h_step_40939) hs0
  have g2 : 0 ≤ |h_step_2373| * h_step_33036 * s := mul_nonneg (mul_nonneg hA h_step_40939) hs0
  have aux_sym_8244 : 0 ≤ h_step_27402 * s := mul_nonneg h_step_49168 hs0
  have aux_sym_10718 : 0 ≤ |h_step_2373| * h_step_27402 * s := mul_nonneg (mul_nonneg hA h_step_49168) hs0
  have aux_sym_1654 : 0 ≤ C1 * h_step_27402 * s := mul_nonneg (mul_nonneg aux_sym_9197 h_step_49168) hs0
  have aux_sym_4651 : 0 ≤ aux_sym_10513 * o * s := mul_nonneg (mul_nonneg hrx ho) hs0
  have aux_sym_421 : 0 ≤ |h_step_2373| * aux_sym_10513 * o * s := mul_nonneg (mul_nonneg (mul_nonneg hA hrx) ho) hs0
  have aux_sym_9160 : 0 ≤ h_step_27043 * s := mul_nonneg hδr hs0
  have aux_sym_712 : 0 ≤ |h_step_2373| * h_step_27043 * s := mul_nonneg (mul_nonneg hA hδr) hs0
  have aux_sym_8560 : 0 ≤ h_step_33036 * s := mul_nonneg h_step_40939 hs0
  nlinarith only [f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, aux_sym_6272, aux_sym_1203, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, aux_sym_4651, aux_sym_421, aux_sym_9160, aux_sym_712, aux_sym_8560, h_step_28215, h_step_15564, hκ, hu, hδ]

end aux_sym_10207.AuxNs200.AuxNs3143
