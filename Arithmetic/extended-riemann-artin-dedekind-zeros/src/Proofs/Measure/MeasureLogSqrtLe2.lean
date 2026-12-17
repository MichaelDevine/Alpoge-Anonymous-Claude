module

public import Proofs.Measure.MeasureExpLog5
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.General.LogNnrealDefs4
public import Proofs.Measure.MeasureExpNnrealLt
public import Proofs.General.ExpLogNnrealLe7
public import Proofs.ZMod.ZmodLogSqrtEq
public import Proofs.Matrix.MatrixAlgHomZmodLe2
public import Proofs.Metric.ZmodDistLogEq4
public import Proofs.General.LogSqrtNnrealLe9
public import Proofs.Metric.DistNnrealFinset13
public import Proofs.General.ExpLogNnreal4
public import Proofs.General.SqrtNnrealLe2
public import Proofs.General.Nnreal40
public import Proofs.Measure.MeasureZmodLog10
public import Proofs.Measure.MeasureDistNnreal2
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem log_sqrt_le_lem_15 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : aux_sym_6449 Pl h_step_43816 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.aux_sym_4055 a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R' : ℕ} {o' δ : ℝ}
    (hH : AuxNs327 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    aux_sym_6649 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → aux_decl_575 a ν Hn wi → (∀ α, Real.log (q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    ∀ y : AuxStruct302 w (Box q), (∀ v, AuxNs5581 (e.auxDef_15 (ν v) y) (R' / t) o') →
      aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (auxDef_10359 A f)) y lo U δ →
        aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_75 e h η lam A f)) (e.nnrealDef_8 hH.inj wi t R' hH.aux_sym_1605 y) lo
          (U - Real.log Hn - 20 * Real.log sc.T) (δ + 100 * o' + 2 * o₁ sc + 100 / t + Θ * Real.sqrt η) := by
  obtain ⟨c₁, h_step_50477⟩ := MatrixAlgHomNs.sqrt_nnreal_le_lem
  obtain ⟨c₂, h_step_73⟩ := ZmodDistNs7.log_sqrt_ne_zero_lem
  refine ⟨2 * (c₁ + c₂) + 10, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_step_43816 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R' o' δ hH hE htc h_step_22233 hS
    aux_sym_2202 hqz h_step_12873 hlo hUT h_step_51167 y aux_sym_9320 hab
  classical
  haveI : Fintype h_step_43816 := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  intro Q' _ hQ' h_step_3053 J'
  rcases isEmpty_or_nonempty σ with h_step_44511 | h_step_20038
  · have h0 := NnrealNs2.aux_lem_2041 (w := w) (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302)
      (e.nnrealDef_8 hH.inj wi t R' hH.aux_sym_1605 y)
    rw [Fintype.card_eq_zero, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    exact h0
  have hT : aux_sym_7357.auxDef_12108 sc := hE.aux_sym_4140
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_26114 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hE.aux_sym_2731
  have h_step_2772 : (3 : ℝ) ≤ sc.lo := by
    have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans hE.aux_sym_10381
    have h_step_36435 : (3 : ℝ) ≤ h * sc.T := by nlinarith [sc.aux_sym_5686]
    exact h_step_36435.trans ((le_self_pow₀ (by linarith) (by omega)).trans hE.aux_sym_4805)
  obtain ⟨h_step_20940, h_step_45810, -, -, -, -⟩ := ExpLogNs11.le_of_nnreal_lem_96 (c' := c₁) (by omega) hE htc hH.aux_sym_3801
  obtain ⟨-, -, h_step_42910, he₂, h_step_6817, aux_sym_799⟩ := ExpLogNs11.le_of_nnreal_lem_96 (c' := c₂) (by omega) hE htc hH.aux_sym_3801
  have aux_sym_9449 : 0 < t := hH.aux_sym_2130
  have aux_sym_6142 : 0 < k := by have := hH.aux_sym_4204; omega
  have h_step_38948 : 1 ≤ Hn := by
    have h1 := hH.nodes ⟨0, aux_sym_6142⟩
    exact le_trans (by exact_mod_cast h1.1) h1.2
  obtain ⟨Q₀, h_step_48101, h_step_7404, h_step_16128, h_step_31179, h_step_20019, h_step_18987, h_step_38207, h_step_25155⟩ :=
    ExpLogNs30.log_le_lem_85 hH.aux_sym_1605 hH.aux_sym_3161 h_step_38948 aux_sym_10464 h_step_51167 Q' hQ' h_step_3053
  have h_step_51077 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [(h_step_20019 α).2]
  have h_step_14738 : ∀ α, Real.log (e.aux_sym_4055 a Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [(h_step_38207 α).2]
  have J₀ : ∀ α, w.AuxNs3805 sc (Q₀ α) (aux_sym_9581 h η (auxDef_10359 A f) α) := fun α =>
    Classical.choice ((hS _ (hH.ok α)).1 (Q₀ α) (h_step_20019 α).1 (by linarith [(h_step_20019 α).2]))
  have J₀' : ∀ α, w.AuxNs3805 sc (e.aux_sym_4055 a Q₀ α) (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) α) := fun α =>
    Classical.choice ((hS _ (of_nnreal_lem_446 hH α)).1 (e.aux_sym_4055 a Q₀ α) (h_step_38207 α).1 (by linarith [(h_step_38207 α).2]))
  have h_step_42737 : ∀ π, w.AuxNs3805 sc (Q₀ (e.lo π)) (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) (e.lo π)) := fun π =>
    Classical.choice ((hS _ (of_nnreal_lem_446 hH (e.lo π))).1 (Q₀ (e.lo π)) (h_step_20019 (e.lo π)).1
      (by linarith [(h_step_20019 (e.lo π)).2]))
  have h0 := hab Q₀ h_step_31179 h_step_20019 J₀
  have h_step_52292 : ∀ v π, ν v * (q (e.lo π) : ℤ) ≤ q (e.up π) := by
    intro v π
    have h1 := (hH.nodes v).2
    have h2 := hH.aux_sym_10411 π
    have h3 := hH.aux_sym_1946
    have aux_sym_2439 : (0 : ℝ) ≤ q (e.lo π) := by positivity
    have h5 : (ν v : ℝ) * q (e.lo π) ≤ Hn * q (e.lo π) := mul_le_mul_of_nonneg_right h1 aux_sym_2439
    have aux_sym_10106 : 0 ≤ Hn * q (e.lo π) * (J - 1) :=
      mul_nonneg (mul_nonneg (by linarith) aux_sym_2439) (by linarith)
    have h4 : (ν v : ℝ) * q (e.lo π) ≤ q (e.up π) := by linarith
    exact_mod_cast h4
  have h_step_12390 : ∀ v, 0 ≤ ν v := fun v => le_trans zero_le_one (hH.nodes v).1
  have h_step_52844 := fun v => AuxNs5084.sqrt_card_of_log_lem_8 hT h_step_26114 (h_step_12390 v) (h_step_52292 v) h_step_31179 h_step_51077 J₀ y h0 (e := e)
  have hcp : auxDef_4804 ν ((a : ℤ) * wi + 1, (a : ℤ)) :=
    ⟨Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩, fun v aux_sym_6589 => aux_sym_2202.2.2 v (by
      have h5 : (a : ℤ) * wi + 1 - ν v * a = 0 := aux_sym_6589
      linear_combination h5)⟩
  set aux_sym_7489 : ℕ := ⌈(Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4)⌉₊ with h_step_7769
  have h_step_21433 : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ aux_sym_7489 := Nat.le_ceil _
  have h_step_41509 : 0 ≤ sc.G := by linarith [sc.aux_sym_5686, sc.aux_sym_10381]
  have h_step_5924 : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ aux_sym_7489 := by
    refine le_trans ?_ h_step_21433
    have h_step_47576 : (0 : ℝ) ≤ t := t.2
    have aux_sym_7333 : (0 : ℝ) ≤ Fintype.card σ := by positivity
    apply mul_le_mul_of_nonneg_left _ aux_sym_7333
    nlinarith
  have h_step_25907 := of_nnreal_lem_162 hH.inj hcp aux_sym_6142 aux_sym_9449 (R := aux_sym_7489) (R' := R') h_step_52844
    (fun v => fun X hX => (DistNnrealNs2.card_of_nnreal_lem_5 J₀ _ (e.aux_lem_9120 (ν v)) aux_sym_9449 h_step_5924 X hX).imp
      fun u hu => ⟨hu.1, hu.2.trans (le_max_right _ _)⟩)
    (fun v => fun X hX => (aux_sym_9320 v X hX).imp fun u hu => ⟨hu.1, hu.2.trans (le_max_left o' _)⟩)
  have h_step_47806 : ∀ i, aux_sym_9581 h η (nnrealDef_75 e h η lam A f) (e (Sum.inr i)) =
      aux_sym_9581 h η (auxDef_10359 A f) (e (Sum.inr i)) := by
    intro i
    show (nnrealDef_75 e h η lam A f (e (Sum.inr i))).aux_sym_3831 h η = (auxDef_10359 A f (e (Sum.inr i))).aux_sym_3831 h η
    congr 1
    funext j k
    simp only [nnrealDef_75, aux_sym_6449.nnrealDef_46, Equiv.symm_apply_apply]
  have h_step_42453 := h_step_73 e h_step_16128 hH.aux_sym_3161 hT h_step_26114 hH.inj hH.aux_sym_4204 (hH.aux_sym_5500.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))) hH.nodes wi aux_sym_2202.1 aux_sym_2202.2.1 aux_sym_2202.2.2 hH.log_fld_39
    h_step_25155 t aux_sym_799 h_step_42910 aux_sym_7489 h_step_21433 h_step_47806 J₀ J₀' h_step_42737 (Θ * Real.sqrt η / 2)
    (h_step_50477 hH h_step_20940 h_step_22233 h_step_45810 aux_sym_2202) he₂
  have aux_sym_9549 := AuxNs6233.sqrt_card_of_log_lem_3 hH.aux_sym_1605 h_step_16128 hH.aux_sym_3161 hT h_step_2772 h_step_26114 aux_sym_2202.1 aux_sym_2202.2.1 h_step_38948 hH.aux_sym_10411 hH.aux_sym_1946 h_step_25155 h_step_31179 h_step_51077 h_step_14738
    hH.inj aux_sym_799 aux_sym_7489 R' J₀ J₀' h_step_42737 _ h_step_25907 h_step_42453
  have h_step_52482 : (0 : ℝ) < Real.sqrt (Fintype.card σ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have h_step_44346 := aux_lem_29511 aux_sym_9549 (div_mul_cancel₀ _ h_step_52482.ne').ge
  have hq4 : ∀ α, (e.aux_sym_4055 a q α : ℝ) * sc.T ^ 4 ≤ Q' α := fun α => by
    have aux_sym_10106 := hQ' α
    have h7 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    have h_step_21241 : (0 : ℝ) ≤ e.aux_sym_4055 a q α := by positivity
    nlinarith
  have hfin := aux_sym_7357.aux_lem_32676 hT h_step_26114 (e.nnrealDef_8 hH.inj wi t R' hH.aux_sym_1605 y) h_step_14738 J₀' h_step_44346 hq4 h_step_18987 J'
  have h_step_31127 : 2 * Fintype.card Pl ≤ Fintype.card σ := by
    have h_step_256 := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h_step_256
    omega
  refine aux_lem_29511 hfin (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hx : 0 ≤ Θ * Real.sqrt η := mul_nonneg (le_trans h_step_8625 hE.aux_sym_10458) (Real.sqrt_nonneg _)
  have ho' : 0 ≤ o' := by
    obtain ⟨E, -, -, h_step_50981, -⟩ := aux_lem_31689 (Box q) ∅
    obtain ⟨u, -, hu⟩ := aux_sym_9320 ⟨0, aux_sym_6142⟩ E h_step_50981
    exact le_trans dist_nonneg hu
  exact SqrtNnrealNs2.aux_sym_3816 hT (Fintype.card_pos) h_step_31127 h_step_26114 h_step_6817 ho' hx

end aux_sym_10207.aux_sym_5838
