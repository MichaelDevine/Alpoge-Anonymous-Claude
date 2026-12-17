module

public import Proofs.Measure.MeasureDistLogLe12
public import Proofs.Measure.MeasureExpLog5
public import Proofs.General.LogNnrealDefs4
public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodExpLe3
public import Proofs.Measure.MeasureNnreal3
public import Proofs.ZMod.ZmodLogSqrtInjective
public import Proofs.Measure.MeasureZmodLogEqZero
public import Proofs.Measure.MeasureDistExp
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Measure.MeasureExpNnrealLt
public import Proofs.Measure.MeasureNnreal4
public import Proofs.Measure.MeasureMatrixDetEq10
public import Proofs.Measure.MeasureNnrealFinset6
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasurePolyMatrixEq14
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFilterDistLe23
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.MeasureZmodNs31

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.aux_sym_5838

theorem sqrt_le_lem_34 (x : ℝ) : x ≤ Real.sqrt x ^ 2 := by
  rcases le_or_gt 0 x with h | h
  · rw [Real.sq_sqrt h]
  · rw [Real.sqrt_eq_zero'.mpr h.le]
    nlinarith

theorem sqrt_le_lem {x z r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (h : x ^ 2 ≤ z + r ^ 2) :
    x ≤ Real.sqrt z + r := by
  have h0 := Real.sqrt_nonneg z
  have h1 := sqrt_le_lem_34 z
  rw [← Real.sqrt_sq hx, ← Real.sqrt_sq (add_nonneg h0 hr)]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg h0 hr])

theorem sqrt_le_lem_65 {x y r : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r) (h : x ≤ y ^ 2 + r ^ 2) :
    Real.sqrt x ≤ y + r := by
  rw [← Real.sqrt_sq (add_nonneg hy hr)]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hy hr])

theorem dist_le_lem_198 {w : aux_sym_9833.AuxNs1686} (x y : w.A.M.F) : aux_sym_2804 x ≤ aux_sym_2804 y + dist x y := by
  show dist x 0 ≤ dist y 0 + dist x y
  linarith [dist_triangle x y 0, dist_comm x y]

theorem aux_lem_21213 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y : AuxStruct302 w Γ} {R o o' : ℝ} (h : AuxNs5581 y R o)
    (ho : o ≤ o') : AuxNs5581 y R o' := fun X hX => by
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu, hd.trans ho⟩

theorem card_sum_le_of_zmod_lem_9 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ]
    {aux_sym_9049 : σ → ℕ} [∀ α, NeZero (aux_sym_9049 α)] {p' : σ → ℕ → ℝ → ℝ≥0} {ζ : ∀ α, ZmodDistLogStruct2 w sc (aux_sym_9049 α) (p' α)}
    (hζ : ∀ α, ZmodNnrealStruct (ζ α)) {E : aux_sym_1797 → ∀ α, ZMod (aux_sym_9049 α)} (hE : AuxNs2909 E) :
    |aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y E) ^ 2 - ∑ α, integralNnrealFinsetDef sc.n (p' α) (p' α)| ≤
      Fintype.card σ * (1 / sc.T) := by
  have hDs := (aux_iff_lem_1763 (E := fun α o => E o α)).1 hE
  have mZ : ∀ α, (ζ α).Y (fun o => E o α) ∈ auxDef_11741 w.A (fun o => E o α) :=
    fun α => ⟨(ζ α).toAuxStruct302.fix _ (hDs.1 α), (ζ α).toAuxStruct302.mean _ (hDs.1 α)⟩
  have hZ2 : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y E) ^ 2 = ∑ α, aux_sym_2804 ((ζ α).Y fun o => E o α) ^ 2 := by
    rw [← aux_sym_2604]
    simp only [← aux_sym_2604]
    exact aux_sym_7504.finset_sum_eq_lem_75 hDs.2 mZ mZ
  rw [hZ2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun α _ => (hζ α).aux_sym_9005 _ (hDs.1 α)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem aux_le_lem_3902 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : aux_sym_6449 Pl h_step_43816 σ) {a : ℕ} (ha : a ≤ 2) (q : σ → ℕ) (α : σ) : e.aux_sym_4055 a q α ≤ 2 * q α := by
  unfold aux_sym_6449.aux_sym_4055
  split
  · split_ifs
    · exact Nat.mul_le_mul_right _ ha
    · exact (Nat.div_le_self _ _).trans (by omega)
  · omega

theorem card_le_lem_106 {σ Pl h_step_43816 : Type} [Fintype σ] [Fintype Pl] (e : aux_sym_6449 Pl h_step_43816 σ) :
    2 * (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
  have h := Fintype.card_le_of_injective (fun p : Pl × Fin 2 => e (Sum.inl p))
    (fun p p' h => Sum.inl_injective (e.injective h))
  rw [Fintype.card_prod, Fintype.card_fin] at h
  have h' : 2 * Fintype.card Pl ≤ Fintype.card σ := by omega
  exact_mod_cast h'

theorem aux_le_lem_335 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) : 100 * sc.T ^ (-(1 / 2 : ℝ)) ≤ o₁ sc := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_44833 : (10 : ℝ) ^ 8 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_step_40367 : (100 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have h' : ((10 : ℝ) ^ 8) ^ (1 / 4 : ℝ) = 100 := by
      rw [show ((10 : ℝ) ^ 8) = (100 : ℝ) ^ ((4 : ℕ) : ℝ) by rw [Real.rpow_natCast]; norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h']
    exact Real.rpow_le_rpow (by positivity) h_step_44833 (by norm_num)
  have hsplit : sc.T ^ (-(1 / 4 : ℝ)) = sc.T ^ (1 / 4 : ℝ) * sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add aux_sym_4786]
    norm_num
  have aux_sym_4200 : sc.T ^ (-(1 / 4 : ℝ)) ≤ o₁ sc := by
    unfold o₁ aux_sym_7357.aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hpos : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by positivity
  nlinarith

theorem sqrt_le_of_log_lem_2 {J ϖ : ℝ} (aux_sym_5952 : 4 ≤ J) (hϖ : ϖ ^ 2 = 10 * Real.log J / J) (h_step_47700 : 0 ≤ ϖ) :
    ϖ ≤ 2 * Real.sqrt ϖ := by
  have hl := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < J)
  have h1 : ϖ ^ 2 ≤ 10 := by
    rw [hϖ, div_le_iff₀ (by linarith)]
    nlinarith
  have h4 : ϖ ≤ 4 := by nlinarith
  have hs := Real.sq_sqrt h_step_47700
  have hs0 := Real.sqrt_nonneg ϖ
  have aux_sym_4074 : Real.sqrt ϖ ≤ 2 := by nlinarith
  nlinarith

theorem sqrt_le_lem_88 {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  have h1 : 1 ≤ Real.sqrt x := by rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hx
  calc Real.sqrt x = Real.sqrt x * 1 := (mul_one _).symm
    _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = x := Real.mul_self_sqrt (by linarith)

theorem sqrt_card_le_of_dist_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {σ Pl h_step_43816 : Type} [Fintype σ]
    [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : aux_sym_6449 Pl h_step_43816 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    {D R o ε h_step_27043 : ℝ} (hH : AuxNs327 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (ht : sc.T ≤ (t : ℝ))
    (h_step_47676 : (1 : ℝ) ≤ Fintype.card σ) (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hδr : h_step_27043 ≤ (sc.T)⁻¹)
    (s : AuxStruct23 w sc h η (auxDef_10359 A f) q D R o ε) (X₀ : aux_sym_1797 → Box q) (h_step_36059 : AuxNs2909 X₀) (aux_sym_9820 : Fin k → w.A.M.F)
    (h_step_43703 : ∀ v, dist (aux_sym_9820 v) (t • (e.auxDef_15 (ν v) s.y).Y X₀) ≤ t * (o + 3 * h_step_27043) + 4) (v : Fin k) :
    aux_sym_2804 (aux_sym_9820 v) ≤ t * (Real.sqrt (AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (auxDef_10359 A f))) +
      (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)) := by
  have hT : aux_sym_7357.auxDef_12108 sc := hH.aux_sym_4140
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9449 : (0 : ℝ) < t := by linarith
  have h_step_35520 : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt h_step_47676
  have h_step_13022 : Real.sqrt (Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt (by positivity)
  set s2 : ℝ := sc.T ^ (-(1 / 2 : ℝ)) with aux_sym_4074
  have h_step_46333 : 0 ≤ s2 := by positivity
  have h_step_10190 : s2 ^ 2 = sc.T⁻¹ := by
    rw [aux_sym_4074, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num [Real.rpow_neg_one]
  have h_step_40367 : 100 * s2 ≤ o₁ sc := aux_le_lem_335 hT
  have h_step_25750 : 0 ≤ o₁ sc := by unfold o₁ aux_sym_7357.aux_decl_302; positivity
  have habs : 300 * sc.T⁻¹ ≤ o₁ sc := aux_le_lem_780 hT le_rfl
  have h_step_7440 : (t : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ aux_sym_4786 ht
  have h_step_36891 : (t : ℝ) * (t : ℝ)⁻¹ = 1 := mul_inv_cancel₀ aux_sym_9449.ne'
  have h_step_42134 : Real.sqrt (Fintype.card Pl : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) :=
    Real.sqrt_le_sqrt (by linarith [card_le_lem_106 e, (Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)])
  have h_step_27875 : AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (auxDef_10359 A f)) =
      ∑ α, integralNnrealFinsetDef sc.n ((auxDef_10359 A f α).aux_sym_3831 h η) ((auxDef_10359 A f α).aux_sym_3831 h η) := rfl
  have h_step_17778 : ∀ X : aux_sym_1797 → Box q, AuxNs2909 X → aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302).Y X) ≤
      Real.sqrt (AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (auxDef_10359 A f))) + Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    intro X hX
    have h1 := (abs_le.1 (MeasureZmodNs31.card_sum_le_of_zmod_lem_9 s.good hX)).2
    apply MeasureZmodNs31.sqrt_le_lem (aux_sym_6881 _) (by positivity)
    rw [mul_pow, h_step_13022, h_step_10190, h_step_27875]
    have : (Fintype.card σ : ℝ) * (1 / sc.T) = Fintype.card σ * sc.T⁻¹ := by ring
    linarith
  have hX' : AuxNs2909 fun o => e.aux_sym_4519 (ν v) (X₀ o) := aux_lem_24513 (e.aux_lem_9120 (ν v)) X₀ h_step_36059
  have h_step_39879 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun o => e.aux_sym_6877 (ν v) (X₀ o)) ≤
      Real.sqrt (Fintype.card Pl : ℝ) * ϖ := by
    have h_step_46249 : Loc (fun o => e.aux_sym_6877 (ν v) (X₀ o)) := h_step_36059.1.comp (e.aux_sym_6877 (ν v))
    have hsq := aux_eq_lem_12804 (W := w.A.toAuxStruct53) h_step_46249
    have aux_sym_10642 : (0 : ℤ) ≤ ν v := by have := (hH.nodes v).1; omega
    have h_step_47210 := e.log_card_le_lem_58 aux_sym_10642 (hH.nodes v).2 hH.aux_sym_1946 X₀ h_step_36059 hH.aux_sym_10411
    rw [← hH.log_fld_52] at h_step_47210
    have h0 := aux_sym_6881 (aux_sym_9505 w.A.toAuxStruct53 fun o => e.aux_sym_6877 (ν v) (X₀ o))
    rw [← Real.sqrt_sq h0, ← Real.sqrt_sq hH.fld_717, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [hsq]
    exact h_step_47210
  have hL : aux_sym_2804 ((e.auxDef_15 (ν v) s.y).Y X₀) ≤
      aux_sym_2804 (s.y.Y fun o => e.aux_sym_4519 (ν v) (X₀ o)) + Real.sqrt (Fintype.card Pl : ℝ) * ϖ := by
    change aux_sym_2804 (s.y.Y (fun o => e.aux_sym_4519 (ν v) (X₀ o)) ⊞₂
      (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => e.aux_sym_6877 (ν v) (X₀ o)) ≤ _
    refine (AuxNs4126.aux_le_lem_3726 _ _).trans ?_
    rw [aux_eq_lem_14871]
    simp only [NNReal.coe_one, one_mul]
    linarith
  have hN := MeasureZmodNs31.dist_le_lem_198 (s.y.Y fun o => e.aux_sym_4519 (ν v) (X₀ o))
    ((AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302).Y fun o => e.aux_sym_4519 (ν v) (X₀ o))
  have h_step_42453 := s.aux_sym_3679 _ hX'
  have hpi := h_step_17778 _ hX'
  have hz := MeasureZmodNs31.dist_le_lem_198 (aux_sym_9820 v) (t • (e.auxDef_15 (ν v) s.y).Y X₀)
  rw [aux_eq_lem_14871] at hz
  have h_step_51359 := h_step_43703 v
  have h_step_7292 := aux_sym_6881 ((e.auxDef_15 (ν v) s.y).Y X₀)
  have hbound : aux_sym_2804 ((e.auxDef_15 (ν v) s.y).Y X₀) ≤
      Real.sqrt (AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (auxDef_10359 A f))) + Real.sqrt (Fintype.card σ : ℝ) * s2 +
        ε * Real.sqrt (Fintype.card σ : ℝ) + Real.sqrt (Fintype.card σ : ℝ) * ϖ := by
    have := mul_le_mul_of_nonneg_right h_step_42134 hH.fld_717
    linarith
  have h_step_2030 : Real.sqrt (Fintype.card σ : ℝ) * s2 + o + 3 * h_step_27043 + 4 * (t : ℝ)⁻¹ ≤
      o₁ sc * Real.sqrt (Fintype.card σ : ℝ) := by
    have e1 : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ Real.sqrt (Fintype.card σ : ℝ) * (o₁ sc / 100) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    have e2 : o₁ sc ≤ o₁ sc * Real.sqrt (Fintype.card σ : ℝ) := le_mul_of_one_le_right h_step_25750 h_step_35520
    have aux_sym_7858 : o ≤ s2 := ho
    linarith
  have h_step_43360 : 0 ≤ ϖ * Real.sqrt (Fintype.card σ : ℝ) := mul_nonneg hH.fld_717 (Real.sqrt_nonneg _)
  have aux_sym_799 := mul_le_mul_of_nonneg_left hbound aux_sym_9449.le
  have aux_sym_4050 := mul_le_mul_of_nonneg_left h_step_2030 aux_sym_9449.le
  have aux_sym_393 : (t : ℝ) * (ϖ * Real.sqrt (Fintype.card σ : ℝ)) ≥ 0 := mul_nonneg aux_sym_9449.le h_step_43360
  have h4 : (t : ℝ) * (4 * (t : ℝ)⁻¹) = 4 := by rw [mul_left_comm, h_step_36891, mul_one]
  linarith only [hz, h_step_51359, aux_sym_799, aux_sym_4050, aux_sym_393, h4]


end aux_sym_10207.aux_sym_5838.MeasureZmodNs31
