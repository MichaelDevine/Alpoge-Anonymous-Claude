module

public import Proofs.Measure.MeasureZmodLog4
public import Proofs.General.AuxModule151
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnreal4
public import Proofs.Measure.MeasureNnrealFinset6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasurableMeasureNs90

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {p : σ → ℕ → ℝ → ℝ≥0}

theorem aux_le_lem_2583 (hT : auxDef_12108 sc) : 60 * √(sc.e * sc.T) ≤ aux_decl_302 sc 1 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_35185 : (3600 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (3600 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have aux_sym_5406 : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 : ℝ) ≤ 55 / 3 by norm_num)
    simpa using this
  have he : sc.e * sc.T ≤ sc.T ^ (-19 : ℝ) := by
    have h1 : sc.T ^ (-19 : ℝ) = sc.T ^ (-20 : ℝ) * sc.T := by
      rw [← Real.rpow_add_one (ne_of_gt aux_sym_4786)]; norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_right hT.2.2 (le_of_lt aux_sym_4786)
  have hsplit : sc.T ^ (-(2 / 3) : ℝ) = sc.T ^ (55 / 3 : ℝ) * sc.T ^ (-19 : ℝ) := by
    rw [← Real.rpow_add aux_sym_4786]; norm_num
  have hpos : 0 ≤ sc.T ^ (-19 : ℝ) := Real.rpow_nonneg (le_of_lt aux_sym_4786) _
  have key : 3600 * (sc.e * sc.T) ≤ sc.T ^ (-(2 / 3) : ℝ) := by
    rw [hsplit]
    calc 3600 * (sc.e * sc.T) ≤ 3600 * sc.T ^ (-19 : ℝ) := by linarith
      _ ≤ sc.T ^ (55 / 3 : ℝ) * sc.T ^ (-19 : ℝ) :=
        mul_le_mul_of_nonneg_right (h_step_35185.trans aux_sym_5406) hpos
  have h_step_14821 : (60 : ℝ) = √3600 := by
    rw [show (3600 : ℝ) = 60 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : √(sc.T ^ (-(2 / 3) : ℝ)) = sc.T ^ (-(1 / 3) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt aux_sym_4786)]; norm_num
  unfold aux_decl_302
  rw [h_step_14821, ← Real.sqrt_mul (by norm_num), show (-((1 / 3 : ℝ) ^ 1)) = -(1 / 3) by norm_num, ← hsq]
  exact Real.sqrt_le_sqrt key

theorem card_sum_le_of_zmod_lem_5 {a b : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.AuxNs3805 sc (Q α) (a α)) (J' : ∀ α, w.AuxNs3805 sc (Q α) (b α)) {X : aux_sym_1797 → ∀ α, ZMod (Q α)}
    (hX : AuxNs2909 X) :
    |aux_sym_6129 ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y X) ((AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302).Y X) -
             ∑ α, integralNnrealFinsetDef sc.n (a α) (b α)| ≤ 100 * sc.e * sc.T * Fintype.card σ := by
  classical
  have h_step_18364 := (aux_iff_lem_1763 (E := fun α ω => X ω α)).1 hX
  have m1 : ∀ α, (J α).Y (fun o => X o α) ∈ auxDef_11741 w.A (fun o => X o α) :=
    fun α => ⟨(J α).fix _ (h_step_18364.1 α), (J α).mean _ (h_step_18364.1 α)⟩
  have aux_sym_1112 : ∀ α, (J' α).Y (fun o => X o α) ∈ auxDef_11741 w.A (fun o => X o α) :=
    fun α => ⟨(J' α).fix _ (h_step_18364.1 α), (J' α).mean _ (h_step_18364.1 α)⟩
  have hip : aux_sym_6129 ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y X) ((AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302).Y X) =
      ∑ α, aux_sym_6129 ((J α).Y fun o => X o α) ((J' α).Y fun o => X o α) :=
    aux_sym_7504.finset_sum_eq_lem_75 h_step_18364.2 m1 aux_sym_1112
  rw [hip, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun α _ => AuxNs1686.AuxNs3805.aux_le_lem_3977 (w := w) (J := J α) (J' := J' α)
    (hX := h_step_18364.1 α)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem eq_of_nnreal_lem_333 (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    integralNnrealFinsetDef n (c • a) (c • a) = (c : ℝ) ^ 2 * integralNnrealFinsetDef n a a := by
  unfold integralNnrealFinsetDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem eq_of_nnreal_lem_511 (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    integralNnrealFinsetDef n a (c • a) = (c : ℝ) * integralNnrealFinsetDef n a a := by
  unfold integralNnrealFinsetDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem of_nnreal_lem_118 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (c : ℝ≥0) (J : ∀ α, w.AuxNs3805 sc (Q α) (p α))
    (J' : ∀ α, w.AuxNs3805 sc (Q α) (c • p α)) :
    aux_sym_7087 (AuxStruct302.smul c (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)) (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302)
      ((1 + c) * (10 * √(sc.e * sc.T * Fintype.card σ))) := by
  intro X hX
  have h_step_11541 := abs_le.1 (card_sum_le_of_zmod_lem_5 J J hX)
  have h_step_11716 := abs_le.1 (card_sum_le_of_zmod_lem_5 J' J' hX)
  have h12 := abs_le.1 (card_sum_le_of_zmod_lem_5 J J' hX)
  simp only [eq_of_nnreal_lem_333, eq_of_nnreal_lem_511, ← Finset.mul_sum] at h_step_11716 h12
  set x := (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y X
  set z := (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302).Y X
  set G := ∑ α, integralNnrealFinsetDef sc.n (p α) (p α)
  set E := 100 * sc.e * sc.T * Fintype.card σ
  have hc : (0 : ℝ) ≤ c := c.2
  have hd : dist (c • x) z ^ 2 ≤ (1 + (c : ℝ)) ^ 2 * E := by
    rw [dist_lem, aux_eq_lem_14871, mul_pow, ← aux_sym_2604, ← aux_sym_2604, aux_sym_1725]
    nlinarith [mul_le_mul_of_nonneg_left h_step_11541.2 (sq_nonneg (c : ℝ)), mul_le_mul_of_nonneg_left h12.1 hc]
  have hE : √E = 10 * √(sc.e * sc.T * Fintype.card σ) := by
    rw [show E = 10 ^ 2 * (sc.e * sc.T * Fintype.card σ) by simp only [E]; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq dist_nonneg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), hE] at h
  exact h

theorem integrable_of_measurable_nnreal_lem_8 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ μ, f μ ≤ 1) (hg1 : ∀ μ, g μ ≤ 1) {L : ℝ} (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < L) :
    IntegrableOn (fun μ => (f μ : ℝ) * g μ / μ) (Set.Ioi 0) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 L) :=
    (continuous_const.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine Integrable.mono' (g := (Set.Ioo 1 L).indicator fun _ => (1 : ℝ))
    (hI.integrable_indicator measurableSet_Ioo).integrableOn
    ((hf.coe_nnreal_real.mul hg.coe_nnreal_real).div measurable_id).aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ => ?_)
  by_cases h0 : f μ = 0
  · simp only [h0, NNReal.coe_zero, zero_mul, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
  · obtain ⟨h1, h2⟩ := hs μ h0
    rw [Set.indicator_of_mem (show μ ∈ Set.Ioo 1 L from ⟨h1, h2⟩), Real.norm_eq_abs]
    have hf' : (f μ : ℝ) ≤ 1 := by exact_mod_cast hf1 μ
    have hg' : (g μ : ℝ) ≤ 1 := by exact_mod_cast hg1 μ
    have aux_sym_706 : (0 : ℝ) ≤ f μ := (f μ).2
    have hg0 : (0 : ℝ) ≤ g μ := (g μ).2
    rw [abs_of_nonneg (div_nonneg (mul_nonneg aux_sym_706 hg0) (by linarith)), div_le_one (by linarith)]
    nlinarith

theorem eq_of_integrable_nnreal_lem_3 (n : ℕ) {a b c : ℕ → ℝ → ℝ≥0}
    (ha : ∀ m, IntegrableOn (fun μ => (a m μ : ℝ) * c m μ / μ) (Set.Ioi 0))
    (hb : ∀ m, IntegrableOn (fun μ => (b m μ : ℝ) * c m μ / μ) (Set.Ioi 0)) :
    integralNnrealFinsetDef n (a + b) c = integralNnrealFinsetDef n a c + integralNnrealFinsetDef n b c := by
  unfold integralNnrealFinsetDef
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_add (ha m) (hb m)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem eq_of_nnreal_lem_241 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : integralNnrealFinsetDef n a b = integralNnrealFinsetDef n b a := by
  unfold integralNnrealFinsetDef
  refine Finset.sum_congr rfl fun m _ => ?_
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only
  ring

theorem integrable_of_nnreal_lem_2 {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {a c : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc Q a) (J' : w.AuxNs3805 sc Q' c) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ) * c m μ / μ) (Set.Ioi 0) :=
  integrable_of_measurable_nnreal_lem_8 (J.aux_sym_3831.1 m) (J'.aux_sym_3831.1 m) (J.le_one m) (J'.le_one m) (J.supp m)

theorem card_of_nnreal_lem_2 {p' : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.AuxNs3805 sc (Q α) (p α)) (J' : ∀ α, w.AuxNs3805 sc (Q α) (p' α))
    (aux_sym_2506 : ∀ α, w.AuxNs3805 sc (Q α) ((p + p') α)) :
    aux_sym_7087 (add (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302))
      (AuxStruct302.aux_decl_151 fun α => (aux_sym_2506 α).toAuxStruct96.toAuxStruct302) (30 * √(sc.e * sc.T * Fintype.card σ)) := by
  intro X hX
  have aux_sym_9233 := abs_le.1 (card_sum_le_of_zmod_lem_5 J J hX)
  have h_step_51704 := abs_le.1 (card_sum_le_of_zmod_lem_5 J' J' hX)
  have hab := abs_le.1 (card_sum_le_of_zmod_lem_5 J J' hX)
  have hss := abs_le.1 (card_sum_le_of_zmod_lem_5 aux_sym_2506 aux_sym_2506 hX)
  have hsa := abs_le.1 (card_sum_le_of_zmod_lem_5 aux_sym_2506 J hX)
  have aux_sym_8090 := abs_le.1 (card_sum_le_of_zmod_lem_5 aux_sym_2506 J' hX)
  have e1 : ∑ α, integralNnrealFinsetDef sc.n ((p + p') α) ((p + p') α) =
      ∑ α, integralNnrealFinsetDef sc.n ((p + p') α) (p α) + ∑ α, integralNnrealFinsetDef sc.n ((p + p') α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [eq_of_nnreal_lem_241, eq_of_nnreal_lem_241 sc.n _ (p α), eq_of_nnreal_lem_241 sc.n _ (p' α)]
    exact eq_of_integrable_nnreal_lem_3 sc.n (integrable_of_nnreal_lem_2 (J α) (aux_sym_2506 α)) (integrable_of_nnreal_lem_2 (J' α) (aux_sym_2506 α))
  have e2 : ∑ α, integralNnrealFinsetDef sc.n ((p + p') α) (p α) =
      ∑ α, integralNnrealFinsetDef sc.n (p α) (p α) + ∑ α, integralNnrealFinsetDef sc.n (p α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [eq_of_nnreal_lem_241 sc.n (p α) (p' α)]
    exact eq_of_integrable_nnreal_lem_3 sc.n (integrable_of_nnreal_lem_2 (J α) (J α)) (integrable_of_nnreal_lem_2 (J' α) (J α))
  have aux_sym_7858 : ∑ α, integralNnrealFinsetDef sc.n ((p + p') α) (p' α) =
      ∑ α, integralNnrealFinsetDef sc.n (p α) (p' α) + ∑ α, integralNnrealFinsetDef sc.n (p' α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact eq_of_integrable_nnreal_lem_3 sc.n (integrable_of_nnreal_lem_2 (J α) (J' α)) (integrable_of_nnreal_lem_2 (J' α) (J' α))
  set x := (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y X
  set y := (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302).Y X
  set z := (AuxStruct302.aux_decl_151 fun α => (aux_sym_2506 α).toAuxStruct96.toAuxStruct302).Y X
  set E := 100 * sc.e * sc.T * Fintype.card σ
  have aux_sym_903 := aux_lem_27896 z x y
  have hd : dist (x ⊞₂ y) z ^ 2 ≤ 9 * E := by
    rw [dist_lem, aux_eq_lem_15214, ← aux_sym_2604, ← aux_sym_2604, ← aux_sym_2604, aux_sym_876 (x ⊞₂ y) z]
    linarith
  have hE : √(9 * E) = 30 * √(sc.e * sc.T * Fintype.card σ) := by
    rw [show 9 * E = 30 ^ 2 * (sc.e * sc.T * Fintype.card σ) by simp only [E]; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq dist_nonneg, hE] at h
  exact h

theorem card_of_nnreal_lem_6 {θ : ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {E : ℝ} (hE : 0 ≤ E)
    (J : ∀ α, w.AuxNs3805 sc (Q α) (p α)) (J' : ∀ α, w.AuxNs3805 sc (Q α) (fun m μ => p α m μ - θ))
    (h_step_26491 : ∀ α, aux_sym_7087 (aux_sym_1960 θ (J α).toAuxStruct96.toAuxStruct302) (J' α).toAuxStruct96.toAuxStruct302 E) :
    aux_sym_7087 (aux_sym_1960 θ (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)) (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302)
      (E * √(Fintype.card σ)) := by
  classical
  intro X hX
  have h_step_18364 := (aux_iff_lem_1763 (E := fun α ω => X ω α)).1 hX
  rw [eq_of_nnreal_lem_236 θ _ X hX]
  set u : σ → w.A.M.F := fun α => (aux_sym_1960 θ (J α).toAuxStruct96.toAuxStruct302).Y fun o => X o α
  set v : σ → w.A.M.F := fun α => (J' α).Y fun o => X o α
  have mu : ∀ α, u α ∈ auxDef_11741 w.A (fun o => X o α) :=
    fun α => ⟨(aux_sym_1960 θ (J α).toAuxStruct96.toAuxStruct302).fix _ (h_step_18364.1 α), (aux_sym_1960 θ (J α).toAuxStruct96.toAuxStruct302).mean _ (h_step_18364.1 α)⟩
  have mv : ∀ α, v α ∈ auxDef_11741 w.A (fun o => X o α) :=
    fun α => ⟨(J' α).fix _ (h_step_18364.1 α), (J' α).mean _ (h_step_18364.1 α)⟩
  have h_step_22072 := aux_sym_7504.finset_sum_eq_lem_75 h_step_18364.2 mu mu
  have h_step_51869 := aux_sym_7504.finset_sum_eq_lem_75 h_step_18364.2 mv mv
  have huv := aux_sym_7504.finset_sum_eq_lem_75 h_step_18364.2 mu mv
  have aux_sym_805 : ∀ α, dist (u α) (v α) ≤ E := fun α => h_step_26491 α _ (h_step_18364.1 α)
  have hsum : dist (aux_sym_4518 Finset.univ u) (aux_sym_4518 Finset.univ v) ^ 2 ≤ (E * √(Fintype.card σ)) ^ 2 := by
    rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, h_step_22072, h_step_51869, huv, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have : ∀ α, aux_sym_6129 (u α) (u α) + aux_sym_6129 (v α) (v α) - 2 * aux_sym_6129 (u α) (v α) ≤ E ^ 2 := fun α => by
      rw [aux_sym_2604, aux_sym_2604, ← dist_lem]
      exact pow_le_pow_left₀ dist_nonneg (aux_sym_805 α) 2
    calc ∑ α, aux_sym_6129 (u α) (u α) + ∑ α, aux_sym_6129 (v α) (v α) - 2 * ∑ α, aux_sym_6129 (u α) (v α)
        = ∑ α, (aux_sym_6129 (u α) (u α) + aux_sym_6129 (v α) (v α) - 2 * aux_sym_6129 (u α) (v α)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ _α : σ, E ^ 2 := Finset.sum_le_sum fun α _ => this α
      _ = E ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 hsum

theorem log_le_lem_687 {T lo U : ℝ} {c₀ : ℕ} (hT : (10 : ℝ) ^ 5000 ≤ T) (h_step_54627 : 0 ≤ lo)
    (hlo : lo + (c₀ + 30) * Real.log T ≤ U) {h_step_30217 : ℕ} (h_step_26102 : 1 ≤ h_step_30217) (hQa : Real.log h_step_30217 ≤ U - 10 * Real.log T) :
    ∃ q' Q₀ : ℕ, 0 < q' ∧ q' ∣ Q₀ ∧ lo ≤ Real.log q' ∧ Real.log q' ≤ lo + 1 ∧ (q' : ℝ) * T ^ c₀ ≤ Q₀ ∧
      (h_step_30217 : ℝ) * T ^ 4 ≤ Q₀ ∧ Real.log Q₀ ≤ U - 5 * Real.log T := by
  have aux_sym_4786 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  have aux_sym_8951 : (5 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (5 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have h_step_14704 : 0 ≤ Real.log T := Real.log_nonneg (le_trans (by norm_num) aux_sym_8951)
  have aux_sym_5406 : ∀ n : ℕ, T ^ n = Real.exp (n * Real.log T) := fun n => by
    rw [Real.exp_nat_mul, Real.exp_log aux_sym_4786]
  have he1 : 1 ≤ Real.exp lo := Real.one_le_exp h_step_54627
  have aux_sym_1386 : Real.exp lo ≤ (⌈Real.exp lo⌉₊ : ℝ) := Nat.le_ceil _
  have aux_sym_5010 : (⌈Real.exp lo⌉₊ : ℝ) < Real.exp lo + 1 := Nat.ceil_lt_add_one (by positivity)
  set q' : ℕ := ⌈Real.exp lo⌉₊ with hq'
  have aux_sym_2439 : (0 : ℝ) < q' := lt_of_lt_of_le (by norm_num) (he1.trans aux_sym_1386)
  have h_step_27044 : 0 < q' := by exact_mod_cast aux_sym_2439
  have h_step_28299 : lo ≤ Real.log q' := by
    rw [← Real.log_exp lo]; exact Real.log_le_log (Real.exp_pos lo) aux_sym_1386
  have hq3 : (q' : ℝ) ≤ 2 * Real.exp lo := by linarith
  have h_step_11388 : Real.log q' ≤ lo + 1 := by
    have h_step_1831 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have : (q' : ℝ) ≤ Real.exp (lo + 1) := by
      rw [Real.exp_add]; nlinarith [Real.exp_pos lo]
    calc Real.log q' ≤ Real.log (Real.exp (lo + 1)) := Real.log_le_log aux_sym_2439 this
      _ = lo + 1 := Real.log_exp _
  set A : ℝ := (h_step_30217 : ℝ) * T ^ 4 + q' * T ^ c₀ with hA
  have h_step_13241 : 0 < T ^ c₀ := pow_pos aux_sym_4786 _
  have aux_sym_2708 : 0 ≤ (h_step_30217 : ℝ) * T ^ 4 := by positivity
  have h_step_37854 : 0 < A := by have := mul_pos aux_sym_2439 h_step_13241; linarith
  have aux_sym_6640 : A / q' ≤ (⌈A / q'⌉₊ : ℝ) := Nat.le_ceil _
  have aux_sym_969 : (⌈A / q'⌉₊ : ℝ) < A / q' + 1 := Nat.ceil_lt_add_one (by positivity)
  set k : ℕ := ⌈A / q'⌉₊ with hk
  have h_step_8187 : A ≤ (q' : ℝ) * k := by
    rw [div_le_iff₀ aux_sym_2439] at aux_sym_6640; linarith
  have h_step_21208 : (q' : ℝ) * k ≤ A + q' := by
    have := mul_lt_mul_of_pos_left aux_sym_969 aux_sym_2439
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt aux_sym_2439)] at this; linarith
  refine ⟨q', q' * k, h_step_27044, dvd_mul_right _ _, h_step_28299, h_step_11388, ?_, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; have := mul_pos aux_sym_2439 h_step_13241; linarith
  · push_cast
    have hpos : (0 : ℝ) < q' * k := lt_of_lt_of_le h_step_37854 h_step_8187
    rw [Real.log_le_iff_le_exp hpos]
    have h_step_33513 : (0 : ℝ) < h_step_30217 := by exact_mod_cast h_step_26102
    have h_step_54788 : (h_step_30217 : ℝ) ≤ Real.exp (U - 10 * Real.log T) := by
      rw [← Real.exp_log h_step_33513]; exact Real.exp_le_exp.2 hQa
    have aux_sym_8407 : (h_step_30217 : ℝ) * T ^ 4 ≤ Real.exp (U - 6 * Real.log T) := by
      rw [aux_sym_5406 4, show U - 6 * Real.log T = (U - 10 * Real.log T) + (4 : ℕ) * Real.log T by push_cast; ring,
        Real.exp_add]
      exact mul_le_mul_of_nonneg_right h_step_54788 (Real.exp_pos _).le
    have hc0 : (0 : ℝ) ≤ c₀ * Real.log T := by positivity
    have aux_sym_6691 : (q' : ℝ) * T ^ c₀ ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      rw [aux_sym_5406 c₀]
      calc (q' : ℝ) * Real.exp (c₀ * Real.log T) ≤ 2 * Real.exp lo * Real.exp (c₀ * Real.log T) :=
            mul_le_mul_of_nonneg_right hq3 (Real.exp_pos _).le
        _ = 2 * Real.exp (lo + c₀ * Real.log T) := by rw [Real.exp_add]; ring
        _ ≤ 2 * Real.exp (U - 30 * Real.log T) := by
            gcongr; linarith
    have aux_sym_5404 : (q' : ℝ) ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      refine hq3.trans ?_
      gcongr; linarith
    have aux_sym_9087 : Real.exp (U - 30 * Real.log T) ≤ Real.exp (U - 6 * Real.log T) := by
      gcongr; linarith
    have aux_sym_7089 : Real.exp (U - 5 * Real.log T) = T * Real.exp (U - 6 * Real.log T) := by
      rw [show U - 5 * Real.log T = Real.log T + (U - 6 * Real.log T) by ring, Real.exp_add, Real.exp_log aux_sym_4786]
    rw [aux_sym_7089]
    have h_step_4308 : 0 ≤ Real.exp (U - 6 * Real.log T) := (Real.exp_pos _).le
    have h5 : (q' : ℝ) * k ≤ 5 * Real.exp (U - 6 * Real.log T) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right aux_sym_8951 h_step_4308]


theorem log_le_lem_67 {x T : ℝ} (hx : 1 ≤ x) (hT : 1 ≤ T) (k : ℕ) :
    x * T ^ k ≤ (⌈x * T ^ k⌉₊ : ℝ) ∧ Real.log (⌈x * T ^ k⌉₊ : ℝ) ≤ Real.log x + k * Real.log T + 1 := by
  have hy1 : 1 ≤ x * T ^ k := one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hT)
  have hy0 : 0 < x * T ^ k := by linarith
  refine ⟨Nat.le_ceil _, ?_⟩
  have hc : (⌈x * T ^ k⌉₊ : ℝ) ≤ 2 * (x * T ^ k) := by
    have := Nat.ceil_lt_add_one (le_of_lt hy0); linarith
  have hcpos : (0 : ℝ) < ⌈x * T ^ k⌉₊ := lt_of_lt_of_le hy0 (Nat.le_ceil _)
  calc Real.log (⌈x * T ^ k⌉₊ : ℝ) ≤ Real.log (2 * (x * T ^ k)) := Real.log_le_log hcpos hc
    _ = Real.log 2 + (Real.log x + k * Real.log T) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hy0), Real.log_mul (by linarith) (by positivity), Real.log_pow]
    _ ≤ Real.log x + k * Real.log T + 1 := by
        have := Real.log_two_lt_d9; linarith

end aux_sym_10207.MeasurableMeasureNs90
