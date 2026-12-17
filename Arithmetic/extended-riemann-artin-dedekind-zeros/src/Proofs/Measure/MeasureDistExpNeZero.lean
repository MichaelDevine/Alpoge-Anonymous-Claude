module

public import Proofs.Measure.MeasureExpLog5
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.General.LogNnrealDefs4
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Measure.MeasureExpNnrealLt
public import Proofs.Measure.MeasureExpLogLe13
public import Proofs.Metric.ZmodDistLogEq4
public import Proofs.Matrix.MatrixAlgHomZmodLe2
public import Proofs.Metric.DistLogSqrtLe2
public import Proofs.Metric.DistLogNnrealLe19
public import Proofs.ZMod.ZmodLogSqrtInjective
public import Proofs.General.NnrealEq9
public import Proofs.Measure.MeasureMatrixZmodEq14
public import Proofs.Measure.MeasureExists
public import Proofs.Measure.MeasureZmodDistEq5
public import Proofs.LinearMap.LinearMapZmodFilterIff

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs994

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem ne_zero_of_exp_lem {σ : Type} {P : σ → aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hk₀ : 0 ≤ k₀) (hr : Real.exp (k₁ * η) ≤ 1.9) (hP : ∀ α, (P α).AuxNs149 m k₀ k₁) :
    ∀ α j μ, aux_sym_9581 h η P α j μ ≠ 0 → h ≤ μ ∧ μ ≤ 19 / 10 * h := by
  intro α j μ aux_sym_8036
  simp only [aux_sym_9581, aux_sym_2427.aux_sym_3831] at aux_sym_8036
  split_ifs at aux_sym_8036 with hμ
  · obtain ⟨hlo, hhi⟩ := (hP α).2.2.2 j _ aux_sym_8036
    have h_step_27654 : 0 < μ / h := div_pos hμ hh
    constructor
    · have h1 : 0 < ⌈Real.log (μ / h) / η⌉ := by omega
      have h2 : 0 < Real.log (μ / h) / η := Int.ceil_pos.1 h1
      have h3 : 0 < Real.log (μ / h) := by
        rw [← div_mul_cancel₀ (Real.log (μ / h)) hη.ne']; exact mul_pos h2 hη
      have h4 : 1 < μ / h := by
        by_contra hc
        push_neg at hc
        have := Real.log_nonpos h_step_27654.le hc
        linarith
      exact ((one_lt_div hh).1 h4).le
    · have h1 : ⌈Real.log (μ / h) / η⌉ ≤ k₁ := by omega
      have h2 : Real.log (μ / h) / η ≤ k₁ := Int.ceil_le.1 h1
      have h3 : Real.log (μ / h) ≤ k₁ * η := (div_le_iff₀ hη).1 h2
      have h4 : μ / h ≤ Real.exp (k₁ * η) := (Real.log_le_iff_le_exp h_step_27654).1 h3
      norm_num at hr
      have h5 : μ / h ≤ 19 / 10 := by linarith
      exact (div_le_iff₀ hh).1 h5
  · exact absurd rfl aux_sym_8036

theorem aux_eq_lem_7028 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : aux_sym_6449 Pl h_step_43816 σ) (Q : σ → ℕ) (α : σ) : e.aux_sym_4055 1 Q α = Q α := by
  unfold aux_sym_6449.aux_sym_4055
  split <;> simp

theorem eq_of_nnreal_lem_225 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : aux_sym_6449 Pl h_step_43816 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (i : h_step_43816) :
    aux_sym_9581 h η (nnrealDef_75 e h η lam A f) (e (Sum.inr i)) = aux_sym_9581 h η (auxDef_10359 A f) (e (Sum.inr i)) := by
  funext j μ
  simp [aux_sym_9581, nnrealDef_75, aux_sym_6449.nnrealDef_46, aux_sym_2427.aux_sym_3831]

theorem le_of_dist_lem_8 {w : aux_sym_9833.AuxNs1686} {x x' : w.A.M.F} {d : ℝ} (h : dist x x' ≤ d) : aux_sym_2804 x ≤ d + aux_sym_2804 x' := by
  rw [← aux_sym_7357.AuxNs1747.dist_eq_lem_53 x, ← aux_sym_7357.AuxNs1747.dist_eq_lem_53 x']
  linarith [dist_triangle x x' 0]

theorem aux_le_lem_5264 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {t : ℝ} (ht : sc.T ≤ t) : 2 / t ≤ o₁ sc := by
  have aux_sym_9572 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have aux_sym_2708 : (4 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (4 : ℝ) ≤ 10).trans (le_self_pow₀ (by norm_num) (by norm_num))) aux_sym_9572
  clear aux_sym_9572
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) aux_sym_2708
  have ho : o₁ sc = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := rfl
  have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := this
      _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) aux_sym_2708 (by norm_num)
  have h3 : sc.T ^ (1 / 2 : ℝ) ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) :=
    Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) aux_sym_2708) (by norm_num)
  have h4 : sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) * sc.T⁻¹ = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add aux_sym_4786]; ring_nf
  have aux_sym_9449 : 0 < t := lt_of_lt_of_le aux_sym_4786 ht
  rw [ho, ← h4]
  calc 2 / t ≤ 2 / sc.T := div_le_div_of_nonneg_left (by norm_num) aux_sym_4786 ht
    _ = 2 * sc.T⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) * sc.T⁻¹ :=
        mul_le_mul_of_nonneg_right (h2.trans h3) (inv_nonneg.2 aux_sym_4786.le)

theorem aux_le_lem_9884 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) : aux_sym_7357.aux_decl_302 sc 4 ≤ o₁ sc := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  unfold o₁ aux_sym_7357.aux_decl_302
  exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)

theorem sqrt_le_lem_27 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {M : ℝ} (hM1 : 1 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Real.sqrt M * aux_sym_7357.aux_decl_302 sc 1 ≤ o₁ sc := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have hS : Real.sqrt M ≤ M :=
    calc Real.sqrt M ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = M := Real.sqrt_sq (by linarith)
  unfold o₁ aux_sym_7357.aux_decl_302
  calc Real.sqrt M * sc.T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 1)) :=
        mul_le_mul_of_nonneg_right (hS.trans hM) (Real.rpow_nonneg aux_sym_4786.le _)
    _ = sc.T ^ ((1 / 1000 : ℝ) + -((1 / 3 : ℝ) ^ 1)) := (Real.rpow_add aux_sym_4786 _ _).symm
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)

theorem aux_le_lem_8985 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {M t : ℝ} (aux_sym_7333 : 0 ≤ M) (hM : M ≤ sc.T)
    (ht : sc.T ^ 3 ≤ t) : 30 * M / t ≤ o₁ sc := by
  have h_step_17508 : (15 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (15 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9449 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1 : 30 * M / t ≤ 2 / sc.T := by
    rw [div_le_div_iff₀ aux_sym_9449 aux_sym_4786]
    have h2 : 30 * M * sc.T ≤ 30 * sc.T * sc.T := by nlinarith
    have h3 : 30 * sc.T * sc.T ≤ 2 * sc.T ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left h_step_17508 (sq_nonneg sc.T)]
    linarith
  exact h1.trans (aux_le_lem_5264 hT le_rfl)

theorem log_sqrt_le_lem_58 (hS : aux_sym_9833.expNnrealDef_4) : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : aux_sym_6449 Pl h_step_43816 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.aux_sym_4055 a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R'' : ℕ}
    (hH : AuxNs327 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    aux_sym_6649 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → aux_decl_575 a ν Hn wi →
    (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' → (R'' : ℝ) ≤ sc.G ^ 7 →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (q α) ∧ zc + c * Real.log sc.T ≤ Real.log (e.aux_sym_4055 a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.aux_sym_4055 a q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.aux_sym_4055 a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ Fintype.card σ →
    ∀ (ζ : ∀ α, ZmodDistLogStruct2 w sc (q α) (aux_sym_9581 h η (auxDef_10359 A f) α)), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      ∀ X : aux_sym_1797 → Box (e.aux_sym_4055 a q), AuxNs2909 X →
        aux_sym_2804 ((e.nnrealDef_8 hH.inj wi t R'' hH.aux_sym_1605 (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)).Y X) ≤
          Real.sqrt (∑ α, integralNnrealFinsetDef sc.n (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) α)
            (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) α)) +
          Θ ^ c * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ) := by
  obtain ⟨aux_sym_3954, hW⟩ := DistLogNs.log_sqrt_le_lem_10 hS
  obtain ⟨aux_sym_519, hB⟩ := DistLogNs4.nnreal_ne_zero_lem_3 hS
  obtain ⟨cF, hF⟩ := ZmodDistNs7.log_sqrt_ne_zero_lem
  obtain ⟨aux_sym_6792, h_step_50477⟩ := MatrixAlgHomNs.sqrt_nnreal_le_lem
  obtain ⟨cS, h_step_55044⟩ := AuxNs5434.log_nnreal_le_lem_48 (aux_sym_3954 + aux_sym_519 + 4)
  refine ⟨cS + 2 * (aux_sym_3954 + aux_sym_519 + 4) + 2 * cF + aux_sym_6792 + 4, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_step_43816 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE htT h_step_22233
    hSup hP hR1 h_step_2433 _ _ _ _ h_step_3077 h_step_2772 h_step_40692 hUT hσ1 ζ hζ X hX
  classical
  set C := cS + 2 * (aux_sym_3954 + aux_sym_519 + 4) + 2 * cF + aux_sym_6792 + 4 with hC
  letI : Fintype h_step_43816 := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  haveI : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have h_step_50137 : aux_sym_7357.auxDef_12108 sc := hH.aux_sym_4140
  have h_step_17508 : (15 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (15 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_step_50137.1
  have h_step_29234 : 5000 * Real.log 10 ≤ Real.log sc.T := by
    have h5 := Real.log_le_log (by positivity) h_step_50137.1
    rw [Real.log_pow] at h5
    push_cast at h5
    exact h5
  have h_step_20448 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos h_step_20448
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg h_step_20448
  have aux_sym_9176 : C ≠ 0 := by omega
  have aux_sym_446 : ∀ n : ℕ, n ≤ C → (n : ℝ) * Real.log sc.T ≤ (C : ℝ) * Real.log sc.T :=
    fun n hn => mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_step_8625
  have h_step_17555 : ∀ n : ℕ, n ≤ C → sc.T ^ n ≤ (t : ℝ) := fun n hn => (pow_le_pow_right₀ h_step_20448 hn).trans htT
  have h_step_23726 : sc.T ≤ (t : ℝ) := (le_self_pow₀ h_step_20448 aux_sym_9176).trans htT
  have aux_sym_799 : (1 : ℝ) ≤ t := h_step_20448.trans h_step_23726
  have h_step_23650 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ h_step_20448) hE.aux_sym_10381
  have h_step_17128 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 h_step_20448
  have h_step_19048 : h * sc.T ≤ sc.G := (le_self_pow₀ h_step_17128 aux_sym_9176).trans hE.fld_2759
  have h_step_41943 : sc.T ≤ sc.G := le_trans (le_mul_of_one_le_left aux_sym_4786.le h_step_23650) h_step_19048
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := h_step_20448.trans h_step_41943
  have h_step_41509 : (0 : ℝ) ≤ sc.G := by linarith
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ1
  have h_step_26114 : (Fintype.card σ : ℝ) ≤ sc.T := hE.aux_sym_2731.trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le h_step_20448 (by norm_num : (1 / 1000 : ℝ) ≤ 1))
  have aux_sym_6142 : 0 < k := by have := hH.aux_sym_4204; omega
  have h_step_12313 : (1 : ℝ) ≤ Hn := by
    have h1 := hH.nodes ⟨0, aux_sym_6142⟩
    have h2 : (1 : ℝ) ≤ (ν ⟨0, aux_sym_6142⟩ : ℝ) := by exact_mod_cast h1.1
    linarith [h1.2]
  have h_step_20723 : (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hH.aux_sym_5500.trans (Real.rpow_le_rpow_of_exponent_le h_step_20448 (by norm_num))
  obtain ⟨wi', h_step_34561⟩ : ∃ wi' : ℤ, wi' = ⌊Hn⌋ := ⟨_, rfl⟩
  have h_step_25197 : ∀ v, ν v ≤ wi' := fun v => by rw [h_step_34561]; exact Int.le_floor.2 (hH.nodes v).2
  have h_step_36615 : 1 ≤ wi' := le_trans (hH.nodes ⟨0, aux_sym_6142⟩).1 (h_step_25197 _)
  have h_step_3010 : (wi' : ℝ) ≤ Hn := by rw [h_step_34561]; exact Int.floor_le Hn
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = wi' + 1 := ⟨_, rfl⟩
  have h_step_53213 : (s : ℝ) ≤ Hn + 1 := by rw [hs]; push_cast; linarith
  have hs0 : (0 : ℝ) ≤ s := by
    have : (1 : ℝ) ≤ wi' := by exact_mod_cast h_step_36615
    rw [hs]; push_cast; linarith
  have h_step_55265 : auxDef_4804 ν (s, 1) := ⟨by simp, fun v => by have := h_step_25197 v; show s - ν v * 1 ≠ 0; omega⟩
  have h_step_7483 : (1 : ℝ) ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
    have : (1 : ℕ) ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow h_step_20448 (by norm_num))
    exact_mod_cast this
  have h_step_44082 : Hn ≤ Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  obtain ⟨g, Q, h_step_17208, h_step_17464, -, h_step_5876, h_step_26254, hCS, h_step_42729, h_step_35594⟩ :=
    h_step_55044 (w := w) hH (hE.mono (by omega)) hSup
      (fun α => by have := (h_step_3077 α).1; have := aux_sym_446 cS (by omega); linarith) h_step_2772
      (fun α => by have := h_step_40692 α; have := aux_sym_446 cS (by omega); linarith) hUT h_step_12313
  haveI := h_step_17208
  have h_step_20908 : ∀ α, w.AuxNs3805 sc (Q α) (aux_sym_9581 h η (auxDef_10359 A f) α) := fun α => Classical.choice (h_step_35594 α)
  have h_step_28182 : ∀ n : ℕ, 2 * n ≤ C → ((t : ℝ) * sc.G * sc.T) ^ n ≤ sc.ω.Λ := fun n hn => by
    have h1 : (t : ℝ) * sc.T ≤ sc.G := (mul_le_mul_of_nonneg_right hH.aux_sym_3801 aux_sym_4786.le).trans h_step_19048
    have h2 : (t : ℝ) * sc.G * sc.T ≤ sc.G ^ 2 :=
      calc (t : ℝ) * sc.G * sc.T = sc.G * ((t : ℝ) * sc.T) := by ring
        _ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left h1 h_step_41509
        _ = sc.G ^ 2 := by ring
    calc ((t : ℝ) * sc.G * sc.T) ^ n ≤ (sc.G ^ 2) ^ n :=
          pow_le_pow_left₀ (mul_nonneg (mul_nonneg (NNReal.coe_nonneg t) h_step_41509) aux_sym_4786.le) h2 n
      _ = sc.G ^ (2 * n) := by rw [← pow_mul]
      _ ≤ sc.G ^ C := pow_le_pow_right₀ aux_sym_4939 hn
      _ ≤ sc.ω.Λ := hE.fld_2092
  have aux_sym_5944 : AuxNs2909 fun o => e.ex a wi (X o) := aux_lem_24513 (e.aux_lem_5235 hH.aux_sym_1605 wi) X hX
  have c1 := ZmodLogNs.sqrt_card_le_of_log_lem (w := w) hH.aux_sym_1605 hH.aux_sym_3161 hP.1 hP.2.1 h_step_12313 hH.aux_sym_1946 hH.aux_sym_10411 hH.log_fld_52
    hH.fld_717 hH.inj t R'' (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) X hX
  have h_step_27896 : auxDef_4804 ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by ring⟩, fun v => ?_⟩
    have h1 := hP.2.2 v
    show (a : ℤ) * wi + 1 - ν v * a ≠ 0
    intro h0
    exact h1 (by linear_combination h0)
  have c2 := AuxNs4379.eq_of_nnreal_lem_23 hH.inj h_step_27896 h_step_55265 t R''
    (fun v => e.auxDef_15 (ν v) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)) (fun o => e.ex a wi (X o)) aux_sym_5944
  have h_step_42453 : ∀ v, aux_sym_7087 (e.auxDef_15 (ν v) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302))
      (AuxNs124.auxDef_11928 e (fun α => (h_step_20908 α).toAuxStruct96.toAuxStruct302) (ν v) q)
      (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) := fun v =>
    hW (aux_sym_3954 + aux_sym_519 + 4) (by omega) w sc g h_step_5876 h_step_26254 e _ m 0 k₁.toNat 5 q Q _ hCS h_step_20908 ζ hζ
      (by have := (hH.nodes v).1; omega) (hH.nodes v).2 h_step_44082 hH.aux_sym_1946 hH.aux_sym_10411 hH.log_fld_52 hH.fld_717
  have aux_sym_10146 := AuxNs994.le_of_dist_lem_8 (AuxNs207.aux_sym_7087.aux_sym_5632 hH.inj h_step_55265 aux_sym_6142 hH.aux_sym_2130 R'' h_step_42453 _ aux_sym_5944)
  haveI : Nonempty (Box Q) := ⟨fun _ => 0⟩
  obtain ⟨B', hB'⟩ := AuxNs3964.AuxNs1842.aux_exists_lem_9 (Θ := Box Q) (fun o => e.ex a wi (X o)) aux_sym_5944
  have h_step_10233 : AuxNs2909 (aux_sym_352 B' fun o => e.ex a wi (X o)) := AuxNs1767.aux_lem_5798 hB'
  have aux_sym_10046 := hB (aux_sym_3954 + aux_sym_519 + 4) (by omega) w sc g h_step_5876 h_step_26254 e _ m 0 k₁.toNat 5 q Q _ hCS h (19 / 10 * h)
    (ne_zero_of_exp_lem (by linarith) hH.fld_2681 hH.fld_864 hH.ratio hH.ok) le_rfl (by linarith) h_step_20908 ν hH.inj hH.aux_sym_4204 h_step_20723
    (fun v => by
      have h1 : (1 : ℝ) ≤ ν v := by exact_mod_cast (hH.nodes v).1
      have h2 := (hH.nodes v).2
      rw [abs_le]; constructor <;> linarith)
    t (h_step_17555 _ (by omega)) hH.aux_sym_3801 (by rw [← hH.aux_sym_2466]; linarith [hH.aux_sym_6560]) (h_step_28182 _ (by omega)) R'' hR1 h_step_2433
    s h_step_55265 (by rw [abs_le]; constructor <;> linarith) B' _ h_step_10233
  have h_step_19518 : e.AuxNs1035 1 Q := ⟨le_rfl, fun _ => one_dvd _⟩
  haveI : ∀ α, NeZero (e.aux_sym_4055 1 Q α) := fun α => ⟨by rw [aux_eq_lem_7028]; exact NeZero.ne _⟩
  haveI : Nonempty (Box (e.aux_sym_4055 1 Q)) := ⟨fun _ => 0⟩
  obtain ⟨V, hV⟩ := AuxNs3964.AuxNs1842.aux_exists_lem_9 (Θ := Box (e.aux_sym_4055 1 Q)) X hX
  have hX' : AuxNs2909 V := aux_lem_24513 AuxNs207.aux_lem_22134 (fun o => (X o, V o)) hV
  have J' : ∀ α, w.AuxNs3805 sc (e.aux_sym_4055 1 Q α) (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) α) := fun α =>
    Classical.choice ((hSup _ (of_nnreal_lem_446 hH α)).1 (e.aux_sym_4055 1 Q α) (by rw [aux_eq_lem_7028]; exact (h_step_42729 α).1)
      (by rw [aux_eq_lem_7028]; linarith [(h_step_42729 α).2.1]))
  have h_step_42737 : ∀ π, w.AuxNs3805 sc (Q (e.lo π)) (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) (e.lo π)) := fun π =>
    Classical.choice ((hSup _ (of_nnreal_lem_446 hH (e.lo π))).1 (Q (e.lo π)) (h_step_42729 _).1
      (by linarith [(h_step_42729 (e.lo π)).2.1]))
  have h_step_6656 : AuxNs327 sc h η m k₀ k₁ e f A q 1 ν Hn J ϖ lam t :=
    { hH with aux_sym_1605 := ⟨le_rfl, fun _ => one_dvd _⟩, aux_sym_3161 := by norm_num }
  have hP1 : aux_decl_575 1 ν Hn wi' := ⟨by omega, h_step_3010, fun v => by have := h_step_25197 v; push_cast; omega⟩
  have hprime := h_step_50477 (w := w) h_step_6656 (hE.mono (by omega)) h_step_22233 (h_step_17555 aux_sym_6792 (by omega)) hP1
  have h_step_45884 : sc.T ^ 4 ≤ (g.β * sc.T) ^ (aux_sym_3954 + aux_sym_519 + 4) := by
    rw [h_step_17464]
    exact (pow_le_pow_right₀ h_step_20448 (by omega)).trans
      (pow_le_pow_left₀ aux_sym_4786.le (le_mul_of_one_le_left aux_sym_4786.le h_step_23650) _)
  have h_step_26816 : ∀ π, Hn * sc.T ^ 4 * (Q (e.lo π) : ℝ) ≤ Q (e.up π) := fun π => by
    have h1 := hCS.fld_2502 π
    have h2 : Hn * sc.T ^ 4 ≤ (Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) * (g.β * sc.T) ^ (aux_sym_3954 + aux_sym_519 + 4) * 1 := by
      rw [mul_one]
      exact mul_le_mul h_step_44082 h_step_45884 (by positivity) (add_nonneg (by linarith) (Nat.cast_nonneg _))
    exact (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)).trans h1
  have h_step_16608 : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R'' := by
    have h_step_25335 : (t : ℝ) ≤ t * sc.G := le_mul_of_one_le_right (NNReal.coe_nonneg t) aux_sym_4939
    have hA : (t : ℝ) * (2 * sc.G + 1) + 4 ≤ 7 * t * sc.G := by linarith
    have aux_sym_7004 : (7 : ℝ) ≤ sc.G ^ 3 :=
      ((by norm_num : (7 : ℝ) ≤ 15).trans (h_step_17508.trans h_step_41943)).trans
        (le_self_pow₀ aux_sym_4939 (by norm_num))
    have h_step_6836 : sc.G * (7 * t * sc.G) ≤ t * sc.G ^ 5 := by
      have := mul_le_mul_of_nonneg_left aux_sym_7004 (by positivity : (0 : ℝ) ≤ t * sc.G ^ 2)
      linarith
    calc (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4)
        ≤ sc.G * ((t : ℝ) * (2 * sc.G + 1) + 4) := mul_le_mul_of_nonneg_right (h_step_26114.trans h_step_41943)
          (add_nonneg (mul_nonneg (NNReal.coe_nonneg t) (by linarith)) (by norm_num))
      _ ≤ sc.G * (7 * t * sc.G) := mul_le_mul_of_nonneg_left hA h_step_41509
      _ ≤ t * sc.G ^ 5 := h_step_6836
      _ ≤ R'' := by linarith
  have aux_sym_6672 := hF (w := w) e h_step_19518 (by norm_num) h_step_50137 hE.aux_sym_2731 hH.inj hH.aux_sym_4204 h_step_20723 hH.nodes wi' (by omega) h_step_3010
    (fun v => by have := h_step_25197 v; push_cast; omega) hH.log_fld_39 h_step_26816 t (by exact_mod_cast aux_sym_799) (h_step_28182 cF (by omega))
    R'' h_step_16608 (st := aux_sym_9581 h η (auxDef_10359 A f)) (st' := aux_sym_9581 h η (nnrealDef_75 e h η lam A f))
    (eq_of_nnreal_lem_225 e h η lam A f) h_step_20908 J' h_step_42737 (Θ * Real.sqrt η / 2) hprime
    (hE.aux_sym_2272.trans (inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ h_step_20448 (by omega))))
  have h_step_8051 := aux_sym_6672 V hX'
  have h_step_10108 : ((((1 : ℕ) : ℤ) * wi' + 1, ((1 : ℕ) : ℤ)) : ℤ × ℤ) = (s, 1) := by rw [hs]; simp
  rw [h_step_10108] at h_step_8051
  have h_step_14244 : dist ((aux_sym_5632 hH.inj (s, 1) t R'' fun v => AuxNs124.zmodDef_145 e (fun α => (h_step_20908 α).toAuxStruct96.toAuxStruct302) (ν v)).Y
      fun o => e.ex 1 wi' (V o))
      ((RingHomZmodNs.aux_sym_7421 e h_step_19518 (fun α => (J' α).toAuxStruct96.toAuxStruct302) (fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302)).Y V) ≤
      Real.sqrt (Fintype.card Pl) * (Θ * Real.sqrt η / 2 + o₁ sc + 30 / t) +
        Fintype.card σ * (aux_sym_7357.aux_decl_302 sc 1 + 30 / t) := h_step_8051
  have h_step_53020 : AuxNs2909 fun o => e.ex 1 wi' (V o) := aux_lem_24513 (e.aux_lem_5235 h_step_19518 wi') V hX'
  have hAdd : AuxNs2909 fun o => zmodDef_292 (B' o) (e.ex a wi (X o)) :=
    aux_lem_24513 AuxNs124.aux_lem_29417 (aux_sym_352 B' fun o => e.ex a wi (X o)) h_step_10233
  have aux_sym_4544 := AuxNs207.aux_eq_lem_7095
    (aux_sym_5632 hH.inj (s, 1) t R'' fun v => AuxNs124.zmodDef_145 e (fun α => (h_step_20908 α).toAuxStruct96.toAuxStruct302) (ν v)) _ _ hAdd h_step_53020
  have aux_sym_6327 := AuxNs994.le_of_dist_lem_8 h_step_14244
  have aux_sym_6317 := MeasureMatrixNs51.sqrt_card_le_of_nnreal_lem e h_step_19518 h_step_50137 hE.aux_sym_2731 J' h_step_42737 V hX'
  have h_step_31127 : 2 * (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    have : 2 * Fintype.card Pl ≤ Fintype.card σ := by omega
    exact_mod_cast this
  have hΘ : (17 : ℝ) ≤ Θ := by
    have h2 : Real.log 2 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    have h3 := Real.log_two_gt_d9
    linarith [hE.aux_sym_10458]
  have aux_sym_7333 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have hS1 : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hM1
  have h_step_18055 : Real.sqrt (2 * Fintype.card Pl) ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_le_sqrt h_step_31127
  have hP' : Real.sqrt (Fintype.card Pl) ≤ Real.sqrt (Fintype.card σ : ℝ) :=
    Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card Pl)])
  have h_step_6475 : 0 ≤ o₁ sc := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_25833 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have h_step_48301 := aux_le_lem_5264 h_step_50137 (le_refl sc.T)
  have h_step_48917 := aux_le_lem_5264 h_step_50137 h_step_23726
  have h_step_10650 := aux_le_lem_9884 h_step_50137
  have h_step_32020 := sqrt_le_lem_27 h_step_50137 hM1 hE.aux_sym_2731
  have h_step_49146 := aux_le_lem_8985 h_step_50137 aux_sym_7333 h_step_26114 (h_step_17555 3 (by omega))
  have h_step_38790 : 30 / (t : ℝ) ≤ o₁ sc :=
    le_trans (div_le_div_of_nonneg_right (by linarith) (NNReal.coe_nonneg t)) h_step_49146
  have h_step_32936 : Θ ≤ Θ ^ C := le_self_pow₀ (by linarith) aux_sym_9176
  have f1 := mul_le_mul_of_nonneg_right h_step_18055 hH.fld_717
  have f2 : 20 * Real.sqrt (Fintype.card σ : ℝ) / sc.T ≤ 10 * Real.sqrt (Fintype.card σ : ℝ) * o₁ sc :=
    calc 20 * Real.sqrt (Fintype.card σ : ℝ) / sc.T = 10 * Real.sqrt (Fintype.card σ : ℝ) * (2 / sc.T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_step_48301 (by linarith)
  have aux_sym_2616 := mul_le_mul_of_nonneg_right hP'
    (add_nonneg (add_nonneg (div_nonneg (mul_nonneg (by linarith) h_step_25833) (by norm_num)) h_step_6475)
      (div_nonneg (by norm_num) (NNReal.coe_nonneg t)) : (0 : ℝ) ≤ Θ * Real.sqrt η / 2 + o₁ sc + 30 / t)
  have aux_sym_9157 := mul_le_mul_of_nonneg_left h_step_38790 hS0
  have aux_sym_3991 : (Fintype.card σ : ℝ) * aux_sym_7357.aux_decl_302 sc 1 ≤ Real.sqrt (Fintype.card σ : ℝ) * o₁ sc :=
    calc (Fintype.card σ : ℝ) * aux_sym_7357.aux_decl_302 sc 1
        = Real.sqrt (Fintype.card σ : ℝ) * (Real.sqrt (Fintype.card σ : ℝ) * aux_sym_7357.aux_decl_302 sc 1) := by
          rw [← mul_assoc, Real.mul_self_sqrt aux_sym_7333]
      _ ≤ _ := mul_le_mul_of_nonneg_left h_step_32020 hS0
  have aux_sym_2362 : (Fintype.card σ : ℝ) * (30 / t) ≤ o₁ sc :=
    calc (Fintype.card σ : ℝ) * (30 / t) = 30 * Fintype.card σ / t := by ring
      _ ≤ _ := h_step_49146
  have aux_sym_6272 : o₁ sc ≤ Real.sqrt (Fintype.card σ : ℝ) * o₁ sc := le_mul_of_one_le_left h_step_6475 hS1
  have g1 := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ Θ ^ C by linarith) (mul_nonneg hH.fld_717 hS0)
  have g2 := mul_le_mul_of_nonneg_right (show Θ / 2 ≤ Θ ^ C by linarith) (mul_nonneg h_step_25833 hS0)
  have aux_sym_8244 := mul_le_mul_of_nonneg_right (show (17 : ℝ) ≤ Θ ^ C by linarith) (mul_nonneg h_step_6475 hS0)
  linarith

end aux_sym_10207.aux_sym_5838.AuxNs994
