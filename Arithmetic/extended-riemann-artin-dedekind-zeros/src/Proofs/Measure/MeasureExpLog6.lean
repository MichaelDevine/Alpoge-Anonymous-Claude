module

public import Proofs.Measure.MeasureExpLog5
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.General.LogNnrealDefs4
public import Proofs.Measure.MeasureDistExpNeZero2
public import Proofs.Measure.MeasureZmodExpLe3
public import Proofs.Measure.MeasureLogSqrtLe2
public import Proofs.Measure.MeasureNnreal3
public import Proofs.Measure.MeasureDistExp
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Measure.MeasureExpNnrealLt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

namespace MeasureExpNs6

private theorem aux_lem_30807 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y y' y'' : AuxStruct302 w Γ} {d d' : ℝ} (h : aux_sym_7087 y y' d)
    (h' : aux_sym_7087 y' y'' d') : aux_sym_7087 y y'' (d + d') :=
  fun X hX => (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

private theorem aux_lem_12792 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y y' : AuxStruct302 w Γ} {d d' : ℝ} (h : aux_sym_7087 y y' d)
    (hd : d ≤ d') : aux_sym_7087 y y' d' :=
  fun X hX => (h X hX).trans hd

private theorem aux_lem_836 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y : AuxStruct302 w Γ} {R R' o o' : ℝ} (h : AuxNs5581 y R o)
    (hR : R ≤ R') (ho : o ≤ o') : AuxNs5581 y R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, hd.trans ho⟩

private theorem aux_le_lem_6616 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : aux_sym_6449 Pl h_step_43816 σ) {q : σ → ℕ} (aux_sym_5406 : ∀ α, ∃ j : ℕ, q α = 2 ^ j) [∀ α, NeZero (e.aux_sym_4055 2 q α)] (α : σ) :
    (q α : ℝ) ≤ 2 * (e.aux_sym_4055 2 q α : ℝ) ∧ (e.aux_sym_4055 2 q α : ℝ) ≤ 2 * (q α : ℝ) := by
  have aux_sym_8036 := NeZero.ne (e.aux_sym_4055 2 q α)
  have aux_sym_2439 : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
  rcases hs : e.symm α with ⟨π, i⟩ | i
  · simp only [aux_sym_6449.aux_sym_4055, hs] at aux_sym_8036 ⊢
    split_ifs at aux_sym_8036 ⊢ with hi
    · push_cast
      constructor <;> linarith
    · obtain ⟨j, hj⟩ := aux_sym_5406 α
      have h2 : 2 ∣ q α := by
        rcases j with _ | j
        · simp [hj] at aux_sym_8036
        · exact ⟨2 ^ j, by rw [hj, pow_succ]; ring⟩
      obtain ⟨r, hr⟩ := h2
      rw [hr, Nat.mul_div_cancel_left r (by norm_num)]
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      push_cast
      constructor <;> linarith
  · simp only [aux_sym_6449.aux_sym_4055, hs]
    constructor <;> linarith

private theorem log_le_lem_487 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : aux_sym_6449 Pl h_step_43816 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] (aux_sym_5406 : ∀ α, ∃ j : ℕ, q α = 2 ^ j)
    [∀ α, NeZero (e.aux_sym_4055 2 q α)] (α : σ) :
    Real.log (q α) ≤ Real.log (e.aux_sym_4055 2 q α) + Real.log 2 ∧
      Real.log (e.aux_sym_4055 2 q α) ≤ Real.log (q α) + Real.log 2 := by
  obtain ⟨h1, h2⟩ := aux_le_lem_6616 e aux_sym_5406 α
  have hq : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hqa : (0 : ℝ) < e.aux_sym_4055 2 q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (e.aux_sym_4055 2 q α))
  constructor
  · have := Real.log_le_log hq h1
    rw [Real.log_mul two_ne_zero hqa.ne'] at this
    linarith
  · have := Real.log_le_log hqa h2
    rw [Real.log_mul two_ne_zero hq.ne'] at this
    linarith

private theorem le_of_nnreal_lem_105 {σ Pl h_step_43816 : Type} [Fintype σ] [Fintype Pl] {sc : AuxStruct286} {h η : ℝ} {m : ℕ}
    {k₀ k₁ : ℤ} {e : aux_sym_6449 Pl h_step_43816 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {k c : ℕ} {Θ lam ε ϖ : ℝ} {t : ℝ≥0}
    (h_step_46747 : ∀ π j, f (e.lo π) j ≤ f (e.up π) j) (hη : 0 < η) (hh : 0 ≤ h) (hΘ : 0 ≤ Θ) (aux_sym_6910 : 0 ≤ lam)
    (hε : 0 ≤ ε) (hT : 0 ≤ sc.T) : 0 ≤ logSqrtNnrealDef sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t := by
  unfold logSqrtNnrealDef
  have hwt : 0 ≤ ∑ π, ((aux_sym_2427.aux_decl_583 (f (e.up π))).wt η m k₀ k₁ - (aux_sym_2427.aux_decl_583 (f (e.lo π))).wt η m k₀ k₁) := by
    refine Finset.sum_nonneg fun π _ => sub_nonneg.2 ?_
    unfold aux_sym_2427.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
    have aux_sym_4200 : 0 ≤ Real.exp ((i + 1) * η) - Real.exp (i * η) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))
    refine mul_le_mul_of_nonneg_right ?_ aux_sym_4200
    unfold aux_sym_2427.aux_decl_583
    have := h_step_46747 π i
    split_ifs with h1 h2 <;> first | (exfalso; omega) | norm_num
  have h_step_11388 : 0 ≤ Real.log ((2 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  have h1 : 0 ≤ (A : ℝ) * h * (∑ π, ((aux_sym_2427.aux_decl_583 (f (e.up π))).wt η m k₀ k₁ -
      (aux_sym_2427.aux_decl_583 (f (e.lo π))).wt η m k₀ k₁)) * Real.log ((2 : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) hwt) h_step_11388
  have hb : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + (t : ℝ) +
      Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by
    have := mul_nonneg aux_sym_6910 (add_nonneg (add_nonneg (add_nonneg hε (Real.sqrt_nonneg ϖ))
      (Real.rpow_nonneg hη.le (1 / 4 : ℝ))) (Real.sqrt_nonneg (o₁ sc)))
    have := mul_nonneg (add_nonneg aux_sym_6910 hh) (Real.rpow_nonneg hT (-(1 / 300 : ℝ)))
    have := Real.sqrt_nonneg (k * lam * h * ϖ)
    have := t.coe_nonneg
    linarith
  have h2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card σ)) (pow_nonneg hΘ c)) hb
  exact add_nonneg h1 h2

private theorem aux_le_lem_8535 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) : 50 * sc.T ^ (-(1 / 2 : ℝ)) ≤ o₁ sc := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_38790 : (50 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have h1 : ((50 : ℝ) ^ (4 : ℕ)) ^ ((4 : ℕ) : ℝ)⁻¹ = 50 := Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    have h2 : ((50 : ℝ) ^ (4 : ℕ)) ^ ((4 : ℕ) : ℝ)⁻¹ ≤ sc.T ^ ((4 : ℕ) : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) (le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)) (by positivity)
    rw [h1] at h2
    have h4 : ((4 : ℕ) : ℝ)⁻¹ = 1 / 4 := by norm_num
    rwa [h4] at h2
  have hsplit : o₁ sc = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ ((1 / 2 : ℝ) - 1 / 243) := by
    unfold o₁ aux_sym_7357.aux_decl_302
    rw [← Real.rpow_add aux_sym_4786]
    norm_num
  have hmono : sc.T ^ (1 / 4 : ℝ) ≤ sc.T ^ ((1 / 2 : ℝ) - 1 / 243) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  rw [hsplit]
  have hX : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg aux_sym_4786.le _
  nlinarith

private theorem aux_le_lem_369 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {o h_step_27043 M t : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ)))
    (hδ : h_step_27043 ≤ (sc.T)⁻¹) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) (ht : sc.T ≤ t) :
    4 * (o + 3 * h_step_27043 + (M + 3) / sc.T) + 10 / t ≤ o₁ sc := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hX := aux_le_lem_8535 hT
  have hinv : (sc.T)⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_26114 : (M + 3) / sc.T ≤ 4 * sc.T ^ (-(1 / 2 : ℝ)) := by
    have aux_sym_3753 : 1 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow aux_sym_9572 (by norm_num)
    have h1 : (M + 3) / sc.T ≤ 4 * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ)) := by
      rw [Real.rpow_neg_one, div_eq_mul_inv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 aux_sym_4786.le)
    rw [← Real.rpow_add aux_sym_4786] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)) (by norm_num))
  have aux_sym_9449 : 0 < t := by linarith
  have h_step_7440 : 10 / t ≤ 10 * (sc.T)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ aux_sym_4786 ht) (by norm_num)
  have h_step_54353 : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg aux_sym_4786.le _
  linarith

end MeasureExpNs6

open MeasureExpNs6

theorem log_sqrt_le_lem_33 (hS : aux_sym_9833.expNnrealDef_4) : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : aux_sym_6449 Pl h_step_43816 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (e.aux_sym_4055 2 q α)] {D R o ε S S₁ h_step_27043 : ℝ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : AuxNs327 sc h η m k₀ k₁ e f A q 2 ν Hn J ϖ lam t),
    aux_sym_6649 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (q α)) → (∀ α, Real.log (e.aux_sym_4055 2 q α) ≤ z) →
    (∀ α, Real.log (q α) ≤ z) → 1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    AuxNs207.AuxStruct74 S S₁ h_step_27043 → h_step_27043 ≤ (sc.T)⁻¹ → R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + logSqrtNnrealDef sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 → Real.log S₁ ≤ Θ →
    1 ≤ Fintype.card σ → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.aux_sym_4055 2 q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    ∀ s : AuxStruct23 w sc h η (auxDef_10359 A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ), aux_decl_575 2 ν Hn wi ∧
        (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 5) ≤ R' ∧
        (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6) ∧
        ∃ s₁ : AuxStruct23 w sc h η (nnrealDef_75 e h η lam A f) (e.aux_sym_4055 2 q)
            (D + logSqrtNnrealDef sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S)
            (R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 50 * h_step_27043 + 10 / t)
            (ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 2 * o₁ sc),
          s₁.y = e.nnrealDef_8 hH.inj wi t R' hH.aux_sym_1605 s.y ∧
          ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (auxDef_10359 A f)) s.y lo U δ →
            aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_75 e h η lam A f)) s₁.y lo (U - Real.log Hn - 20 * Real.log sc.T)
              (δ + 100 * (o + 3 * h_step_27043) + 2 * o₁ sc + 100 / t + Θ * Real.sqrt η) := by
  obtain ⟨c₄, h₄⟩ := log_sqrt_le_lem_15
  obtain ⟨h_step_17870, h₅⟩ := log_sqrt_le_lem_68 hS
  obtain ⟨c₆, h₆⟩ := log_sqrt_ne_zero_lem_2 hS
  refine ⟨c₄ + h_step_17870 + c₆ + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_step_43816 _ _ _ _ e f A q _ _ D R o ε S S₁ h_step_27043 k ν Hn J ϖ lam t hH hE ht hSup
    h_step_50983 hqa hqz aux_sym_10234 h_step_12873 h_step_22233 h_step_51072 h_step_11209 h_step_43533 h_step_10213 hδr h_step_46481 h_step_23479 hD0 h_step_48966 h_step_6475 h_step_52891 hε0 aux_sym_3785 h_step_3475 h_step_15378 hUT h_step_50127 h_step_32828 hM1
    h_step_48617 h5 h_step_2772 h_step_41701 s
  have h_step_50137 := hE.aux_sym_4140
  have aux_sym_2979 : (10 : ℝ) ^ 6 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h_step_50137.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) aux_sym_2979
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_2986 : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := le_trans (le_trans Real.exp_one_lt_d9.le (by norm_num)) aux_sym_2979
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
  have h_step_31917 : 0 ≤ Real.log sc.T := by linarith
  have h_step_34751 : Real.log 2 ≤ Real.log sc.T :=
    Real.log_le_log (by norm_num) (le_trans (by norm_num) aux_sym_2979)
  have h_step_36657 : 1 ≤ Θ := h_step_2986.trans hE.aux_sym_10458
  have hc₄ : c₄ ≤ c₄ + h_step_17870 + c₆ + 1 := by omega
  have h_step_26086 : h_step_17870 ≤ c₄ + h_step_17870 + c₆ + 1 := by omega
  have h_step_48336 : c₆ ≤ c₄ + h_step_17870 + c₆ + 1 := by omega
  have aux_sym_446 : ∀ c' ≤ c₄ + h_step_17870 + c₆ + 1, (c' : ℝ) * Real.log sc.T ≤ ((c₄ + h_step_17870 + c₆ + 1 : ℕ) : ℝ) * Real.log sc.T :=
    fun c' hc' => mul_le_mul_of_nonneg_right (by exact_mod_cast hc') h_step_31917
  have h_step_13241 : ∀ c' ≤ c₄ + h_step_17870 + c₆ + 1, sc.T ^ c' ≤ (t : ℝ) := fun c' hc' => (pow_le_pow_right₀ aux_sym_9572 hc').trans ht
  have h_step_14812 : ∀ c' ≤ c₄ + h_step_17870 + c₆ + 1, Θ ^ c' ≤ Θ ^ (c₄ + h_step_17870 + c₆ + 1) := fun c' hc' => pow_le_pow_right₀ h_step_36657 hc'
  have h_step_23726 : sc.T ≤ (t : ℝ) := (le_self_pow₀ aux_sym_9572 (by omega)).trans ht
  have aux_sym_9449 : (0 : ℝ) < t := by linarith
  have h_step_23650 : 1 ≤ h := aux_sym_9572.trans (h_step_23726.trans hH.aux_sym_3801)
  have aux_sym_8602 : 0 ≤ h := by linarith
  have h_step_41741 : 0 ≤ lam := by linarith [hH.aux_sym_6560]
  have h_step_47700 := hH.fld_717
  have h_step_12313 : 1 ≤ Hn := by
    have hk := hH.aux_sym_4204
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, by omega⟩
    have h_step_48525 : (1 : ℝ) ≤ (ν ⟨0, by omega⟩ : ℝ) := by exact_mod_cast h1
    linarith
  have h_step_38067 : 0 ≤ Real.log Hn := Real.log_nonneg h_step_12313
  have h_step_37909 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have h_step_13124 : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    have := Real.sqrt_le_sqrt h_step_37909
    rwa [Real.sqrt_one] at this
  have h_step_28603 : (1 : ℝ) ≤ S₁ := le_trans (by norm_num) h_step_10213.fld_2679
  have h_step_39859 : 0 ≤ Real.log S₁ := Real.log_nonneg h_step_28603
  have h_step_39578 : 0 ≤ Real.log S := Real.log_nonneg (le_trans (by norm_num) h_step_10213.fld_1307)
  have h_step_27875 : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ := mul_nonneg (Real.sqrt_nonneg _) h_step_39859
  have h_step_14066 := fun α => log_le_lem_487 e hH.aux_sym_4335 α
  have h_step_35219 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) aux_sym_10234) h_step_12873
  have h_step_20889 : 0 ≤ ((c₄ + h_step_17870 + c₆ + 1 : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_step_31917
  have hG : sc.T ≤ sc.G := sc.aux_sym_10381
  have h_step_41708 : h ≤ sc.G := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right aux_sym_8602 aux_sym_9572
    have h2 : h * sc.T ≤ (h * sc.T) ^ (c₄ + h_step_17870 + c₆ + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572) (by omega)
    exact h1.trans (h2.trans hE.fld_2759)
  have aux_sym_4939 : (100 : ℝ) ≤ sc.G := le_trans (le_trans (by norm_num) aux_sym_2979) hG
  have h_step_13761 : logSqrtNnrealDef sc h η m k₀ k₁ e f A 2 k c₆ Θ lam ε ϖ t ≤
      logSqrtNnrealDef sc h η m k₀ k₁ e f A 2 k (c₄ + h_step_17870 + c₆ + 1) Θ lam ε ϖ t :=
    le_of_nnreal_lem_49 h_step_48336 h_step_36657 h_step_41741 hε0 h_step_47700 aux_sym_8602
  have h_step_26058 : 0 ≤ logSqrtNnrealDef sc h η m k₀ k₁ e f A 2 k (c₄ + h_step_17870 + c₆ + 1) Θ lam ε ϖ t :=
    le_of_nnreal_lem_105 (fun π j => (hH.aux_sym_3472 π j).1) hH.fld_2681 aux_sym_8602 (by linarith) h_step_41741 hε0 aux_sym_4786.le
  have h_step_19550 : 0 ≤ 100 * S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_step_39578
  have h_step_19628 : D ≤ S / 10 ^ 10 := by linarith
  have hRS : R ≤ S₁ / 2 := by linarith
  have h_step_5632 : (k : ℝ) * Θ ^ c₆ * ϖ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h_step_14812 c₆ h_step_48336) (Nat.cast_nonneg k)) h_step_47700) h_step_48617
  obtain ⟨wi, R', h_step_26073, h_step_25986, h_step_29233, aux_sym_8683⟩ := h₆ hH (aux_sym_6649.mono h_step_48336 hE) (h_step_13241 c₆ h_step_48336) hSup h_step_15378 h_step_3475
    (fun α => ⟨by linarith [h_step_50983 α, (h_step_14066 α).1, aux_sym_446 c₆ h_step_48336], hqz α, hqa α⟩) aux_sym_10234 h_step_12873 h_step_22233 h_step_51072 h_step_11209 h_step_43533 h_step_10213 hδr
    h_step_46481 h_step_23479 hD0 (le_trans (by linarith) h_step_48966) h_step_32828 hM1 (fun v v' => by omega) h_step_6475 h_step_52891 hε0 aux_sym_3785 h_step_5632
    (fun α => ⟨by linarith [(h5 α).1, aux_sym_446 c₆ h_step_48336], by linarith [(h5 α).2, aux_sym_446 c₆ h_step_48336]⟩) h_step_2772
    (fun α => by linarith [h_step_41701 α, aux_sym_446 c₆ h_step_48336]) hUT s
  have hcell : ∀ α, ∃ ζ : ZmodDistLogStruct2 w sc (e.aux_sym_4055 2 q α) (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) α), aux_sym_7357.ZmodNnrealStruct ζ := by
    intro α
    exact (hSup _ (of_nnreal_lem_446 hH α)).2 (e.aux_sym_4055 2 q α)
      (by linarith [h_step_50983 α, (h_step_14066 α).1])
      (by linarith [h_step_3475 α, (h_step_14066 α).2])
  choose ζ' hζ' using hcell
  have h_step_14737 : (t : ℝ) * sc.G ^ 5 + 2 ≤ ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have h_step_45639 : ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) ≤ sc.G ^ 7 := by
    have hx : 0 ≤ (t : ℝ) * sc.G ^ 5 := by positivity
    have h1 := Nat.ceil_lt_add_one hx
    have h2 : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 :=
      calc (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 :=
            mul_le_mul_of_nonneg_right ((hH.aux_sym_3801).trans h_step_41708) (by positivity)
        _ = sc.G ^ 6 := by ring
    have h3 : 100 ≤ sc.G ^ 6 := le_trans aux_sym_4939 (le_self_pow₀ (by linarith) (by norm_num))
    have h5 : sc.G ^ 6 * 2 ≤ sc.G ^ 7 := by
      rw [show sc.G ^ 7 = sc.G ^ 6 * sc.G by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    push_cast
    linarith only [h1, h2, h3, h5]
  have h_step_996 : R' ≤ ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 := by
    have h1 : (R' : ℝ) ≤ (t : ℝ) * sc.G ^ 5 := by
      refine h_step_29233.trans (mul_le_mul_of_nonneg_left ?_ aux_sym_9449.le)
      linarith
    have h2 : (R' : ℝ) ≤ ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) := h1.trans (by linarith only [h_step_14737])
    exact_mod_cast h2
  have hrange : R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ (R' : ℝ) / t := by
    rw [le_div_iff₀ aux_sym_9449]
    linarith only [h_step_25986, aux_sym_9449]
  have aux_sym_9320 : ∀ v, AuxNs5581 (e.auxDef_15 (ν v) s.y) (R' / t) (o + 3 * h_step_27043) := fun v =>
    aux_lem_836 (aux_lem_11380 (log_sqrt_lem_7 e (ν v) h_step_10213 hqz aux_sym_10234 h_step_23479 hRS h_step_19628 s.rat)) hrange le_rfl
  have h_step_4015 : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ)) / t := by
    rw [le_div_iff₀ aux_sym_9449]
    have hM : (Fintype.card σ : ℝ) ≤ sc.G :=
      h_step_35219.trans ((Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num : (1 / 1000 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one]; exact hG))
    have aux_sym_7803 : 2 ≤ sc.G ^ 2 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have aux_sym_7114 : 2 ≤ sc.G ^ 3 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have h_step_6722 : sc.G * Fintype.card σ ≤ sc.G ^ 2 :=
      calc sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left hM (by linarith)
        _ = sc.G ^ 2 := by ring
    have h_step_35520 : Real.sqrt (Fintype.card σ) ≤ (Fintype.card σ : ℝ) :=
      calc Real.sqrt (Fintype.card σ) = Real.sqrt (Fintype.card σ) * 1 := by ring
        _ ≤ Real.sqrt (Fintype.card σ) * Real.sqrt (Fintype.card σ) :=
          mul_le_mul_of_nonneg_left h_step_13124 (Real.sqrt_nonneg _)
        _ = Fintype.card σ := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have h_step_36921 : Real.log sc.T ≤ sc.G := by linarith [Real.log_le_sub_one_of_pos aux_sym_4786]
    have aux_sym_9614 : Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ sc.G * sc.G :=
      mul_le_mul (h_step_35520.trans hM) h_step_36921 h_step_31917 (by linarith)
    have h_step_9872 : 62 ≤ sc.G ^ 3 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have aux_sym_6163 : 61 * sc.G ^ 2 + 1 ≤ sc.G ^ 5 := by
      have h_step_21241 := mul_le_mul_of_nonneg_left h_step_9872 (by positivity : (0 : ℝ) ≤ sc.G ^ 2)
      have h_step_256 : sc.G ^ 2 * sc.G ^ 3 = sc.G ^ 5 := by ring
      have h_step_42554 : sc.G * sc.G = sc.G ^ 2 := by ring
      linarith only [h_step_21241, h_step_256, aux_sym_7803]
    have h7 : (sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1) * (t : ℝ) ≤
        sc.G ^ 5 * t := by
      refine mul_le_mul_of_nonneg_right ?_ aux_sym_9449.le
      have h_step_42554 : sc.G * sc.G = sc.G ^ 2 := by ring
      linarith only [h_step_6722, aux_sym_6163, aux_sym_9614, h_step_42554]
    linarith only [h7, h_step_14737]
  have aux_sym_6035 : 0 ≤ h_step_27043 := (div_nonneg zero_le_one (by linarith)).trans h_step_10213.fld_1423
  have h_step_37393 : 0 ≤ ((Fintype.card σ : ℝ) + 3) / sc.T := div_nonneg (by positivity) aux_sym_4786.le
  have h_step_10034 : ∀ v, AuxNs5581 (e.auxDef_15 (ν v) (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302))
      ((((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ)) / t) (o + 3 * h_step_27043 + (Fintype.card σ + 3) / sc.T) := fun v =>
    aux_lem_836 (log_sqrt_of_nnreal_lem e s.ζ s.good (ν v) h_step_50137 h_step_35219) h_step_4015 (by linarith)
  have h_step_55286 := of_nnreal_lem_377 hH.inj hH.aux_sym_1605 wi (by have := hH.aux_sym_4204; omega) h_step_26073.2.2 hH.aux_sym_2130 h_step_996
    (fun v => aux_lem_836 (aux_sym_9320 v) le_rfl (by linarith)) h_step_10034 s.aux_sym_3679
  have h_step_35691 := h₅ hH (aux_sym_6649.mono h_step_26086 hE) (h_step_13241 h_step_17870 h_step_26086) h_step_22233 hSup h_step_26073 h_step_14737 h_step_45639
    (fun α => ⟨by linarith [h_step_50983 α, aux_sym_446 h_step_17870 h_step_26086, Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)],
      by linarith [h_step_50983 α, (h_step_14066 α).1, aux_sym_446 h_step_17870 h_step_26086], hqz α, hqa α⟩) h_step_12873 h_step_15378 h_step_3475
    (fun α => ⟨by linarith [(h5 α).1, aux_sym_446 h_step_17870 h_step_26086], by linarith [(h5 α).2, aux_sym_446 h_step_17870 h_step_26086]⟩) h_step_2772
    (fun α => by linarith [h_step_41701 α, aux_sym_446 h_step_17870 h_step_26086]) hUT hM1 s.ζ ζ' s.good hζ'
  have h_step_1806 := aux_le_lem_369 h_step_50137 h_step_52891 hδr h_step_35219 h_step_23726
  have h_step_11874 : Θ ^ h_step_17870 * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) ≤
      Θ ^ (c₄ + h_step_17870 + c₆ + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h_step_14812 h_step_17870 h_step_26086)
      (add_nonneg (add_nonneg (Real.sqrt_nonneg ϖ) (Real.rpow_nonneg hH.fld_2681.le _)) (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _)
  have h_step_44402 : 0 ≤ o₁ sc := Real.rpow_nonneg aux_sym_4786.le _
  have hno := mul_le_mul_of_nonneg_left h_step_13124 h_step_44402
  have h_step_25721 : aux_sym_7087 (e.nnrealDef_8 hH.inj wi t R' hH.aux_sym_1605 s.y) (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302)
      ((ε + Θ ^ (c₄ + h_step_17870 + c₆ + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 2 * o₁ sc) * Real.sqrt (Fintype.card σ)) := by
    refine aux_lem_12792 (aux_lem_30807 h_step_55286 h_step_35691) ?_
    linarith only [h_step_11874, h_step_1806, hno]
  refine ⟨wi, R', h_step_26073, h_step_25986, h_step_29233.trans (mul_le_mul_of_nonneg_left (by linarith) aux_sym_9449.le),
    ⟨ζ', hζ', e.nnrealDef_8 hH.inj wi t R' hH.aux_sym_1605 s.y, aux_lem_32701 aux_sym_8683 le_rfl (by linarith) le_rfl, h_step_25721⟩, rfl,
    fun δ hδ => ?_⟩
  exact h₄ hH (aux_sym_6649.mono hc₄ hE) (h_step_13241 c₄ hc₄) h_step_22233 hSup h_step_26073 hqz h_step_12873 h_step_15378 hUT h_step_3475 s.y aux_sym_9320 hδ

end aux_sym_10207.aux_sym_5838

end
