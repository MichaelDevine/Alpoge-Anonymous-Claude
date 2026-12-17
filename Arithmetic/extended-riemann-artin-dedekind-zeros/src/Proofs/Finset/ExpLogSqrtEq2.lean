module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodDistEq
public import Proofs.Measure.MeasureZmodDist61
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureFilterNnrealEq6

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.ExpLogNs22

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs77.MeasureFilterNs11

variable {w : aux_sym_9833.AuxNs1686}

theorem eq_of_nnreal_lem_338 {Γ : Type} [Fintype Γ] (a b : ℝ≥0) (y : AuxStruct302 w Γ) :
    AuxStruct302.smul a (AuxStruct302.smul b y) = AuxStruct302.smul (a * b) y := by
  apply aux_eq_lem_9321
  funext X
  simp only [AuxStruct302.smul, smul_smul]

theorem aux_eq_lem_9893 {Γ : Type} [Fintype Γ] (y : AuxStruct302 w Γ) : AuxStruct302.smul 1 y = y := by
  apply aux_eq_lem_9321
  funext X
  simp only [AuxStruct302.smul, one_smul]

theorem sqrt_lem {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) {q : ℕ} [NeZero q]
    {y y' : AuxStruct302 w (Box fun _ : σ => q)} {e : ℝ} (he : 0 ≤ e) (h : aux_sym_7087 y y' e) :
    aux_sym_7087 (nnrealDef_57 r y) (nnrealDef_57 r y') (r * Real.sqrt (r + 1) * e) := by
  unfold nnrealDef_57
  refine aux_lem_22123 (aux_sym_7087.aux_sym_254 _ (aux_sym_7087.aux_decl_151 fun l : Fin (r + 1) => aux_sym_7087.smul _ h)) ?_
  have hl : ∀ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e) ^ 2 ≤ ((r : ℝ) * e) ^ 2 := by
    intro l
    have h1 : (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) ≤ r := by
      rw [NNReal.coe_natCast]
      exact_mod_cast Nat.sub_le r l
    have h0 : 0 ≤ (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e := mul_nonneg (NNReal.coe_nonneg _) he
    exact pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_right h1 he) 2
  calc Real.sqrt (∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e) ^ 2)
      ≤ Real.sqrt (∑ _l : Fin (r + 1), ((r : ℝ) * e) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ => hl l)
    _ = r * Real.sqrt (r + 1) * e := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg r) he)]
        push_cast
        ring

theorem sqrt_card_of_log_lem_10 {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {h η : ℝ} {P : σ → aux_sym_2427}
    {q Q : ℕ} [NeZero q] [NeZero Q] {D R o ε : ℝ} (st : AuxStruct23 w sc h η P (fun _ => q) D R o ε)
    (hT : aux_sym_7357.auxDef_12108 sc) (h_step_38262 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ)) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_42608 : ∀ a, w.AuxNs3805 sc Q ((P a).aux_sym_3831 h η))
    (J : ∀ a, w.AuxNs3805 sc q ((P a).aux_sym_3831 h η)) :
    aux_sym_7087 st.y (AuxStruct302.aux_decl_151 fun a => (J a).toAuxStruct96.toAuxStruct302)
      (ε * Real.sqrt (Fintype.card σ) + 2 / sc.T * Real.sqrt (Fintype.card σ)) := by
  have hc : ∀ a, aux_sym_7087 (st.ζ a).toAuxStruct302 (J a).toAuxStruct96.toAuxStruct302 (2 / sc.T) := by
    intro a
    obtain ⟨ζ, hζ, -⟩ := aux_sym_7357.eq_of_log_nnreal_lem_2 hT h_step_38262 (J a)
    have h1 := aux_sym_7357.of_log_lem_32 hQ h_step_49029 (h_step_42608 a) (st.ζ a) ζ
    rw [hζ] at h1
    exact h1
  refine aux_lem_17280 st.aux_sym_3679 (aux_lem_22123 (aux_sym_7087.aux_decl_151 hc) (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (div_nonneg (by norm_num) (le_trans (by norm_num) sc.aux_sym_5686))]
  ring


theorem le_of_exp_lem_3 {η : ℝ} (hη : 0 < η) {k : ℤ}
    (hk : 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) : 0 ≤ k ∧ k < logDef_54 η := by
  obtain ⟨h1, h2⟩ := hk
  constructor
  · by_contra hneg
    push_neg at hneg
    have h3 : (k : ℝ) * η < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hneg) hη
    have h4 : Real.exp (k * η) < 1 := by
      have h5 := Real.exp_lt_exp.mpr h3
      rwa [Real.exp_zero] at h5
    linarith
  · have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
      rw [← Real.log_exp (((k : ℝ) + 1) * η)]
      exact Real.log_le_log (Real.exp_pos _) h2
    have h4 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have h5 : (k : ℝ) + 1 < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have aux_sym_10106 : Real.log 1.8 / η ≤ (logDef_54 η : ℝ) := by
      unfold logDef_54
      exact Int.le_ceil _
    have h7 : (k : ℝ) + 1 < (logDef_54 η : ℝ) := lt_of_lt_of_le h5 aux_sym_10106
    have h_step_21241 : k + 1 < logDef_54 η := by exact_mod_cast h7
    omega

theorem aux_lem_24601 {η : ℝ} (hη : 0 < η) {m : ℕ} {g : ℤ → ℕ} (hgm : ∀ k, g k ≤ m)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    (aux_sym_2427.aux_decl_583 g).AuxNs149 m 0 (logDef_54 η) := by
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · simp only [aux_sym_2427.aux_decl_583]
    by_cases h1 : j < g k <;> by_cases h2 : j' < g k <;> simp [h1, h2] <;> omega
  · simp only [aux_sym_2427.aux_decl_583]
    split_ifs <;> simp
  · simp only [aux_sym_2427.aux_decl_583]
    have := hgm k
    rw [if_neg (by omega)]
  · simp only [aux_sym_2427.aux_decl_583] at aux_sym_8036
    split_ifs at aux_sym_8036 with h1
    · exact le_of_exp_lem_3 hη (hg k (by omega))
    · exact absurd rfl aux_sym_8036

theorem aux_lem_24343 {η : ℝ} (hη : 0 < η) {m r : ℕ} (hr : 1 ≤ r) {g : ℤ → ℕ} (hgm : ∀ k, g k ≤ m)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (l : ℕ) :
    (nnrealDef_104 r g l).AuxNs149 m 0 (logDef_54 η) := by
  have hpos : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · simp only [nnrealDef_104]
    by_cases h2 : j' < g k
    · have h1 : j < g k := lt_of_le_of_lt hjj' h2
      rw [if_pos h2, if_pos h1]
      apply (div_le_div_iff_of_pos_right hpos).mpr
      have hN : 5 * r + (r - (l + j')) - (l + j' + 1 - g k) ≤ 5 * r + (r - (l + j)) - (l + j + 1 - g k) := by
        omega
      exact_mod_cast hN
    · rw [if_neg h2]
      exact zero_le'
  · simp only [nnrealDef_104]
    split_ifs
    · rw [div_le_one hpos]
      have hN : 5 * r + (r - (l + j)) - (l + j + 1 - g k) ≤ 10 * r := by omega
      exact_mod_cast hN
    · exact zero_le_one
  · simp only [nnrealDef_104]
    have := hgm k
    rw [if_neg (by omega)]
  · simp only [nnrealDef_104] at aux_sym_8036
    split_ifs at aux_sym_8036 with h1
    · exact le_of_exp_lem_3 hη (hg k (by omega))
    · exact absurd rfl aux_sym_8036

theorem aux_lem_19674 {r C C₄ ε o h T s t u v v₁ τ : ℝ} (hr : 1 ≤ r) (h_step_30400 : 1 ≤ C₄) (hC : 2 * C₄ ≤ C)
    (hε : 0 ≤ ε) (ho : 0 ≤ o) (hs : 1 ≤ s) (ht : 1 ≤ t) (hT : 0 < T) (hh : 0 < h) (hu : u ≤ τ)
    (h_step_41579 : 1 / T ≤ τ) (h_step_18337 : 1 / h ≤ τ) (hτ : 100 * τ ≤ v) (hv₁ : 100 * v₁ ≤ v) (h_step_23888 : 0 ≤ v₁) :
    (10 * r)⁻¹ * (3 * (4 * (C₄ * r ^ 2 * o + u) + 4 / (2 / 5 * h)) +
        3 * (4 * (r * t * (ε * s + 2 / T * s)) + 2 / (2 / 5 * h)) + v₁ * (s * t)) ≤
      (C * ε + C * r ^ 2 * o + v) * (s * t) := by
  have hr0 : 0 < r := by linarith
  have hP : 1 ≤ s * t := one_le_mul_of_one_le_of_one_le hs ht
  have h_step_31128 : 0 ≤ τ := le_trans (by positivity) h_step_41579
  have h_step_23650 : 4 / (2 / 5 * h) = 10 * (1 / h) := by field_simp <;> ring
  have h_step_269 : 2 / (2 / 5 * h) = 5 * (1 / h) := by field_simp <;> ring
  have aux_sym_10464 : 2 / T * s = 2 * (1 / T) * s := by ring
  rw [h_step_23650, h_step_269, aux_sym_10464, inv_mul_le_iff₀ (by positivity)]
  have aux_sym_9176 : 0 ≤ C := by linarith
  have h_step_3109 : 0 ≤ s * t := by linarith
  have hx1 : 12 * (C₄ * r ^ 2 * o) ≤ 10 * r * (C * r ^ 2 * o) * (s * t) := by
    have h_step_55372 : C ≤ r * C := le_mul_of_one_le_left aux_sym_9176 hr
    have h1b : r * C ≤ r * C * (s * t) := le_mul_of_one_le_right (by positivity) hP
    have h1 : 12 * C₄ ≤ 10 * r * C * (s * t) := by nlinarith
    have h2 : 0 ≤ r ^ 2 * o := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) h2]
  have hx2 : 12 * r * t * ε * s ≤ 10 * r * (C * ε) * (s * t) := by
    have h1 : 0 ≤ r * ε * (s * t) := by positivity
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 10 * C - 12 by linarith) h1]
  have hx3 : 24 * r * t * (1 / T) * s ≤ 24 * r * τ * (s * t) := by
    have h1 : 0 ≤ r * (s * t) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr h_step_41579) h1]
  have h_step_28230 : 12 * u + 30 * (1 / h) + 15 * (1 / h) ≤ 57 * τ := by linarith
  have aux_sym_10642 : 0 ≤ v := by linarith
  have h_step_13333 : 57 * τ + 24 * r * τ * (s * t) + v₁ * (s * t) ≤ 10 * r * v * (s * t) := by
    have h3 : 0 ≤ r * (s * t) := by positivity
    have h4 : 1 ≤ r * (s * t) := one_le_mul_of_one_le_of_one_le hr hP
    have h1 : 57 * τ ≤ 57 * r * τ * (s * t) := by nlinarith [mul_nonneg h_step_31128 (sub_nonneg.mpr h4)]
    have h2 : v₁ * (s * t) ≤ r * v₁ * (s * t) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg h_step_23888 h_step_3109)]
    nlinarith [mul_nonneg h3 (sub_nonneg.mpr hτ), mul_nonneg h3 (sub_nonneg.mpr hv₁), mul_nonneg h3 aux_sym_10642]
  nlinarith [hx1, hx2, hx3, h_step_28230, h_step_13333]

end aux_sym_10207.AuxNs259.ExpLogNs22
