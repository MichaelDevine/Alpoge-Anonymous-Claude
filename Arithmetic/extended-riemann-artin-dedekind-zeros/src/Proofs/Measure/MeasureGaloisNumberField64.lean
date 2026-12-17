module

public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero35
public import Proofs.Measure.MeasureGaloisNumberFieldLe172
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero39
public import Proofs.Measure.MeasurableMeasureIntegrableEq32
public import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs5495
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs92

open Classical in
def aux_sym_6888 (E : AuxNs3964 L) (r : ℕ) : AuxNs2220 L := fun τ j => if j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ, j) = (τ, j) then r else 0

open Classical in
def algHomDef_147 (W : (L ≃ₐ[ℚ] L) × ℕ) (r : ℕ) : AuxNs2220 L := fun τ j => if (τ, j) = W then r else 0

theorem eq_of_alg_hom_lem_75 (E : AuxNs3964 L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (h : E.aux_sym_7328 - E.m₁ ≤ j) (hj : j < E.aux_sym_7328) :
    E.auxDef_12773 (τ, j) = (τ, j) := by
  have hk : (E.aux_sym_7328 - 1 - j) / E.m₁ = 0 := Nat.div_eq_of_lt (by have := E.fld_423; omega)
  show (E.aux_sym_2504⁻¹ ^ ((E.aux_sym_7328 - 1 - j) / E.m₁) * τ, j + (E.aux_sym_7328 - 1 - j) / E.m₁ * E.m₁) = (τ, j)
  rw [hk, pow_zero, one_mul, zero_mul, add_zero]

theorem le_of_alg_hom_lem_37 (E : AuxNs3964 L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.auxDef_252) :
    V.2 < E.aux_sym_7328 ∧ E.aux_sym_7328 - E.m₁ ≤ V.2 ∧ E.auxDef_12773 V = V := by
  classical
  have hm := E.fld_423
  simp only [AuxNs3964.auxDef_252, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range] at hV
  obtain ⟨⟨τ', j'⟩, hj', rfl⟩ := hV
  simp only at hj'
  have h1 := Nat.mod_add_div (E.aux_sym_7328 - 1 - j') E.m₁
  have h3 := Nat.mod_lt (E.aux_sym_7328 - 1 - j') (show 0 < E.m₁ by omega)
  rw [mul_comm] at h1
  have hlt : (E.auxDef_12773 (τ', j')).2 < E.aux_sym_7328 := by
    show j' + (E.aux_sym_7328 - 1 - j') / E.m₁ * E.m₁ < E.aux_sym_7328
    omega
  have aux_sym_1561 : E.aux_sym_7328 - E.m₁ ≤ (E.auxDef_12773 (τ', j')).2 := by
    show E.aux_sym_7328 - E.m₁ ≤ j' + (E.aux_sym_7328 - 1 - j') / E.m₁ * E.m₁
    omega
  exact ⟨hlt, aux_sym_1561, eq_of_alg_hom_lem_75 E _ aux_sym_1561 hlt⟩

theorem aux_le_lem_9182 (E : AuxNs3964 L) {a b : ℕ} (h : a ≤ b) : E.expDef_32 a ≤ E.expDef_32 b := by
  unfold AuxNs3964.expDef_32
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) E.g.fld_2271.le
  have hab : (a : ℝ) ≤ b := by exact_mod_cast h
  have hN : (0 : ℝ) ≤ E.N₁ := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hN) E.g.fld_2681.le

open Classical in
theorem aux_lem_323 (E : AuxNs3964 L) (σ : ℕ → ℝ) (r : ℕ) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.auxDef_252)
    (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.algHomDef_92 (E.algHomDef_114 (fun _ => σ) r) V τ j k =
      if (τ, j) = V ∧ k < r then (σ k / (E.A : ℝ)).toNNReal else 0 := by
  obtain ⟨h1, -, h3⟩ := le_of_alg_hom_lem_37 E hV
  simp only [AuxNs3964.algHomDef_92, AuxNs3964.algHomDef_114]
  by_cases hx : (τ, j) = V
  · subst hx
    have h_step_48525 : j < E.aux_sym_7328 := h1
    by_cases hk : k < r
    · rw [if_pos h3, if_pos ⟨h_step_48525, h3, hk⟩, if_pos ⟨rfl, hk⟩]
    · rw [if_pos h3, if_neg (fun h => hk h.2.2), if_neg (fun h => hk h.2)]
  · rw [if_neg (show ¬((τ, j) = V ∧ k < r) from fun h => hx h.1)]
    split_ifs with ha hb
    · exact (hx (hb.2.1.symm.trans ha)).elim
    · rfl
    · rfl

theorem le_of_alg_hom_lem_90 (E : AuxNs3964 L) {v : AuxNs4072 L} {f : AuxNs2220 L} (aux_sym_6589 : ∀ τ j k, v τ j k ≤ 1)
    (hf : ∀ τ j k, v τ j k ≠ 0 → k < f τ j) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.aux_sym_8338 v τ k μ ≤ E.aux_sym_205 f τ k μ := by
  simp only [AuxNs3964.aux_sym_8338, AuxNs3964.aux_sym_205]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hk : k < f τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left zero_le (aux_sym_6589 τ j k)
  · have h0 : v τ j k = 0 := by
      by_contra h
      exact hk (hf τ j k h)
    rw [if_neg hk, h0, zero_mul]

theorem le_of_alg_hom_lem_93 (E : AuxNs3964 L) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.algHomFinsetSumDef_4 (aux_sym_6888 E r) V ≤ r := by
  classical
  unfold AuxNs3964.algHomFinsetSumDef_4
  rw [Finset.sum_eq_single V]
  · simp only [aux_sym_6888]
    split_ifs <;> omega
  · intro b hb h_step_35645
    simp only [Finset.mem_filter] at hb
    simp only [aux_sym_6888]
    rw [if_neg]
    rintro ⟨_, hfix⟩
    exact h_step_35645 (hfix.symm.trans hb.2)
  · intro hV
    simp only [aux_sym_6888]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hV (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr h1⟩, h2⟩)

theorem le_of_alg_hom_lem_10 (E : AuxNs3964 L) (W : (L ≃ₐ[ℚ] L) × ℕ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.algHomFinsetSumDef_4 (algHomDef_147 W r) V ≤ r := by
  unfold AuxNs3964.algHomFinsetSumDef_4
  simp only [algHomDef_147, Prod.mk.eta, Finset.sum_ite_eq', Finset.sum_ite_eq]
  split_ifs <;> omega

theorem aux_lem_1514 (E : AuxNs3964 L) {m r q : ℕ} (h : E.auxDef_6628 m (2 * r) q) : E.AuxNs421 m r q := by
  obtain ⟨h1, h2, h3⟩ := h
  have h_step_42166 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hP1 : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have h_step_51132 : E.Υ ^ 2 ≤ E.Υ ^ 4 := Nat.pow_le_pow_right h_step_42166 (by norm_num)
  refine ⟨?_, ?_, h3⟩
  · have h_step_54321 : (E.Υ : ℝ) ^ 2 ≤ (E.Υ : ℝ) ^ 4 := by exact_mod_cast h_step_51132
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    by_cases hY : 0 ≤ E.sc.Y ^ m
    · exact (mul_le_mul_of_nonneg_left h_step_54321 hY).trans h1
    · push_neg at hY
      nlinarith [mul_nonneg (neg_nonneg.mpr hY.le) (sq_nonneg (E.Υ : ℝ))]
  · calc E.P ^ r * E.Υ ^ 2 ≤ E.P ^ (2 * r) * E.Υ ^ 4 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hP1 (by omega)) h_step_51132
      _ ≤ q := h2

end MeasureGaloisNs92

open MeasureGaloisNs92 in
theorem aux_decl_171 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : aux_sym_1797 → aux_sym_8728 E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) →
      (∀ j, σ j - σ (j + 1) ≤ E.expDef_32 (E.aux_sym_7328 - E.m₁)) →
      aux_sym_7570 E.w E.sc m q → E.auxDef_6628 m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → AuxNs2909 X →
      E.auxDef_5233 * (E.auxDef_252.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 - E.g.β ^ 2 * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.A • E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_114 (fun _ => σ) r)) q X) (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) := by
  intro k
  obtain ⟨k', c₁, hC⟩ := aux_sym_2126 hH (k + 4)
  obtain ⟨c₂, hR⟩ := aux_le_lem_2430 hH k'
  obtain ⟨c₃, hU⟩ := dist_sum_eq_zero_lem_2 hH (k + 2)
  obtain ⟨c₄, hN⟩ := log_finset_eq_zero_lem (L := L) 0
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun E hE m r q _ σ X hm hrm h_step_38147 hmn hanti h_step_27709 h_step_41279 aux_sym_5024 aux_sym_8976 h_step_12497
    aux_sym_2784 h_step_4337 hX => ?_⟩
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (by omega)
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (by omega)
  have h_step_29921 : E.AuxNs149 c₃ := hE.mono (by omega)
  have h_step_27359 : E.AuxNs149 c₄ := hE.mono (by omega)
  have hβ := E.g.fld_2271
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : 0 < E.Z := by linarith
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    show ((E.g.β * E.Z).toNNReal : ℝ) = _
    exact Real.coe_toNNReal _ (mul_pos hβ h_step_1054).le
  have h_step_51935 : (0 : ℝ) < E.A := by rw [hA]; exact mul_pos hβ h_step_1054
  have h_step_37854 : (E.A : ℝ) ≠ 0 := h_step_51935.ne'
  have h_step_17432 : ∀ j, 0 ≤ σ j := by
    intro j
    by_cases hj : j < r
    · have := hanti hj.le
      rw [h_step_41279 r le_rfl] at this
      exact this
    · rw [h_step_41279 j (by omega)]
  have h_step_25315 : (r : ℝ) ≤ E.Z := le_trans (by exact_mod_cast hrm) h_step_38147
  have h_step_43660 : (r : ℝ) ≤ E.Z ^ 3 := h_step_25315.trans (by nlinarith)
  have h_step_52402 : E.AuxNs421 m r q := aux_lem_1514 E aux_sym_2784
  have h_step_37655 : ∀ V ∈ E.auxDef_252, E.auxDef_5233 * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) - E.g.β * (E.Z ^ (k + 4))⁻¹ ≤
      E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_92 (E.algHomDef_114 (fun _ => σ) r) V)) q X) (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) := by
    intro V hV
    obtain ⟨τ, i⟩ := V
    obtain ⟨hi, hlo, -⟩ := le_of_alg_hom_lem_37 E hV
    have hi' : i < E.aux_sym_7328 := hi
    have h_step_50089 : E.aux_sym_7328 - E.m₁ ≤ i := hlo
    have hv1 : ∀ τ' j k, E.algHomDef_92 (E.algHomDef_114 (fun _ => σ) r) (τ, i) τ' j k ≤ 1 := by
      intro τ' j k
      rw [aux_lem_323 E σ r hV]
      split_ifs
      · rw [← Real.toNNReal_one]
        exact Real.toNNReal_le_toNNReal ((div_le_one h_step_51935).mpr (h_step_27709 k))
      · exact zero_le_one
    have h_step_27353 : ∀ τ' j k, E.algHomDef_92 (E.algHomDef_114 (fun _ => σ) r) (τ, i) τ' j (k + 1) ≤
        E.algHomDef_92 (E.algHomDef_114 (fun _ => σ) r) (τ, i) τ' j k := by
      intro τ' j k
      rw [aux_lem_323 E σ r hV, aux_lem_323 E σ r hV]
      split_ifs with h1 h2 h2
      · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (hanti (Nat.le_succ k)) h_step_51935.le)
      · exact (h2 ⟨h1.1, Nat.lt_of_succ_lt h1.2⟩).elim
      · exact zero_le
      · exact le_rfl
    have hvm : ∀ τ' j k, m ≤ k → E.algHomDef_92 (E.algHomDef_114 (fun _ => σ) r) (τ, i) τ' j k = 0 := by
      intro τ' j k hk
      rw [aux_lem_323 E σ r hV, if_neg]
      rintro ⟨_, hk'⟩
      omega
    have h_step_26461 := MeasurableMeasureNs74.aux_lem_32151 E hv1 h_step_27353 hvm
    have hvf : ∀ τ' j k, E.algHomDef_92 (E.algHomDef_114 (fun _ => σ) r) (τ, i) τ' j k ≠ 0 →
        k < algHomDef_147 (τ, i) r τ' j := by
      intro τ' j k h
      rw [aux_lem_323 E σ r hV] at h
      split_ifs at h with hc
      · simp only [algHomDef_147]
        rw [if_pos hc.1]
        exact hc.2
      · exact (h rfl).elim
    have h_step_51779 := hR E h_step_26162 m r _ (algHomDef_147 (τ, i) r) hm h_step_38147 hmn h_step_43660
      (fun τ' j => by simp only [algHomDef_147]; split_ifs <;> omega) h_step_26461
      (fun τ' j μ => le_of_alg_hom_lem_90 E hv1 hvf τ' j μ) (fun V' => le_of_alg_hom_lem_10 E (τ, i) r V')
    have hst : ∀ j, σ j - σ (j + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ σ j - σ (j + 1) ∧ σ j - σ (j + 1) ≤ E.expDef_32 i) := by
      intro j
      by_cases hj : j < r
      · rcases aux_sym_5024 j hj with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, (aux_sym_8976 j).trans (aux_le_lem_9182 E h_step_50089)⟩
      · left
        rw [h_step_41279 j (by omega), h_step_41279 (j + 1) (by omega), sub_zero]
    have hc := hC E h_step_20940 m m r q σ σ τ i _ X hm le_rfl hrm h_step_38147 hmn hi' hanti
      (fun j => (h_step_27709 j).trans_eq hA) h_step_41279 h_step_41279 (fun _ => le_rfl) hst ⟨hm, hmn, h_step_38147, h_step_26461, h_step_12497⟩ h_step_51779 h_step_52402
      h_step_4337 hX
    have hs : ∑ j ∈ Finset.range r,
        σ j * ((E.algHomDef_92 (E.algHomDef_114 (fun _ => σ) r) (τ, i) τ i j : ℝ≥0) : ℝ) =
        (∑ j ∈ Finset.range r, σ j ^ 2) / E.A := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [aux_lem_323 E σ r hV, if_pos ⟨rfl, Finset.mem_range.mp hj⟩,
        Real.coe_toNNReal _ (div_nonneg (h_step_17432 j) h_step_51935.le)]
      ring
    rw [hs] at hc
    exact hc
  have hvol : E.S.aux_sym_10069 (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) = 0 := (E.S.aux_sym_195.dist_nnreal_eq_zero_lem (E.finsetDef_11 σ r X) (E.finsetDef_11 σ r X)).2.1
  have h_step_11155 := hN E h_step_27359 m r q σ X hanti h_step_27709 h_step_41279 h_step_12497 aux_sym_2784 hX
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have hP : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast (show 0 < E.P from E.p.1.P.prop.pos)
    have h1 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
      Real.log_le_log (by positivity) E.pow_le
    rw [Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos h_step_1054
    linarith
  have h_step_660 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ E.P from E.p.1.P.prop.one_lt.le))
  have aux_sym_3086 : ∑ j ∈ Finset.range r, σ j ^ 2 ≤ E.Z * (E.A : ℝ) ^ 2 := by
    calc ∑ j ∈ Finset.range r, σ j ^ 2 ≤ ∑ j ∈ Finset.range r, (E.A : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (h_step_17432 j) (h_step_27709 j) 2
      _ = r * (E.A : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ E.Z * (E.A : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h_step_25315 (by positivity)
  have hs0 : 0 ≤ ∑ j ∈ Finset.range r, σ j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h_step_14260 : aux_sym_2804 (E.finsetDef_11 σ r X) ≤ E.A * E.Z ^ 2 := by
    rw [pow_zero, inv_one, mul_one] at h_step_11155
    have hD0 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) := by positivity
    have h1 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 ≤
        E.Z * (E.Z * (E.A : ℝ) ^ 2) :=
      mul_le_mul hd aux_sym_3086 hs0 h_step_1054.le
    have h_step_22145 : E.g.β ≤ E.A := by rw [hA]; nlinarith
    have h_step_6493 : E.g.β ^ 2 ≤ (E.A : ℝ) ^ 2 := pow_le_pow_left₀ hβ.le h_step_22145 2
    have hZ2 : 2 * E.Z ^ 2 ≤ E.Z ^ 4 := by nlinarith
    have h_step_7981 : (E.A : ℝ) ^ 2 * (2 * E.Z ^ 2) ≤ (E.A : ℝ) ^ 2 * E.Z ^ 4 :=
      mul_le_mul_of_nonneg_left hZ2 (sq_nonneg _)
    have hA1 : (E.A : ℝ) ^ 2 ≤ (E.A : ℝ) ^ 2 * E.Z ^ 2 :=
      le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
    have aux_sym_1930 : 0 ≤ aux_sym_2804 (E.finsetDef_11 σ r X) := aux_sym_6881 _
    by_contra hcon
    push_neg at hcon
    have := mul_self_lt_mul_self (by positivity) hcon
    nlinarith
  have hdist : dist (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) AuxNs423.o ≤ E.A * E.Z ^ 2 := by
    have h0 := E.S.aux_sym_195.dist_eq_lem_21 (E.finsetDef_11 σ r X)
    calc dist (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) AuxNs423.o = aux_sym_2804 (E.finsetDef_11 σ r X).aux_sym_2728 := h0
      _ ≤ aux_sym_2804 (E.finsetDef_11 σ r X) := aux_sym_6440.aux_le_lem_2853 E.S.aux_sym_195.aux_sym_1852 _
      _ ≤ E.A * E.Z ^ 2 := h_step_14260
  have h_step_37396 : ∀ τ j k, E.algHomDef_114 (fun _ => σ) r τ j k ≤ 1 :=
    fun τ j k => MeasurableMeasureNs74.le_of_alg_hom_lem_36 E (σ := fun _ => σ) r (fun _ _ k => h_step_27709 k) τ j k
  have h_step_52306 : ∀ τ j k, E.algHomDef_114 (fun _ => σ) r τ j (k + 1) ≤ E.algHomDef_114 (fun _ => σ) r τ j k :=
    fun τ j k => MeasurableMeasureNs74.le_of_alg_hom_lem_27 E (σ := fun _ => σ) r (fun _ _ => hanti) τ j k
  have h_step_3914 : ∀ τ j k, m ≤ k → E.algHomDef_114 (fun _ => σ) r τ j k = 0 :=
    fun τ j k hk => MeasurableMeasureNs74.eq_zero_of_alg_hom_lem_14 E _ (by omega : r ≤ k) τ j
  have h_step_1667 := MeasurableMeasureNs74.aux_lem_32151 E h_step_37396 h_step_52306 h_step_3914
  have h_step_26442 : ∀ τ j k, E.algHomDef_114 (fun _ => σ) r τ j k ≠ 0 → k < aux_sym_6888 E r τ j := by
    intro τ j k h
    simp only [AuxNs3964.algHomDef_114] at h
    split_ifs at h with hc
    · simp only [aux_sym_6888]
      rw [if_pos ⟨hc.1, hc.2.1⟩]
      exact hc.2.2
    · exact (h rfl).elim
  have h_step_35108 := hU E h_step_29921 m r q (E.algHomDef_114 (fun _ => σ) r) (aux_sym_6888 E r) X (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) hm h_step_38147 hmn h_step_43660
    (fun τ j => by simp only [aux_sym_6888]; split_ifs <;> omega) h_step_1667
    (fun τ j μ => le_of_alg_hom_lem_90 E h_step_37396 h_step_26442 τ j μ) (fun V => le_of_alg_hom_lem_93 E r V) h_step_12497 h_step_52402 hX hvol hdist
  have h_step_41642 := Finset.sum_le_sum h_step_37655
  rw [Finset.sum_const, nsmul_eq_mul] at h_step_41642
  have hsum : (E.auxDef_252.card : ℝ) * (E.auxDef_5233 * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) -
      E.g.β * (E.Z ^ (k + 4))⁻¹) - E.g.β * (E.Z ^ (k + 2))⁻¹ ≤
      E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_114 (fun _ => σ) r)) q X) (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) := by
    linarith
  clear hC hR hU hN h_step_37655
  have aux_sym_2955 : E.S.b (E.A • E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_114 (fun _ => σ) r)) q X) (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) =
      (E.A : ℝ) * E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_114 (fun _ => σ) r)) q X) (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) := by
    have h := E.S.aux_sym_195.aux_sym_1544 E.A 0 (E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_114 (fun _ => σ) r)) q X) (E.S.aux_sym_344 (E.finsetDef_11 σ r X))
    rw [aux_sym_6440.aux_eq_lem_6083] at h
    exact h
  have ht : (E.auxDef_252.card : ℝ) ≤ E.Z ^ 2 := AuxNs3630.card_le_lem_215 E
  have key : E.Z * ((E.auxDef_252.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have h_step_54247 : E.Z * ((E.auxDef_252.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) =
        (E.Z ^ k)⁻¹ * (((E.auxDef_252.card : ℝ) + E.Z ^ 2) / E.Z ^ 3) := by
      have h_step_45489 : E.Z ^ k ≠ 0 := pow_ne_zero _ h_step_1054.ne'
      rw [pow_add, pow_add]
      field_simp
    rw [h_step_54247]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    have h2 : E.Z ^ 2 * 2 ≤ E.Z ^ 2 * E.Z := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    nlinarith
  have h_step_34401 : (E.A : ℝ) * E.g.β = E.g.β ^ 2 * E.Z := by rw [hA]; ring
  have h_step_1806 : (E.A : ℝ) * E.g.β * ((E.auxDef_252.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) ≤
      E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
    rw [h_step_34401, mul_assoc]
    exact mul_le_mul_of_nonneg_left key (sq_nonneg _)
  have hAs : (E.A : ℝ) * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) = ∑ j ∈ Finset.range r, σ j ^ 2 := by
    field_simp
  have aux_sym_2347 : (E.A : ℝ) * ((E.auxDef_252.card : ℝ) * (E.auxDef_5233 * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) -
      E.g.β * (E.Z ^ (k + 4))⁻¹) - E.g.β * (E.Z ^ (k + 2))⁻¹) =
      E.auxDef_5233 * (E.auxDef_252.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 -
        (E.A : ℝ) * E.g.β * ((E.auxDef_252.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) := by
    linear_combination (E.auxDef_5233 * (E.auxDef_252.card : ℝ)) * hAs
  have hfin := mul_le_mul_of_nonneg_left hsum h_step_51935.le
  rw [aux_sym_2955]
  linarith

end aux_sym_10207.AuxNs3964.AuxNs5495

end
