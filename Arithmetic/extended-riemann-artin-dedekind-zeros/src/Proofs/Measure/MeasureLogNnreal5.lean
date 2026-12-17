module
public import Proofs.Measure.MeasureLogNnreal17
public import Proofs.Finset.NnrealFinsetList
public import Proofs.Measure.MeasureExpLogEq4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs5455
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

variable {w : AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ}
  {θ : ℝ≥0} {Hn J h_step_37746 h_step_30203 lo U h_step_53366 h_step_30160 h_step_47098 h_step_4971 aux_sym_2821 aux_sym_10459 aux_sym_7733 h_step_22307 h_step_44938 h_step_23554 h_step_31169 h_step_53329 h_step_37338 h_step_38385 h_step_29187 h_step_14345 h_step_16434 h_step_32499 : ℝ}

namespace AuxNs339

def auxDef_3648 (e : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => e
  | k + 1 => auxDef_1222 (auxDef_3648 e k) k

theorem aux_eq_lem_5865 (e : ℕ → ℕ) (k : ℕ) : auxDef_3648 e (k + 1) = auxDef_1222 (auxDef_3648 e k) k := rfl

theorem aux_eq_zero_lem_2049 (e : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    auxDef_3648 e k j = if j = 0 then e 0 - 1 else if j = k then e k + 1 else e j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | aux_sym_6142
    · rw [aux_eq_lem_5865]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [auxDef_3648, auxDef_1222]
      · rcases eq_or_ne j 1 with rfl | hj1
        · simp [auxDef_3648, auxDef_1222]
        · simp [auxDef_3648, auxDef_1222, Function.update_apply, hj0, hj1]
    · have h_step_2061 : k ≠ 0 := aux_sym_6142.ne'
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [aux_eq_lem_5865, auxDef_1222, Function.update_apply, ih aux_sym_6142, h_step_2061, h_step_2061.symm]
      · rcases eq_or_ne j k with rfl | hjk
        · simp [aux_eq_lem_5865, auxDef_1222, Function.update_apply, ih aux_sym_6142, hj0, h_step_2061]
        · rcases eq_or_ne j (k + 1) with rfl | h_step_36101
          · simp [aux_eq_lem_5865, auxDef_1222, Function.update_apply, ih aux_sym_6142, h_step_2061]
          · simp [aux_eq_lem_5865, auxDef_1222, Function.update_apply, ih aux_sym_6142, hj0, hjk, h_step_36101]

theorem aux_le_lem_1831 (hη : 0 ≤ η) {a b : ℕ} (hab : a ≤ b) : auxDef_11608 η m f a ≤ auxDef_11608 η m f b := by
  unfold auxDef_11608 aux_sym_2427.wt
  refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))
  simp only [aux_sym_2427.aux_decl_583]
  split_ifs <;> simp <;> omega

theorem aux_le_lem_216 (hη : 0 ≤ η) (s : ℕ) : 0 ≤ auxDef_11608 η m f s := by
  unfold auxDef_11608 aux_sym_2427.wt
  refine Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  exact mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))

theorem aux_sym_7415 {e : ℕ → ℕ} (he0 : 1 ≤ e 0) (h_step_4520 : ∀ α ≤ m, h_step_37746 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ h_step_30203) (k : ℕ) :
    ∀ α ≤ m, h_step_37746 ≤ auxDef_3648 e k α ∧ (auxDef_3648 e k α : ℝ) + 1 ≤ h_step_30203 := by
  intro α hα
  obtain ⟨h1, h2⟩ := h_step_4520 α hα
  rcases Nat.eq_zero_or_pos k with rfl | aux_sym_6142
  · exact ⟨by simp only [auxDef_3648]; linarith, by simp only [auxDef_3648]; linarith⟩
  · rw [aux_eq_zero_lem_2049 e aux_sym_6142 α]
    split_ifs with ha0 hak
    · subst ha0
      rw [Nat.cast_sub he0]; push_cast
      exact ⟨by linarith, by linarith⟩
    · subst hak; push_cast
      exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩

theorem aux_le_lem_7756 {e : ℕ → ℕ} {S k : ℕ} (aux_sym_3898 : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (h_step_16911 : k < S) : Hn * J * 2 ^ auxDef_3648 e k k ≤ (2 : ℝ) ^ auxDef_3648 e k (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | aux_sym_6142
  · have hg := aux_sym_3898 0 h_step_16911
    show Hn * J * 2 ^ e 0 ≤ (2 : ℝ) ^ e (0 + 1)
    have hp : (0 : ℝ) < 2 ^ e 0 := by positivity
    have hq : (0 : ℝ) < 2 ^ e (0 + 1) := by positivity
    rw [pow_succ] at hg
    by_cases h_step_55315 : 0 ≤ Hn * J
    · linarith [mul_nonneg h_step_55315 hp.le]
    · linarith [mul_neg_of_neg_of_pos (not_le.mp h_step_55315) hp]
  · rw [aux_eq_zero_lem_2049 e aux_sym_6142 k, aux_eq_zero_lem_2049 e aux_sym_6142 (k + 1)]
    simpa [aux_sym_6142.ne'] using aux_sym_3898 k h_step_16911

theorem aux_sym_2818 {A : ℝ≥0} {S k : ℕ} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A) (hk : k ≤ S) :
    ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) = A - 2 * k * θ := by
  have h_step_20869 : (k : ℝ) ≤ S := by exact_mod_cast hk
  have hle : 2 * (k : ℝ≥0) * θ ≤ A := by
    rw [← NNReal.coe_le_coe]; push_cast
    have := mul_le_mul_of_nonneg_right h_step_20869 θ.coe_nonneg
    linarith
  rw [NNReal.coe_sub hle]; push_cast; ring

theorem aux_sym_257 (hh : 0 ≤ h) (hη : 0 ≤ η) {A : ℝ≥0} (hA1 : A ≤ 1) {S k : ℕ} (hk : k ≤ S) :
    (A : ℝ) * h * (auxDef_11608 η m f k - auxDef_11608 η m f 0) * Real.log 2 ≤ h * auxDef_11608 η m f S * Real.log 2 := by
  have aux_sym_5417 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_29323 : (A : ℝ) ≤ 1 := by exact_mod_cast hA1
  have hx : 0 ≤ auxDef_11608 η m f k - auxDef_11608 η m f 0 := sub_nonneg.2 (aux_le_lem_1831 hη (Nat.zero_le k))
  have h_step_16911 := aux_le_lem_1831 (m := m) (f := f) hη hk
  have h_step_17229 := aux_le_lem_216 (m := m) (f := f) hη 0
  calc (A : ℝ) * h * (auxDef_11608 η m f k - auxDef_11608 η m f 0) * Real.log 2
      = A * (h * (auxDef_11608 η m f k - auxDef_11608 η m f 0) * Real.log 2) := by ring
    _ ≤ 1 * (h * (auxDef_11608 η m f k - auxDef_11608 η m f 0) * Real.log 2) :=
        mul_le_mul_of_nonneg_right h_step_29323 (mul_nonneg (mul_nonneg hh hx) aux_sym_5417.le)
    _ ≤ h * auxDef_11608 η m f S * Real.log 2 := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hh) aux_sym_5417.le

theorem aux_sym_9254 (h_step_54397 : logNnrealDef_7 w sc h η m f θ Hn J h_step_37746 h_step_30203 lo U h_step_53366 h_step_30160 h_step_47098 h_step_4971 aux_sym_2821 aux_sym_10459 aux_sym_7733 h_step_22307 h_step_44938 h_step_23554 h_step_16434)
    (hh : 0 ≤ h) (hη : 0 ≤ η) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {S : ℕ} (h_step_50624 : S ≤ m)
    (aux_sym_3898 : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (h_step_4520 : ∀ α ≤ m, h_step_37746 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ h_step_30203) {A : ℝ≥0} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A)
    (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + 2 * h * auxDef_11608 η m f S * Real.log 2 + S * aux_sym_2821 + h_step_31169 ≤ h_step_53366) (hR : R + S * aux_sym_10459 + h_step_53329 ≤ h_step_30160)
    (h_step_6475 : 0 ≤ o) (ho : o + S * aux_sym_7733 + h_step_37338 ≤ h_step_47098) (hε0 : 0 ≤ ε) (hε : ε + S * h_step_22307 ≤ h_step_4971)
    (h_step_7753 : 0 ≤ aux_sym_7733) (h_step_43112 : 0 ≤ h_step_22307) (h_step_13652 : 0 ≤ aux_sym_2821) (h_step_15418 : 0 ≤ h_step_31169) (hKr : 0 ≤ aux_sym_10459) (h_step_7290 : 0 ≤ h_step_53329)
    (h_step_45004 : 0 ≤ h_step_37338) (hUc : Uc ≤ U) (hU : h_step_30203 * Real.log 2 + h_step_16434 + h_step_32499 + S * h_step_44938 + h_step_29187 ≤ Uc)
    (hKu : 0 ≤ h_step_44938) (h_step_24749 : 0 ≤ h_step_29187) (h_step_7881 : 0 ≤ h_step_32499) (st : nnrealDef_42 w sc h η m f e A D R o ε) (k : ℕ)
    (hk : k ≤ S) :
    ∃ st' : nnrealDef_42 w sc h η m f (auxDef_3648 e k) (A - 2 * (k : ℝ≥0) * θ)
      (D + A * h * (auxDef_11608 η m f k - auxDef_11608 η m f 0) * Real.log 2 + k * aux_sym_2821) (R + k * aux_sym_10459) (o + k * aux_sym_7733)
      (ε + k * h_step_22307),
      ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_179 A (auxDef_4878 m f))) st.y lo Uc δ →
        aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_179 (A - 2 * (k : ℝ≥0) * θ) (auxDef_4878 m f))) st'.y lo (Uc - k * h_step_44938)
          (δ + k * h_step_23554) := by
  have aux_sym_5417 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_54337 : (0 : ℝ) ≤ θ := θ.coe_nonneg
  induction k with
  | zero =>
    have h0 : A - 2 * ((0 : ℕ) : ℝ≥0) * θ = A := by simp
    rw [h0]
    obtain ⟨s', hs'⟩ := AuxStruct23.mono
      (D' := D + A * h * (auxDef_11608 η m f 0 - auxDef_11608 η m f 0) * Real.log 2 + ((0 : ℕ) : ℝ) * aux_sym_2821)
      (R' := R + ((0 : ℕ) : ℝ) * aux_sym_10459) (o' := o + ((0 : ℕ) : ℝ) * aux_sym_7733) (ε' := ε + ((0 : ℕ) : ℝ) * h_step_22307)
      (by simp) (by simp) (by simp) (by simp) st
    refine ⟨s', fun δ hδ => ?_⟩
    rw [hs']
    exact of_nnreal_lem_6 (by simp) (by simp) hδ
  | succ k ih =>
    have h_step_16911 : k < S := hk
    obtain ⟨sk, hsk⟩ := ih h_step_16911.le
    have h_step_35290 := aux_sym_2818 (θ := θ) hA h_step_16911.le
    have h_step_20869 : (k : ℝ) + 1 ≤ S := by exact_mod_cast hk
    have aux_sym_9143 : k < m := lt_of_lt_of_le h_step_16911 h_step_50624
    have h1 : 1 ≤ auxDef_3648 e k k := by
      rcases Nat.eq_zero_or_pos k with rfl | aux_sym_6142
      · exact he0
      · rw [aux_eq_zero_lem_2049 e aux_sym_6142]; split_ifs <;> omega
    have aux_sym_4153 : 1 / 2 + 2 * (θ : ℝ) ≤ ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) := by
      rw [h_step_35290]
      have := mul_le_mul_of_nonneg_right h_step_20869 h_step_54337
      linarith
    have aux_sym_2090 : A - 2 * (k : ℝ≥0) * θ ≤ 1 := tsub_le_self.trans hA1
    have hx : 0 ≤ auxDef_11608 η m f k - auxDef_11608 η m f 0 := sub_nonneg.2 (aux_le_lem_1831 hη (Nat.zero_le k))
    have h_step_43015 : 0 ≤ D + A * h * (auxDef_11608 η m f k - auxDef_11608 η m f 0) * Real.log 2 + k * aux_sym_2821 := by
      have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) hx) aux_sym_5417.le
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h_step_13652
      linarith
    have h_step_4169 : D + A * h * (auxDef_11608 η m f k - auxDef_11608 η m f 0) * Real.log 2 + k * aux_sym_2821
        + h * auxDef_11608 η m f (k + 1) * Real.log 2 + aux_sym_2821 ≤ h_step_53366 := by
      have e1 := aux_sym_257 (m := m) (f := f) hh hη hA1 h_step_16911.le
      have e2 : h * auxDef_11608 η m f (k + 1) * Real.log 2 ≤ h * auxDef_11608 η m f S * Real.log 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (aux_le_lem_1831 hη hk) hh) aux_sym_5417.le
      have aux_sym_7858 := mul_le_mul_of_nonneg_right h_step_20869 h_step_13652
      linarith
    have h_step_52766 : R + k * aux_sym_10459 + aux_sym_10459 ≤ h_step_30160 := by
      have := mul_le_mul_of_nonneg_right h_step_20869 hKr; linarith
    have h_step_23351 : 0 ≤ o + k * aux_sym_7733 := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h_step_7753; linarith
    have h_step_41620 : o + k * aux_sym_7733 + aux_sym_7733 ≤ h_step_47098 := by
      have := mul_le_mul_of_nonneg_right h_step_20869 h_step_7753; linarith
    have h_step_20808 : 0 ≤ ε + k * h_step_22307 := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h_step_43112; linarith
    have h_step_42623 : ε + k * h_step_22307 ≤ h_step_4971 := by
      have := mul_le_mul_of_nonneg_right h_step_20869 h_step_43112; linarith
    have h_step_48400 : Uc - k * h_step_44938 ≤ U := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hKu; linarith
    have h_step_22528 : h_step_30203 * Real.log 2 + h_step_16434 ≤ Uc - k * h_step_44938 := by
      have := mul_le_mul_of_nonneg_right h_step_20869 hKu; linarith
    obtain ⟨s1, hs1⟩ := h_step_54397 k (auxDef_3648 e k) (A - 2 * (k : ℝ≥0) * θ)
      (D + A * h * (auxDef_11608 η m f k - auxDef_11608 η m f 0) * Real.log 2 + k * aux_sym_2821) (R + k * aux_sym_10459) (o + k * aux_sym_7733)
      (ε + k * h_step_22307) (Uc - k * h_step_44938) aux_sym_9143 h1 (aux_le_lem_7756 aux_sym_3898 h_step_16911) (aux_sym_7415 he0 h_step_4520 k) aux_sym_4153 aux_sym_2090 h_step_43015 h_step_4169 h_step_52766 h_step_23351 h_step_41620 h_step_20808 h_step_42623
      h_step_48400 h_step_22528 sk
    have h_step_10671 : A - 2 * (k : ℝ≥0) * θ - 2 * θ = A - 2 * ((k + 1 : ℕ) : ℝ≥0) * θ := by
      rw [tsub_tsub]; congr 1; push_cast; ring
    rw [← h_step_10671, aux_eq_lem_5865]
    have hD' : D + A * h * (auxDef_11608 η m f k - auxDef_11608 η m f 0) * Real.log 2 + k * aux_sym_2821 +
        ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) * h * (auxDef_11608 η m f (k + 1) - auxDef_11608 η m f k) * Real.log 2 + aux_sym_2821 ≤
        D + A * h * (auxDef_11608 η m f (k + 1) - auxDef_11608 η m f 0) * Real.log 2 + ((k + 1 : ℕ) : ℝ) * aux_sym_2821 := by
      rw [h_step_35290]
      have hΔ : 0 ≤ h * (auxDef_11608 η m f (k + 1) - auxDef_11608 η m f k) * Real.log 2 :=
        mul_nonneg (mul_nonneg hh (sub_nonneg.2 (aux_le_lem_1831 hη (Nat.le_succ k)))) aux_sym_5417.le
      have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h_step_54337) hΔ
      push_cast
      linarith
    obtain ⟨s2, aux_sym_4074⟩ := AuxStruct23.mono
      (D' := D + A * h * (auxDef_11608 η m f (k + 1) - auxDef_11608 η m f 0) * Real.log 2 + ((k + 1 : ℕ) : ℝ) * aux_sym_2821)
      (R' := R + ((k + 1 : ℕ) : ℝ) * aux_sym_10459) (o' := o + ((k + 1 : ℕ) : ℝ) * aux_sym_7733)
      (ε' := ε + ((k + 1 : ℕ) : ℝ) * h_step_22307) hD' (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) s1
    refine ⟨s2, fun δ hδ => ?_⟩
    rw [aux_sym_4074]
    exact of_nnreal_lem_6 (by push_cast; linarith) (by push_cast; linarith) (hs1 (δ + k * h_step_23554) (hsk δ hδ))

end AuxNs339

open AuxNs339 in
theorem log_exists_of_nnreal_lem (h_step_54397 : logNnrealDef_7 w sc h η m f θ Hn J h_step_37746 h_step_30203 lo U h_step_53366 h_step_30160 h_step_47098 h_step_4971 aux_sym_2821 aux_sym_10459 aux_sym_7733 h_step_22307 h_step_44938 h_step_23554 h_step_16434)
    (h_step_2957 : logNnrealDef_3 w sc h η m f h_step_37746 h_step_30203 lo U h_step_53366 h_step_30160 h_step_47098 h_step_31169 h_step_53329 h_step_37338 h_step_38385 h_step_29187 h_step_14345 h_step_32499)
    (hh : 0 ≤ h) (hη : 0 ≤ η) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {S : ℕ} (hS1 : 1 ≤ S) (h_step_50624 : S ≤ m)
    (aux_sym_3898 : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (h_step_4520 : ∀ α ≤ m, h_step_37746 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ h_step_30203) {A : ℝ≥0} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A)
    (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + 2 * h * auxDef_11608 η m f S * Real.log 2 + S * aux_sym_2821 + h_step_31169 ≤ h_step_53366) (hR : R + S * aux_sym_10459 + h_step_53329 ≤ h_step_30160)
    (h_step_6475 : 0 ≤ o) (ho : o + S * aux_sym_7733 + h_step_37338 ≤ h_step_47098) (hε0 : 0 ≤ ε) (hε : ε + S * h_step_22307 ≤ h_step_4971)
    (h_step_7753 : 0 ≤ aux_sym_7733) (h_step_43112 : 0 ≤ h_step_22307) (h_step_13652 : 0 ≤ aux_sym_2821) (h_step_15418 : 0 ≤ h_step_31169) (hKr : 0 ≤ aux_sym_10459) (h_step_7290 : 0 ≤ h_step_53329) (h_step_45004 : 0 ≤ h_step_37338) (hUc : Uc ≤ U) (hU : h_step_30203 * Real.log 2 + h_step_16434 + h_step_32499 + S * h_step_44938 + h_step_29187 ≤ Uc)
    (hKu : 0 ≤ h_step_44938) (h_step_24749 : 0 ≤ h_step_29187) (h_step_38072 : 0 ≤ h_step_16434) (h_step_7881 : 0 ≤ h_step_32499) (st : nnrealDef_42 w sc h η m f e A D R o ε) :
    ∃ st' : nnrealDef_42 w sc h η m f (aux_decl_454 e S) (A - 2 * S * θ)
        (D + A * h * auxDef_11608 η m f S * Real.log 2 + S * aux_sym_2821 + h_step_31169) (R + S * aux_sym_10459 + h_step_53329) (o + S * aux_sym_7733 + h_step_37338)
        (ε + S * h_step_22307 + h_step_38385),
      ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_179 A (auxDef_4878 m f))) st.y lo Uc δ →
        aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_179 (A - 2 * S * θ) (auxDef_4878 m f))) st'.y lo (Uc - S * h_step_44938 - h_step_29187)
          (δ + S * h_step_23554 + h_step_14345) := by
  have aux_sym_5417 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_34500 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  obtain ⟨aux_sym_8567, hsS⟩ := aux_sym_9254 h_step_54397 hh hη he0 h_step_50624 aux_sym_3898 h_step_4520 hA hA1 hD0 hD hR h_step_6475 ho hε0 hε h_step_7753 h_step_43112 h_step_13652 h_step_15418
    hKr h_step_7290 h_step_45004 hUc hU hKu h_step_24749 h_step_7881 st S le_rfl
  have h_step_13480 : D + A * h * (auxDef_11608 η m f S - auxDef_11608 η m f 0) * Real.log 2 + S * aux_sym_2821 + h_step_31169 ≤ h_step_53366 := by
    have e1 := aux_sym_257 (m := m) (f := f) hh hη hA1 (le_refl S)
    have e2 : 0 ≤ h * auxDef_11608 η m f S * Real.log 2 :=
      mul_nonneg (mul_nonneg hh (aux_le_lem_216 hη S)) aux_sym_5417.le
    linarith
  have h_step_49755 : 0 ≤ D + A * h * (auxDef_11608 η m f S - auxDef_11608 η m f 0) * Real.log 2 + S * aux_sym_2821 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh)
      (sub_nonneg.2 (aux_le_lem_1831 (m := m) (f := f) hη (Nat.zero_le S)))) aux_sym_5417.le
    have := mul_nonneg h_step_34500 h_step_13652
    linarith
  obtain ⟨aux_sym_7098, h_step_49251⟩ := h_step_2957 (e 0) (auxDef_3648 e S) (A - 2 * (S : ℝ≥0) * θ)
    (D + A * h * (auxDef_11608 η m f S - auxDef_11608 η m f 0) * Real.log 2 + S * aux_sym_2821) (R + S * aux_sym_10459) (o + S * aux_sym_7733)
    (ε + S * h_step_22307) (Uc - S * h_step_44938) (aux_sym_7415 he0 h_step_4520 S)
    ⟨by linarith [(h_step_4520 0 (Nat.zero_le m)).1], by linarith [(h_step_4520 0 (Nat.zero_le m)).2]⟩
    (tsub_le_self.trans hA1) h_step_49755 h_step_13480 hR (by have := mul_nonneg h_step_34500 h_step_7753; linarith) ho
    (by have := mul_nonneg h_step_34500 hKu; linarith) (by linarith) aux_sym_8567
  have h_step_6688 : Function.update (auxDef_3648 e S) 0 (e 0) = aux_decl_454 e S := by
    funext j
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [aux_decl_454, (show S ≠ 0 by omega).symm]
    · simp [aux_decl_454, Function.update_apply, aux_eq_zero_lem_2049 e hS1, hj0]
  rw [← h_step_6688]
  have hfin : D + A * h * (auxDef_11608 η m f S - auxDef_11608 η m f 0) * Real.log 2 + S * aux_sym_2821 + h_step_31169 ≤
      D + A * h * auxDef_11608 η m f S * Real.log 2 + S * aux_sym_2821 + h_step_31169 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) (aux_le_lem_216 (m := m) (f := f) hη 0)) aux_sym_5417.le
    linarith
  obtain ⟨aux_sym_9858, h_step_6837⟩ := AuxStruct23.mono (D' := D + A * h * auxDef_11608 η m f S * Real.log 2 + S * aux_sym_2821 + h_step_31169)
    (R' := R + S * aux_sym_10459 + h_step_53329) (o' := o + S * aux_sym_7733 + h_step_37338) (ε' := ε + S * h_step_22307 + h_step_38385) hfin le_rfl le_rfl le_rfl aux_sym_7098
  refine ⟨aux_sym_9858, fun δ hδ => ?_⟩
  rw [h_step_6837]
  exact h_step_49251 _ (hsS δ hδ)

end aux_sym_10207.AuxNs5455
