module

public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero35
public import Proofs.Measure.MeasureGaloisNumberFieldLe172
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero14
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero33
public import Proofs.Measure.MeasureGaloisNumberFieldLt6
public import Proofs.Measure.MeasureGaloisNumberFieldLt5
public import Proofs.Measure.MeasureGaloisNumberFieldLe72

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs112

open Classical in
def algHomDef_126 (τ : L ≃ₐ[ℚ] L) (i F : ℕ) : AuxNs4072 L :=
  fun τ' j k => if τ' = τ ∧ j = i ∧ k < F then 1 else 0

theorem nnreal_lt_of_alg_hom_lem (τ : L ≃ₐ[ℚ] L) (i F k : ℕ) :
    ((algHomDef_126 τ i F τ i k : ℝ≥0) : ℝ) = if k < F then 1 else 0 := by
  unfold algHomDef_126
  by_cases hk : k < F <;> simp [hk]

theorem eq_of_alg_hom_lem_182 (E : AuxNs3964 L) (τ : L ≃ₐ[ℚ] L) (i F : ℕ) :
    E.aux_sym_8338 (algHomDef_126 τ i F) = E.aux_sym_205 (aux_sym_7240 τ i F) := by
  funext τ' k μ
  simp only [aux_sym_8338, aux_sym_205, algHomDef_126, aux_sym_7240]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : τ' = τ ∧ j = i
  · obtain ⟨rfl, rfl⟩ := h
    by_cases hk : k < F <;> simp [hk]
  · have h' : ¬ (τ' = τ ∧ j = i ∧ k < F) := fun h'' => h ⟨h''.1, h''.2.1⟩
    simp [h, h']

theorem sum_le_of_finset_lem_117 {ι : Type*} (S : Finset ι) (g : ι → ℕ) (n : ℕ) (hg : ∀ x ∈ S, g x ≤ n)
    (h1 : ∀ x ∈ S, ∀ y ∈ S, g x ≠ 0 → g y ≠ 0 → x = y) : ∑ x ∈ S, g x ≤ n := by
  by_cases h : ∃ x ∈ S, g x ≠ 0
  · obtain ⟨x, hx, hgx⟩ := h
    rw [Finset.sum_eq_single_of_mem x hx fun y hy hyx => by
      by_contra hgy
      exact hyx (h1 y hy x hx hgy hgx)]
    exact hg x hx
  · push_neg at h
    rw [Finset.sum_eq_zero h]
    exact Nat.zero_le _

theorem finset_sum_eq_lem (r : ℝ) (F : ℕ) :
    ∑ i ∈ Finset.range F, (r - i) = r * F - (F : ℝ) * ((F : ℝ) - 1) / 2 := by
  induction F with
  | zero => simp
  | succ F ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem aux_lem_1514 (E : AuxNs3964 L) {m r q : ℕ} (h : E.auxDef_6628 m r q) : E.AuxNs421 m r q := by
  obtain ⟨h1, h2, h3⟩ := h
  have h_step_2954 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have h_step_44419 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast h_step_2954
  refine ⟨?_, ?_, h3⟩
  · rcases le_or_gt 0 (E.sc.Y ^ m) with hY | hY
    · calc E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.sc.Y ^ m * (E.Υ : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_44419 (by norm_num)) hY
        _ ≤ q := h1
    · have h0 : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) 2)
      exact h0.trans (Nat.cast_nonneg q)
  · calc E.P ^ r * E.Υ ^ 2 ≤ E.P ^ r * E.Υ ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_step_2954 (by norm_num))
      _ ≤ q := h2

end MeasureGaloisNs112

open MeasureGaloisNs112 AuxNs548

theorem alg_hom_exp_ne_zero_lem_9 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (n r q : ℕ) [NeZero q] (f : AuxNs2220 L) (t : ℝ) (X : aux_sym_1797 → aux_sym_8728 E.w.D q),
      1 ≤ n → n ≤ r → (r : ℝ) ≤ E.Z → (∀ τ j, f τ j ≤ n) →
      (∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.aux_sym_7328 → y.2 < E.aux_sym_7328 → f x.1 x.2 ≠ 0 → f y.1 y.2 ≠ 0 →
        E.auxDef_12773 x = E.auxDef_12773 y → x = y) →
      (∀ τ j, j < E.aux_sym_7328 → f τ j ≠ 0 → (r : ℝ) * E.expDef_32 j ≤ t) → t ≤ E.g.β * E.Z →
      E.AuxNs2627 n (E.aux_sym_205 f) q → E.auxDef_6628 n r q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → AuxNs2909 X →
      ∑ τ, ∑ j ∈ Finset.range E.aux_sym_7328,
          E.auxDef_5233 * E.expDef_32 j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_205 f) q X) (E.S.aux_sym_344 (t.toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 r X))) := by
  intro k
  obtain ⟨k', c1, hc1⟩ := aux_sym_2126 hH (k + 3)
  obtain ⟨c2, aux_sym_514⟩ := aux_le_lem_2430 hH k'
  obtain ⟨aux_sym_10146, hc3⟩ := alg_hom_dist_ne_zero_lem hH (k + 1)
  obtain ⟨aux_sym_10046, h_step_8279⟩ := dist_eq_zero_lem_2 (L := L)
  refine ⟨max (max c1 c2) (max aux_sym_10146 aux_sym_10046), ?_⟩
  intro E hE n r q _ f t X hn hnr h_step_25315 aux_sym_875 aux_sym_3753 aux_sym_8976 ht h_step_34073 h_step_51285 h_step_4337 hX
  classical
  have aux_sym_4735 : E.AuxNs149 c1 := hE.mono (by omega)
  have aux_sym_2947 : E.AuxNs149 c2 := hE.mono (by omega)
  have aux_sym_3652 : E.AuxNs149 aux_sym_10146 := hE.mono (by omega)
  have aux_sym_4384 : E.AuxNs149 aux_sym_10046 := hE.mono (by omega)
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : 0 < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.fld_2271
  have h_step_4118 : 0 ≤ E.g.β * E.Z := mul_nonneg hβ.le h_step_1054.le
  have h_step_28167 : r ≤ E.sc.n := by
    have := E.aux_sym_10437
    exact_mod_cast h_step_25315.trans this
  have h_step_13948 : (n : ℝ) ≤ E.Z := (Nat.cast_le.mpr hnr).trans h_step_25315
  have h_step_23097 : n ≤ E.sc.n := hnr.trans h_step_28167
  have hr1 : 1 ≤ r := hn.trans hnr
  have h_step_43660 : (r : ℝ) ≤ E.Z ^ 3 := h_step_25315.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h_step_13404 := aux_lem_1514 E h_step_51285
  have hmax : (max t 0).toNNReal = t.toNNReal := by
    rcases le_total 0 t with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, Real.toNNReal_zero, Real.toNNReal_of_nonpos h]
  obtain ⟨hvol, hdist⟩ := h_step_8279 E aux_sym_4384 n r q (max t 0) X hn h_step_25315 (le_max_right _ _) (max_le ht h_step_4118) h_step_51285 hX
  rw [hmax] at hvol hdist
  obtain ⟨f', hf'⟩ : ∃ f' : AuxNs2220 L, f' = fun τ j => if j < E.aux_sym_7328 then f τ j else 0 := ⟨_, rfl⟩
  have h_step_22216 : E.aux_sym_205 f' = E.aux_sym_205 f := by
    funext τ k μ
    simp only [aux_sym_205, hf']
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_pos (Finset.mem_range.mp hj)]
  have h_step_48015 : ∀ τ j, f' τ j ≤ n := by
    intro τ j
    rw [hf']
    simp only
    split_ifs
    exacts [aux_sym_875 τ j, Nat.zero_le _]
  have h_step_23293 : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, f' x.1 x.2 ≠ 0 → x.2 < E.aux_sym_7328 ∧ f x.1 x.2 ≠ 0 := by
    intro x hx
    rw [hf'] at hx
    simp only at hx
    split_ifs at hx with h
    · exact ⟨h, hx⟩
    · exact absurd rfl hx
  have h_step_12345 : ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f' x.1 x.2 ≠ 0 → f' y.1 y.2 ≠ 0 →
      E.auxDef_12773 x = E.auxDef_12773 y → x = y := by
    intro x y hx hy hxy
    obtain ⟨hx1, hx2⟩ := h_step_23293 x hx
    obtain ⟨hy1, hy2⟩ := h_step_23293 y hy
    exact aux_sym_3753 x y hx1 hy1 hx2 hy2 hxy
  have h_step_41141 : ∀ V, E.algHomFinsetSumDef_4 f' V ≤ r := by
    intro V
    unfold algHomFinsetSumDef_4
    refine (sum_le_of_finset_lem_117 _ _ n (fun x _ => h_step_48015 _ _) fun x hx y hy hfx hfy => ?_).trans hnr
    exact h_step_12345 x y hfx hfy (by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2])
  have h_step_9430 : E.AuxNs2627 n (E.aux_sym_205 f') q := by
    rw [h_step_22216]
    exact h_step_34073
  have hsum := hc3 E aux_sym_3652 n r q f' X (E.S.aux_sym_344 (t.toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 r X))) hn h_step_43660 h_step_48015 h_step_12345
    h_step_41141 h_step_9430 h_step_13404 hX hvol hdist
  rw [h_step_22216] at hsum
  have he : ∀ τ, ∑ j ∈ Finset.range E.aux_sym_7328,
      E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_205 (aux_sym_7240 τ j (f' τ j))) q X) (E.S.aux_sym_344 (t.toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 r X))) =
      ∑ j ∈ Finset.range E.aux_sym_7328,
      E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_205 (aux_sym_7240 τ j (f τ j))) q X) (E.S.aux_sym_344 (t.toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 r X))) := by
    intro τ
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hf']
    simp only [if_pos (Finset.mem_range.mp hj)]
  simp only [he] at hsum
  have h_step_19583 : ∀ τ, ∀ j ∈ Finset.range E.aux_sym_7328,
      E.auxDef_5233 * E.expDef_32 j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) -
          E.g.β * (E.Z ^ (k + 3))⁻¹ ≤
        E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_205 (aux_sym_7240 τ j (f τ j))) q X)
          (E.S.aux_sym_344 (t.toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 r X))) := by
    intro τ j hj
    have h_step_39851 := Finset.mem_range.mp hj
    have aux_sym_4200 : 1 ≤ Real.exp ((j : ℝ) * E.N₁ * E.g.η) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) E.g.fld_2681.le)
    have h_step_14704 : 0 ≤ E.expDef_32 j := mul_nonneg hβ.le (Real.exp_pos _).le
    have h_step_6641 : E.g.β / E.sc.T ≤ E.expDef_32 j := by
      have h1 : E.g.β / E.sc.T ≤ E.g.β := div_le_self hβ.le (by linarith [E.sc.aux_sym_5686])
      have h2 : E.g.β * 1 ≤ E.g.β * Real.exp ((j : ℝ) * E.N₁ * E.g.η) :=
        mul_le_mul_of_nonneg_left aux_sym_4200 hβ.le
      unfold expDef_32
      linarith
    have aux_sym_7333 : (0 : ℝ) ≤ max t 0 := le_max_right _ _
    have h_step_13727 : t ≤ max t 0 := le_max_left _ _
    have h_step_42289 : max t 0 ≤ E.g.β * E.Z := max_le ht h_step_4118
    obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ, σ = fun i => if i < r then max t 0 else 0 := ⟨_, rfl⟩
    obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ, α = fun i =>
        if f τ j = 0 then 0 else if i < r then ((r : ℝ) - i) * E.expDef_32 j else 0 := ⟨_, rfl⟩
    have hanti : Antitone σ := by
      intro a b hab
      rw [hσ]
      simp only
      split_ifs <;> first | exact le_rfl | exact aux_sym_7333 | omega
    have h_step_2280 : ∀ i, σ i ≤ E.g.β * E.Z := by
      intro i
      rw [hσ]
      simp only
      split_ifs
      exacts [h_step_42289, h_step_4118]
    have h_step_41279 : ∀ i, r ≤ i → σ i = 0 := by
      intro i hi
      rw [hσ]
      simp only
      rw [if_neg (by omega)]
    have hα0 : ∀ i, r ≤ i → α i = 0 := by
      intro i hi
      rw [hα]
      simp only
      split_ifs <;> first | rfl | omega
    have h_step_45532 : ∀ i, α i ≤ σ i := by
      intro i
      rw [hα, hσ]
      simp only
      by_cases h0 : f τ j = 0
      · simp only [h0, ↓reduceIte]
        split_ifs
        exacts [aux_sym_7333, le_rfl]
      · by_cases hi : i < r
        · simp only [h0, hi, ↓reduceIte]
          have hl := aux_sym_8976 τ j h_step_39851 h0
          have h3 : ((r : ℝ) - i) * E.expDef_32 j ≤ r * E.expDef_32 j :=
            mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) h_step_14704
          linarith
        · simp [h0, hi]
    have h_step_835 : ∀ i, α i - α (i + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ α i - α (i + 1) ∧ α i - α (i + 1) ≤ E.expDef_32 j) := by
      intro i
      rw [hα]
      simp only
      by_cases h0 : f τ j = 0
      · left
        simp [h0]
      · by_cases hi1 : i + 1 < r
        · have hi : i < r := by omega
          simp only [h0, hi, hi1, ↓reduceIte]
          right
          have h4 : ((r : ℝ) - i) * E.expDef_32 j - ((r : ℝ) - ((i + 1 : ℕ) : ℝ)) * E.expDef_32 j =
              E.expDef_32 j := by
            push_cast
            ring
          rw [h4]
          exact ⟨h_step_6641, le_rfl⟩
        · by_cases hi : i < r
          · have hri : (r : ℝ) - i = 1 := by
              have h5 : r = i + 1 := by omega
              rw [h5]
              push_cast
              ring
            simp only [h0, hi, hi1, ↓reduceIte]
            right
            rw [hri, one_mul, sub_zero]
            exact ⟨h_step_6641, le_rfl⟩
          · have h_step_42304 : ¬ i + 1 < r := by omega
            simp only [h0, hi, h_step_42304, ↓reduceIte]
            left
            ring
    have aux_sym_9255 : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, aux_sym_7240 τ j (f τ j) x.1 x.2 ≠ 0 → x = (τ, j) := by
      intro x hx
      by_contra hc
      apply hx
      simp only [aux_sym_7240]
      rw [if_neg]
      intro h
      exact hc (Prod.ext h.1 h.2)
    have h_step_2394 : E.AuxNs2627 n (E.aux_sym_8338 (algHomDef_126 τ j (f τ j))) q := by
      rw [eq_of_alg_hom_lem_182]
      obtain ⟨h1, h2, h3, h4, h5⟩ := h_step_34073
      exact ⟨h1, h2, h3, of_alg_hom_lem_7 E h4 τ j, h5⟩
    have h_step_6499 : E.AuxNs2658 n r (E.Z ^ k')⁻¹ (E.aux_sym_8338 (algHomDef_126 τ j (f τ j))) := by
      refine aux_sym_514 E aux_sym_2947 n r (algHomDef_126 τ j (f τ j)) (aux_sym_7240 τ j (f τ j)) hn h_step_13948 h_step_23097 h_step_43660 ?_ ?_ ?_ ?_
      · intro τ' j'
        simp only [aux_sym_7240]
        split_ifs
        exacts [aux_sym_875 τ j, Nat.zero_le _]
      · rw [eq_of_alg_hom_lem_182]
        exact of_alg_hom_lem_7 E h_step_34073.2.2.2.1 τ j
      · intro τ' j' μ
        exact (congrFun (congrFun (congrFun (eq_of_alg_hom_lem_182 E τ j (f τ j)) τ') j') μ).le
      · intro V
        unfold algHomFinsetSumDef_4
        refine sum_le_of_finset_lem_117 _ _ r (fun x _ => ?_) fun x _ y _ hx hy => (aux_sym_9255 x hx).trans (aux_sym_9255 y hy).symm
        simp only [aux_sym_7240]
        split_ifs
        exacts [(aux_sym_875 τ j).trans hnr, Nat.zero_le _]
    have key := hc1 E aux_sym_4735 n r r q σ α τ j (algHomDef_126 τ j (f τ j)) X hn hnr le_rfl h_step_25315 h_step_28167 h_step_39851 hanti
      h_step_2280 h_step_41279 hα0 h_step_45532 h_step_835 h_step_2394 h_step_6499 h_step_13404 h_step_4337 hX
    rw [eq_of_alg_hom_lem_182, hσ, aux_lt_lem_627 E hr1 t X] at key
    have aux_sym_1515 : ∑ i ∈ Finset.range r, α i * ((algHomDef_126 τ j (f τ j) τ j i : ℝ≥0) : ℝ) =
        E.expDef_32 j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) := by
      by_cases h0 : f τ j = 0
      · rw [hα]
        simp [h0]
      · have hfr : f τ j ≤ r := (aux_sym_875 τ j).trans hnr
        rw [← Finset.sum_range_add_sum_Ico _ hfr]
        have h1 : ∑ i ∈ Finset.range (f τ j), α i * ((algHomDef_126 τ j (f τ j) τ j i : ℝ≥0) : ℝ) =
            ∑ i ∈ Finset.range (f τ j), ((r : ℝ) - i) * E.expDef_32 j := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          rw [hα, nnreal_lt_of_alg_hom_lem]
          simp [h0, hi', show i < r by omega]
        have h2 : ∑ i ∈ Finset.Ico (f τ j) r, α i * ((algHomDef_126 τ j (f τ j) τ j i : ℝ≥0) : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' := (Finset.mem_Ico.mp hi).1
          rw [nnreal_lt_of_alg_hom_lem]
          simp [show ¬ i < f τ j by omega]
        rw [h1, h2, add_zero, ← Finset.sum_mul, finset_sum_eq_lem]
        ring
    rw [aux_sym_1515] at key
    linarith
  have h_step_26222 := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (hj : j ∈ Finset.range E.aux_sym_7328) => h_step_19583 τ j hj
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Finset.card_univ,
    nsmul_eq_mul] at h_step_26222
  have hcard := alg_hom_card_le_lem_3 E
  have hw : 0 ≤ E.g.β * (E.Z ^ (k + 3))⁻¹ := mul_nonneg hβ.le (inv_nonneg.mpr (pow_nonneg h_step_1054.le _))
  have hw1 : 0 ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := mul_nonneg hβ.le (inv_nonneg.mpr (pow_nonneg h_step_1054.le _))
  have e1 : (E.Z ^ (k + 3))⁻¹ * E.Z ^ 2 = (E.Z ^ (k + 1))⁻¹ := by
    field_simp
    ring
  have e2 : (E.Z ^ (k + 1))⁻¹ * E.Z = (E.Z ^ k)⁻¹ := by
    field_simp
    ring
  have h_step_2075 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.aux_sym_7328 * (E.g.β * (E.Z ^ (k + 3))⁻¹)) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.aux_sym_7328 * (E.g.β * (E.Z ^ (k + 3))⁻¹)) =
          ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.aux_sym_7328) * (E.g.β * (E.Z ^ (k + 3))⁻¹) := by ring
      _ ≤ E.Z ^ 2 * (E.g.β * (E.Z ^ (k + 3))⁻¹) := mul_le_mul_of_nonneg_right hcard hw
      _ = E.g.β * ((E.Z ^ (k + 3))⁻¹ * E.Z ^ 2) := by ring
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by rw [e1]
  have h_step_7756 : 2 * (E.g.β * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [← e2]
    nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ E.Z by linarith) hw1]
  linarith

end aux_sym_10207.AuxNs3964

end

