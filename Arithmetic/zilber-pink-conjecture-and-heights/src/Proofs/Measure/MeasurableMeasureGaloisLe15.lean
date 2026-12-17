module
public import Proofs.Measure.MeasureGaloisNumberField348
public import Proofs.Measure.MeasureGaloisNumberField310
public import Proofs.Measure.MeasureGaloisNumberField313
public import Proofs.Measure.MeasureGaloisNumberField327
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureLogNnreal21

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

private lemma aux_le_lem_1069 (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : aux_sym_55 j I m μ ≤ 1 := by
  unfold aux_sym_55
  split_ifs
  · by_cases h : μ ∈ I <;> simp [h]
  · simp

private lemma aux_eq_zero_lem_2059 (j : ℕ) : aux_sym_55 j (∅ : Set ℝ) = 0 := by
  funext m μ
  unfold aux_sym_55
  split_ifs <;> simp

private lemma measurable_lem_129 (j : ℕ) {I : Set ℝ} (hI : MeasurableSet I) (m : ℕ) :
    Measurable (aux_sym_55 j I m) := by
  unfold aux_sym_55
  split_ifs
  · exact measurable_const.indicator hI
  · exact measurable_const

private lemma aux_le_lem_1780 (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : aux_sym_55 j I (m + 1) μ ≤ aux_sym_55 j I m μ := by
  unfold aux_sym_55
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · simp
  · exact le_rfl

private lemma sum_mem_of_measurable_finset_lem {n : ℕ} (s : Finset ℕ) (j : ℕ → ℕ) (I : ℕ → Set ℝ)
    (hj : ∀ d ∈ s, j d ≤ n) (hI : ∀ d ∈ s, MeasurableSet (I d)) :
    AuxNs5949 n (∑ d ∈ s, aux_sym_55 (j d) (I d)) := by
  refine ⟨fun m => ?_, ⟨s.card, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Finset.sum_apply]
    have h := Finset.measurable_sum s (f := fun d μ => aux_sym_55 (j d) (I d) m μ)
      (fun d hd => measurable_lem_129 (j d) (hI d hd) m)
    convert h using 1
    funext μ
    simp [Finset.sum_apply]
  · simp only [Finset.sum_apply]
    calc ∑ d ∈ s, aux_sym_55 (j d) (I d) m μ ≤ ∑ _d ∈ s, (1 : ℝ≥0) :=
          Finset.sum_le_sum fun d _ => aux_le_lem_1069 _ _ _ _
      _ = s.card := by simp
  · simp only [Finset.sum_apply]
    exact Finset.sum_le_sum fun d _ => aux_le_lem_1780 _ _ _ _
  · funext μ
    simp only [Finset.sum_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun d hd => ?_
    have : ¬ m < j d := by have := hj d hd; omega
    simp [aux_sym_55, this]

private lemma log_le_lem_591 {ω : AuxNs26} {S : ℝ} {n q : ℕ} (hS : 1 ≤ S)
    (h_step_34073 : AuxNs2627 ω S n (fun _ : Unit => q)) : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  obtain ⟨aux_sym_5417, hq⟩ := h_step_34073 ()
  have h4 := hq P hP
  have h_step_5230 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.2.pos
  have h_step_43576 : (0 : ℝ) < (P : ℝ) ^ n := pow_pos h_step_5230 n
  have h_step_14798 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hle : (P : ℝ) ^ n ≤ q := by nlinarith
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
    _ ≤ Real.log q := Real.log_le_log h_step_43576 hle
    _ ≤ S := aux_sym_5417

private lemma of_nnreal_lem_482 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.AuxNs346 ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.AuxNs346 ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem exp_log_le_lem_44 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : expLogDef_3 L) :
    ∃ c : ℕ, ∀ (w : AuxNs1686 L) (ω : AuxNs26) (β : L ≃ₐ[ℚ] L) (S G T : ℝ) (Y n q : ℕ) [NeZero q] (p : ℕ → ℝ),
    w.AuxNs6363 ω S G → w.aux_sym_9065 ≤ T → 100 ≤ T → T ^ c ≤ S → w.AuxNs1736 ω Y (S ^ c)⁻¹ → n * Real.log (2 * Y) ≤ T →
    1 ≤ n → (n : ℝ) ≤ S → 1 ≤ p 0 → (∀ d < n, p d ≤ p (d + 1)) →
    (∀ d < n, (S * p (d + 1) / p d) ^ c ≤ p d) → (p n * S) ^ c ≤ Y → (p n * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (p n * S) ^ c ≤ q → (q : ℝ) ≤ Real.exp T → w.AuxNs2627 ω S n (fun _ : Unit => q) →
    ∑ d ∈ Finset.range n, p (d + 1) * T ^ c ≤ G →
    w.AuxNs346 ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
        ∑ d ∈ Finset.range n, aux_sym_55 (d + 1) (Set.Ioc (p d) (p (d + 1))))
      β (fun _ => q) (∑ d ∈ Finset.range n, p (d + 1) * T ^ c + S ^ 30) (n / T + 1 / S) := by
  obtain ⟨c, hc⟩ := hW
  refine ⟨c, ?_⟩
  intro w ω β S G T Y n q aux_sym_2439 p hreg aux_sym_10160 hT hTS h_step_12496 h_step_55190 hn1 hnS hp0 hmono aux_sym_5024 aux_sym_4677 h_step_19582 h_step_21971 h_step_38262 h_step_34073 hG
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have key : ∀ k d, d + k ≤ n → p d ≤ p (d + k) := by
    intro k
    induction k with
    | zero => intro d _; simp
    | succ k ih =>
      intro d hd
      calc p d ≤ p (d + k) := ih d (by omega)
        _ ≤ p (d + k + 1) := hmono (d + k) (by omega)
  have h_step_51236 : ∀ d ≤ n, p d ≤ p n := by
    intro d hd
    have := key (n - d) d (by omega)
    rwa [Nat.add_sub_cancel' hd] at this
  have h_step_42344 : ∀ d ≤ n, 1 ≤ p d := by
    intro d hd
    have := key d 0 (by omega)
    simp only [zero_add] at this
    linarith
  set s := (Finset.range n).filter (fun d => p d < p (d + 1)) with h_step_18713
  have h_step_55944 : s ⊆ Finset.range n := Finset.filter_subset _ _
  have h_step_29934 : s.card ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  set a : ℕ → Nat.Primes → Unit → ℕ → ℝ → ℝ≥0 := fun d _ _ => aux_sym_55 (d + 1) (Set.Ioc (p d) (p (d + 1)))
    with h_step_6211
  have h_step_13241 : (0 : ℝ) < T ^ c := pow_pos aux_sym_4786 c
  have h_step_37414 : ∀ d ∈ Finset.range n, 0 ≤ p (d + 1) * T ^ c := by
    intro d hd
    have := h_step_42344 (d + 1) (by simp at hd; omega)
    positivity
  have h_step_52458 := log_le_lem_591 (by linarith) h_step_34073.aux_sym_345
  have h_step_9603 : ∀ t ⊆ Finset.range n, AuxNs2219 ω S n (∑ d ∈ t, a d) := by
    intro t ht
    refine ⟨fun P _ => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, h_step_52458⟩
    · have : (∑ d ∈ t, a d) P α = ∑ d ∈ t, aux_sym_55 (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
        simp [h_step_6211, Finset.sum_apply]
      rw [this]
      exact sum_mem_of_measurable_finset_lem t _ _ (fun d hd => by have := ht hd; simp at this; omega)
        (fun d _ => measurableSet_Ioc)
    · have h1 : ((∑ d ∈ t, a d) P α m μ : ℝ) ≤ t.card := by
        have : (∑ d ∈ t, a d) P α m μ ≤ ∑ _d ∈ t, (1 : ℝ≥0) := by
          simp only [Finset.sum_apply, h_step_6211]
          exact Finset.sum_le_sum fun d _ => aux_le_lem_1069 _ _ _ _
        have h2 : ((∑ _d ∈ t, (1 : ℝ≥0) : ℝ≥0) : ℝ) = t.card := by simp
        exact (NNReal.coe_le_coe.mpr this).trans h2.le
      have : (t.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_card ht).trans (by simp)
      linarith
  have aux_sym_3753 : ∀ d ∈ s, AuxNs2219 ω S n (a d) := by
    intro d hd
    have := h_step_9603 {d} (by simpa using h_step_55944 hd)
    simpa using this
  have h_step_19583 : ∀ d ∈ s, w.AuxNs346 ω S n (a d) β (fun _ => q) (p (d + 1) * T ^ c) T⁻¹ := by
    intro d hd
    have hdn : d < n := by simpa using h_step_55944 hd
    have hlt : p d < p (d + 1) := (Finset.mem_filter.mp hd).2
    have hhi : p (d + 1) ≤ p n := h_step_51236 (d + 1) (by omega)
    have h_step_26028 : (p (d + 1) * S) ^ c ≤ (p n * S) ^ c :=
      pow_le_pow_left₀ (by have := h_step_42344 (d + 1) (by omega); positivity)
        (mul_le_mul_of_nonneg_right hhi hS0) c
    have h_step_29079 : (0 : ℝ) ≤ (Y : ℝ) ^ n := by positivity
    exact hc w ω β S G T (p d) (p (d + 1)) Y n (d + 1) q hreg aux_sym_10160 hT hTS h_step_12496 h_step_55190 (by omega) (by omega)
      (h_step_42344 d (by omega)) (aux_sym_5024 d hdn) hlt (h_step_26028.trans aux_sym_4677) (h_step_26028.trans h_step_19582)
      ((mul_le_mul_of_nonneg_left h_step_26028 h_step_29079).trans h_step_21971) h_step_38262
  have h_step_37358 : ∑ d ∈ s, p (d + 1) * T ^ c ≤ ∑ d ∈ Finset.range n, p (d + 1) * T ^ c :=
    Finset.sum_le_sum_of_subset_of_nonneg h_step_55944 (fun d hd _ => h_step_37414 d hd)
  have h_step_47183 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hsum := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs346.aux_sym_39 hreg s ((by exact_mod_cast h_step_29934 : (s.card : ℝ) ≤ n).trans hnS) aux_sym_3753
    (h_step_9603 s h_step_55944) h_step_34073 (B := fun d => p (d + 1) * T ^ c) (e := fun _ => T⁻¹)
    (fun d hd => (Finset.single_le_sum h_step_37414 (h_step_55944 hd)).trans hG) (h_step_37358.trans hG)
    (fun _ _ => h_step_47183) h_step_19583
  have aux_sym_9871 : (fun (_ : Nat.Primes) (_ : Unit) =>
      ∑ d ∈ Finset.range n, aux_sym_55 (d + 1) (Set.Ioc (p d) (p (d + 1)))) = ∑ d ∈ s, a d := by
    funext P α
    simp only [Finset.sum_apply, h_step_6211, h_step_18713]
    symm
    refine Finset.sum_filter_of_ne fun d _ aux_sym_8036 => ?_
    by_contra hlt
    apply aux_sym_8036
    rw [Set.Ioc_eq_empty hlt, aux_eq_zero_lem_2059]
  rw [aux_sym_9871]
  refine of_nnreal_lem_482 hsum (by linarith) ?_
  have : ∑ _d ∈ s, T⁻¹ ≤ (n : ℝ) / T := by
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_29934) (inv_nonneg.mpr aux_sym_4786.le)
  linarith

end aux_sym_9833.Field.AuxNs305
