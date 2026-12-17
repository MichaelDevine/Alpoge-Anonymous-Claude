module
public import Proofs.Measure.MeasureGaloisNumberField286
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero50
public import Proofs.Measure.MeasureIntegralGalois16
public import Proofs.Measure.MeasureGaloisNumberField367
public import Proofs.Galois.GaloisNumberFieldPolyLe4
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.NumberField.NumberFieldPlaceSubmodule6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs40
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem aux_le_lem_1574 (g : aux_sym_6503) {i j : ℕ} (h : i ≤ j) : expDef_47 g i ≤ expDef_47 g j := by
  unfold expDef_47
  apply mul_le_mul_of_nonneg_left _ g.fld_2271.le
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.fld_2681.le

theorem exp_eq_lem_60 (g : aux_sym_6503) (i k : ℕ) : expDef_47 g (i + k) = expDef_47 g i * Real.exp (k * g.η) := by
  unfold expDef_47
  push_cast
  rw [add_mul, Real.exp_add, mul_assoc]

def finsetDef_330 (i₀ i₁ : ℕ) : ℕ → ℕ := fun i => if i ∈ Finset.Ico i₀ i₁ then 1 else 0

theorem aux_eq_lem_3990 (g : aux_sym_6503) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) :
    (auxDef_3425 g (finsetDef_330 i₀ i₁)).aux_sym_3831 = g.nnrealFinsetIndicatorDef_9 i₀ i₁ := by
  funext m μ
  simp only [AuxNs38.aux_sym_3831, auxDef_3425, aux_sym_6503.nnrealFinsetIndicatorDef_9, one_mul]
  by_cases hm : m = 0
  · subst hm
    simp only [if_true]
    have hsub : Finset.Ico i₀ i₁ ⊆ Finset.range g.K := by
      intro i hi
      simp only [Finset.mem_Ico] at hi
      simp only [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [finsetDef_330, hi]
    · intro i _ hi
      simp [finsetDef_330, hi]
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro i _
    have : ¬ m < finsetDef_330 i₀ i₁ i := by
      unfold finsetDef_330
      split_ifs <;> omega
    simp [this]

theorem aux_eq_zero_lem_899 (g : aux_sym_6503) : (auxDef_3425 g fun _ => 0).aux_sym_3831 = 0 := by
  funext m μ
  simp [AuxNs38.aux_sym_3831, auxDef_3425]

theorem aux_lem_6461 (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) (α₀ : κ) :
    ∃ lo hi : ℝ, g.β ≤ lo ∧ lo ≤ hi ∧ hi ≤ g.β * sc.T ^ 2 ∧
      hi / lo ≤ (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) * (1 - 1 / sc.T) ∧
      auxDef_6478 (g := g) (AuxNs1686.algHomNnrealDef_2 (Sum.inl : κ → κ ⊕ Unit) σ fun α => nnrealDef_131 g (K.iA α) (aux_sym_11017 p))
        (.inl α₀) (.inr ()) σ lo hi := by
  classical
  have hβ := g.fld_2271
  have hη := g.fld_2681
  have h_step_21851 : g.η ≤ 1 := le_trans g.fld_1681 (by norm_num)
  have h_step_30095 := K.fld_1559
  have hT := sc.aux_sym_5686
  have hP2 : (2 : ℝ) ≤ (aux_sym_1974 p : ℝ) := by exact_mod_cast p.1.P.2.two_le
  haveI : (RingHom.ker p.1.ι).IsPrime := RingHom.ker_isPrime _
  obtain ⟨hf, hcard⟩ := card_lt_of_ideal_lem (L := L) (P := p.1.P) (RingHom.ker p.1.ι) (ring_hom_mem_lem_6 p.1.ι)
  have hfd : ringHomDef_152 p ≤ Fintype.card w.D := by
    rw [w.finrank_card_eq_lem]
    exact (finrank_ideal_le_lem_7 p).2.2
  have hf' : 0 < ringHomDef_152 p := hf
  have hq : (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) = (aux_sym_1974 p : ℝ) * aux_sym_11017 p := by
    rw [hcard]
    unfold aux_sym_11017
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hf']
    rfl
  have h_step_8187 : 1 ≤ aux_sym_11017 p := one_le_pow₀ (by linarith)
  have h_step_49029 : aux_sym_11017 p ≤ aux_sym_5427 :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) K.aux_sym_6155
  have h_step_42429 : Real.exp (K.iA α₀ * g.η) ≤ aux_sym_5427 := by
    have := K.exp_fld_4 α₀
    exact le_of_mul_le_mul_left this hβ
  have h_step_30179 : Real.exp g.η ≤ aux_sym_5427 := by
    have h1 : Real.exp g.η ≤ Real.exp 1 := Real.exp_le_exp.mpr h_step_21851
    have h2 := Real.exp_one_lt_d9
    linarith
  have h_step_34892 : g.β * aux_sym_5427 * aux_sym_5427 ≤ g.β * sc.T ^ 2 := by
    rw [K.T_eq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hβ.le
    rw [← pow_two, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  set a := K.iA α₀ with ha
  set Q := aux_sym_11017 p with hQ
  set iU := logDef_10 g a Q with hiU
  have h_step_7849 : iU ≤ g.K := K.fld_1628 α₀
  have h_step_53243 : expDef_47 g (a + 1) = expDef_47 g a * Real.exp g.η := by
    rw [exp_eq_lem_60]; simp
  have h_step_20140 : expDef_47 g a ≤ expDef_47 g (a + 1) := aux_le_lem_1574 g (Nat.le_succ a)
  have h_step_37854 : 0 < expDef_47 g a := by unfold expDef_47; positivity
  have h_step_54627 : 0 < expDef_47 g (a + 1) := by unfold expDef_47; positivity
  have htop : expDef_47 g iU ≤ expDef_47 g a * Q := by
    have h1 : iU ≤ a + ⌊Real.log Q / g.η⌋₊ := by rw [hiU]; unfold logDef_10; omega
    refine le_trans (aux_le_lem_1574 g h1) ?_
    rw [exp_eq_lem_60]
    apply mul_le_mul_of_nonneg_left _ h_step_37854.le
    have hl : 0 ≤ Real.log Q / g.η := div_nonneg (Real.log_nonneg h_step_8187) hη.le
    have h2 : (⌊Real.log Q / g.η⌋₊ : ℝ) * g.η ≤ Real.log Q := by
      have := Nat.floor_le hl
      calc (⌊Real.log Q / g.η⌋₊ : ℝ) * g.η ≤ Real.log Q / g.η * g.η :=
            mul_le_mul_of_nonneg_right this hη.le
        _ = Real.log Q := div_mul_cancel₀ _ hη.ne'
    calc Real.exp (⌊Real.log Q / g.η⌋₊ * g.η) ≤ Real.exp (Real.log Q) := Real.exp_le_exp.mpr h2
      _ = Q := Real.exp_log (by linarith)
  refine ⟨expDef_47 g (a + 1), max (expDef_47 g (a + 1)) (expDef_47 g a * Q), ?_, le_max_left _ _, ?_, ?_, ?_⟩
  · unfold expDef_47
    have : 1 ≤ Real.exp (((a + 1 : ℕ) : ℝ) * g.η) := Real.one_le_exp (by positivity)
    nlinarith
  · apply max_le
    · rw [h_step_53243]
      calc expDef_47 g a * Real.exp g.η ≤ g.β * aux_sym_5427 * aux_sym_5427 := by
            apply mul_le_mul (K.exp_fld_4 α₀) h_step_30179 (Real.exp_pos _).le (by positivity)
        _ ≤ _ := h_step_34892
    · calc expDef_47 g a * Q ≤ g.β * aux_sym_5427 * aux_sym_5427 := by
            apply mul_le_mul (K.exp_fld_4 α₀) h_step_49029 (by linarith) (by positivity)
        _ ≤ _ := h_step_34892
  · rw [div_le_iff₀ h_step_54627, hq]
    have aux_sym_9572 : (1 : ℝ) / 2 ≤ 1 - 1 / sc.T := by
      have : 1 / sc.T ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hPQ : Q ≤ (aux_sym_1974 p : ℝ) * Q * (1 - 1 / sc.T) := by
      have : (1 : ℝ) ≤ (aux_sym_1974 p : ℝ) * (1 - 1 / sc.T) := by nlinarith
      nlinarith
    apply max_le
    · nlinarith
    · calc expDef_47 g a * Q ≤ expDef_47 g (a + 1) * Q := mul_le_mul_of_nonneg_right h_step_20140 (by linarith)
        _ ≤ expDef_47 g (a + 1) * ((aux_sym_1974 p : ℝ) * Q * (1 - 1 / sc.T)) :=
            mul_le_mul_of_nonneg_left hPQ h_step_54627.le
        _ = _ := by ring
  · refine ⟨fun τ' => if τ' = σ then auxDef_3425 g (finsetDef_330 (a + 1) iU) else auxDef_3425 g fun _ => 0,
      fun _ => auxDef_3425 g fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro τ'
      by_cases h : τ' = σ
      · subst h
        simp only [AuxNs1686.algHomNnrealDef_2, if_true]
        rw [Sum.inl_injective.extend_apply, aux_eq_lem_3990 g h_step_7849]
        rfl
      · simp only [AuxNs1686.algHomNnrealDef_2, h, if_false, aux_eq_zero_lem_899]
    · intro τ'
      simp only [AuxNs1686.algHomNnrealDef_2, aux_eq_zero_lem_899]
      split_ifs
      · rw [Function.extend_apply']
        · rfl
        · rintro ⟨b, hb⟩; cases hb
      · rfl
    · intro τ' h
      simp [h]
    · intro i
      simp [auxDef_3425]
    · intro i
      simp only [if_true, auxDef_3425]
      refine ⟨?_, ?_, ?_, ?_⟩
      · first | trivial | rfl
      · first | trivial | exact Nat.zero_le _
      · unfold finsetDef_330; split_ifs <;> omega
      · intro aux_sym_8036
        have hi : i ∈ Finset.Ico (a + 1) iU := by
          by_contra hc; exact aux_sym_8036 (by simp [finsetDef_330, hc])
        rw [Finset.mem_Ico] at hi
        refine ⟨aux_le_lem_1574 g hi.1, ?_⟩
        exact le_trans (aux_le_lem_1574 g hi.2) (le_trans htop (le_max_right _ _))

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs40
