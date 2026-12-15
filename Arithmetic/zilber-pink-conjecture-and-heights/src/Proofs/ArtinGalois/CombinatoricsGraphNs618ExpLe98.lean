module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart30
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Exp36
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91
public import Proofs.ArtinGalois.CombinatoricsGraphNs618IdealNormIdeal
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.FieldIdealPrimeEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs672
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem exp_le_lem_98 (g : CoreArithmeticNs2422) {i j : ℕ} (h : i ≤ j) : expDef_36 g i ≤ expDef_36 g j := by
  unfold expDef_36
  apply mul_le_mul_of_nonneg_left _ g.val_fld_5168.le
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.val_fld_6058.le

theorem exp_eq_lem_80 (g : CoreArithmeticNs2422) (i k : ℕ) : expDef_36 g (i + k) = expDef_36 g i * Real.exp (k * g.η) := by
  unfold expDef_36
  push_cast
  rw [add_mul, Real.exp_add, mul_assoc]

def IsArtinGaloisLePred128 (i₀ i₁ : ℕ) : ℕ → ℕ := fun i => if i ∈ Finset.Ico i₀ i₁ then 1 else 0

theorem artin_galois_eq_lem_2420 (g : CoreArithmeticNs2422) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) :
    (artinGaloisDef_420 g (IsArtinGaloisLePred128 i₀ i₁)).convex_measure_eq_lem_2594 = g.sumDef_520 i₀ i₁ := by
  funext m μ
  simp only [WittSubspaceNs8.convex_measure_eq_lem_2594, artinGaloisDef_420, CoreArithmeticNs2422.sumDef_520, one_mul]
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
      simp [IsArtinGaloisLePred128, hi]
    · intro i _ hi
      simp [IsArtinGaloisLePred128, hi]
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro i _
    have : ¬ m < IsArtinGaloisLePred128 i₀ i₁ i := by
      unfold IsArtinGaloisLePred128
      split_ifs <;> omega
    simp [this]

theorem card_exists_lem_50 (g : CoreArithmeticNs2422) : (artinGaloisDef_420 g fun _ => 0).convex_measure_eq_lem_2594 = 0 := by
  funext m μ
  simp [WittSubspaceNs8.convex_measure_eq_lem_2594, artinGaloisDef_420]

theorem tensor_liouville_eq_lem_190 (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) (α₀ : κ) :
    ∃ lo hi : ℝ, g.β ≤ lo ∧ lo ≤ hi ∧ hi ≤ g.β * sc.T ^ 2 ∧
      hi / lo ≤ (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) * (1 - 1 / sc.T) ∧
      IsArtinGaloisEqPred1026 (g := g) (CombinatoricsGraphNs232.artinGaloisDef_306 (Sum.inl : κ → κ ⊕ Unit) σ fun α => IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p))
        (.inl α₀) (.inr ()) σ lo hi := by
  classical
  have hβ := g.val_fld_5168
  have hη := g.val_fld_6058
  have h_le_hyp_6070 : g.η ≤ 1 := le_trans g.prop_fld_1322 (by norm_num)
  have h_le_hyp_8404 := K.prop_fld_1224
  have hT := sc.artin_galois_le_lem_1846
  have hP2 : (2 : ℝ) ≤ (artinGaloisDef_310 p : ℝ) := by exact_mod_cast p.1.P.2.two_le
  haveI : (RingHom.ker p.1.ι).IsPrime := RingHom.ker_isPrime _
  obtain ⟨hf, hcard⟩ := card_lt_of_ideal_prime_lem (L := L) (P := p.1.P) (RingHom.ker p.1.ι) (prime_mem_lem_20 p.1.ι)
  have hfd : artinGaloisDef_1386 p ≤ Fintype.card w.D := by
    rw [w.finrank_card_le_lem_2]
    exact (ideal_norm_ideal_finrank_le_lem_8 p).2.2
  have hf' : 0 < artinGaloisDef_1386 p := hf
  have hq : (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) = (artinGaloisDef_310 p : ℝ) * artinGaloisDef_1616 p := by
    rw [hcard]
    unfold artinGaloisDef_1616
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hf']
    rfl
  have h_step_hyp_9322 : 1 ≤ artinGaloisDef_1616 p := one_le_pow₀ (by linarith)
  have h_step_hyp_55370 : artinGaloisDef_1616 p ≤ val_fld_3224 :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) K.abs_eq_zero_lem_264
  have h_exp_hyp_126 : Real.exp (K.iA α₀ * g.η) ≤ val_fld_3224 := by
    have := K.exp_fld_2 α₀
    exact le_of_mul_le_mul_left this hβ
  have h_exp_le_hyp_66 : Real.exp g.η ≤ val_fld_3224 := by
    have h1 : Real.exp g.η ≤ Real.exp 1 := Real.exp_le_exp.mpr h_le_hyp_6070
    have h2 := Real.exp_one_lt_d9
    linarith
  have h_eq_hyp_6070 : g.β * val_fld_3224 * val_fld_3224 ≤ g.β * sc.T ^ 2 := by
    rw [K.T_eq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hβ.le
    rw [← pow_two, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  set a := K.iA α₀ with ha
  set Q := artinGaloisDef_1616 p with hQ
  set iU := logDef_6 g a Q with hiU
  have h_le_hyp_2136 : iU ≤ g.K := K.prop_fld_1274 α₀
  have h_step_hyp_60138 : expDef_36 g (a + 1) = expDef_36 g a * Real.exp g.η := by
    rw [exp_eq_lem_80]; simp
  have h_le_hyp_5602 : expDef_36 g a ≤ expDef_36 g (a + 1) := exp_le_lem_98 g (Nat.le_succ a)
  have h_ne_zero_hyp_1368 : 0 < expDef_36 g a := by unfold expDef_36; positivity
  have h_le_hyp_15048 : 0 < expDef_36 g (a + 1) := by unfold expDef_36; positivity
  have htop : expDef_36 g iU ≤ expDef_36 g a * Q := by
    have h1 : iU ≤ a + ⌊Real.log Q / g.η⌋₊ := by rw [hiU]; unfold logDef_6; omega
    refine le_trans (exp_le_lem_98 g h1) ?_
    rw [exp_eq_lem_80]
    apply mul_le_mul_of_nonneg_left _ h_ne_zero_hyp_1368.le
    have hl : 0 ≤ Real.log Q / g.η := div_nonneg (Real.log_nonneg h_step_hyp_9322) hη.le
    have h2 : (⌊Real.log Q / g.η⌋₊ : ℝ) * g.η ≤ Real.log Q := by
      have := Nat.floor_le hl
      calc (⌊Real.log Q / g.η⌋₊ : ℝ) * g.η ≤ Real.log Q / g.η * g.η :=
            mul_le_mul_of_nonneg_right this hη.le
        _ = Real.log Q := div_mul_cancel₀ _ hη.ne'
    calc Real.exp (⌊Real.log Q / g.η⌋₊ * g.η) ≤ Real.exp (Real.log Q) := Real.exp_le_exp.mpr h2
      _ = Q := Real.exp_log (by linarith)
  refine ⟨expDef_36 g (a + 1), max (expDef_36 g (a + 1)) (expDef_36 g a * Q), ?_, le_max_left _ _, ?_, ?_, ?_⟩
  · unfold expDef_36
    have : 1 ≤ Real.exp (((a + 1 : ℕ) : ℝ) * g.η) := Real.one_le_exp (by positivity)
    nlinarith
  · apply max_le
    · rw [h_step_hyp_60138]
      calc expDef_36 g a * Real.exp g.η ≤ g.β * val_fld_3224 * val_fld_3224 := by
            apply mul_le_mul (K.exp_fld_2 α₀) h_exp_le_hyp_66 (Real.exp_pos _).le (by positivity)
        _ ≤ _ := h_eq_hyp_6070
    · calc expDef_36 g a * Q ≤ g.β * val_fld_3224 * val_fld_3224 := by
            apply mul_le_mul (K.exp_fld_2 α₀) h_step_hyp_55370 (by linarith) (by positivity)
        _ ≤ _ := h_eq_hyp_6070
  · rw [div_le_iff₀ h_le_hyp_15048, hq]
    have val_fld_5822 : (1 : ℝ) / 2 ≤ 1 - 1 / sc.T := by
      have : 1 / sc.T ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hPQ : Q ≤ (artinGaloisDef_310 p : ℝ) * Q * (1 - 1 / sc.T) := by
      have : (1 : ℝ) ≤ (artinGaloisDef_310 p : ℝ) * (1 - 1 / sc.T) := by nlinarith
      nlinarith
    apply max_le
    · nlinarith
    · calc expDef_36 g a * Q ≤ expDef_36 g (a + 1) * Q := mul_le_mul_of_nonneg_right h_le_hyp_5602 (by linarith)
        _ ≤ expDef_36 g (a + 1) * ((artinGaloisDef_310 p : ℝ) * Q * (1 - 1 / sc.T)) :=
            mul_le_mul_of_nonneg_left hPQ h_le_hyp_15048.le
        _ = _ := by ring
  · refine ⟨fun τ' => if τ' = σ then artinGaloisDef_420 g (IsArtinGaloisLePred128 (a + 1) iU) else artinGaloisDef_420 g fun _ => 0,
      fun _ => artinGaloisDef_420 g fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro τ'
      by_cases h : τ' = σ
      · subst h
        simp only [CombinatoricsGraphNs232.artinGaloisDef_306, if_true]
        rw [Sum.inl_injective.extend_apply, artin_galois_eq_lem_2420 g h_le_hyp_2136]
        rfl
      · simp only [CombinatoricsGraphNs232.artinGaloisDef_306, h, if_false, card_exists_lem_50]
    · intro τ'
      simp only [CombinatoricsGraphNs232.artinGaloisDef_306, card_exists_lem_50]
      split_ifs
      · rw [Function.extend_apply']
        · rfl
        · rintro ⟨b, hb⟩; cases hb
      · rfl
    · intro τ' h
      simp [h]
    · intro i
      simp [artinGaloisDef_420]
    · intro i
      simp only [if_true, artinGaloisDef_420]
      refine ⟨?_, ?_, ?_, ?_⟩
      · first | trivial | rfl
      · first | trivial | exact Nat.zero_le _
      · unfold IsArtinGaloisLePred128; split_ifs <;> omega
      · intro coeff_ne_zero_of_val_lem
        have hi : i ∈ Finset.Ico (a + 1) iU := by
          by_contra hc; exact coeff_ne_zero_of_val_lem (by simp [IsArtinGaloisLePred128, hc])
        rw [Finset.mem_Ico] at hi
        refine ⟨exp_le_lem_98 g hi.1, ?_⟩
        exact le_trans (exp_le_lem_98 g hi.2) (le_trans htop (le_max_right _ _))

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs672
