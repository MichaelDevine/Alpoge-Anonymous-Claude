module

public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasurableMeasureIntegrableLe72
public import Proofs.Measure.MeasurableMeasureIntegrableMem5
public import Proofs.Measure.MeasurableMeasureZmodMem3
public import Proofs.Measure.MeasureZmodDist25
public import Proofs.Measure.MeasureLogNnrealLe7
public import Proofs.Measure.MeasureIntegralZmodEqZero3
public import Proofs.General.LogNnrealLe11
public import Proofs.Metric.DistNnreal4
public import Proofs.Finset.LogNnrealFinsetEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs3800 LogNnrealNs2

set_option maxHeartbeats 800000 in
theorem zmod_exp_le_lem_5 (hH : expNnrealDef_4) : ∃ c₂ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : AuxNs1686), distDef_18 w.A →
    ∀ (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ), aux_sym_7899 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (A : Finset σ) (Ps : Finset Nat.Primes),
      (∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T) →
    ∀ X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1), AuxNs2909 (fun ω k => X k ω) →
      -(2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β * S ^ c₂) -
          (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 3 ≤
        ∑ P ∈ Ps, Real.log P * (w.auxDef_10495 P (w.zmodNnrealDef_11 N J X) (w.aux_decl_8 N (expDef_80 sc g) Ω P A X) -
          N * ∑ α ∈ A, (integralNnrealFinsetDef_5 sc.n (a α) - g.β / z ^ 2)) := by
  obtain ⟨h_step_24413, c₀, hG⟩ := zmod_exp_le_lem_8 hH
  obtain ⟨h_step_40579, cN, h_step_12645⟩ := zmod_log_le_lem_2 hH 10
  obtain ⟨aux_sym_2291, aux_sym_5952⟩ := zmod_dist_le_lem_37 hH c₀ cN
  refine ⟨h_step_24413 + 2 * h_step_40579 + 33, aux_sym_2291 + c₀ + cN + 1, ?_⟩
  intro c' hc' w hiso sc g S z hM σ _ _ N a q Ω _ hF J A Ps hPs X hX
  have h_step_4953 : (100 : ℝ) ≤ S := hM.fld_935.trans hM.aux_sym_7790
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_49283 : sc.T ^ c' ≤ g.β := hM.aux_sym_7415.2.2.2.1
  have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ (by linarith)) h_step_49283
  have h_step_32110 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have h_step_2210 : 0 ≤ ∑ P ∈ Ps, Real.log P := Finset.sum_nonneg fun P _ => h_step_32110 P
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    subst hA
    have hc : Fintype.card σ = 0 := Fintype.card_eq_zero
    have h0 : ∀ P : Nat.Primes, w.auxDef_10495 P (w.zmodNnrealDef_11 N J X) (w.aux_decl_8 N (expDef_80 sc g) Ω P ∅ X) = 0 := by
      intro P
      rw [eq_zero_of_zmod_nnreal_lem_2 w N J X]
      exact aux_sym_4556 w P _
    simp [h0, hc]
  obtain ⟨α₀⟩ := hσ
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hF.aux_sym_3267
  have h_step_38417 : 1 ≤ N := by exact_mod_cast hN1
  have h_step_38920 : (N : ℝ) ≤ sc.T := hF.aux_sym_9794.trans (by
    calc sc.T ^ (1 / 10 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_step_32069 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨α₀⟩
  set M : ℝ := ((Fintype.card σ * N : ℕ) : ℝ) with h_step_20107
  have h_step_22929 : M = (Fintype.card σ : ℝ) * N := by rw [h_step_20107]; push_cast; ring
  have hM1 : (1 : ℝ) ≤ M := by rw [h_step_22929]; nlinarith
  have hNM : (N : ℝ) ≤ M := by rw [h_step_22929]; nlinarith
  have h_step_32240 : (A.card : ℝ) * N ≤ M := by
    rw [h_step_22929]
    have : (A.card : ℝ) ≤ Fintype.card σ := by exact_mod_cast Finset.card_le_univ A
    nlinarith
  have h_step_8625 : Real.log sc.T ≤ z := by
    have h_step_12600 : (1 : ℝ) ≤ Ω α₀ := by
      have aux_sym_8036 : Ω α₀ ≠ 0 := fun h => by
        have hd := hF.fld_1795 α₀
        rw [h, zero_dvd_iff] at hd
        exact NeZero.ne (q α₀) hd
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr aux_sym_8036
    have h_step_5398 : sc.T ≤ q α₀ := calc
      sc.T = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ c' := pow_le_pow_right₀ (by linarith) (by omega)
      _ = sc.T ^ c' * 1 := (mul_one _).symm
      _ ≤ sc.T ^ c' * Ω α₀ := by gcongr
      _ ≤ q α₀ := hF.fld_1244 α₀
    exact (Real.log_le_log (by linarith) h_step_5398).trans (hF.log_fld_15 α₀)
  have h_step_3067 : z ≤ S := hM.aux_sym_7790
  have h_step_39070 : (100 : ℝ) ≤ z := hM.fld_935
  have hnz : (sc.n : ℝ) ≤ z := hM.aux_sym_9024
  have h_step_19585 : Real.exp (g.K * g.η) ≤ 2 := hM.aux_sym_4968
  have h_step_20807 : g.η ≤ (z ^ 3)⁻¹ := hM.fld_1681
  set L : ℕ := ⌈S ^ 7⌉₊ with h_step_47527
  have aux_sym_9303 : S ^ 7 ≤ L := Nat.le_ceil _
  have h_step_12023 : (1 : ℝ) ≤ S ^ 7 := one_le_pow₀ hS1
  have hL2 : (L : ℝ) ≤ 2 * S ^ 7 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 7 by positivity)
    linarith
  have aux_sym_4302 : S ^ 6 ≤ (L : ℝ) := (pow_le_pow_right₀ hS1 (by norm_num)).trans aux_sym_9303
  have h_step_40826 : (1 : ℝ) ≤ L := h_step_12023.trans aux_sym_9303
  have h_step_25146 : (0 : ℝ) < L := by linarith
  have h_step_17528 : 1 ≤ L := by exact_mod_cast h_step_40826
  obtain ⟨sc', hn', hT', hY', aux_sym_7333, hMN, h_step_35441, h_step_42453⟩ := aux_sym_5952 c' (by omega) w sc g S z hM σ N a q Ω hF J L aux_sym_9303 hL2
  set t := expDef_80 sc g with h_step_40009
  have aux_sym_9449 : 0 ≤ t := by
    simp only [h_step_40009, expDef_80]
    have := g.fld_2271
    positivity
  have aux_sym_4050 : t ≤ 2 * z * g.β := by
    simp only [h_step_40009, expDef_80]
    have := g.fld_2271
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 := by gcongr
      _ = 2 * z * g.β := by ring
  have hθ : ∀ l : Fin L, (0 : ℝ) ≤ (((l : ℕ) : ℝ) + 1) / L := fun l => by positivity
  have h_step_21305 : ∀ (l : Fin L) α, AuxNs5949 sc.n (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).aux_sym_3831 ∧
      g.AuxNs4445 (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).aux_sym_3831 ∧
      ∀ m μ, (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).aux_sym_3831 m μ ≤ 1 :=
    fun l α => le_of_nnreal_lem_111 (J α).aux_sym_3831 (hF.tiles α) (hθ l)
  have hqc : ∀ k : ℕ, k ≤ c' → ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ q α := by
    intro k hk α
    have h_step_45884 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
    have aux_sym_5406 : (g.β * sc.T) ^ k ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_step_45884 hk
    rcases le_or_gt 0 (sc.Y ^ sc.n) with h_step_33655 | h_step_33655
    · exact le_trans (mul_le_mul_of_nonneg_left aux_sym_5406 h_step_33655) (hF.aux_sym_1787 α)
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h_step_33655.le (by positivity)
      exact this.trans (Nat.cast_nonneg _)
  have h_step_53365 : ∀ l : Fin L,
      Frame c' sc' g S z N (fun α => (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).aux_sym_3831) q Ω :=
    fun l => ⟨hF.card_le, hF.aux_sym_3267, by rw [hT']; exact hF.aux_sym_9794, fun α => (h_step_21305 l α).2.1,
      by rw [hY', hn', hT']; exact hF.aux_sym_1787, hF.log_fld_15, hF.fld_1795, by rw [hT']; exact hF.fld_1244,
      by rw [hT']; exact hF.fld_1643⟩
  have htd : expDef_80 sc' g = t := by simp only [h_step_40009, expDef_80, hn']
  have h_step_32190 : ∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc'.T := by rw [hT']; exact hPs
  let ν : aux_sym_279.AuxNs3 w.A := ⟨Ps, fun P => (w.A.pl P).aux_sym_344 (w.aux_decl_8 N t Ω P A X),
    fun P => ((w.A.pl P).dist_nnreal_eq_zero_lem (w.aux_decl_8 N t Ω P A X) (w.aux_decl_8 N t Ω P A X)).2.1⟩
  have hbs : ∀ y : w.A.M.F, aux_sym_2836 ν y = ∑ P ∈ Ps, Real.log P * w.auxDef_10495 P y (w.aux_decl_8 N t Ω P A X) :=
    fun y => rfl
  set h_step_19661 := ∑ P ∈ Ps, Real.log P with h_step_7627
  have h_step_46039 : ∀ l : Fin L, -(2 * M * g.β * S ^ h_step_24413) - h_step_19661 * M * g.β / S ^ 4 ≤
      aux_sym_2836 ν (w.zmodNnrealDef_11 N (fun α => h_step_35441 α l) X) -
        h_step_19661 * (N * ∑ α ∈ A, (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).expFinsetSumDef_2) := by
    intro l
    have h := hG c' (by omega) w hiso sc' g S z aux_sym_7333 σ N
      (fun α => expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)) q Ω (h_step_53365 l) (fun α i => rfl)
      (fun α i => by rw [hn']; exact le_of_nnreal_lem_2 _ _ _ _ _) (fun α => h_step_35441 α l) A Ps h_step_32190 X hX
    rw [htd] at h
    have e : ∑ P ∈ Ps, Real.log P * (w.auxDef_10495 P (w.zmodNnrealDef_11 N (fun α => h_step_35441 α l) X) (w.aux_decl_8 N t Ω P A X) -
        N * ∑ α ∈ A, (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).expFinsetSumDef_2) =
        aux_sym_2836 ν (w.zmodNnrealDef_11 N (fun α => h_step_35441 α l) X) -
          h_step_19661 * (N * ∑ α ∈ A, (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).expFinsetSumDef_2) := by
      rw [hbs, h_step_7627, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun P _ => by ring
    linarith
  have h_step_43605 : ∀ l : Fin L, w.aux_sym_49 (w.zmodNnrealDef_11 N (fun α => h_step_35441 α l) X) (2 * N * S ^ h_step_40579)
      (2 * N * g.β * S ^ h_step_40579) (2 * Real.sqrt N * (S ^ 10)⁻¹) := by
    intro l
    exact h_step_12645 w sc' g S z hMN σ hF.card_le _ (fun α => (h_step_21305 l α).2.1) q
      (by rw [hY', hn', hT']; exact hqc cN (by omega)) hF.log_fld_15 (fun α => h_step_35441 α l) N h_step_38417
      (by rw [hT']; exact h_step_38920) X hX
  have h_step_18726 : (0 : ℝ) < z := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_step_45916 : (0 : ℝ) < g.β := g.fld_2271
  have h_step_7366 : ∀ P ∈ Ps, (w.aux_decl_8 N t Ω P A X).aux_sym_181 = 0 ∧
      aux_sym_2804 (w.aux_decl_8 N t Ω P A X) ≤ 4 * S ^ 2 * g.β * Real.sqrt M := by
    intro P hP
    obtain ⟨h0, h1⟩ := card_of_zmod_log_lem w N aux_sym_9449 Ω P A X hX hF.log_fld_15
    refine ⟨h0, h1.trans ?_⟩
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
    have h_step_660 : Real.log P ≤ z := (Real.log_le_log (by linarith) (hPs P hP).2).trans h_step_8625
    have aux_sym_7472 : (N : ℝ) * A.card * (Real.log P + z) ≤ M * (2 * S) := by
      have h2 : Real.log P + z ≤ 2 * S := by linarith
      have h3 : 0 ≤ Real.log P + z := by linarith [h_step_32110 P]
      calc (N : ℝ) * A.card * (Real.log P + z) = (A.card * N) * (Real.log P + z) := by ring
        _ ≤ M * (2 * S) := mul_le_mul h_step_32240 h2 h3 (by linarith)
    have aux_sym_4074 : Real.sqrt (2 * S) ≤ 2 * S := by
      calc Real.sqrt (2 * S) ≤ Real.sqrt ((2 * S) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * S := Real.sqrt_sq (by linarith)
    calc t * Real.sqrt (N * A.card * (Real.log P + z)) ≤ (2 * z * g.β) * Real.sqrt (M * (2 * S)) :=
          mul_le_mul aux_sym_4050 (Real.sqrt_le_sqrt aux_sym_7472) (Real.sqrt_nonneg _) (by positivity)
      _ = (2 * z * g.β) * (Real.sqrt M * Real.sqrt (2 * S)) := by rw [Real.sqrt_mul (by linarith)]
      _ ≤ (2 * S * g.β) * (Real.sqrt M * (2 * S)) :=
          mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_left aux_sym_4074 (Real.sqrt_nonneg _))
            (by positivity) (by positivity)
      _ = 4 * S ^ 2 * g.β * Real.sqrt M := by ring
  have h_step_50472 : distSumDef ν ≤ h_step_19661 * (4 * S ^ 2 * g.β * Real.sqrt M) := by
    have aux_sym_1270 : distSumDef ν = ∑ P ∈ Ps, Real.log P * dist ((w.A.pl P).aux_sym_344 (w.aux_decl_8 N t Ω P A X)) AuxNs423.o := by
      simp only [distSumDef, ν]
    rw [aux_sym_1270, h_step_7627, Finset.sum_mul]
    refine Finset.sum_le_sum fun P hP => ?_
    have hd : dist ((w.A.pl P).aux_sym_344 (w.aux_decl_8 N t Ω P A X)) AuxNs423.o = aux_sym_2804 (w.aux_decl_8 N t Ω P A X) := by
      rw [(w.A.pl P).dist_eq_lem_21, aux_eq_lem_9758 (h_step_7366 P hP).1]
    rw [hd]
    exact mul_le_mul_of_nonneg_left (h_step_7366 P hP).2 (h_step_32110 P)
  have h_step_50071 : 0 ≤ distSumDef ν := aux_le_lem_9430 ν
  have aux_sym_6035 : (0 : ℝ) < (S ^ 10)⁻¹ := by positivity
  have hδ1 : (S ^ 10)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hR1 : (1 : ℝ) ≤ 2 * N * S ^ h_step_40579 := by
    have h1 : (1 : ℝ) ≤ N * S ^ h_step_40579 := one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ hS1)
    linarith
  have hsplit := log_sum_le_of_finset_lem_11 w (Finset.univ : Finset (Fin L)) (N := L) (by simp)
    (fun l => w.zmodNnrealDef_11 N (fun α => h_step_35441 α l) X) (fun l _ => eq_zero_of_zmod_nnreal_lem_13 w N _ X hX)
    (fun _ => 2 * N * g.β * S ^ h_step_40579) (fun _ => 2 * Real.sqrt N * (S ^ 10)⁻¹) (fun l _ => h_step_43605 l)
    aux_sym_6035 hδ1 hR1 ν
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsplit
  obtain ⟨Y', h_step_45242⟩ : ∃ Y', Y' = aux_sym_4518 Finset.univ fun l : Fin L => (L : ℝ≥0)⁻¹ • w.zmodNnrealDef_11 N (fun α => h_step_35441 α l) X :=
    ⟨_, rfl⟩
  obtain ⟨aux_sym_1749, h_step_27330⟩ : ∃ aux_sym_1749, aux_sym_1749 = aux_sym_2836 ν (aux_sym_4518 Finset.univ fun l : Fin L => w.zmodNnrealDef_11 N (fun α => h_step_35441 α l) X) :=
    ⟨_, rfl⟩
  have h_step_27083 : aux_sym_2836 ν Y' = (L : ℝ)⁻¹ * aux_sym_1749 := by
    have h_step_49377 : Y' = (L : ℝ≥0)⁻¹ • aux_sym_4518 Finset.univ (fun l : Fin L => w.zmodNnrealDef_11 N (fun α => h_step_35441 α l) X) := by
      rw [h_step_45242]; exact (aux_sym_9833.aux_sym_670 _ _ _).symm
    rw [h_step_49377, h_step_27330, hbs, hbs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    have h := (w.A.pl P).aux_sym_1544 ((L : ℝ≥0)⁻¹) 0
      (aux_sym_4518 Finset.univ (fun l : Fin L => w.zmodNnrealDef_11 N (fun α => h_step_35441 α l) X)) ((w.A.pl P).aux_sym_344 (w.aux_decl_8 N t Ω P A X))
    rw [aux_sym_6440.aux_eq_lem_6083] at h
    simp only [AuxNs1686.auxDef_10495]
    rw [h]
    push_cast
    ring
  have h_step_44034 : (w.zmodNnrealDef_11 N J X).aux_sym_181 = 0 := eq_zero_of_zmod_nnreal_lem_13 w N J X hX
  have h_step_50965 : Y'.aux_sym_181 = 0 := by
    rw [h_step_45242]; exact eq_zero_of_nnreal_finset_lem w _ _ _ (fun l _ => eq_zero_of_zmod_nnreal_lem_13 w N _ X hX)
  have hlip : aux_sym_2836 ν Y' - aux_sym_2836 ν (w.zmodNnrealDef_11 N J X) ≤ dist (w.zmodNnrealDef_11 N J X) Y' * distSumDef ν := by
    rw [hbs, hbs, ← Finset.sum_sub_distrib]
    show _ ≤ _ * ∑ P ∈ Ps, Real.log P * dist ((w.A.pl P).aux_sym_344 (w.aux_decl_8 N t Ω P A X)) AuxNs423.o
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun P _ => ?_
    have h := dist_le_lem_61 (w.A.pl P) h_step_44034 h_step_50965 (ν.aux_sym_10069 P)
    have h' := (abs_le.mp h).1
    simp only [AuxNs1686.auxDef_10495]
    have hl := h_step_32110 P
    calc Real.log P * (w.A.pl P).b Y' ((w.A.pl P).aux_sym_344 (w.aux_decl_8 N t Ω P A X)) -
          Real.log P * (w.A.pl P).b (w.zmodNnrealDef_11 N J X) ((w.A.pl P).aux_sym_344 (w.aux_decl_8 N t Ω P A X)) =
          Real.log P * ((w.A.pl P).b Y' ((w.A.pl P).aux_sym_344 (w.aux_decl_8 N t Ω P A X)) -
            (w.A.pl P).b (w.zmodNnrealDef_11 N J X) ((w.A.pl P).aux_sym_344 (w.aux_decl_8 N t Ω P A X))) := by ring
      _ ≤ Real.log P * (dist (w.zmodNnrealDef_11 N J X) Y' * dist ((w.A.pl P).aux_sym_344 (w.aux_decl_8 N t Ω P A X)) AuxNs423.o) :=
          mul_le_mul_of_nonneg_left (by rw [← neg_sub]; exact neg_le.mpr h') hl
      _ = dist (w.zmodNnrealDef_11 N J X) Y' * (Real.log P * dist ((w.A.pl P).aux_sym_344 (w.aux_decl_8 N t Ω P A X)) AuxNs423.o) := by ring
  have hnr : dist (w.zmodNnrealDef_11 N J X) Y' ≤ Real.sqrt M / S ^ 6 := by
    have := h_step_42453 X hX
    rw [← h_step_45242] at this
    rw [h_step_22929]
    exact this
  have h_step_25833 : 0 ≤ g.η := g.fld_2681.le
  have h_step_21851 : 0 ≤ 1 - g.η := by linarith [g.fld_1681]
  have h_step_4308 : 0 ≤ Real.exp (g.K * g.η) - 1 := by
    have h1 := Real.add_one_le_exp (g.K * g.η)
    have h2 : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) h_step_25833
    linarith
  have h_step_9445 : ∀ α, (L : ℝ) * (integralNnrealFinsetDef_5 sc.n (a α) - g.β / z ^ 2 - 2 * z * g.β / S ^ 6) ≤
      ∑ l : Fin L, (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).expFinsetSumDef_2 := by
    intro α
    have hd := exp_finset_le_of_nnreal_lem (g := g) (J α).aux_sym_3831 (hF.tiles α) (J α).le_one h_step_17528
    have aux_sym_1538 := exp_le_of_nnreal_lem (g := g) (J α).aux_sym_3831 (hF.tiles α) (J α).le_one
    rw [← Fin.sum_univ_eq_sum_range
      (fun l : ℕ => integralNnrealFinsetDef_5 sc.n (expNnrealFinsetDef g sc.n (a α) (((l : ℝ) + 1) / L)).aux_sym_3831) L] at hd
    have hfg : (1 - g.η) * ∑ l : Fin L, integralNnrealFinsetDef_5 sc.n (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).aux_sym_3831 ≤
        ∑ l : Fin L, (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).expFinsetSumDef_2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => AuxNs38.aux_le_lem_3128 _ _
    have h_step_18296 : 0 ≤ g.β * Real.exp (g.K * g.η) := mul_nonneg h_step_45916.le (Real.exp_pos _).le
    have hε : (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L ≤ 2 * z * g.β / S ^ 6 := by
      rw [div_le_div_iff₀ h_step_25146 (pow_pos hS0 6)]
      have h1 : (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) ≤ z * (g.β * 2) :=
        mul_le_mul hnz (mul_le_mul_of_nonneg_left h_step_19585 h_step_45916.le) h_step_18296 h_step_18726.le
      calc (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) * S ^ 6 ≤ z * (g.β * 2) * S ^ 6 :=
            mul_le_mul_of_nonneg_right h1 (pow_pos hS0 6).le
        _ ≤ z * (g.β * 2) * L := mul_le_mul_of_nonneg_left aux_sym_4302 (mul_nonneg h_step_18726.le (by linarith))
        _ = 2 * z * g.β * L := by ring
    have h_step_19628 : integralNnrealFinsetDef_5 sc.n (a α) ≤ z * g.β := by
      have h1 : (sc.n : ℝ) * (g.β * (Real.exp (g.K * g.η) - 1)) ≤ z * (g.β * 1) :=
        mul_le_mul hnz (mul_le_mul_of_nonneg_left (by linarith) h_step_45916.le) (mul_nonneg h_step_45916.le h_step_4308) h_step_18726.le
      linarith
    have h_step_15859 : g.η * integralNnrealFinsetDef_5 sc.n (a α) ≤ g.β / z ^ 2 := by
      calc g.η * integralNnrealFinsetDef_5 sc.n (a α) ≤ g.η * (z * g.β) := mul_le_mul_of_nonneg_left h_step_19628 h_step_25833
        _ ≤ (z ^ 3)⁻¹ * (z * g.β) := mul_le_mul_of_nonneg_right h_step_20807 (mul_nonneg h_step_18726.le h_step_45916.le)
        _ = g.β / z ^ 2 := by field_simp
    have hε0 : 0 ≤ (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) h_step_18296) h_step_25146.le
    set s := ∑ l : Fin L, integralNnrealFinsetDef_5 sc.n (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).aux_sym_3831 with hs
    set D := integralNnrealFinsetDef_5 sc.n (a α) with hD
    set ε := (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L with h_step_14735
    have h_step_3799 : (L : ℝ) * (D - ε) ≤ s := by
      have h1 := mul_le_mul_of_nonneg_left hd h_step_25146.le
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ h_step_25146.ne', one_mul] at h1
      linarith
    have h2 : (1 - g.η) * ((L : ℝ) * (D - ε)) ≤ (1 - g.η) * s := mul_le_mul_of_nonneg_left h_step_3799 h_step_21851
    have h4 : (L : ℝ) * (g.η * D) ≤ L * (g.β / z ^ 2) := mul_le_mul_of_nonneg_left h_step_15859 h_step_25146.le
    have h5 : (L : ℝ) * ε ≤ L * (2 * z * g.β / S ^ 6) := mul_le_mul_of_nonneg_left hε h_step_25146.le
    have aux_sym_10106 : 0 ≤ (L : ℝ) * (g.η * ε) := mul_nonneg h_step_25146.le (mul_nonneg h_step_25833 hε0)
    linarith
  have h_step_31584 : ∑ l : Fin L, h_step_19661 * (N * ∑ α ∈ A, (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).expFinsetSumDef_2) -
      L * (2 * M * g.β * S ^ h_step_24413 + h_step_19661 * M * g.β / S ^ 4) ≤ ∑ l : Fin L, aux_sym_2836 ν (w.zmodNnrealDef_11 N (fun α => h_step_35441 α l) X) := by
    have h := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin L))) => h_step_46039 l
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    linarith
  have hswap : ∑ l : Fin L, h_step_19661 * (N * ∑ α ∈ A, (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).expFinsetSumDef_2) =
      h_step_19661 * (N * ∑ α ∈ A, ∑ l : Fin L, (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).expFinsetSumDef_2) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  rw [hswap] at h_step_31584
  have hA : (L : ℝ) * ∑ α ∈ A, (integralNnrealFinsetDef_5 sc.n (a α) - g.β / z ^ 2) - L * (A.card * (2 * z * g.β / S ^ 6)) ≤
      ∑ α ∈ A, ∑ l : Fin L, (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).expFinsetSumDef_2 := by
    have h := Finset.sum_le_sum fun α (_ : α ∈ A) => h_step_9445 α
    have e : ∑ α ∈ A, (L : ℝ) * (integralNnrealFinsetDef_5 sc.n (a α) - g.β / z ^ 2 - 2 * z * g.β / S ^ 6) =
        L * ∑ α ∈ A, (integralNnrealFinsetDef_5 sc.n (a α) - g.β / z ^ 2) - L * (A.card * (2 * z * g.β / S ^ 6)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have h_step_30753 : 0 ≤ h_step_19661 * N := mul_nonneg h_step_2210 (Nat.cast_nonneg N)
  have h_step_20169 := mul_le_mul_of_nonneg_left hA h_step_30753
  have h_step_6668 : h_step_19661 * N * (A.card * (2 * z * g.β / S ^ 6)) ≤ 2 * (h_step_19661 * M * g.β / S ^ 5) := by
    calc h_step_19661 * N * (A.card * (2 * z * g.β / S ^ 6)) = h_step_19661 * (A.card * N) * (2 * z * g.β / S ^ 6) := by ring
      _ ≤ h_step_19661 * M * (2 * S * g.β / S ^ 6) := by gcongr
      _ = 2 * (h_step_19661 * M * g.β / S ^ 5) := by field_simp; try ring
  have h_step_20688 := mul_le_mul_of_nonneg_left h_step_6668 h_step_25146.le
  have h_step_13124 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (by linarith)
  have h_step_30590 : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM1
  have h_step_39940 : Real.sqrt N ≤ Real.sqrt M := Real.sqrt_le_sqrt hNM
  have hdt : dist (w.zmodNnrealDef_11 N J X) Y' * distSumDef ν ≤ 4 * (h_step_19661 * M * g.β / S ^ 4) := by
    calc dist (w.zmodNnrealDef_11 N J X) Y' * distSumDef ν ≤ (Real.sqrt M / S ^ 6) * (h_step_19661 * (4 * S ^ 2 * g.β * Real.sqrt M)) :=
          mul_le_mul hnr h_step_50472 h_step_50071 (by positivity)
      _ = 4 * (h_step_19661 * (Real.sqrt M * Real.sqrt M) * g.β / S ^ 4) := by field_simp; try ring
      _ = 4 * (h_step_19661 * M * g.β / S ^ 4) := by rw [h_step_13124]
  have h_step_12692 : 2 * (L * (2 * Real.sqrt N * (S ^ 10)⁻¹) + 4 * L * (S ^ 10)⁻¹) * distSumDef ν ≤
      L * (48 * (h_step_19661 * M * g.β / S ^ 8)) := by
    have hk : 2 * Real.sqrt N + 4 ≤ 6 * Real.sqrt M := by linarith
    have hpre : 0 ≤ 2 * (L : ℝ) * (S ^ 10)⁻¹ := by positivity
    calc 2 * (L * (2 * Real.sqrt N * (S ^ 10)⁻¹) + 4 * L * (S ^ 10)⁻¹) * distSumDef ν =
          (2 * L * (S ^ 10)⁻¹) * (2 * Real.sqrt N + 4) * distSumDef ν := by ring
      _ ≤ (2 * L * (S ^ 10)⁻¹) * (6 * Real.sqrt M) * (h_step_19661 * (4 * S ^ 2 * g.β * Real.sqrt M)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk hpre) h_step_50472 h_step_50071 (by positivity)
      _ = L * (48 * (h_step_19661 * (Real.sqrt M * Real.sqrt M) * g.β / S ^ 8)) := by field_simp; try ring
      _ = L * (48 * (h_step_19661 * M * g.β / S ^ 8)) := by rw [h_step_13124]
  have h_step_4059 := mul_le_mul_of_nonneg_left (log_le_lem_19 h_step_40579 h_step_4953 hN1 h_step_38920 h_step_8625 h_step_3067 h_step_40826 hL2) h_step_25146.le
  have h_step_47151 : (L : ℝ) * aux_sym_2836 ν Y' = aux_sym_1749 := by rw [h_step_27083, ← mul_assoc, mul_inv_cancel₀ h_step_25146.ne', one_mul]
  rw [← h_step_27330] at hsplit
  have h_step_54589 := aux_le_lem_10613 h_step_24413 h_step_40579 h_step_4953 (Nat.cast_nonneg N) hNM h_step_10953
  have h_step_38681 := aux_le_lem_6700 (Λ := h_step_19661) (M := M) (β := g.β) h_step_4953 (by positivity)
  have h_step_9026 : ∑ P ∈ Ps, Real.log P * (w.auxDef_10495 P (w.zmodNnrealDef_11 N J X) (w.aux_decl_8 N t Ω P A X) -
      N * ∑ α ∈ A, (integralNnrealFinsetDef_5 sc.n (a α) - g.β / z ^ 2)) =
      aux_sym_2836 ν (w.zmodNnrealDef_11 N J X) - h_step_19661 * (N * ∑ α ∈ A, (integralNnrealFinsetDef_5 sc.n (a α) - g.β / z ^ 2)) := by
    rw [hbs, h_step_7627, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  rw [h_step_9026]
  have h_step_27740 := mul_le_mul_of_nonneg_left (hlip.trans hdt) h_step_25146.le
  have h_step_42392 := mul_le_mul_of_nonneg_left (add_le_add h_step_54589 h_step_38681) h_step_25146.le
  have key : (L : ℝ) * (-(2 * M * g.β * S ^ (h_step_24413 + 2 * h_step_40579 + 33)) - h_step_19661 * M * g.β / S ^ 3) ≤
      L * (aux_sym_2836 ν (w.zmodNnrealDef_11 N J X) - h_step_19661 * (N * ∑ α ∈ A, (integralNnrealFinsetDef_5 sc.n (a α) - g.β / z ^ 2))) := by
    linarith
  exact le_of_mul_le_mul_left key h_step_25146

end aux_sym_10207

end
