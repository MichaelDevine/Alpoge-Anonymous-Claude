module

public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Metric.DistLogNnrealEq5
public import Proofs.Measure.MeasureZmodPrime68
public import Proofs.Measure.MeasureZmodNnrealLe
public import Proofs.Measure.MeasurableMeasureIntegrableLe53
public import Proofs.Measure.MeasureZmodExpEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3800

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable (w : AuxNs1686) {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem eq_zero_of_zmod_nnreal_lem_13 (N : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (q α) (a α))
    (X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) (hX : AuxNs2909 (fun ω k => X k ω)) : (w.zmodNnrealDef_11 N J X).aux_sym_181 = 0 := by
  unfold aux_sym_9833.AuxNs1686.zmodNnrealDef_11 aux_sym_9833.AuxNs1686.nnrealFinsetDef
  exact w.eq_zero_of_finset_lem_37 _ _ fun k _ => (J k.1).mean _ ((aux_iff_lem_1763.mp hX).1 k)

theorem card_of_zmod_log_lem (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) (hX : AuxNs2909 (fun ω k => X k ω)) {z : ℝ}
    (hq : ∀ α, Real.log (q α) ≤ z) :
    (w.aux_decl_8 N t Ω P A X).aux_sym_181 = 0 ∧ aux_sym_2804 (w.aux_decl_8 N t Ω P A X) ≤ t * Real.sqrt (N * A.card * (Real.log P + z)) := by
  classical
  rw [aux_sym_10207.AuxNs4287.MeasureZmodNs48.zmod_finset_eq_lem_6 w N t Ω P A X hX]
  obtain ⟨hU, hI⟩ := (aux_iff_lem_1763 (E := fun k ω => X k ω)).mp hX
  have hc := fun k => aux_sym_10207.AuxNs4287.MeasureZmodNs48.zmod_eq_zero_of_nnreal_lem w Ω P X hX
    (fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal) k
  refine ⟨w.eq_zero_of_finset_lem_37 _ _ fun k _ => (hc k).1, ?_⟩
  obtain ⟨-, hn, -⟩ := aux_sym_2044 hI (fun k => ⟨(hc k).1, (hc k).2.1⟩) (fun k => ⟨(hc k).1, (hc k).2.1⟩)
  have h_step_660 : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hper : ∀ k : σ × Fin N, aux_sym_2804 ((if k.1 ∈ A then t else 0).toNNReal • aux_sym_9505 w.A.toAuxStruct53
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        if k.1 ∈ A then t ^ 2 * (Real.log (P : ℕ) + z) else 0 := by
    intro k
    obtain ⟨-, -, hL, h_step_55675⟩ := hc k
    have h_step_6656 := aux_le_lem_9674 (hU k).1 h_step_55675
    have h_step_43708 : H (X k) ≤ Real.log (Fintype.card (ZMod (q k.1))) := aux_sym_9833.log_card_le_lem_38 (hU k).1
    rw [ZMod.card] at h_step_43708
    have aux_sym_4641 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        Real.log (P : ℕ) + z := by
      rw [aux_eq_lem_12804 hL]; linarith [hq k.1]
    rw [aux_eq_lem_14871, mul_pow]
    split_ifs with hk
    · rw [Real.coe_toNNReal t ht]
      exact mul_le_mul_of_nonneg_left aux_sym_4641 (sq_nonneg _)
    · simp
  have h_step_40890 : (0 : ℝ) ≤ N * A.card * (Real.log (P : ℕ) + z) := by
    rcases A.eq_empty_or_nonempty with hA | ⟨α, -⟩
    · simp [hA]
    · have h0 : 0 ≤ Real.log (q α) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
      have hz : 0 ≤ Real.log (P : ℕ) + z := by linarith [hq α]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hz
  have hsum : ∑ k : σ × Fin N, (if k.1 ∈ A then t ^ 2 * (Real.log (P : ℕ) + z) else 0) =
      t ^ 2 * (N * A.card * (Real.log (P : ℕ) + z)) := by
    have key : ∀ c : ℝ, ∑ k : σ × Fin N, (if k.1 ∈ A then c else 0) = N * A.card * c := by
      intro c
      rw [Fintype.sum_prod_type]
      have h1 : ∀ x : σ, ∑ _y : Fin N, (if x ∈ A then c else 0) = N * (if x ∈ A then c else 0) := by
        intro x
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [key]
    ring
  have h2 : aux_sym_2804 (aux_sym_4518 Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal • aux_sym_9505 w.A.toAuxStruct53
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        (t * Real.sqrt (N * A.card * (Real.log P + z))) ^ 2 := by
    rw [hn, mul_pow, Real.sq_sqrt h_step_40890, ← hsum]
    exact Finset.sum_le_sum fun k _ => hper k
  calc _ = Real.sqrt (aux_sym_2804 (aux_sym_4518 Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal •
        aux_sym_9505 w.A.toAuxStruct53 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2) :=
        (Real.sqrt_sq (aux_sym_6881 _)).symm
    _ ≤ Real.sqrt ((t * Real.sqrt (N * A.card * (Real.log P + z))) ^ 2) := Real.sqrt_le_sqrt h2
    _ = t * Real.sqrt (N * A.card * (Real.log P + z)) := Real.sqrt_sq (mul_nonneg ht (Real.sqrt_nonneg _))

theorem exp_le_of_nnreal_lem {g : aux_sym_6503} {n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : AuxNs5949 n b) (ht : g.AuxNs4445 b)
    (h1 : ∀ m μ, b m μ ≤ 1) : integralNnrealFinsetDef_5 n b ≤ n * (g.β * (Real.exp (g.K * g.η) - 1)) := by
  have hβ := g.fld_2271
  have aux_sym_4735 : 1 ≤ Real.exp (g.K * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le)
  have hsub : ∀ i < g.K, g.aux_sym_2084 i ⊆ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
    intro i hi μ hμ
    obtain ⟨h1, h2⟩ := hμ
    constructor
    · calc g.β ≤ g.β * Real.exp (i * g.η) :=
            le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le))
        _ < μ := h1
    · refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le)
      have : ((i : ℝ) + 1) ≤ g.K := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right this g.fld_2681.le
  have aux_sym_2202 : ∀ m μ, (b m μ : ℝ) ≤ (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
    intro m μ
    by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [Set.indicator_of_mem hμ]; exact_mod_cast h1 m μ
    · rw [Set.indicator_of_notMem hμ, ht.2 m μ (fun i hi h_step_27829 => hμ (hsub i hi h_step_27829))]; simp
  have hint : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ) ≤ g.β * (Real.exp (g.K * g.η) - 1) := by
    intro m
    have h_step_41930 : Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) ∩ Set.Ioi 0 = Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) :=
      Set.inter_eq_left.2 fun μ h => lt_trans hβ h.1
    calc ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ)
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _) ?_
            (Filter.Eventually.of_forall fun μ => aux_sym_2202 m μ)
          refine (integrable_indicator_iff measurableSet_Ioc).2 ?_
          refine integrableOn_const ?_
          rw [Measure.restrict_apply measurableSet_Ioc, h_step_41930, Real.volume_Ioc]
          exact ENNReal.ofReal_ne_top
      _ = g.β * (Real.exp (g.K * g.η) - 1) := by
          rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, h_step_41930,
            setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le
              (le_mul_of_one_le_right hβ.le aux_sym_4735)]
          ring
  unfold integralNnrealFinsetDef_5
  calc ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ)
      ≤ ∑ _m ∈ Finset.range n, g.β * (Real.exp (g.K * g.η) - 1) := Finset.sum_le_sum fun m _ => hint m
    _ = n * (g.β * (Real.exp (g.K * g.η) - 1)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem eq_zero_of_nnreal_finset_lem {ι : Type} (s : Finset ι) (c : ℝ≥0) (p : ι → w.A.M.F) (hp : ∀ i ∈ s, (p i).aux_sym_181 = 0) :
    (aux_sym_4518 s fun i => c • p i).aux_sym_181 = 0 := by
  exact w.of_finset_lem_230 s (fun _ => c) p hp

theorem aux_sym_4556 (P : Nat.Primes) (n : w.A.X P) : (w.A.pl P).b 0 n = 0 := by
  exact aux_sym_9833.aux_sym_4556 P n

theorem eq_zero_of_zmod_nnreal_lem_2 [IsEmpty σ] (N : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (q α) (a α))
    (X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) : w.zmodNnrealDef_11 N J X = 0 := by
  unfold aux_sym_9833.AuxNs1686.zmodNnrealDef_11 aux_sym_9833.AuxNs1686.nnrealFinsetDef
  rw [Finset.univ_eq_empty]
  simp only [aux_sym_4518, Finset.toList_empty, List.map_nil, List.foldr_nil]

end aux_sym_10207.AuxNs3800

end
