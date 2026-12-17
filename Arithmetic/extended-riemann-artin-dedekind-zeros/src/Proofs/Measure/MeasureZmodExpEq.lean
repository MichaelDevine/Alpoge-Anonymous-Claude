module

public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.ZMod.ZmodNnrealFinsetEqZero
public import Proofs.Finset.NnrealFinsetListMem
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasurableMeasureIntegrableMem4
public import Proofs.Measure.MeasureZmodNnrealLe
public import Proofs.Metric.ZmodDistLog2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4287.MeasureZmodNs48

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem exp_eq_lem_63 {g : aux_sym_6503} (sc : AuxStruct286) (s : AuxNs38 g) (hf : ∀ i, s.f i ≤ sc.n) {P : ℕ}
    (hP : 3 * Real.exp (g.K * g.η) ≤ P) :
    s.aux_sym_5421 (g.β * Real.exp (g.K * g.η)) (expDef_80 sc g) P = s.expFinsetSumDef_2 := by
  have hβ := g.fld_2271
  have hη := g.fld_2681
  have hE := Real.exp_pos ((g.K : ℝ) * g.η)
  have hP0 : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) hP
  unfold AuxNs38.aux_sym_5421 AuxNs38.expFinsetSumDef_2 expDef_80
  rw [Finset.filter_true_of_mem]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h_step_47289 : i < g.K := Finset.mem_range.mp hi
    have aux_sym_4200 : Real.exp ((i : ℝ) * g.η) ≤ Real.exp (g.K * g.η) := by
      apply Real.exp_le_exp.2
      have : (i : ℝ) ≤ g.K := by exact_mod_cast h_step_47289.le
      nlinarith
    have hfi : (s.f i : ℝ) ≤ sc.n := by exact_mod_cast hf i
    have h_step_53596 : 0 ≤ g.β * Real.exp ((i : ℝ) * g.η) := mul_nonneg hβ.le (Real.exp_pos _).le
    have h1 : (s.f i : ℝ) * (g.β * Real.exp ((i : ℝ) * g.η)) ≤ sc.n * (g.β * Real.exp ((i : ℝ) * g.η)) :=
      mul_le_mul_of_nonneg_right hfi h_step_53596
    have h2 : (sc.n : ℝ) * (g.β * Real.exp ((i : ℝ) * g.η)) ≤ sc.n * (g.β * Real.exp (g.K * g.η)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux_sym_4200 hβ.le) (Nat.cast_nonneg _)
    have hle : (s.f i : ℝ) * (g.β * Real.exp ((i : ℝ) * g.η)) ≤ sc.n * g.β * Real.exp (g.K * g.η) := by
      have e : (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) = sc.n * g.β * Real.exp (g.K * g.η) := by ring
      linarith
    rw [min_eq_left hle]
  · intro i _
    have h1 : 3 * (g.β * Real.exp (g.K * g.η)) / P ≤ g.β := by
      rw [div_le_iff₀ hP0]
      nlinarith
    have h2 : g.β ≤ g.β * Real.exp ((i : ℝ) * g.η) := by
      have : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp (by positivity)
      nlinarith
    linarith

theorem aux_eq_zero_lem_785 {g : aux_sym_6503} (s : AuxNs38 g) (hi : ℝ) (P : ℕ) : s.aux_sym_5421 hi 0 P = 0 := by
  unfold AuxNs38.aux_sym_5421
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [min_eq_right (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg g.fld_2271.le (Real.exp_pos _).le)), mul_zero]

theorem aux_sym_277 {g : aux_sym_6503} (s : AuxNs38 g) : s.AuxNs1162 (g.β * Real.exp (g.K * g.η)) := by
  intro i hi _ _
  have h1 : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast Nat.succ_le_of_lt hi
  have h2 : ((i : ℝ) + 1) * g.η ≤ g.K * g.η := mul_le_mul_of_nonneg_right h1 g.fld_2681.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) g.fld_2271.le

theorem card_le_of_nnreal_lem_2 (w : AuxNs1686) {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) {g : aux_sym_6503}
    (ht : ∀ α, g.AuxNs4445 (a α)) {z : ℝ} (hz : sc.n * (g.K * g.η) ≤ z) (he : 100 * sc.e * sc.T ≤ 1)
    (X : ∀ α, aux_sym_1797 → ZMod (q α)) (hX : AuxNs2909 fun ω α => X α ω) :
    aux_sym_2804 (w.nnrealFinsetDef J X) ≤ √(Fintype.card σ * (z + 1)) := by
  obtain ⟨hU, hI⟩ := (aux_iff_lem_1763 (E := fun α ω => X α ω)).mp hX
  have hc : ∀ α, ((J α).Y (X α)).aux_sym_181 = 0 ∧ aux_sym_34 (X α) ((J α).Y (X α)) :=
    fun α => ⟨(J α).mean _ (hU α), (J α).fix _ (hU α)⟩
  obtain ⟨-, hn, -⟩ := aux_sym_2044 hI hc hc
  have hper : ∀ α, aux_sym_2804 ((J α).Y (X α)) ^ 2 ≤ z + 1 := by
    intro α
    have h1 := AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w (J α) (hU α)
    have h2 := le_of_measurable_nnreal_lem_7 (n := sc.n) (ht α) (J α).le_one (J α).aux_sym_3831.1
    have h3 := le_abs_self (aux_sym_2804 ((J α).Y (X α)) ^ 2 - integralNnrealFinsetDef sc.n (a α) (a α))
    linarith
  have h2 : aux_sym_2804 (w.nnrealFinsetDef J X) ^ 2 ≤ Fintype.card σ * (z + 1) := by
    rw [show w.nnrealFinsetDef J X = aux_sym_4518 Finset.univ (fun α => (J α).Y (X α)) from rfl, hn]
    calc _ ≤ ∑ _α : σ, (z + 1) := Finset.sum_le_sum fun α _ => hper α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc aux_sym_2804 (w.nnrealFinsetDef J X) = √(aux_sym_2804 (w.nnrealFinsetDef J X) ^ 2) := (Real.sqrt_sq (aux_sym_6881 _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt h2

variable (w : AuxNs1686) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem zmod_eq_zero_of_nnreal_lem {N : ℕ} (Ω : σ → ℕ) (P : Nat.Primes) (X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1))
    (hX : AuxNs2909 fun ω k => X k ω) (r : σ × Fin N → ℝ≥0) (k : σ × Fin N) :
    (r k • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))).aux_sym_181 = 0 ∧
      aux_sym_34 (X k) (r k • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ∧
      Loc (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) ∧
      auxDef_10189 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) (X k) := by
  obtain ⟨hU, -⟩ := (aux_iff_lem_1763 (E := fun k ω => X k ω)).mp hX
  have h_step_55675 : auxDef_10189 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) (X k) := by
    intro ω ω' h
    dsimp only
    rw [h]
  have hL : Loc (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) := Loc.aux_decl_1006 (hU k).1 h_step_55675
  have hm : (aux_sym_9505 w.A.toAuxStruct53 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))).aux_sym_181 = 0 :=
    (w.A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 hL)).1
  refine ⟨by rw [aux_sym_6440.aux_sym_1080, hm, mul_zero], (aux_lem_5172 _).1.smul _ _ ((aux_sym_9660 hL).mono h_step_55675), hL, h_step_55675⟩

theorem zmod_finset_eq_lem_6 (N : ℕ) (t : ℝ) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) (hX : AuxNs2909 fun ω k => X k ω) :
    w.aux_decl_8 N t Ω P A X = aux_sym_4518 Finset.univ fun k : σ × Fin N =>
      (if k.1 ∈ A then t else 0).toNNReal • aux_sym_9505 w.A.toAuxStruct53
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) := by
  classical
  obtain ⟨-, hI⟩ := (aux_iff_lem_1763 (E := fun k ω => X k ω)).mp hX
  have hc : ∀ k : σ × Fin N, AuxNs3846 ((if k.1 ∈ A then t else 0).toNNReal • aux_sym_9505 w.A.toAuxStruct53
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ∧
      aux_sym_34 (X k) ((if k.1 ∈ A then t else 0).toNNReal • aux_sym_9505 w.A.toAuxStruct53
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) := by
    intro k
    obtain ⟨h1, h2, -, -⟩ := zmod_eq_zero_of_nnreal_lem w Ω P X hX (fun k => (if k.1 ∈ A then t else 0).toNNReal) k
    exact ⟨aux_lem_25551 w.A.prod h1, h2⟩
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 hI hc
  have hsplit : (Finset.univ : Finset (σ × Fin N)) =
      Finset.univ.filter (fun k : σ × Fin N => k.1 ∈ A) ∪ Finset.univ.filter (fun k : σ × Fin N => ¬ k.1 ∈ A) :=
by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em _
  rw [hsplit, eq_of_finset_lem_24 hK (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1) (fun k _ => hmem k)]
  have h0 : aux_sym_4518 (Finset.univ.filter fun k : σ × Fin N => ¬ k.1 ∈ A) (fun k : σ × Fin N =>
      (if k.1 ∈ A then t else 0).toNNReal • aux_sym_9505 w.A.toAuxStruct53
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) = 0 := by
    rw [aux_eq_lem_11186 (v := fun _ => (0 : w.A.M.F)) fun k hk => by
      rw [if_neg (Finset.mem_filter.mp hk).2, Real.toNNReal_zero, aux_sym_10020.nnreal_eq_zero_lem_2]]
    exact eq_zero_of_finset_lem_21 _
  rw [h0, aux_sym_4274]
  unfold AuxNs1686.aux_decl_8
  exact aux_eq_lem_11186 fun k hk => by rw [if_pos (Finset.mem_filter.mp hk).2]

theorem card_of_zmod_log_lem (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) (hX : AuxNs2909 fun ω k => X k ω) {z : ℝ}
    (h_step_18726 : 0 ≤ z) (hq : ∀ α, Real.log (q α) ≤ z) :
    aux_sym_2804 (w.aux_decl_8 N t Ω P A X) ≤ t * √(Fintype.card σ * N * z) := by
  classical
  rw [zmod_finset_eq_lem_6 w N t Ω P A X hX]
  obtain ⟨hU, hI⟩ := (aux_iff_lem_1763 (E := fun k ω => X k ω)).mp hX
  have hc := fun k => zmod_eq_zero_of_nnreal_lem w Ω P X hX (fun k => (if k.1 ∈ A then t else 0).toNNReal) k
  obtain ⟨-, hn, -⟩ := aux_sym_2044 hI (fun k => ⟨(hc k).1, (hc k).2.1⟩) (fun k => ⟨(hc k).1, (hc k).2.1⟩)
  have hper : ∀ k : σ × Fin N, aux_sym_2804 ((if k.1 ∈ A then t else 0).toNNReal • aux_sym_9505 w.A.toAuxStruct53
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤ t ^ 2 * z := by
    intro k
    obtain ⟨-, -, hL, h_step_55675⟩ := hc k
    have h_step_6656 := aux_le_lem_9674 (hU k).1 h_step_55675
    have h_step_43708 : H (X k) ≤ Real.log (Fintype.card (ZMod (q k.1))) := aux_sym_9833.log_card_le_lem_38 (hU k).1
    rw [ZMod.card] at h_step_43708
    have aux_sym_4641 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤ z := by
      rw [aux_eq_lem_12804 hL]; linarith [hq k.1]
    have hs : (((if k.1 ∈ A then t else 0).toNNReal : ℝ≥0) : ℝ) ≤ t := by
      split_ifs <;> simp [ht]
    have hs0 : (0 : ℝ) ≤ ((if k.1 ∈ A then t else 0).toNNReal : ℝ≥0) := NNReal.coe_nonneg _
    rw [aux_eq_lem_14871, mul_pow]
    have aux_sym_4074 : (((if k.1 ∈ A then t else 0).toNNReal : ℝ≥0) : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs0 hs 2
    exact mul_le_mul aux_sym_4074 aux_sym_4641 (sq_nonneg _) (sq_nonneg _)
  have h2 : aux_sym_2804 (aux_sym_4518 Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal • aux_sym_9505 w.A.toAuxStruct53
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        (t * √(Fintype.card σ * N * z)) ^ 2 := by
    rw [hn]
    calc _ ≤ ∑ _k : σ × Fin N, t ^ 2 * z := Finset.sum_le_sum fun k _ => hper k
      _ = t ^ 2 * (Fintype.card σ * N * z) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ = (t * √(Fintype.card σ * N * z)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc _ = √(aux_sym_2804 (aux_sym_4518 Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal •
        aux_sym_9505 w.A.toAuxStruct53 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2) :=
        (Real.sqrt_sq (aux_sym_6881 _)).symm
    _ ≤ √((t * √(Fintype.card σ * N * z)) ^ 2) := Real.sqrt_le_sqrt h2
    _ = t * √(Fintype.card σ * N * z) := Real.sqrt_sq (mul_nonneg ht (Real.sqrt_nonneg _))

end aux_sym_10207.AuxNs4287.MeasureZmodNs48
