import Proofs.CombinatoricsGraph.CoreArithmeticNs3364WeightsAbsLe1072Part2

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open Function

section Extend

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {σ σ' : Type} [Fintype σ] [Fintype σ']

private theorem sum_eq_of_inj_lem_14 {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0)
    (F : σ' → ℝ) : ∑ x, ((extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · simp [extend_apply' _ _ _ hx]
  · rw [hf.extend_apply]

private theorem sum_eq_of_inj_lem_6 [DecidableEq σ'] (S : CoreArithmeticNs1672 d n) {f : σ → σ'} (hf : Injective
    f)
    (w : σ × Fin n → ℝ≥0) (b : σ' × Fin n → ℝ) :
    CoreArithmeticNs3958.sumDef_54 S (fun x => ((extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, matrixMatrixDef_4 σ' n S.κ (Prod.map f id p) y * b y := by
  simp_rw [CoreArithmeticNs3958.sumDef_54, mul_assoc, ← Finset.mul_sum]
  exact sum_eq_of_inj_lem_14 (hf.prodMap injective_id) w _

private theorem core_arithmetic_eq_of_inj_lem_72 [DecidableEq σ] [DecidableEq σ'] (S : CoreArithmeticNs1672 d n) {f : σ → σ'}
    (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    CoreArithmeticNs3958.coreArithmeticDef_1642 S (extend (Prod.map f id) w 0) 0 = CoreArithmeticNs3958.coreArithmeticDef_1642 S w 0 := by
  simp only [CoreArithmeticNs3958.coreArithmeticDef_1642, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [sum_eq_of_inj_lem_6 S hf, CoreArithmeticNs3958.sumDef_54]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  simp_rw [mul_comm (matrixMatrixDef_4 σ' n S.κ _ _), sum_eq_of_inj_lem_14 (hf.prodMap injective_id),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [matrixMatrixDef_4, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]
  ring

end Extend

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_eq_lem_426 {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.logHeightFinrankDef_6 z a = ∑ p, (a p : ℝ) * (((p.2 : ℕ) + 1) * K.level.κ * z p.1) := by
  simp only [CombinatoricsGraphNs514.logHeightFinrankDef_6, Heights.mass_2, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem core_arithmetic_le_lem_4028 (h : K.CombinatoricsGraphNs1010) {m z : ℝ} (hm : m ≤ K.Q)
    (h_step_hyp_21172 : 0 ≤ z) (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.level.κ * z ≤ K.coreArithmeticDef_152 ^ 2 * (K.J / (K.Q : ℝ) ^ 11) := by
  have h_le_hyp_5262 := K.level.prop_fld_2326
  have hκ : K.level.κ ≤ 2 / 5 * K.coreArithmeticDef_152 ^ 2 := h.artinGaloisDef_72.2.1.trans h.artinGaloisDef_72.2.2
  have hQ := h.core_arithmetic_le_lem_6550
  calc m * K.level.κ * z
      ≤ K.Q * (2 / 5 * K.coreArithmeticDef_152 ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by gcongr
    _ = K.coreArithmeticDef_152 ^ 2 * ((K.Q : ℝ) ^ 1 * (K.J / (K.Q : ℝ) ^ 12)) := by ring
    _ = _ := by rw [h.core_arithmetic_eq_lem_23080 K.J (a := 1) (i := 11) (j := 12) rfl]

private theorem sum_le_lem_40 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) {ℓ : ℝ}
    (hℓ : K.coreArithmeticDef_2540 - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : WittSubspaceNs122 dep → ℝ≥0) (p : MatrixLinearNs1586 dep × Fin n) :
    (G.wt dep s t p : ℝ) * (((p.2 : ℕ) + 1) * K.level.κ * absDef_426 K dep (absAbsDef_20 K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) * ∑ y, matrixMatrixDef_4 (CoreArithmeticStruct32 K dep) n K.level.κ
          (Prod.map (absAbsDef_20 K dep τ) id p) y * (absDef_320 K dep τ y : ℝ)) +
        (G.wt dep s t p : ℝ) * (K.coreArithmeticDef_152 ^ 2 * (K.J / (K.Q : ℝ) ^ 11)) := by
  obtain ⟨⟨β, b⟩, j⟩ := p
  set S := ∑ y, matrixMatrixDef_4 (CoreArithmeticStruct32 K dep) n K.level.κ
    (Prod.map (absAbsDef_20 K dep τ) id ((β, b), j)) y * (absDef_320 K dep τ y : ℝ)
  have hκ := K.level.prop_fld_2326
  have matrix_eq_zero_lem_168 := h.core_arithmetic_le_lem_4924.le
  have h_step_hyp_9926 : ∀ x y, 0 ≤ matrixMatrixDef_4 (CoreArithmeticStruct32 K dep) n K.level.κ x y := fun x y => by
    unfold matrixMatrixDef_4; split_ifs <;> positivity
  have hS : 0 ≤ S := Finset.sum_nonneg fun y _ => mul_nonneg (h_step_hyp_9926 _ _) (absDef_320 K dep τ y).2
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.coreArithmeticDef_2540 :=
    div_le_div_of_nonneg_left matrix_eq_zero_lem_168 (h.core_arithmetic_le_lem_914 13) (h.core_arithmetic_le_lem_2596 (by norm_num))
  have h_step_hyp_7750 : 0 ≤ ℓ := by linarith
  by_cases hj : (j : ℕ) = G.WittSubspaceNs122.coreArithmeticDef_96 β
  swap
  · simp [G.wt, hj]
  suffices key : (((j : ℕ) : ℝ) + 1) * K.level.κ * absDef_426 K dep (absAbsDef_20 K dep τ (β, b)) ≤
      ℓ * S + K.coreArithmeticDef_152 ^ 2 * (K.J / (K.Q : ℝ) ^ 11) by
    exact (mul_le_mul_of_nonneg_left key (G.wt dep s t ((β, b), j)).coe_nonneg).trans_eq (by ring)
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := le_trans (by exact_mod_cast j.isLt) h.core_arithmetic_le_lem_3926
  obtain ⟨h_step_hyp_61424, hP0, h_le_hyp_14620, h_prod_ne_zero_hyp_6, hW⟩ := h.abelian_heights_le_lem_248
  cases b with
  | true =>
    have hc := core_arithmetic_le_lem_4028 h hm h_step_hyp_61424 (by linarith)
    exact le_add_of_nonneg_of_le (mul_nonneg h_step_hyp_7750 hS) hc
  | false =>
    obtain ⟨-, hr, -⟩ := core_arithmetic_le_lem_4324 hs (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
    have hr' : (absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hr
    set r : ℝ := (absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℝ)
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have h_abs_hyp_36 : (((j : ℕ) : ℝ) + 1) * K.level.κ * r ≤ S := by
      refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun y _ => mul_nonneg (h_step_hyp_9926 _ y)
        (absDef_320 K dep τ y).2) (Finset.mem_univ (absAbsDef_20 K dep τ (β, false), j)))
      simp [core_arithmetic_eq_lem_9858 hs, matrixMatrixDef_4, coreArithmeticDef_1952, hj, r]
    have hz : K.val_fld_486 + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have norm_le_lem_480 : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        linarith [h.core_arithmetic_le_lem_3050 13]
      have h_step_hyp_13460 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        rw [← h.core_arithmetic_eq_lem_23080 K.J (a := 13) (i := 47) (j := 60) rfl, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right norm_le_lem_480 (div_nonneg matrix_eq_zero_lem_168 (h.core_arithmetic_le_lem_914 60).le)
      linarith [h.core_arithmetic_le_lem_2876 matrix_eq_zero_lem_168 (i := 12) (j := 47) (by norm_num)]
    have h_le_hyp_708 : 0 ≤ K.val_fld_486 := by linarith [div_nonneg matrix_eq_zero_lem_168 (h.core_arithmetic_le_lem_914 12).le]
    have hc := core_arithmetic_le_lem_4028 h hm (by positivity) hz
    have h_mem_hyp_1914 := mul_le_mul hℓ h_abs_hyp_36 (by positivity) h_step_hyp_7750
    rw [show absDef_426 K dep (absAbsDef_20 K dep τ (β, false)) = K.val_fld_486 + r * K.coreArithmeticDef_2540 from
      core_arithmetic_eq_lem_5420 β hr]
    nlinarith

theorem core_arithmetic_eq_zero_lem_612 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (N : ℕ)
    (s t : WittSubspaceNs122 dep → ℝ≥0) (ℓ : ℝ) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hℓ : K.coreArithmeticDef_2540 - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) :
    ∃ a : CoreArithmeticStruct32 K dep × Fin n → ℝ≥0,
      (∀ α j, a (absAbsDef_20 K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧
      (∀ x, x.1 ∉ Set.range (absAbsDef_20 K dep τ) → a x = 0) ∧
      CoreArithmeticNs3958.coreArithmeticDef_1642 K.level a 0 ≤ N * (K.Q * K.coreArithmeticDef_152) ∧
      N * (K.logHeightFinrankDef_6 (absDef_426 K dep ∘ absAbsDef_20 K dep τ) (G.wt dep s t) -
          2 * K.mvpolyPolyFinrankDef 10 * K.coreArithmeticDef_152 * K.J) ≤
        ℓ * CoreArithmeticNs3958.sumDef_54 K.level
            (fun x => (a x : ℝ)) fun x => (absDef_320 K dep τ x : ℝ) := by
  have hf := inj_eq_lem_442 hs
  obtain ⟨hgd, hsum⟩ := sum_le_lem_398 h hs N s t hst
  refine ⟨extend (Prod.map (absAbsDef_20 K dep τ) id) ((N : ℝ≥0) • G.wt dep s t)
    (0 : CoreArithmeticStruct32 K dep × Fin n → ℝ≥0),
    fun α j => (hf.prodMap injective_id).extend_apply _ _ (α, j),
    fun x hx => extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p.1, congrArg Prod.fst hp⟩, ?_, ?_⟩
  · rw [core_arithmetic_eq_of_inj_lem_72 K.level hf]
    refine hgd.trans (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg)
    nlinarith [mul_pos h.core_arithmetic_le_lem_6550 h.core_arithmetic_le_lem_2562]
  · rw [sum_eq_of_inj_lem_6 K.level hf, sum_eq_lem_426]
    have hc : K.coreArithmeticDef_152 ^ 2 * (K.J / (K.Q : ℝ) ^ 11) * (2 * K.Q) =
        2 * K.mvpolyPolyFinrankDef 10 * K.coreArithmeticDef_152 * K.J := by
      have := h.core_arithmetic_le_lem_6550.ne'
      rw [K.core_arithmetic_eq_lem_1796]
      field_simp
    have hle := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => sum_le_lem_40 h hs hℓ s t p
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hle
    have h_sum_hyp_258 := mul_le_mul_of_nonneg_left hsum (by have := h.core_arithmetic_le_lem_4924; positivity :
      0 ≤ K.coreArithmeticDef_152 ^ 2 * (K.J / (K.Q : ℝ) ^ 11))
    rw [← hc]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, comp_apply,
      mul_assoc, ← Finset.mul_sum] at hle ⊢
    nlinarith [mul_le_mul_of_nonneg_left hle N.cast_nonneg,
      mul_le_mul_of_nonneg_left h_sum_hyp_258 N.cast_nonneg]

end ExplicitBounds.CoreArithmeticNs3364
