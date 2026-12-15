module

public import Proofs.TensorLiouville.TensorLiouvilleNs164TensorLiouville8
public import Proofs.CoreArithmetic.TensorLiouvilleNs164LogExpCard

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164

variable {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} {j : ℕ}

theorem log_le_lem_1544 (Y : ConvexMeasureNs106 matrixDef_658) : 0 ≤ logDef_70 Y I j := Real.log_natCast_nonneg _

theorem log_card_le_lem_50 (Y : ConvexMeasureNs106 matrixDef_658) : logDef_70 Y I j ≤ 2 ^ j * Real.log (Fintype.card (MatrixLinearStruct4 I)) := by
  classical
  have h : #(univ.image (CMFieldProperties.convexMeasureDef_462 Y : CMFieldProperties I j → ConvexMeasureNs544 I j)) ≤ Fintype.card (MatrixLinearStruct4 I) ^ 2 ^ j :=
    card_image_le.trans ((Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin]))
  have h' : Real.log ((Fintype.card (MatrixLinearStruct4 I) ^ 2 ^ j : ℕ)) = 2 ^ j * Real.log (Fintype.card (MatrixLinearStruct4 I)) := by
    push_cast
    rw [Real.log_pow]
    push_cast
    rfl
  rw [← h', logDef_70]
  rcases Nat.eq_zero_or_pos #(univ.image (CMFieldProperties.convexMeasureDef_462 Y : CMFieldProperties I j → ConvexMeasureNs544 I j)) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 h)

private theorem core_arithmetic_prop_of_sum_lem {n : ℕ} (e : Fin (n + 1) → ℝ) (h0 : e 0 = 0) (L : Fin (n + 2) → ℝ)
    (hL : L (Fin.last _) = 0) : ∑ i, e i * (L i.castSucc - L i.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero]
  rfl

def matrixDef_8 {n : ℕ} (e : Fin n → ℝ) (N : Fin n → ℕ) (j : ℕ) (i : Fin n) : TensorLiouvilleTellNs (Fin (N i)) :=
  tensorLiouvilleDef_128 (Fin (N i)) (fun α => if α ≤ i then e α * absDef_16 j else 0)
    (-(e i * absDef_16 j / 2 * Real.log (Fintype.card (Fin (N i)))))

theorem log_mono_card_exists_lem (hx : CombinatoricsGraphNs406 I x) : ∃ (n : ℕ) (e : Fin n → ℝ), Monotone e ∧ (∀ i, 0 ≤ e i) ∧ ∀ j, #I ≤ j →
    ∃ (N : Fin n → ℕ) (f : CMFieldProperties I j ≃ ∀ i, Fin (N i)),
      (∀ i, Real.log (N i) ≤ 2 ^ j * Real.log (Fintype.card (MatrixLinearStruct4 I))) ∧
      (tensorLiouvilleDef_174 I j x).TensorLiouvilleNs146 ((TensorLiouvilleTellNs.coreArithmeticDef_34 (matrixDef_8 e N j)).tensorLiouvilleDef_10 f) ∧ (TensorLiouvilleTellNs.polynomialRingsDef_20 _).TensorLiouvilleNs146 ((TensorLiouvilleTellNs.coreArithmeticDef_34 (matrixDef_8 0 N j)).tensorLiouvilleDef_10 f) := by
  obtain ⟨n, e, he, h0, hE⟩ := tensor_liouville_exists_lem_56 fun e (he : e ∈ matrix_linear_exists_lem_284 x) => tensor_liouville_exists_lem_6 he
  refine ⟨n + 1, e, he.monotone, fun i => h0 ▸ he.monotone i.zero_le, fun j hj => ?_⟩
  let Y : Fin (n + 2) → ConvexMeasureNs106 matrixDef_658 := Fin.snoc (fun α => x (e α)) ⊤
  have h_exists_hyp_348 : ∀ α, Y α.castSucc = x (e α) := Fin.snoc_castSucc _ _
  have h_le_hyp_1588 : Y (Fin.last _) = ⊤ := Fin.snoc_last _ _
  have h_mem_hyp_2608 : Y 0 = ⊥ := (h_exists_hyp_348 0).trans (hx.1.2 _ h0.le)
  have hY : Monotone Y := fun a b hab => by
    induction b using Fin.lastCases with
    | last => exact h_le_hyp_1588 ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt b.castSucc_lt_last).ne
      rw [h_exists_hyp_348, h_exists_hyp_348]
      exact hx.2.mono (he.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  obtain ⟨N, f, hN, hf⟩ := zmod_eq_of_lin_indep_lem_2 hj Y hY (h_mem_hyp_2608 ▸ bot_le) h_le_hyp_1588
  have det : ∀ e', CoreArithmeticNs3032 ((TensorLiouvilleTellNs.coreArithmeticDef_34 (matrixDef_8 e' N j)).tensorLiouvilleDef_10 f) fun ω l => f ω l.1 := fun e' =>
    (CoreArithmeticNs3032.coreArithmeticDef_34 fun i => core_arithmetic_eq_lem_19524 _ _ _).tensorLiouvilleDef_10 f
  have word : ∀ {e' ω ω'}, (∀ l, ((TensorLiouvilleTellNs.coreArithmeticDef_34 (matrixDef_8 e' N j)).tensorLiouvilleDef_10 f).d l = 0 → f ω l.1 = f ω' l.1) → ω = ω' :=
    fun h => f.injective (funext fun i => h ⟨i, none⟩ rfl)
  have level : ∀ u : matrix_linear_exists_lem_284 x, ∃ α : Fin (n + 1), e α = u := fun u =>
    let ⟨α, _, hα⟩ := mem_image.1 (hE.symm ▸ u.2 : (u : ℝ) ∈ univ.image fun α : Fin n => e α.succ)
    ⟨_, hα⟩
  have place : ∀ (u : matrix_linear_exists_lem_284 x) (α i : Fin (n + 1)), e α = u → α ≤ i →
      ((TensorLiouvilleTellNs.coreArithmeticDef_34 (matrixDef_8 e N j)).tensorLiouvilleDef_10 f).d ⟨i, some α⟩ = (tensorLiouvilleDef_174 I j x).d (some u) := fun u α i hα hi => by
    simp only [TensorLiouvilleTellNs.tensorLiouvilleDef_10, TensorLiouvilleTellNs.coreArithmeticDef_34, matrixDef_8, tensorLiouvilleDef_128, tensorLiouvilleDef_174, tensorLiouvilleDef_180, Option.elim, hi, ite_true, hα]
  refine ⟨N, f, fun i => ?_, core_arithmetic_prop_lem_2426 (tensor_liouville_eq_lem_450 _ _ _ _) (det e) ?_ ?_ (le_of_eq ?_),
    core_arithmetic_prop_lem_2426 (CoreArithmeticNs3032.polynomialRingsDef_20 _) (det 0) (fun _ => .inl rfl) (fun _ _ _ => word) (le_of_eq ?_)⟩
  · linarith [hN i, log_card_le_lem_50 (I := I) (j := j) (Y i.castSucc), log_le_lem_1544 (I := I) (j := j) (Y i.succ)]
  · rintro (_ | u)
    · exact .inl rfl
    · obtain ⟨α, hα⟩ := level u
      exact .inr ⟨_, place u α α hα le_rfl⟩
  · rintro (_ | u) ω ω' h
    · exact word h
    · obtain ⟨α, hα⟩ := level u
      change ω.convexMeasureDef_462 (x u) = ω'.convexMeasureDef_462 (x u)
      rw [← hα, ← h_exists_hyp_348]
      exact (hf _ ω ω').2 fun i hi => h _ (place u α i hα (Fin.castSucc_le_castSucc_iff.1 hi))
  · change -integralDef_22 x I j = ∑ i, -(e i * absDef_16 j / 2 * Real.log (Fintype.card (Fin (N i))))
    rw [combinatorics_graph_prop_of_sum_lem_8 hx.1.1 e he h0 (hE.symm ▸ tensor_liouville_subset_lem hx.1.1)]
    simp only [← h_exists_hyp_348, Fintype.card_fin, hN]
    rw [← core_arithmetic_prop_of_sum_lem e h0 (fun i => logDef_70 (Y i) I j) (by rw [h_le_hyp_1588, combinatorics_graph_eq_zero_lem_554]), mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  · simp [TensorLiouvilleTellNs.polynomialRingsDef_20, TensorLiouvilleTellNs.tensorLiouvilleDef_10, TensorLiouvilleTellNs.coreArithmeticDef_34, matrixDef_8, tensorLiouvilleDef_128]

private theorem core_arithmetic_le_of_mono_lem {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (j : ℕ) (i α : Fin n) :
    (if α ≤ i then e α * absDef_16 j else 0) ∈ Set.Icc 0 (e i * absDef_16 j) := by
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) (sqrt_lt_lem_10 j).le, mul_le_mul_of_nonneg_right (he h) (sqrt_lt_lem_10 j).le⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) (sqrt_lt_lem_10 j).le⟩

private theorem exp_prod_le_of_log_mono_lem (F : Flat) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) {n : ℕ} {e e' : Fin n → ℝ}
    (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (matrix_linear_eq_zero_lem_1192 : Monotone e') (h_deriv_hyp_28 : ∀ i, 0 ≤ e' i) {N : Fin n → ℕ}
    [Nonempty (∀ i, Fin (N i))] {C : ℝ} (hN : ∀ i, Real.log (N i) ≤ 2 ^ j * C) :
    (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.coreArithmeticDef_34 (matrixDef_8 e N j)) (TensorLiouvilleTellNs.coreArithmeticDef_34 (matrixDef_8 e' N j))).ex F G ≤
      ∏ i, Real.exp ((e' i - e i) ^ 2 / (2 * s) * C / G) := by
  refine (prod_le_lem_258 F hs.le hG (fun i => core_arithmetic_eq_lem_19524 _ _ _) fun i => core_arithmetic_eq_lem_19524 _ _ _).trans
    (prod_le_prod₀ (fun i _ => CoreArithmeticNs3752.exp_ne_zero_lem_4 _ _ _) fun i _ => ?_)
  have : Nonempty (Fin (N i)) := Nonempty.map (fun f : ∀ i, Fin (N i) => f i) inferInstance
  refine (log_exp_card_le_lem_4 F (mul_nonneg (h0 i) (sqrt_lt_lem_10 j).le) (mul_nonneg (h_deriv_hyp_28 i) (sqrt_lt_lem_10 j).le)
    (core_arithmetic_le_of_mono_lem he h0 j i) (core_arithmetic_le_of_mono_lem matrix_linear_eq_zero_lem_1192 h_deriv_hyp_28 j i) hs hG).trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hG.le))
  rw [Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (hN i) (by positivity)).trans_eq ?_
  rw [← sub_mul, mul_pow, tendsto_eq_lem_562]
  field_simp
  ring

private theorem core_arithmetic_exists_lem_1104 (F : Flat) (hx : CombinatoricsGraphNs406 I x) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) : ∃ B, ∀ j, #I ≤ j →
    (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 _) (tensorLiouvilleDef_174 I j x)).ex F G ≤ B ∧ (mvpoly_poly_eq_lem_28 s (tensorLiouvilleDef_174 I j x) (TensorLiouvilleTellNs.polynomialRingsDef_20 _)).ex F G ≤ B := by
  obtain ⟨n, e, he, h0, h⟩ := log_mono_card_exists_lem hx
  refine ⟨∏ i, Real.exp (e i ^ 2 / (2 * s) * Real.log (Fintype.card (MatrixLinearStruct4 I)) / G), fun j hj => ?_⟩
  obtain ⟨N, f, hN, h₁, h₂⟩ := h j hj
  have : Nonempty (∀ i, Fin (N i)) := (CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj).map f
  constructor
  · refine (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (matrix_eq_lem_876 h₂ h₁) hG).trans ?_
    rw [core_arithmetic_eq_lem_5140]
    simpa using exp_prod_le_of_log_mono_lem F hs hG (e := 0) monotone_const (fun _ => le_rfl) he h0 hN
  · refine (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (matrix_eq_lem_876 h₁ h₂) hG).trans ?_
    rw [core_arithmetic_eq_lem_5140]
    simpa using exp_prod_le_of_log_mono_lem F hs hG (e' := 0) he h0 monotone_const (fun _ => le_rfl) hN

theorem core_arithmetic_eventually_lem_12 (F : Flat) {x y : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I x) (hy : CombinatoricsGraphNs406 I y) {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (mvpoly_poly_eq_lem_28 s (tensorLiouvilleDef_174 I j y) (tensorLiouvilleDef_174 I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := core_arithmetic_exists_lem_1104 F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := core_arithmetic_exists_lem_1104 F hy (half_pos hs) hs
  refine ⟨B * B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (core_arithmetic_prop_lem_502 (s / 2) (s / 2) (tensorLiouvilleDef_174 I j y) (tensorLiouvilleDef_174 I j x)) hs
  rw [add_halves, CoreArithmeticNs3752.exp_eq_zero_lem_6, exp_eq_zero_lem_4] at h
  exact h.trans (mul_le_mul (hB j hj).1 (hB' j hj).2 (CoreArithmeticNs3752.exp_ne_zero_lem_4 _ _ _) ((CoreArithmeticNs3752.exp_ne_zero_lem_4 _ _ _).trans (hB j hj).1))

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164
