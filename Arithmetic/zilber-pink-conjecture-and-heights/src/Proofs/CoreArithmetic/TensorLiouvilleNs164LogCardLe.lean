module

public import Proofs.TensorLiouville.TensorLiouvilleNs164TensorLiouville8Part2
public import Proofs.CoreArithmetic.TensorLiouvilleNs164LogExpCardPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164

variable {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} {j : ℕ}

theorem log_card_le_lem_50 (Y : ConvexMeasureNs106 matrixDef_658) : logDef_70 Y I j ≤ 2 ^ j * Real.log (Fintype.card (MatrixLinearStruct4 I)) := by
  have hc : (univ.image (CMFieldProperties.convexMeasureDef_462 (I := I) (j := j) Y)).card ≤ Fintype.card (MatrixLinearStruct4 I) ^ 2 ^ j :=
    (card_image_le.trans_eq card_univ).trans ((Fintype.card_subtype_le _).trans_eq (by simp))
  have hl := Real.log_pow (Fintype.card (MatrixLinearStruct4 I) : ℝ) (2 ^ j)
  push_cast at hl
  rw [logDef_70, ← hl]
  obtain h | h := Nat.eq_zero_or_pos (univ.image (CMFieldProperties.convexMeasureDef_462 (I := I) (j := j) Y)).card
  · rw [h, Nat.cast_zero, Real.log_zero]; exact_mod_cast Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hc)

private theorem core_arithmetic_prop_of_sum_lem {n : ℕ} (e : Fin (n + 1) → ℝ) (h0 : e 0 = 0) (L : Fin (n + 2) → ℝ)
    (hL : L (Fin.last _) = 0) : ∑ i, e i * (L i.castSucc - L i.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ (f := fun i => e i * L i.castSucc),
    Fin.sum_univ_castSucc (f := fun i => e i * L i.succ)]
  simp only [h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero, Fin.succ_castSucc]

def matrixDef_8 {n : ℕ} (e : Fin n → ℝ) (N : Fin n → ℕ) (j : ℕ) (i : Fin n) : TensorLiouvilleTellNs (Fin (N i)) :=
  tensorLiouvilleDef_128 (Fin (N i)) (fun α => if α ≤ i then e α * absDef_16 j else 0)
    (-(e i * absDef_16 j / 2 * Real.log (Fintype.card (Fin (N i)))))

theorem log_mono_card_exists_lem (hx : CombinatoricsGraphNs406 I x) : ∃ (n : ℕ) (e : Fin n → ℝ), Monotone e ∧
    (∀ i, 0 ≤ e i) ∧ ∀ j, #I ≤ j →
    ∃ (N : Fin n → ℕ) (f : CMFieldProperties I j ≃ ∀ i, Fin (N i)),
      (∀ i, Real.log (N i) ≤ 2 ^ j * Real.log (Fintype.card (MatrixLinearStruct4 I))) ∧
      (tensorLiouvilleDef_174 I j x).TensorLiouvilleNs146 ((TensorLiouvilleTellNs.coreArithmeticDef_34 (matrixDef_8 e N j)).tensorLiouvilleDef_10 f) ∧
      (TensorLiouvilleTellNs.polynomialRingsDef_20 _).TensorLiouvilleNs146 ((TensorLiouvilleTellNs.coreArithmeticDef_34 (matrixDef_8 0 N j)).tensorLiouvilleDef_10 f) := by
  obtain ⟨n, e, he, he0, hE⟩ := tensor_liouville_exists_lem_56 fun _ => tensor_liouville_exists_lem_6 (x := x)
  have hP : x.CombinatoricsGraphNs34 := ⟨I, hx.2⟩
  let Y : Fin (n + 2) → ConvexMeasureNs106 matrixDef_658 := Fin.snoc (x ∘ e) ⊤
  have h_exists_hyp_348 : ∀ m : Fin (n + 1), Y m.castSucc = x (e m) := fun m => by simp [Y]
  have h_log_le_hyp_598 : Monotone Y := fun a b hab => by
    induction b using Fin.lastCases with
    | last => simp [Y]
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
      | cast a => rw [h_exists_hyp_348, h_exists_hyp_348]; exact hx.2.mono (he.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  have h_mem_hyp_2608 : Y 0 = ⊥ := by rw [← Fin.castSucc_zero, h_exists_hyp_348, he0, hx.1.2 0 le_rfl]
  refine ⟨n + 1, e, he.monotone, fun i => he0 ▸ he.monotone (Fin.zero_le i), fun j hj => ?_⟩
  obtain ⟨N, f, hN, hf⟩ := zmod_eq_of_lin_indep_lem_2 hj Y h_log_le_hyp_598 (h_mem_hyp_2608 ▸ bot_le) (by simp [Y])
  have h_sum_hyp_246 : ∀ Z : ConvexMeasureNs106 matrixDef_658, 0 ≤ logDef_70 Z I j := fun _ => Real.log_natCast_nonneg _
  refine ⟨N, f, fun i => ?_, core_arithmetic_prop_lem_2426 (tensor_liouville_eq_lem_450 I j x (matrix_linear_exists_lem_284 x))
    ((CoreArithmeticNs3032.coreArithmeticDef_34 fun i => core_arithmetic_eq_lem_19524 _ _ _).tensorLiouvilleDef_10 f) ?_ ?_ ?_, core_arithmetic_prop_lem_2426 (CoreArithmeticNs3032.polynomialRingsDef_20 _)
    ((CoreArithmeticNs3032.coreArithmeticDef_34 fun i => core_arithmetic_eq_lem_19524 _ _ _).tensorLiouvilleDef_10 f) (fun _ => Or.inl rfl)
    (fun _ β β' h => f.injective (funext fun i => h ⟨i, none⟩ rfl)) ?_⟩
  · rw [hN]; linarith [h_sum_hyp_246 (Y i.succ), log_card_le_lem_50 (I := I) (j := j) (Y i.castSucc)]
  · rintro (_ | ⟨u, hu⟩)
    · exact Or.inl rfl
    obtain ⟨α, -, rfl⟩ := mem_image.1 (hE ▸ hu)
    exact Or.inr ⟨⟨α.succ, some α.succ⟩, by simp [TensorLiouvilleTellNs.tensorLiouvilleDef_10, TensorLiouvilleTellNs.coreArithmeticDef_34, matrixDef_8, tensorLiouvilleDef_128, tensorLiouvilleDef_174, tensorLiouvilleDef_180]⟩
  · rintro (_ | ⟨u, hu⟩) β β' h
    · exact f.injective (funext fun i => h ⟨i, none⟩ rfl)
    obtain ⟨α, -, rfl⟩ := mem_image.1 (hE ▸ hu)
    show CMFieldProperties.convexMeasureDef_462 _ β = CMFieldProperties.convexMeasureDef_462 _ β'
    rw [← h_exists_hyp_348]
    refine (hf _ β β').2 fun i hi => h ⟨i, some α.succ⟩ ?_
    simp [TensorLiouvilleTellNs.tensorLiouvilleDef_10, TensorLiouvilleTellNs.coreArithmeticDef_34, matrixDef_8, tensorLiouvilleDef_128, tensorLiouvilleDef_174, tensorLiouvilleDef_180, Fin.castSucc_le_castSucc_iff.1 hi]
  · have hs := core_arithmetic_prop_of_sum_lem e he0 (fun m => logDef_70 (Y m) I j) (by simp [Y, combinatorics_graph_eq_zero_lem_554])
    simp only [h_exists_hyp_348] at hs
    show -integralDef_22 x I j ≤ ∑ i, -(e i * absDef_16 j / 2 * Real.log (Fintype.card (Fin (N i))))
    rw [combinatorics_graph_prop_of_sum_lem_8 hP e he he0 (hE ▸ tensor_liouville_subset_lem hP), ← hs, mul_sum, ← sum_neg_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by rw [Fintype.card_fin, hN, h_exists_hyp_348]; ring)
  · simp [TensorLiouvilleTellNs.tensorLiouvilleDef_10, TensorLiouvilleTellNs.coreArithmeticDef_34, matrixDef_8, tensorLiouvilleDef_128, TensorLiouvilleTellNs.polynomialRingsDef_20]

private theorem core_arithmetic_le_of_mono_lem {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (j : ℕ)
    (i α : Fin n) : (if α ≤ i then e α * absDef_16 j else 0) ∈ Set.Icc 0 (e i * absDef_16 j) := by
  have hw := (sqrt_lt_lem_10 j).le
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) hw, mul_le_mul_of_nonneg_right (he h) hw⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) hw⟩

private theorem exp_prod_le_of_log_mono_lem (F : Flat) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) {n : ℕ}
    {e e' : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (matrix_linear_eq_zero_lem_1192 : Monotone e')
    (h_deriv_hyp_28 : ∀ i, 0 ≤ e' i) {N : Fin n → ℕ} [Nonempty (∀ i, Fin (N i))] {C : ℝ}
    (hN : ∀ i, Real.log (N i) ≤ 2 ^ j * C) :
    (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.coreArithmeticDef_34 (matrixDef_8 e N j)) (TensorLiouvilleTellNs.coreArithmeticDef_34 (matrixDef_8 e' N j))).ex F G ≤
      ∏ i, Real.exp ((e' i - e i) ^ 2 / (2 * s) * C / G) := by
  refine (prod_le_lem_258 F hs.le hG (fun i => core_arithmetic_eq_lem_19524 _ _ _) fun i => core_arithmetic_eq_lem_19524 _ _ _).trans
    (prod_le_prod₀ (fun i _ => CoreArithmeticNs3752.exp_ne_zero_lem_4 _ _ _) fun i _ => ?_)
  have : Nonempty (Fin (N i)) := ⟨Classical.arbitrary (∀ i, Fin (N i)) i⟩
  have hw := (sqrt_lt_lem_10 j).le
  refine (log_exp_card_le_lem_4 F (mul_nonneg (h0 i) hw) (mul_nonneg (h_deriv_hyp_28 i) hw) (core_arithmetic_le_of_mono_lem he h0 j i)
    (core_arithmetic_le_of_mono_lem matrix_linear_eq_zero_lem_1192 h_deriv_hyp_28 j i) hs hG).trans ?_
  rw [Real.exp_le_exp, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ hG.le
  have hsq : (e' i * absDef_16 j - e i * absDef_16 j) ^ 2 = (e' i - e i) ^ 2 * (2 / 2 ^ j) := by
    rw [← sub_mul, mul_pow, tendsto_eq_lem_562]
  have hN' : Real.log (N i) / 2 ^ j ≤ C := by rw [div_le_iff₀ (by positivity)]; linarith [hN i]
  calc _ = (e' i - e i) ^ 2 / (2 * s) * (Real.log (N i) / 2 ^ j) := by
        rw [hsq]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN' (by positivity)

private theorem core_arithmetic_exists_lem_1104 (F : Flat) (hx : CombinatoricsGraphNs406 I x) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) :
    ∃ B, ∀ j, #I ≤ j → (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 _) (tensorLiouvilleDef_174 I j x)).ex F G ≤ B ∧
      (mvpoly_poly_eq_lem_28 s (tensorLiouvilleDef_174 I j x) (TensorLiouvilleTellNs.polynomialRingsDef_20 _)).ex F G ≤ B := by
  obtain ⟨n, e, he, h0, hfr⟩ := log_mono_card_exists_lem hx
  refine ⟨∏ i, Real.exp (e i ^ 2 / (2 * s) * Real.log (Fintype.card (MatrixLinearStruct4 I)) / G),
    fun j hj => ?_⟩
  obtain ⟨N, f, hN, hp, hq⟩ := hfr j hj
  have : Nonempty (∀ i, Fin (N i)) := have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj; ⟨f (Classical.arbitrary _)⟩
  constructor
  · refine ((matrix_eq_lem_876 hq hp).combinatorics_graph_le_lem_722 F hG).trans ((core_arithmetic_eq_lem_5140 F f _ _).trans_le ?_)
    exact (exp_prod_le_of_log_mono_lem F hs hG monotone_const (fun _ => le_rfl) he h0 hN).trans_eq (by simp)
  · refine ((matrix_eq_lem_876 hp hq).combinatorics_graph_le_lem_722 F hG).trans ((core_arithmetic_eq_lem_5140 F f _ _).trans_le ?_)
    exact (exp_prod_le_of_log_mono_lem F hs hG he h0 monotone_const (fun _ => le_rfl) hN).trans_eq (by simp)

theorem core_arithmetic_eventually_lem_12 (F : Flat) {x y : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I x) (hy : CombinatoricsGraphNs406 I y) {s : ℝ}
    (hs : 0 < s) : ∃ B, ∀ᶠ j in atTop, (mvpoly_poly_eq_lem_28 s (tensorLiouvilleDef_174 I j y) (tensorLiouvilleDef_174 I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := core_arithmetic_exists_lem_1104 F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := core_arithmetic_exists_lem_1104 F hy (half_pos hs) hs
  refine ⟨B * B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := core_arithmetic_prop_lem_502 (s / 2) (s / 2) (tensorLiouvilleDef_174 I j y) (tensorLiouvilleDef_174 I j x)
  rw [add_halves] at h
  refine (h.combinatorics_graph_le_lem_722 F hs).trans ?_
  rw [CoreArithmeticNs3752.exp_eq_zero_lem_6, exp_eq_zero_lem_4]
  exact mul_le_mul (hB j hj).1 (hB' j hj).2 (CoreArithmeticNs3752.exp_ne_zero_lem_4 _ _ _)
    ((CoreArithmeticNs3752.exp_ne_zero_lem_4 _ _ _).trans (hB j hj).1)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164
