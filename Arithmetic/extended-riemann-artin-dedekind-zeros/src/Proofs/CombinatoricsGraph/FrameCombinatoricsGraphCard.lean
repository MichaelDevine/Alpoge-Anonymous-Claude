module

public import Proofs.CoreArithmetic.MatrixLinearNs116CoreArithmeticLt
import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ArtinDedekindLSeries.Local2.CoreArithmeticNs3248.Frame

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.Local2.CoreArithmeticNs3248

variable {S : CoreArithmeticNs3722} {D : Type} [Fintype D] [DecidableEq D] (L : CoreArithmeticNs2822 S D)

theorem combinatorics_graph_prop_of_card_lem_6 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : MatrixLinearNs1134 Z' := by
  choose g hg using IsConvexMeasureExistsPred82.surjective
  have hZ' : Z' = (fun x => Z' (g x)) ∘ Z := funext fun ω => ((h _ _).1 (hg (Z ω))).symm
  have hinj : Function.Injective fun x => Z' (g x) := fun x y hxy =>
    calc x = Z (g x) := (hg x).symm
      _ = Z (g y) := (h _ _).2 hxy
      _ = y := hg y
  rw [hZ']
  exact ConvexMeasureNs878.convex_measure_prop_of_bij_lem_18 IsConvexMeasureExistsPred82 ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hc⟩)

theorem combinatorics_graph_eq_lem_1956 {i : ℕ} (hi : i < S.r) (ω : towerBound) (c : D) : L.IsAbsEqZeroPred22 (i + 1) ω c = ((L.A ω ⟨i, hi⟩ c).val : ℤ) := by
  unfold CoreArithmeticNs2822.IsAbsEqZeroPred22
  rw [dif_neg (by omega), dif_pos (by omega)]
  rfl

theorem combinatorics_graph_eq_lem_5064 {ω ω' : towerBound} (hV : L.V ω = L.V ω') (hA : L.A ω = L.A ω') (j : ℕ) : L.IsAbsEqZeroPred22 j ω = L.IsAbsEqZeroPred22 j ω' := by
  funext c
  simp only [CoreArithmeticNs2822.IsAbsEqZeroPred22, hV, hA]

theorem combinatorics_graph_eq_lem_5932 {ω ω' : towerBound} (h_le_hyp_14208 : L.IsAbsLePred26 ω = L.IsAbsLePred26 ω') (hV : L.V ω = L.V ω') (hA : L.A ω = L.A ω') (j : ℕ) :
    L.T j ω = L.T j ω' := by
  induction j with
  | zero => funext c; simp only [CoreArithmeticNs2822.T, h_le_hyp_14208]
  | succ j ih => funext c; simp only [CoreArithmeticNs2822.T, ih, combinatorics_graph_eq_lem_5064 L hV hA j]

theorem zmod_eq_lem_858 {i : ℕ} {ω ω' : towerBound} (hX : L.X i ω = L.X i ω') (hT : L.T i ω = L.T i ω') (c : D) :
    ((L.IsAbsEqZeroPred22 i ω c : ℤ) : ZMod (S.N i)) = ((L.IsAbsEqZeroPred22 i ω' c : ℤ) : ZMod (S.N i)) := by
  have h := congrFun hX c
  simp only [CoreArithmeticNs2822.X, hT] at h
  push_cast at h
  exact add_right_cancel h

theorem combinatorics_graph_eq_of_zmod_lem_16 {i : ℕ} (hi : i < S.r) {ω ω' : towerBound}
    (h : ∀ c, ((L.IsAbsEqZeroPred22 (i + 1) ω c : ℤ) : ZMod (S.N (i + 1))) = ((L.IsAbsEqZeroPred22 (i + 1) ω' c : ℤ) : ZMod (S.N (i + 1)))) :
    L.A ω ⟨i, hi⟩ = L.A ω' ⟨i, hi⟩ := by
  funext c
  have e := h c
  rw [combinatorics_graph_eq_lem_1956 L hi, combinatorics_graph_eq_lem_1956 L hi] at e
  simpa using e

theorem zmod_eq_lem_344 (ω : towerBound) (c : D) :
    L.X 0 ω c = ((S.Ω * (L.V ω c).val + (L.IsAbsLePred26 ω c).val : ℕ) : ZMod (S.N 0)) := by
  simp [CoreArithmeticNs2822.X, CoreArithmeticNs2822.IsAbsEqZeroPred22, CoreArithmeticNs2822.T, TensorLiouvilleStruct26]

theorem combinatorics_graph_le_lem_3068 (ω : towerBound) (c : D) : S.Ω * (L.V ω c).val + (L.IsAbsLePred26 ω c).val < S.N 0 := by
  rw [MatrixLinearNs116.core_arithmetic_eq_lem_10904]
  have h1 : (L.V ω c).val + 1 ≤ S.cardSumZmodDef := ZMod.val_lt (L.V ω c)
  have h2 := ZMod.val_lt (L.IsAbsLePred26 ω c)
  have h3 := Nat.mul_le_mul_left S.Ω h1
  rw [mul_add, mul_one] at h3
  linarith

theorem combinatorics_graph_lt_lem_396 {ω ω' : towerBound} (h0 : L.X 0 ω = L.X 0 ω') : L.IsAbsLePred26 ω = L.IsAbsLePred26 ω' ∧ L.V ω = L.V ω' := by
  have h_step_hyp_61992 : 0 < S.Ω := Nat.pos_of_ne_zero (NeZero.ne _)
  have key : ∀ c, S.Ω * (L.V ω c).val + (L.IsAbsLePred26 ω c).val = S.Ω * (L.V ω' c).val + (L.IsAbsLePred26 ω' c).val := by
    intro c
    have h := congrFun h0 c
    rw [zmod_eq_lem_344, zmod_eq_lem_344] at h
    have e := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (combinatorics_graph_le_lem_3068 L ω c),
      Nat.mod_eq_of_lt (combinatorics_graph_le_lem_3068 L ω' c)] at e
  have hVc : ∀ c, (L.V ω c).val = (L.V ω' c).val := fun c => by
    have e := congrArg (· / S.Ω) (key c)
    rwa [Nat.mul_add_div h_step_hyp_61992, Nat.mul_add_div h_step_hyp_61992, Nat.div_eq_of_lt (ZMod.val_lt _),
      Nat.div_eq_of_lt (ZMod.val_lt _), add_zero, add_zero] at e
  refine ⟨funext fun c => ZMod.val_injective _ ?_, funext fun c => ZMod.val_injective _ (hVc c)⟩
  have e := key c
  rw [hVc c] at e
  exact Nat.add_left_cancel e

theorem combinatorics_graph_eq_lem_5988 {ω ω' : towerBound} (hX : ∀ i, i ≤ S.r → L.X i ω = L.X i ω') :
    L.IsAbsLePred26 ω = L.IsAbsLePred26 ω' ∧ L.V ω = L.V ω' ∧ L.A ω = L.A ω' := by
  obtain ⟨h_le_hyp_14208, hV⟩ := combinatorics_graph_lt_lem_396 L (hX 0 (Nat.zero_le _))
  have h_le_hyp_1160 : ∀ i, i ≤ S.r → L.IsAbsEqZeroPred22 i ω = L.IsAbsEqZeroPred22 i ω' ∧ L.T i ω = L.T i ω' := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨funext fun c => by simp [CoreArithmeticNs2822.IsAbsEqZeroPred22, hV], funext fun c => by simp [CoreArithmeticNs2822.T, h_le_hyp_14208]⟩
    | succ i ih =>
      intro hi
      obtain ⟨ha, ht⟩ := ih (by omega)
      have ht' : L.T (i + 1) ω = L.T (i + 1) ω' := funext fun c => by simp only [CoreArithmeticNs2822.T, ha, ht]
      refine ⟨funext fun c => ?_, ht'⟩
      have h_submodule_hyp_62 := combinatorics_graph_eq_of_zmod_lem_16 L (by omega : i < S.r) (zmod_eq_lem_858 L (hX (i + 1) hi) ht')
      rw [combinatorics_graph_eq_lem_1956 L (by omega), combinatorics_graph_eq_lem_1956 L (by omega), h_submodule_hyp_62]
  refine ⟨h_le_hyp_14208, hV, funext fun k => ?_⟩
  obtain ⟨i, hi⟩ := k
  exact combinatorics_graph_eq_of_zmod_lem_16 L hi (zmod_eq_lem_858 L (hX (i + 1) (by omega)) (h_le_hyp_1160 (i + 1) (by omega)).2)

theorem matrix_linear_eq_of_zmod_lem_106 (j : ℕ) (hj : j ≤ S.r) :
    MatrixLinearNs1134 fun ω => ((fun i : Fin j => L.X' i ω), (fun i : Fin (S.r + 1 - j) => L.X (j + i) ω), L.U ω) := by
  have hc : Fintype.card (convexMeasureDef_696 D S.Ω × convexMeasureDef_696 D S.cardSumZmodDef × ((k : Fin S.r) → convexMeasureDef_696 D (S.N (k + 1))) ×
      (Fin S.r → convexMeasureDef_696 D S.IsDetNormEqPred)) = Fintype.card (((i : Fin j) → convexMeasureDef_696 D (S.N i)) ×
      ((i : Fin (S.r + 1 - j)) → convexMeasureDef_696 D (S.N (j + i))) × (Fin S.r → convexMeasureDef_696 D S.IsDetNormEqPred)) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, ZMod.card, Finset.prod_const,
      Finset.card_univ]
    have e1 : ∏ i : Fin j, S.N i ^ Fintype.card D = ∏ i ∈ Finset.range j, S.N i ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N i ^ Fintype.card D) j
    have e2 : ∏ i : Fin (S.r + 1 - j), S.N (j + i) ^ Fintype.card D =
        ∏ i ∈ Finset.range (S.r + 1 - j), S.N (j + i) ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N (j + i) ^ Fintype.card D) (S.r + 1 - j)
    have matrix_linear_eq_lem_9940 : ∏ i : Fin S.r, S.N (i + 1) ^ Fintype.card D =
        ∏ i ∈ Finset.range S.r, S.N (i + 1) ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N (i + 1) ^ Fintype.card D) S.r
    have matrix_linear_eq_lem_662 := Finset.prod_range_add (fun i => S.N i ^ Fintype.card D) j (S.r + 1 - j)
    have matrix_linear_eq_lem_8308 := Finset.prod_range_succ' (fun i => S.N i ^ Fintype.card D) S.r
    rw [Nat.add_sub_cancel' (by omega : j ≤ S.r + 1)] at matrix_linear_eq_lem_662
    rw [e1, e2, matrix_linear_eq_lem_9940, ← mul_assoc (∏ i ∈ Finset.range j, S.N i ^ Fintype.card D), ← matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, MatrixLinearNs116.core_arithmetic_eq_lem_10904,
      mul_pow]
    ring
  refine combinatorics_graph_prop_of_card_lem_6 L.deriv_norm_eventually_lem (fun ω ω' => ?_) hc
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h_le_hyp_14208, hV, hA, hU⟩
    have hX : ∀ k, L.X k ω = L.X k ω' := fun k => funext fun c => by
      simp only [CoreArithmeticNs2822.X, combinatorics_graph_eq_lem_5064 L hV hA, combinatorics_graph_eq_lem_5932 L h_le_hyp_14208 hV hA]
    refine ⟨funext fun i => funext fun c => ?_, funext fun i => hX _, hU⟩
    simp only [CoreArithmeticNs2822.X', hX]
  · rintro ⟨h1, h2, hU⟩
    have h_step_hyp_34514 : ∀ i, j ≤ i → i ≤ S.r → L.X i ω = L.X i ω' := by
      intro i hji hir
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
      exact congrFun h2 ⟨d, by omega⟩
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ k, k ≤ j → L.X (j - k) ω = L.X (j - k) ω' := by
      intro k
      induction k with
      | zero => intro _; simpa using h_step_hyp_34514 j le_rfl hj
      | succ k ih =>
        intro hk
        have h' := ih (by omega)
        have hxp : L.X' (j - (k + 1)) ω = L.X' (j - (k + 1)) ω' := congrFun h1 ⟨j - (k + 1), by omega⟩
        rw [show j - k = j - (k + 1) + 1 by omega] at h'
        funext c
        have e := congrFun hxp c
        simp only [CoreArithmeticNs2822.X', h'] at e
        exact add_right_cancel e
    have hX : ∀ i, i ≤ S.r → L.X i ω = L.X i ω' := by
      intro i hi
      by_cases hji : j ≤ i
      · exact h_step_hyp_34514 i hji hi
      · have e := polynomial_rings_le_of_mvpoly_poly_lem_152 (j - i) (by omega)
        rwa [show j - (j - i) = i by omega] at e
    obtain ⟨h_le_hyp_14208, hV, hA⟩ := combinatorics_graph_eq_lem_5988 L hX
    exact ⟨h_le_hyp_14208, hV, hA, hU⟩

end ArtinDedekindLSeries.Local2.CoreArithmeticNs3248.Frame
