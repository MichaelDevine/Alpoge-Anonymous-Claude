module

public import Proofs.CoreArithmetic.CoreArithmeticNs762TotSumEq1594Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762.CoreArithmeticNs3798
open Flat (PolynomialRingsNs1990)
variable {H : CoreArithmeticNs2198} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K''] (F : Flat)
  {h s G R : ℝ}

def combinatorics_graph_le_lem_538 (R G : ℝ) : ℝ := Real.exp (Real.pi * R * Real.log 2 / G)

theorem log_exp_card_le_lem_34 (R G : ℝ) : 0 < combinatorics_graph_le_lem_538 R G := Real.exp_pos _

theorem log_exp_le_of_norm_lem_8 {Q : Type} [Fintype Q] (q : Q → EuclideanPlaneR2) (hG : 0 < G) (hh : 0 ≤ h)
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R ∨ q p = !₂[0, h]) :
    Real.exp ((PolynomialRingsNs1990 (Sum.elim (fun v : coreArithmeticDef_1360 H.L => H.norm_iff_lem h s v) q) -
      PolynomialRingsNs1990 fun v : coreArithmeticDef_1360 H.L => H.norm_iff_lem h s v) * Real.log (Fintype.card Bool) / G) ≤
      combinatorics_graph_le_lem_538 R G := by
  have hV := tensor_liouville_le_of_norm_lem_2 (Sum.elim (fun v : coreArithmeticDef_1360 H.L => H.norm_iff_lem h s v) q) hh hR (by
    rintro (⟨v, core_arithmetic_eq_lem_15176⟩ | p)
    · simp only [coreArithmeticDef_1360, mem_insert, mem_singleton] at core_arithmetic_eq_lem_15176
      rcases core_arithmetic_eq_lem_15176 with rfl | rfl
      · exact .inl (by simpa [CoreArithmeticNs2198.norm_iff_lem] using hR)
      · exact .inr ⟨h, ⟨hh, le_rfl⟩, rfl⟩
    · exact (hq p).imp id fun e => ⟨h, ⟨hh, le_rfl⟩, e⟩)
  have := H.norm_le_lem_1098 hh s
  rw [combinatorics_graph_le_lem_538, Fintype.card_bool, Nat.cast_ofNat]
  gcongr
  linarith

def IsCoreArithmeticNeZeroPred12 (P : CoreArithmeticNs3798 H K') (Z : CoreArithmeticNs3798 H K) (h s : ℝ) : CoreArithmeticNs3752 :=
  ((core_arithmetic_eq_lem_10314 H K ⊞ Z).coreArithmeticDef_2640 h s).coreArithmeticDef_2944 .o fun x => (computable_abs_exists_lem P h (convexMeasureDef_462 (core_arithmetic_eq_lem_10314 H K) Z h s .o x)).IsMatrixDetNeZeroPred8 F

theorem norm_abs_ne_zero_lem_2 {P : CoreArithmeticNs3798 H K'} (hP : (P.coreArithmeticDef_2640 h h).T ≠ 0) : ∀ m, (computable_abs_exists_lem P h m).T ≠ 0
  | false => core_arithmetic_ne_zero_lem_394
  | true => hP

private theorem norm_ne_zero_lem_72 (a : CoreArithmeticNs3752) : 0 ≤ CoreArithmeticNs3752.ex F G a := by
  unfold CoreArithmeticNs3752.ex; split_ifs <;> positivity

theorem core_arithmetic_le_of_norm_lem_18 {P : CoreArithmeticNs3798 H K'} (hP : (P.coreArithmeticDef_2640 h h).T ≠ 0) (Z : CoreArithmeticNs3798 H K) (hG : 0 < G)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    (P.matrixDef_316 K ⊞ Z).ex F h s G ≤ (IsCoreArithmeticNeZeroPred12 F P Z h s).ex F G * combinatorics_graph_le_lem_538 R G := by
  have h1 : ((P.matrixDef_316 K ⊞ Z).coreArithmeticDef_2640 h s).TensorLiouvilleNs146 (IsCoreArithmeticEqPred2612 P Z h s) := CoreArithmeticNs3752.combinatorics_graph_prop_lem_1560 _ _ _ _
  refine ((h1.trans (abs_lt_lem_414 P Z h s).1).combinatorics_graph_le_lem_722 F hG).trans ?_
  refine (CoreArithmeticNs3752.log_exp_card_le_lem_6 F _ _ _ (core_arithmetic_eq_lem_11514 (core_arithmetic_eq_lem_10314 H K) Z h s) (v₀ := .o) (by simp [coreArithmeticDef_1360])
    (computable_abs_exists_lem P h) (norm_abs_ne_zero_lem_2 hP) hG).trans (mul_le_mul_of_nonneg_left ?_ (norm_ne_zero_lem_72 F _))
  refine log_exp_le_of_norm_lem_8 _ hG hh hR ?_
  rintro ⟨_ | _, v⟩
  · exact Empty.elim v
  · cases v with
    | o => exact .inl (by simpa [computable_abs_exists_lem, CoreArithmeticNs2198.norm_iff_lem] using hR)
    | coreArithmeticDef_2274 l => exact .inl (hd l)
    | _ => exact .inr rfl

theorem core_arithmetic_le_of_norm_lem_14 {P : CoreArithmeticNs3798 H K'} (hP : (P.coreArithmeticDef_2640 h h).T ≠ 0) (Z : CoreArithmeticNs3798 H K) (hG : 0 < G)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    (IsCoreArithmeticNeZeroPred12 F P Z h s).ex F G ≤ (P.matrixDef_316 K ⊞ Z).ex F h s G * combinatorics_graph_le_lem_538 R G := by
  refine (CoreArithmeticNs3752.combinatorics_graph_le_lem_842 F ((core_arithmetic_eq_lem_10314 H K ⊞ Z).coreArithmeticDef_2640 h s) .o (convexMeasureDef_462 (core_arithmetic_eq_lem_10314 H K) Z h s .o) (computable_abs_exists_lem P h)
    (norm_abs_ne_zero_lem_2 hP) hG).trans (((abs_lt_lem_414 P Z h s).2.combinatorics_graph_le_lem_722 F hG).trans ?_)
  exact (CoreArithmeticNs3752.log_exp_card_le_lem_8 F _ _ _ (core_arithmetic_eq_lem_11514 (P.matrixDef_316 K) Z h s) (v₀ := .o) (by simp [coreArithmeticDef_1360]) H.d
    hG).trans (mul_le_mul_of_nonneg_left (log_exp_le_of_norm_lem_8 _ hG hh hR fun l => .inl (hd l))
      (norm_ne_zero_lem_72 F _))

theorem core_arithmetic_prop_lem_1884 {P : CoreArithmeticNs3798 H K'} {P' : CoreArithmeticNs3798 H K''} (core_arithmetic_eq_lem_15176 : (P.coreArithmeticDef_2640 h h).IsMatrixDetNeZeroPred8 F ≤ (P'.coreArithmeticDef_2640 h h).IsMatrixDetNeZeroPred8 F)
    (Z : CoreArithmeticNs3798 H K) : (IsCoreArithmeticNeZeroPred12 F P Z h s).TensorLiouvilleNs146 (IsCoreArithmeticNeZeroPred12 F P' Z h s) := by
  refine tensor_liouville_prop_lem_224 id (fun _ _ _ e => e _ rfl) (fun _ => rfl) fun x _ => ?_
  have key : ∀ b, (computable_abs_exists_lem P h b).IsMatrixDetNeZeroPred8 F ≤ (computable_abs_exists_lem P' h b).IsMatrixDetNeZeroPred8 F
    | false => le_rfl
    | true => core_arithmetic_eq_lem_15176
  simp only [IsCoreArithmeticNeZeroPred12, CoreArithmeticNs3752.witt_subspace_eq_lem_40, CoreArithmeticNs3752.coreArithmeticDef_2944, CoreArithmeticNs3752.core_arithmetic_mem_lem_676, id]
  refine add_le_add (sum_le_sum fun v _ => add_le_add le_rfl ?_) le_rfl
  split_ifs
  exacts [key _, le_rfl]

theorem core_arithmetic_prop_of_norm_lem {P : CoreArithmeticNs3798 H K'} {P' : CoreArithmeticNs3798 H K''} (hP : (P.coreArithmeticDef_2640 h h).T ≠ 0)
    (core_arithmetic_eq_lem_15176 : P.ex F h h h ≤ P'.ex F h h h) (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : Le F h s G (combinatorics_graph_le_lem_538 R G ^ 2) (P.matrixDef_316 K) (P'.matrixDef_316 K) := by
  have hP' : (P'.coreArithmeticDef_2640 h h).T ≠ 0 := fun e =>
    lt_irrefl 0 (((CoreArithmeticNs3752.exp_lt_lem_30 F h hP).trans_le core_arithmetic_eq_lem_15176).trans_eq (ite_eq_left e : CoreArithmeticNs3752.ex F h _ = 0))
  have hrv : (P.coreArithmeticDef_2640 h h).IsMatrixDetNeZeroPred8 F ≤ (P'.coreArithmeticDef_2640 h h).IsMatrixDetNeZeroPred8 F := by
    rw [CoreArithmeticNs3798.ex, CoreArithmeticNs3798.ex] at core_arithmetic_eq_lem_15176
    simpa [CoreArithmeticNs3752.ex, hP, hP', div_le_div_iff_of_pos_right hh] using core_arithmetic_eq_lem_15176
  intro Z
  calc _ ≤ _ := core_arithmetic_le_of_norm_lem_18 F hP Z hG hh.le hR hd
    _ ≤ _ := mul_le_mul_of_nonneg_right (((core_arithmetic_prop_lem_1884 F hrv Z).combinatorics_graph_le_lem_722 F hG).trans
      (core_arithmetic_le_of_norm_lem_14 F hP' Z hG hh.le hR hd)) (log_exp_card_le_lem_34 R G).le
    _ = _ := by ring

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762.CoreArithmeticNs3798
