module

public import Proofs.CoreArithmetic.CoreArithmeticNs2166CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs3704ClosureCoreArithmeticClosure

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2166
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Ξ v)] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ) (y : V → EuclideanPlaneR2)

private theorem sum_eq_lem_1238 (q : V → Fin m) (v : V) :
    IsSumEqPred34 y (coreArithmeticDef_986 q v, v) = ∑ u, (((q u : ℕ) : ℝ) + 1) • y u := by
  have h (u : V) : (((q u : ℕ) : ℝ) + 1) • y u = ((coreArithmeticDef_986 q v u : ℕ) : ℝ) • y u + if u = v then y u else 0 := by
    unfold coreArithmeticDef_986
    split_ifs <;> simp [add_smul]
  simp [IsSumEqPred34, h, sum_add_distrib]

private def IsSumProdNeZeroPred (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  ∏ t, G t fun v => w (t, v)

private theorem sum_le_lem_1346 (F : Flat) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (hG : ∀ t, G t ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (IsSumProdNeZeroPred G) (IsSumEqPred34 y)) ≤ ∑ t, F.val (core_arithmetic_eq_lem_4396 (G t) y) := by
  let B (t : V → Fin (m + 1)) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ := G t fun v => w (t, v)
  have hB (t) : B t ≠ 0 := by
    obtain ⟨w, hw⟩ := Function.ne_iff.1 (hG t)
    exact Function.ne_iff.2 ⟨fun s => w s.2, hw⟩
  refine (F.tensor_liouville_le_lem_2 (T := sum_eq_lem_390 B) (TensorRestricts.sub' (fun _ a _ => a) fun _ => rfl) _).trans ?_
  rw [F.sum_eq_lem_390 B hB]
  refine sum_le_sum fun t _ => ?_
  refine le_trans (F.tensor_liouville_le_of_prod_lem (fun v => (t, v)) (B t) (G t) (fun _ _ => 1) (fun _ a => a) (by simp [B]) _) ?_
  rw [← F.matrix_linear_prop_lem_16 (core_arithmetic_eq_lem_4396 (G t) y) (∑ u, ((t u : ℕ) : ℝ) • y u)]
  exact (congrArg (fun p => F.val (core_arithmetic_eq_lem_4396 (G t) p)) (funext fun v => add_comm ..)).le

open Classical in
private def kernel (x : ∀ s : WittSubspaceNs64 V m, Ξ s.1.2) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  (∏ s : WittSubspaceNs64 V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a * if ∀ v, w (coreArithmeticDef_986 q v, v) = r q a v then 1 else 0

private theorem core_arithmetic_eq_lem_22012 : CoreArithmeticNs3704.Loc (fun s : WittSubspaceNs64 V m => IsSumEqPred34 y s.1) (IsSumEqPred34 y) (kernel r θ) := by
  classical
  unfold kernel
  refine CoreArithmeticNs3704.Loc.mul (CoreArithmeticNs3704.Loc.sum_prod_mem_of_mvpoly_poly_lem _ fun s _ => CoreArithmeticNs3704.CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := IsSumEqPred34 y s.1) fun x x' w w' hx hw => ?_)
    (CoreArithmeticNs3704.Loc.sum_prod_mem_of_mvpoly_poly_lem _ fun q _ => CoreArithmeticNs3704.CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := ∑ u, (((q u : ℕ) : ℝ) + 1) • y u) fun x x' w w' _ hw => ?_)
  · rw [hx s rfl, hw s.1 rfl]
  · refine sum_congr rfl fun a _ => congrArg _ (if_congr (forall_congr' fun v => ?_) rfl rfl)
    rw [hw (coreArithmeticDef_986 q v, v) (sum_eq_lem_1238 y q v)]

private theorem core_arithmetic_iff_lem_390 (z : (V → Fin m) → A) (x : ∀ s : WittSubspaceNs64 V m, Ξ s.1.2)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : (w = fun s : _ × V => IsCoreArithmeticExistsPred454 r z x s.1 s.2) ↔
      (∀ s : WittSubspaceNs64 V m, w s.1 = x s) ∧ ∀ q v, w (coreArithmeticDef_986 q v, v) = r q (z q) v := by
  constructor
  · rintro rfl
    exact ⟨core_arithmetic_eq_lem_23734 r z x, core_arithmetic_eq_lem_11438 r z x⟩
  · rintro ⟨h1, h2⟩
    funext ⟨t, v⟩
    by_cases ht : ∃ q : V → Fin m, coreArithmeticDef_986 q v = t
    · obtain ⟨q, rfl⟩ := ht
      rw [h2, core_arithmetic_eq_lem_11438]
    · exact (h1 ⟨(t, v), ht⟩).trans (core_arithmetic_eq_lem_23734 r z x ⟨(t, v), ht⟩).symm

private theorem core_arithmetic_eq_lem_24962 (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) :
    absDef_574 r θ G = CoreArithmeticNs3704.coreArithmeticDef_502 (kernel r θ) (IsSumProdNeZeroPred G) := by
  classical
  have hK (x w) : kernel r θ x w =
      ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * if w = fun s : _ × V => IsCoreArithmeticExistsPred454 r z x s.1 s.2 then 1 else 0 := by
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib, mul_left_comm]
    simp only [core_arithmetic_iff_lem_390, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one]
  funext x
  simp only [CoreArithmeticNs3704.coreArithmeticDef_502, hK, sum_mul]
  rw [sum_comm]
  simp [absDef_574, IsSumProdNeZeroPred]

theorem sum_le_lem_88 (F : Flat) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} (h : absDef_574 r θ G ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (absDef_574 r θ G) fun s => IsSumEqPred34 y s.1) ≤ ∑ t, F.val (core_arithmetic_eq_lem_4396 (G t) y) := by
  refine le_trans ?_ (sum_le_lem_1346 y F G (core_arithmetic_ne_zero_lem_130 r θ h))
  rw [core_arithmetic_eq_lem_24962]
  exact CoreArithmeticNs3704.core_arithmetic_le_lem_150 F.toLogPlacedTensorCost (core_arithmetic_eq_lem_22012 r θ y) _

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2166
