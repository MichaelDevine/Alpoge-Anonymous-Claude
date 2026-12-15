module

public import Proofs.CoreArithmetic.CoreArithmeticNs2166CoreArithmeticExistsPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3704ClosureCoreArithmeticClosurePart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2166
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Ξ v)]
  {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ) (y : V → EuclideanPlaneR2)

private theorem sum_eq_lem_1238 (q : V → Fin m) (v : V) :
    IsSumEqPred34 y (coreArithmeticDef_986 q v, v) = ∑ u, (((q u : ℕ) : ℝ) + 1) • y u := by
  have h : ∀ u, ((coreArithmeticDef_986 q v u : ℕ) : ℝ) • y u = (((q u : ℕ) : ℝ) + 1) • y u -
      if u = v then y u else 0 := by
    intro u
    by_cases hu : u = v <;> simp [coreArithmeticDef_986, hu, add_smul]
  simp [IsSumEqPred34, h, sum_sub_distrib]

private def IsSumProdNeZeroPred (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  ∏ t, G t fun v => w (t, v)

private theorem sum_le_lem_1346 (F : Flat) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (hG : ∀ t, G t ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (IsSumProdNeZeroPred G) (IsSumEqPred34 y)) ≤ ∑ t, F.val (core_arithmetic_eq_lem_4396 (G t) y) := by
  have hr : TensorRestricts (IsSumProdNeZeroPred G)
      (sum_eq_lem_390 fun t (z : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) => G t fun v => z (t, v)) :=
    TensorRestricts.sub' (fun _ a _ => a) fun _ => rfl
  refine (F.tensor_liouville_le_lem_2 hr _).trans ?_
  rw [F.toLogPlacedTensorCost.sum_eq_lem_390 _ (fun t e => hG t (funext fun x => by simpa using congrFun e fun s => x s.2))]
  refine sum_le_sum fun t _ =>
    (F.tensor_liouville_le_of_prod_lem (fun v => (t, v)) _ (G t) (fun _ _ => 1) (fun _ a => a) (fun _ => by simp)
      _).trans_eq ?_
  convert F.matrix_linear_prop_lem_16 (core_arithmetic_eq_lem_4396 (G t) y) (∑ u, ((t u : ℕ) : ℝ) • y u) using 3
  funext v
  simp [IsSumEqPred34, add_comm]

open Classical in
private def kernel (x : ∀ s : WittSubspaceNs64 V m, Ξ s.1.2) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) :
    ℚ :=
  (∏ s : WittSubspaceNs64 V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a * if ∀ v, w (coreArithmeticDef_986 q v, v) = r q a v then 1 else 0

private theorem core_arithmetic_eq_lem_22012 :
    CoreArithmeticNs3704.Loc (fun s : WittSubspaceNs64 V m => IsSumEqPred34 y s.1) (IsSumEqPred34 y) (kernel r θ) := by
  classical
  refine (CoreArithmeticNs3704.Loc.mul (CoreArithmeticNs3704.Loc.sum_prod_mem_of_mvpoly_poly_lem univ fun s _ =>
    CoreArithmeticNs3704.CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := IsSumEqPred34 y s.1) ?_) (CoreArithmeticNs3704.Loc.sum_prod_mem_of_mvpoly_poly_lem univ fun q _ =>
    CoreArithmeticNs3704.CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := ∑ u, (((q u : ℕ) : ℝ) + 1) • y u) ?_)).congr fun _ _ => rfl
  · exact fun a a' b b' ha hb => by rw [ha s rfl, hb s.1 rfl]
  · intro a a' b b' _ hb
    have e : ∀ v, b (coreArithmeticDef_986 q v, v) = b' (coreArithmeticDef_986 q v, v) := fun v => hb _ (sum_eq_lem_1238 y q v)
    simp only [e]

private theorem core_arithmetic_iff_lem_390 (z : (V → Fin m) → A) (x : ∀ s : WittSubspaceNs64 V m, Ξ s.1.2)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) :
    (w = fun s : _ × V => IsCoreArithmeticExistsPred454 r z x s.1 s.2) ↔
      (∀ s : WittSubspaceNs64 V m, w s.1 = x s) ∧ ∀ q v, w (coreArithmeticDef_986 q v, v) = r q (z q) v := by
  constructor
  · rintro rfl
    exact ⟨core_arithmetic_eq_lem_23734 r z x, fun q v => core_arithmetic_eq_lem_11438 r z x q v⟩
  · rintro ⟨h1, h2⟩
    funext ⟨t, v⟩
    by_cases h : ∃ q, coreArithmeticDef_986 q v = t
    · obtain ⟨q, rfl⟩ := h
      rw [h2, core_arithmetic_eq_lem_11438]
    · exact (h1 ⟨(t, v), h⟩).trans (core_arithmetic_eq_lem_23734 r z x ⟨(t, v), h⟩).symm

private theorem core_arithmetic_eq_lem_24962 (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) :
    absDef_574 r θ G = CoreArithmeticNs3704.coreArithmeticDef_502 (kernel r θ) (IsSumProdNeZeroPred G) := by
  classical
  funext x
  have hk : ∀ w, kernel r θ x w = ∑ z : (V → Fin m) → A,
      (∏ q, θ q (z q)) * if w = (fun s : _ × V => IsCoreArithmeticExistsPred454 r z x s.1 s.2) then 1 else 0 := by
    intro w
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [prod_mul_distrib, Fintype.prod_boole, core_arithmetic_iff_lem_390]
    split_ifs <;> simp_all
  simp only [CoreArithmeticNs3704.coreArithmeticDef_502, hk, sum_mul, mul_assoc, ite_mul, one_mul, zero_mul, mul_ite,
    mul_zero]
  rw [sum_comm]
  simp [absDef_574, IsSumProdNeZeroPred]

theorem sum_le_lem_88 (F : Flat) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ}
    (h : absDef_574 r θ G ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (absDef_574 r θ G) fun s => IsSumEqPred34 y s.1) ≤ ∑ t, F.val (core_arithmetic_eq_lem_4396 (G t) y) := by
  rw [core_arithmetic_eq_lem_24962]
  exact (CoreArithmeticNs3704.core_arithmetic_le_lem_150 F.toLogPlacedTensorCost (core_arithmetic_eq_lem_22012 r θ y) _).trans
    (sum_le_lem_1346 y F G (core_arithmetic_ne_zero_lem_130 r θ h))

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2166
