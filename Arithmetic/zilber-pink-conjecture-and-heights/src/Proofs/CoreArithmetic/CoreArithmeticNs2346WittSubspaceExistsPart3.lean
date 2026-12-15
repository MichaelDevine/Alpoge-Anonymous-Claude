module
public import Proofs.CoreArithmetic.MatrixLinearNs1650Zmod2Part2
import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370MeasurableEq40

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs2346
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {γ γ' : ℝ → ℝ≥0}

theorem witt_subspace_exists_lem_6 (h : CombinatoricsGraphNs812 p γ) : ∃ lam : ℝ≥0, ∀ μ, γ μ ≤ lam := by
  obtain ⟨lam, val_fld_4140⟩ := h.1.core_arithmetic_prop_of_computable_lem
  refine ⟨lam, fun μ => ?_⟩
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · exact val_fld_4140 μ ⟨by linarith [hμ.1], hμ.2.trans_le (half_le_self (by positivity))⟩
  · simp [h.2 μ hμ]

theorem sum_mem_lem_1224 {Γ Δ σ : Type} [Fintype Γ] [AddCommGroup Γ] {x : (towerBound → Γ) → W.M.F}
    {Z : towerBound → Δ} {y : W.M.F} {s : Finset σ} {f : σ → Δ → Γ}
    (h : ∀ l ∈ s, ConvexMeasureNs250 0 x Z (f l) y) : ConvexMeasureNs250 0 x Z (fun z => ∑ l ∈ s, f l z) y := by
  classical
  induction s using Finset.induction_on with
  | empty => intro E _ _; simp
  | insert a s ha ih =>
    intro E hE hi
    obtain ⟨h_exp_le_hyp_114, hi'⟩ := CoreArithmeticNs3634.shift hE hi (f a)
    simp only [Finset.sum_insert ha, ← add_assoc]
    rw [dist_le_zero.1 (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)) _ h_exp_le_hyp_114 hi'),
      dist_le_zero.1 (h a (Finset.mem_insert_self a s) E hE hi), dist_self]

variable (S : WittSubspaceNs1120 D) [W.IsDense] {n i : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
  {Z : σ → towerBound → ZMod (p ^ n)} {j j' : σ → ℕ}

omit [W.IsDense] in
theorem zmod_eq_lem_256 (hγ : CombinatoricsGraphNs812 p γ) (hi : i ≤ n) (E : towerBound → ZMod (p ^ n)) :
    Cone (S.complex_analytic_eq_lem_98 n E) (S.G γ n i E) := .gen (Or.inl ⟨γ, i, hγ, hi, rfl⟩)
omit [W.IsDense] in
theorem sum_eq_of_zmod_lem_4 (E : towerBound → ZMod (p ^ n)) : Cone (S.complex_analytic_eq_lem_98 n E) (IsMvpolyPolyIdealEqZeroPred12 W E) := .gen (Or.inr (Or.inr rfl))

variable (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω l => Z l ω)
include IsConvexMeasureExistsPred82

theorem sum_eq_lem_1164 {x y : σ → W.M.F} (hx : ∀ l, Cone (S.complex_analytic_eq_lem_98 n (Z l)) (x l))
    (hy : ∀ l, Cone (S.complex_analytic_eq_lem_98 n (Z l)) (y l)) :
    tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ y) = ∑ l, tensorLiouvilleDef_126 (x l) (y l) := by
  obtain ⟨K, hK, mem, -, matrix_linear_eq_zero_lem_1342⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 IsConvexMeasureExistsPred82
  rw [hK.sum_mem_lem_946 (fun l _ => mem l _ (hx l)) fun l _ => mem l _ (hy l)]
  exact Finset.sum_congr rfl fun l _ =>
    Finset.sum_eq_single l (fun k _ hk => matrix_linear_eq_zero_lem_1342 l k _ _ (Ne.symm hk) (hx l) (hy k)) (by simp)

theorem sum_eq_lem_2248 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (hj : ∀ l, j l ≤ n) (hj' : ∀ l, j' l ≤ n) :
    tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun l => S.G γ n (j l) (Z l))
             (core_arithmetic_prop_lem_1546 Finset.univ fun l => S.G γ' n (j' l) (Z l)) =
      primeIntegralPrimeDef p γ γ' * ∑ l, ((min (j l) (j' l) : ℕ) : ℝ) := by
  rw [sum_eq_lem_1164 S IsConvexMeasureExistsPred82 (fun l => zmod_eq_lem_256 S hγ (hj l) _) (fun l => zmod_eq_lem_256 S hγ' (hj' l) _),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [S.gram γ γ' n _ _ _ hγ hγ' (hj l) (hj' l) ((convex_measure_iff_lem_316.1 IsConvexMeasureExistsPred82).1 l), mul_comm]

theorem sum_eq_lem_1240 (hγ : CombinatoricsGraphNs812 p γ) (hj : ∀ l, j l ≤ n) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W fun ω l => Z l ω) (core_arithmetic_prop_lem_1546 Finset.univ fun l => S.G γ n (j l) (Z l)) =
      primeIntegralPrimeDef_2 p γ * ∑ l, (j l : ℝ) := by
  rw [convex_measure_eq_lem_6542 IsConvexMeasureExistsPred82 Finset.univ (by simp [funext_iff]),
    sum_eq_lem_1164 S IsConvexMeasureExistsPred82 (fun l => sum_eq_of_zmod_lem_4 S _) (fun l => zmod_eq_lem_256 S hγ (hj l) _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [S.convex_measure_eq_lem_2468 hγ (hj l) ((convex_measure_iff_lem_316.1 IsConvexMeasureExistsPred82).1 l), mul_comm]

theorem core_arithmetic_eq_lem_2962 (hγ : CombinatoricsGraphNs812 p γ) (hj : ∀ l, j l ≤ n) :
    ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 Finset.univ fun l => S.G γ n (j l) (Z l)) ∧
      ConvexMeasureConeNs2 (fun ω l => Z l ω) (core_arithmetic_prop_lem_1546 Finset.univ fun l => S.G γ n (j l) (Z l)) := by
  obtain ⟨K, hK, mem, hN, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 IsConvexMeasureExistsPred82
  exact hN _ (hK.core_arithmetic_mem_lem_430 fun l _ => mem l _ (zmod_eq_lem_256 S hγ (hj l) _))

theorem core_arithmetic_eq_lem_4688 (hγ : CombinatoricsGraphNs812 p γ) (hj : ∀ l, j l ≤ n) {τ : Type} [Fintype τ] (e : τ ↪ σ)
    (h0 : ∀ l ∉ Set.range e, j l = 0) : (core_arithmetic_prop_lem_1546 Finset.univ fun l => S.G γ n (j l) (Z l)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun k => S.G γ n (j (e k)) (Z (e k)) := by
  obtain ⟨K, hK, mem, -, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 IsConvexMeasureExistsPred82
  exact hK.core_arithmetic_eq_lem_23568 e (fun l => mem l _ (zmod_eq_lem_256 S hγ (hj l) _)) fun l hl => by
    rw [h0 l hl, S.convex_measure_eq_zero_lem_32 hγ ((convex_measure_iff_lem_316.1 IsConvexMeasureExistsPred82).1 l)]

theorem core_arithmetic_eq_of_zmod_lem_102 (hγ : CombinatoricsGraphNs812 p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) (l : σ) {c : ZMod (p ^ n)}
    (hc : (p : ZMod (p ^ n)) ^ (i - j l) ∣ c) : ConvexMeasureNs250 0 (S.G γ n i) (fun ω l => Z l ω)
      (fun z => c * z l) (core_arithmetic_prop_lem_1546 Finset.univ fun k => S.G γ n (j k) (Z k)) := by
  obtain ⟨χ, rfl⟩ := hc
  have hu := (convex_measure_iff_lem_316.1 IsConvexMeasureExistsPred82).1
  obtain ⟨K, hK, mem, hN, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 IsConvexMeasureExistsPred82
  have hs := fun k => mem k _ (zmod_eq_lem_256 S hγ (hj k) _)
  have of : IsConvexMeasureEqPred184 (Z l) fun ω l => Z l ω := fun _ _ h => congrFun h l
  rw [← Finset.insert_erase (Finset.mem_univ l),
    convex_measure_eq_lem_5106 hK (Finset.notMem_erase l _) fun k _ => hs k]
  refine ConvexMeasureNs250.box (S.convex_measure_le_lem_3974 hγ hi) (((S.convex_measure_le_lem_3974 hγ (hj l)).eqv.polynomial_rings_exists_lem (hu l)).mono of)
    (hN _ (hK.core_arithmetic_mem_lem_430 fun k _ => hs k)).2 fun E hE hi' => ?_
  dsimp only
  rw [S.zmod_prop_lem_66 hγ hi (hj l) (by omega : i ≤ j l + (i - j l)) χ E (Z l)
    (convex_measure_iff_lem_102.2 ⟨hE, hu l, hi'.mono (CoreArithmeticNs3634.core_arithmetic_eq_lem_17244 E) of⟩), dist_self]

theorem sum_le_of_zmod_lem_28 (hγ : CombinatoricsGraphNs812 p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) {c : σ → ZMod (p ^ n)}
    (hc : ∀ l, (p : ZMod (p ^ n)) ^ (i - j l) ∣ c l) (hA : MatrixLinearNs1134 fun ω => ∑ l, c l * Z l ω) :
    i * primeIntegralPrimeDef p γ γ ≤ tensorLiouvilleDef_126 (S.G γ n i fun ω => ∑ l, c l * Z l ω)
      (core_arithmetic_prop_lem_1546 Finset.univ fun l => S.G γ n (j l) (Z l)) := by
  obtain ⟨lam, val_fld_4140⟩ := witt_subspace_exists_lem_6 hγ
  have h := convex_measure_le_lem_2224 (S.convex_measure_le_lem_3974 hγ hi) (S.convex_measure_eq_lem_6666 hγ val_fld_4140 hi) IsConvexMeasureExistsPred82.1
    (f := fun z => ∑ l, c l * z l) hA (core_arithmetic_eq_lem_2962 S IsConvexMeasureExistsPred82 hγ hj).2
    (sum_mem_lem_1224 fun l _ => core_arithmetic_eq_of_zmod_lem_102 S IsConvexMeasureExistsPred82 hγ hj hi l (hc l))
  have sq := S.gram γ γ n i i _ hγ hγ hi hi hA
  rw [min_self, convex_measure_eq_zero_lem_266] at sq
  rw [zero_mul, sub_zero] at h
  rw [← sq]
  exact h

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs2346
