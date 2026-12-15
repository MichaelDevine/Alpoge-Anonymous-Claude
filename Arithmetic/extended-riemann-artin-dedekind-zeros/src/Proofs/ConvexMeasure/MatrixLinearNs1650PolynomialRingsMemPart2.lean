module
public import Proofs.ConvexMeasure.MatrixLinearNs1650CombinatoricsGraphLtPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasure1434Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellsSumIntegralEqPart2
import Proofs.CombinatoricsGraph.MatrixLinearNs1650PolyEq2
import Proofs.ConvexMeasure.CombinatoricsGraphNs638WindowsConvexMeasureLePart2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}
namespace WittSubspaceNs1120
variable (S : WittSubspaceNs1120 D)

def polynomial_rings_mem_lem_2 (γ : ℝ → ℝ≥0) (n : ℕ) : Heights.SchemesCurvesNs758 W n := fun E a =>
  core_arithmetic_prop_lem_1546 Finset.univ fun α => core_arithmetic_prop_lem_1546 Finset.univ fun j : Fin n => a (α, j) • S.G γ n (j + 1) (E α)

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]
  {E : σ → towerBound → ZMod (p ^ n)}

omit [W.IsDense] [DecidableEq σ] in
private theorem convex_measure_eq_of_zmod_lem_380 (γ : ℝ → ℝ≥0) (E : σ → towerBound → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    S.polynomial_rings_mem_lem_2 γ n E a = core_arithmetic_prop_lem_1546 Finset.univ fun α => S.poly_eq_lem_2 γ n (fun j => a (α, j)) (E α) := rfl

omit [W.IsDense] in
private theorem convex_measure_eq_of_zmod_lem_162 (γ : ℝ → ℝ≥0) (E : towerBound → ZMod (p ^ n)) (a : Unit × Fin n → ℝ≥0) :
    S.polynomial_rings_mem_lem_2 γ n (fun _ : Unit => E) a = S.poly_eq_lem_2 γ n (fun j => a ((), j)) E := by
  simp [convex_measure_eq_of_zmod_lem_380, core_arithmetic_prop_lem_1546]

omit [W.IsDense] [DecidableEq σ] in
private theorem convex_measure_eq_of_zmod_lem_578 (γ : ℝ → ℝ≥0) (E : σ → towerBound → ZMod (p ^ n)) (t : ℝ≥0)
    (a : σ × Fin n → ℝ≥0) :
    S.polynomial_rings_mem_lem_2 γ n E (t • a) = t • S.polynomial_rings_mem_lem_2 γ n E a := by
  rw [convex_measure_eq_of_zmod_lem_380, convex_measure_eq_of_zmod_lem_380, convex_measure_eq_lem_336]
  exact convex_measure_eq_lem_5068 fun α _ => S.core_arithmetic_eq_of_zmod_lem_86 γ t _ (E α)

private theorem combinatorics_graph_eq_lem_6112 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    S.polynomial_rings_mem_lem_2 γ n E (a + b) = S.polynomial_rings_mem_lem_2 γ n E a ⊞₂ S.polynomial_rings_mem_lem_2 γ n E b := by
  obtain ⟨deriv_norm_eventually_lem, -⟩ := convex_measure_iff_lem_316.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 hE
  rw [convex_measure_eq_of_zmod_lem_380, convex_measure_eq_of_zmod_lem_380, convex_measure_eq_of_zmod_lem_380, ← flat.convex_measure_eq_lem_5844 (fun α _ => mem α _ (S.core_arithmetic_eq_lem_3954 hγ (deriv_norm_eventually_lem α) _))
    fun α _ => mem α _ (S.core_arithmetic_eq_lem_3954 hγ (deriv_norm_eventually_lem α) _)]
  exact convex_measure_eq_lem_5068 fun α _ => S.core_arithmetic_eq_lem_24700 hγ (deriv_norm_eventually_lem α) _ _

theorem combinatorics_graph_eq_lem_618 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) (α : σ) (j : Fin n) :
    S.polynomial_rings_mem_lem_2 γ n E (Pi.single (α, j) 1) = S.G γ n (j + 1) (E α) := by
  have u := (convex_measure_iff_lem_316.1 hE).1
  obtain ⟨ℒ, flat, mem, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 hE
  rw [convex_measure_eq_of_zmod_lem_380,
    flat.convex_measure_eq_lem_1656 (Finset.mem_univ α) (mem α _ (S.core_arithmetic_eq_lem_3954 hγ (u α) _)) fun β _ hβ => ?_,
    S.core_arithmetic_eq_lem_2704 hγ (u α) j fun j' hj' => by simp [hj'], Pi.single_eq_same, one_smul]
  simpa [hβ, Pi.zero_def] using S.complex_analytic_eq_zero_of_diff_lem γ (E β)

private theorem sum_eq_lem_1476 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (a b : σ × Fin n → ℝ≥0) : tensorLiouvilleDef_126 (S.polynomial_rings_mem_lem_2 γ n E a) (S.polynomial_rings_mem_lem_2 γ' n E b) =
      ∑ x, ∑ y, (a x : ℝ) * Heights.matrixMatrixDef_4 σ n (primeIntegralPrimeDef p γ γ') x y * b y := by
  obtain ⟨deriv_norm_eventually_lem, -⟩ := convex_measure_iff_lem_316.1 hE
  obtain ⟨ℒ, flat, mem, -, matrix_linear_eq_zero_lem_1342⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 hE
  rw [convex_measure_eq_of_zmod_lem_380, convex_measure_eq_of_zmod_lem_380, flat.sum_mem_lem_946 (fun α _ => mem α _ (S.core_arithmetic_eq_lem_3954 hγ (deriv_norm_eventually_lem α) _))
    (fun α _ => mem α _ (S.core_arithmetic_eq_lem_3954 hγ' (deriv_norm_eventually_lem α) _))]
  simp only [Fintype.sum_prod_type, Heights.matrixMatrixDef_4]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases e : α = β
  · subst e
    rw [S.core_arithmetic_prop_of_sum_lem_28 hγ hγ' (deriv_norm_eventually_lem α)]
    simp
  · rw [matrix_linear_eq_zero_lem_1342 α β _ _ e (S.core_arithmetic_eq_lem_3954 hγ (deriv_norm_eventually_lem α) _) (S.core_arithmetic_eq_lem_3954 hγ' (deriv_norm_eventually_lem β) _)]
    simp [e]

private theorem convex_measure_eq_lem_280 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    ConvexMeasureConeNs14 (S.polynomial_rings_mem_lem_2 γ n E a) ∧ ConvexMeasureConeNs2 (fun ω α => E α ω) (S.polynomial_rings_mem_lem_2 γ n E a) := by
  obtain ⟨deriv_norm_eventually_lem, -⟩ := convex_measure_iff_lem_316.1 hE
  obtain ⟨ℒ, flat, mem, hN, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 hE
  exact hN _ (flat.core_arithmetic_mem_lem_430 fun α _ => mem α _ (S.core_arithmetic_eq_lem_3954 hγ (deriv_norm_eventually_lem α) _))

private theorem convex_measure_eq_lem_164 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) {τ : Type} [Fintype τ]
    (i : τ ↪ σ)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    S.polynomial_rings_mem_lem_2 γ n E a = S.polynomial_rings_mem_lem_2 γ n (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨deriv_norm_eventually_lem, -⟩ := convex_measure_iff_lem_316.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 hE
  refine flat.core_arithmetic_eq_lem_23568 i (fun α => mem α _ (S.core_arithmetic_eq_lem_3954 hγ (deriv_norm_eventually_lem α) _)) fun α hα => ?_
  exact (congrArg (S.poly_eq_lem_2 γ n · (E α)) (funext fun j => ha (α, j) hα)).trans (S.complex_analytic_eq_zero_of_diff_lem γ (E α))

private theorem convex_measure_eq_lem_3516 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) {α β : σ} (e : α ≠ β)
    (a : σ × Fin n → ℝ≥0) : S.polynomial_rings_mem_lem_2 γ n E a =
      (S.poly_eq_lem_2 γ n (fun j => a (α, j)) (E α) ⊞₂ S.poly_eq_lem_2 γ n (fun j => a (β, j)) (E β)) ⊞₂
      core_arithmetic_prop_lem_1546 ((Finset.univ.erase α).erase β) fun δ => S.poly_eq_lem_2 γ n (fun j => a (δ, j)) (E δ) := by
  obtain ⟨deriv_norm_eventually_lem, -⟩ := convex_measure_iff_lem_316.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 hE
  exact flat.convex_measure_eq_lem_4176 e fun α => mem α _ (S.core_arithmetic_eq_lem_3954 hγ (deriv_norm_eventually_lem α) _)

private theorem convex_measure_eq_of_zmod_lem_318 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0)
    {α β : σ} (e : α ≠ β)
    (u : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (ha : ∀ m, Heights.core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) m ≤ Heights.core_arithmetic_eq_of_matrix_lem_476 (fun j => a (β, j)) m) :
    S.polynomial_rings_mem_lem_2 γ n (Function.update E α fun ω => u * E α ω + χ * E β ω) a = S.polynomial_rings_mem_lem_2 γ n E a := by
  have two := CoreArithmeticNs2898.prime_integral_eq_lem hE e
  rw [S.convex_measure_eq_lem_3516 hγ (CoreArithmeticNs2898.matrix_linear_eq_lem_8256 hE e u χ) e, S.convex_measure_eq_lem_3516 hγ hE e, Function.update_self,
    Function.update_of_ne e.symm]
  have hu : (fun ω => (u : ZMod (p ^ n)) * E α ω + χ * E β ω) =
      fun ω => (u : ZMod (p ^ n)) * (E α ω + (u⁻¹ : (ZMod (p ^ n))ˣ) * χ * E β ω) := by
    funext ω
    rw [mul_add, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hu, S.core_arithmetic_eq_of_zmod_lem_52 hγ _ u (convex_measure_iff_lem_102.1 (CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 two _)).1,
    S.core_arithmetic_prop_of_zmod_lem_46 hγ _ ha _ _ two]
  congr 1
  exact convex_measure_eq_lem_5068 fun δ hδ => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

private theorem convex_measure_exists_lem_442 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (δ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, ConvexMeasureNs1140 p (δ α i)) ∧
      MatrixLinearExpansionNs Ξ (S.polynomial_rings_mem_lem_2 γ n E a) (core_arithmetic_prop_lem_1546 Finset.univ fun α => convexMeasureDef_818 D n (δ α) (E α)) := by
  have deriv_norm_eventually_lem := (convex_measure_iff_lem_316.1 hE).1
  rcases n with _ | m
  · refine ⟨0, 0, fun _ _ => CoreArithmeticNs2898.integrable_eq_zero_lem, convex_measure_iff_lem_106.2 ?_⟩
    rw [convex_measure_eq_of_zmod_lem_380]
    refine convex_measure_eq_lem_5068 fun α _ => ?_
    simp [poly_eq_lem_2, convexMeasureDef_818]
  · have row : ∀ α, matrix_linear_prop_of_mvpoly_poly_lem_16 ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => by
      funext ω
      simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.one_apply]
    have h_step_hyp_21856 : ∀ α i, zmodZmodDef_18 i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = zmodZmodDef_58 p i ∘ E α := by
      intro α i
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by have := S.val_fld_5902; omega)⟩
      have zero : zmodZmodDef_58 p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [zmodZmodDef_58]
      have one : zmodZmodDef_58 p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [zmodZmodDef_58, ZMod.val_one]
      funext ω
      simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.one_apply, apply_ite (zmodZmodDef_58 p 0), zero, one]
    choose δ convex_measure_ne_zero_lem_166 sum_ne_zero_of_abs_lem using fun α => S.core_arithmetic_prop_lem_466 hγ (deriv_norm_eventually_lem α) fun j => a (α, j)
    have h := artin_galois_eq_lem_7100 hE 1 isUnit_one δ convex_measure_ne_zero_lem_166 (fun α => S.poly_eq_lem_2 γ (m + 1) (fun j => a (α, j)) (E α))
      (fun α => by rw [row]; exact (S.core_arithmetic_prop_lem_2082 hγ _).eqv.polynomial_rings_exists_lem (deriv_norm_eventually_lem α))
      (fun α => by rw [row]; exact sum_ne_zero_of_abs_lem α) (by have := S.val_fld_5902; omega)
    simp only [h_step_hyp_21856] at h
    exact ⟨_, δ, convex_measure_ne_zero_lem_166, h⟩

theorem convex_measure_prop_lem_1496 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    PolynomialRingsNs74 (S.polynomial_rings_mem_lem_2 γ n E a) := by
  obtain ⟨Ξ, δ, hδ, sum_ne_zero_of_abs_lem⟩ := S.convex_measure_exists_lem_442 hγ hE a
  have digits := CoreArithmeticNs2898.combinatorics_graph_lt_lem_636 hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => zmodZmodDef_58 p q.2 ∘ E q.1) digits
  have sum : (core_arithmetic_prop_lem_1546 Finset.univ fun α => convexMeasureDef_818 D n (δ α) (E α)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun q : σ × Fin n => D.zmod_eq_of_measurable_lem_2 (δ q.1 q.2) (zmodZmodDef_58 p q.2 ∘ E q.1) := by
    rw [flat.core_arithmetic_eq_lem_576 fun q => mem _ q (hδ _ _)]
    exact convex_measure_eq_lem_5068 fun α _ => flat.core_arithmetic_eq_lem_24696 fun i hi => mem _ (α, ⟨i, hi⟩) (hδ α i)
  rw [sum] at sum_ne_zero_of_abs_lem
  rw [PolynomialRingsNs74, sum_ne_zero_of_abs_lem.schemes_curves_eq_lem_2.1, sum_ne_zero_of_abs_lem.schemes_curves_eq_lem_2.2.1]
  exact convex_measure_eq_of_zmod_lem_282 D (by have := S.val_fld_5902; omega) digits (fun q => δ q.1 q.2) fun q => hδ _ _

theorem convex_measure_prop_lem_1608 (hγ : CombinatoricsGraphNs812 p γ) (le : ∀ μ, γ μ ≤ lam) :
    Heights.ZmodZmodStruct (S.polynomial_rings_mem_lem_2 γ n) (primeIntegralPrimeDef p γ γ) (primeIntegralPrimeDef_2 p γ) lam where
  add E a b hE := S.combinatorics_graph_eq_lem_6112 hγ hE a b
  smul E t a _ := S.convex_measure_eq_of_zmod_lem_578 γ E t a
  gram E a b hE := S.sum_eq_lem_1476 hγ hγ hE a b
  sub E i a hE ha := S.convex_measure_eq_lem_164 hγ hE i ha
  zmod_eq_lem_226 E a g hE := by
    rw [convex_measure_eq_of_zmod_lem_380, convex_measure_eq_of_zmod_lem_380, abs_eq_lem_178]
    refine convex_measure_eq_lem_5068 fun α _ => ?_
    exact (S.core_arithmetic_prop_lem_2082 hγ _).eqv g _ ((convex_measure_iff_lem_316.1 hE).1 α)
  wittSubspaceDef_454 E a α β u χ e hu hE ha := S.convex_measure_eq_of_zmod_lem_318 hγ hE a e hu.unit χ ha
  zmod_fld_2 E Z f a hE ind ha := by
    have eqv := (S.core_arithmetic_prop_lem_2082 hγ fun j => a ((), j)).eqv
    have bound := (S.sum_eq_lem_508 hγ le fun j => a ((), j)).convex_measure_eq_lem_996 eqv (mul_le_of_le_one_right' ha)
    rw [convex_measure_eq_of_zmod_lem_162, convex_measure_eq_of_zmod_lem_162]
    exact convex_measure_eq_lem_4232 eqv bound hE ind f
  mod E E' a hE h_exp_le_hyp_114 := by
    have h := TensorLiouvilleNs16 (S.core_arithmetic_prop_lem_2082 hγ fun j => a ((), j)).eqv
      (val_iff_lem.1 (S.sum_eq_lem_508 hγ le fun j => a ((), j))) hE h_exp_le_hyp_114
    rw [convex_measure_eq_of_zmod_lem_162, convex_measure_eq_of_zmod_lem_162]
    simpa using h
  zmod_fld E Z a hE ind := by
    have hx := S.core_arithmetic_eq_lem_3954 hγ hE fun j => a ((), j)
    have cone := (S.abs_prop_lem_10 hE).2
    have h := convex_measure_eq_lem_7626 ind (cone _ hx).1 (convex_measure_eq_lem_3042 hE.1) (cone _ (hx.box (S.core_arithmetic_eq_of_zmod_lem E))).1
      (cone _ hx).2
      (convex_measure_eq_lem_6708 hE.1) (closed_abs_eq_lem_2 Z).1.zero (convex_measure_eq_lem_6708 ind.2.1)
    rw [Heights.convexMeasureDef_462, one_smul, convex_measure_eq_of_zmod_lem_162, ← S.core_arithmetic_eq_lem_7536 hγ hE]
    simp [← (convex_measure_eq_zero_lem_1022 ind).1] at h
    exact h.2.1
  matrix_linear_mem_lem_128 _ _ _ _ := ConvexMeasureNs210.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod E Z a b y y' hE ind hy hy' := by
    obtain ⟨sum_le_lem_288, fa⟩ := S.convex_measure_eq_lem_280 hγ hE a
    obtain ⟨nb, fb⟩ := S.convex_measure_eq_lem_280 hγ hE b
    have matrixDef_160 := S.combinatorics_graph_eq_lem_6112 hγ hE a b ▸ (S.convex_measure_eq_lem_280 hγ hE (a + b)).1
    exact (convex_measure_eq_lem_7626 ind sum_le_lem_288 nb matrixDef_160 fa fb hy.2 hy'.2).1
  mean E a hE := (S.convex_measure_eq_lem_280 hγ hE a).1.integrable_integral_eq_of_tendsto_lem
  tail E a A hE := by
    obtain ⟨int, bound⟩ := (S.convex_measure_prop_lem_1496 hγ hE a).convex_measure_prop_lem_1822 2
    refine (Heights.CombinatoricsGraphNs638.integral_le_of_integrable_lem_12 _ A int).trans (bound.trans_eq ?_)
    norm_num [Nat.doubleFactorial]

theorem convex_measure_exists_of_abs_lem (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) {x : W.M.F}
    (hx : Cone {y | ∃ α j, j ≤ n ∧ y = S.G γ n j (E α)} x) : ∃ a, x = S.polynomial_rings_mem_lem_2 γ n E a := by
  have zero : S.polynomial_rings_mem_lem_2 γ n E 0 = 0 := by simpa using S.convex_measure_eq_of_zmod_lem_578 γ E 0 0
  induction hx with
  | gen h =>
    obtain ⟨α, j, hj, rfl⟩ := h
    rcases j with _ | k
    · exact ⟨0, by rw [S.convex_measure_eq_zero_lem_32 hγ ((convex_measure_iff_lem_316.1 hE).1 α), zero]⟩
    · exact ⟨Pi.single (α, ⟨k, hj⟩) 1, (S.combinatorics_graph_eq_lem_618 hγ hE α ⟨k, hj⟩).symm⟩
  | zero => exact ⟨0, zero.symm⟩
  | box _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (S.combinatorics_graph_eq_lem_6112 hγ hE a b).symm⟩
  | smul c _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨c • a, (S.convex_measure_eq_of_zmod_lem_578 γ E c a).symm⟩

omit [Fintype σ] in
private theorem convex_measure_le_lem_548 {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    Heights.matrixMatrixDef_4 σ n κ x y ≤ n * κ := by
  have := x.2.isLt
  unfold Heights.matrixMatrixDef_4
  split_ifs
  · exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by omega)) hκ
  · positivity

theorem sum_le_lem_552 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (hE : MatrixLinearNs1134 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    dist (S.polynomial_rings_mem_lem_2 γ n E a) (S.polynomial_rings_mem_lem_2 γ' n E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * primeIntegralPrimeDef_4 p γ γ' := by
  have hd : 0 ≤ primeIntegralPrimeDef_4 p γ γ' := MeasureTheory.integral_nonneg fun μ => sq_nonneg _
  have key : ∀ x y, Heights.matrixMatrixDef_4 σ n (primeIntegralPrimeDef_4 p γ γ') x y = Heights.matrixMatrixDef_4 σ n (primeIntegralPrimeDef p γ γ) x y +
      Heights.matrixMatrixDef_4 σ n (primeIntegralPrimeDef p γ' γ') x y - 2 * Heights.matrixMatrixDef_4 σ n (primeIntegralPrimeDef p γ γ') x y := by
    intro x y
    rw [convex_measure_eq_lem_7548 hγ.1 hγ'.1]
    unfold Heights.matrixMatrixDef_4
    split_ifs <;> ring
  rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, S.sum_eq_lem_1476 hγ hγ hE, S.sum_eq_lem_1476 hγ' hγ' hE,
    S.sum_eq_lem_1476 hγ hγ' hE, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (convex_measure_le_lem_548 hd x y) (a x).coe_nonneg)
    (a y).coe_nonneg
  rw [key] at h
  linarith

private theorem convex_measure_eq_lem_5276 {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) (𝒥 : ConvexMeasureNs280 W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, MatrixLinearNs1134 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (convexMeasureDef_566 η l) n (j + 1) E)
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (w : σ × Λ × Fin n → ℝ≥0) :
    𝒥.comb E w = core_arithmetic_prop_lem_1546 Finset.univ fun q => w q • S.G (convexMeasureDef_566 η q.2.1) n (q.2.2 + 1) (E q.1) := by
  obtain ⟨deriv_norm_eventually_lem, -⟩ := convex_measure_iff_lem_316.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 hE
  have hG : ∀ q : σ × Λ × Fin n, w q • S.G (convexMeasureDef_566 η q.2.1) n (q.2.2 + 1) (E q.1) ∈ ℒ := fun q =>
    mem q.1 _ (.smul _ (S.zmod_eq_lem_256 (measurable_subset_lem (hΛ _ q.2.1.2)) q.2.2.2 _))
  have one : ∀ q : σ × Λ × Fin n,
      𝒥.comb E (Pi.single q 1) = S.G (convexMeasureDef_566 η q.2.1) n (q.2.2 + 1) (E q.1) := by
    intro q
    rw [𝒥.sub E ⟨fun _ : Unit => q.1, fun _ _ _ => rfl⟩ _ hE fun r hr => ?_]
    · convert h q.2.1 q.2.2 (E q.1) (deriv_norm_eventually_lem q.1) using 2
      all_goals first
        | rfl
        | funext r
          simp only [Pi.single_apply, Prod.ext_iff]
          exact if_congr ⟨And.right, fun h => ⟨rfl, h⟩⟩ rfl rfl
    · have : r.1 ≠ q.1 := fun e => hr ⟨(), e.symm⟩
      simp [Prod.ext_iff, this]
  have part : ∀ s : Finset (σ × Λ × Fin n), 𝒥.comb E (∑ q ∈ s, w q • Pi.single q 1) =
      core_arithmetic_prop_lem_1546 s fun q => w q • S.G (convexMeasureDef_566 η q.2.1) n (q.2.2 + 1) (E q.1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using 𝒥.convex_measure_eq_of_zmod_lem_578 E 0 0 hE
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, 𝒥.combinatorics_graph_eq_lem_6112 E _ _ hE, 𝒥.convex_measure_eq_of_zmod_lem_578 E _ _ hE, one, ih,
        convex_measure_eq_lem_5106 flat hq fun r _ => hG r]
  rw [← part]
  congr 1
  funext r
  simp [Finset.sum_apply, Pi.single_apply]

theorem sum_mem_lem_604 {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) (𝒥 : ConvexMeasureNs280 W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, MatrixLinearNs1134 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (convexMeasureDef_566 η l) n (j + 1) E)
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    Heights.absDef_114 𝒥 E a = S.polynomial_rings_mem_lem_2 (∑ l ∈ Λ, (lo η l).toNNReal • convexMeasureDef_566 η l) n E a := by
  obtain ⟨deriv_norm_eventually_lem, -⟩ := convex_measure_iff_lem_316.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 hE
  have m : ∀ α (l : Λ) (j : Fin n) (c : ℝ≥0), c • S.G (convexMeasureDef_566 η l) n (j + 1) (E α) ∈ ℒ :=
    fun α l j c => mem α _ (.smul c (S.zmod_eq_lem_256 (measurable_subset_lem (hΛ _ l.2)) j.2 _))
  have steps : ∀ α (j : Fin n), S.G (∑ l : Λ, (lo η l).toNNReal • convexMeasureDef_566 η l) n (j + 1) (E α) =
      core_arithmetic_prop_lem_1546 Finset.univ fun l : Λ => (lo η l).toNNReal • S.G (convexMeasureDef_566 η l) n (j + 1) (E α) := by
    intro α j
    rw [S.sum_mem_lem_454 (fun l _ => (measurable_subset_lem (hΛ _ l.2)).smul _) j.2 (deriv_norm_eventually_lem α)]
    exact convex_measure_eq_lem_5068 fun l _ => S.matrix_linear_eq_lem_7334 (measurable_subset_lem (hΛ _ l.2)) _ j.2 (deriv_norm_eventually_lem α)
  rw [← Finset.sum_coe_sort Λ, Heights.absDef_114, S.convex_measure_eq_lem_5276 hΛ 𝒥 h hE, convex_measure_eq_of_zmod_lem_380,
    flat.core_arithmetic_eq_lem_576 fun q => m _ _ _ _]
  refine convex_measure_eq_lem_5068 fun α _ => ?_
  rw [flat.core_arithmetic_eq_lem_576 fun q => m _ _ _ _, poly_eq_lem_2, flat.core_arithmetic_eq_lem_3778 fun l _ j _ => m _ _ _ _]
  refine convex_measure_eq_lem_5068 fun j _ => ?_
  rw [steps, convex_measure_eq_lem_336]
  exact convex_measure_eq_lem_5068 fun l _ => mul_smul _ _ _

end WittSubspaceNs1120
end PlacedTensorLiouville.MatrixLinearNs1650
