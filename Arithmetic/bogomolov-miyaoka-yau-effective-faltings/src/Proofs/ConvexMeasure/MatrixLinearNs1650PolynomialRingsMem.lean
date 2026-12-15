module
public import Proofs.ConvexMeasure.MatrixLinearNs1650CombinatoricsGraphLt
public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasure1434
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellsSumIntegralEq
import Proofs.CoreArithmetic.MatrixLinearNs1650PolyEq2
import Proofs.ConvexMeasure.CombinatoricsGraphNs638WindowsConvexMeasureLe

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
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
  rw [convex_measure_eq_of_zmod_lem_380, Finset.univ_unique, convex_measure_mem_lem_64]

omit [W.IsDense] [DecidableEq σ] in
private theorem convex_measure_eq_of_zmod_lem_578 (γ : ℝ → ℝ≥0) (E : σ → towerBound → ZMod (p ^ n)) (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) :
    S.polynomial_rings_mem_lem_2 γ n E (t • a) = t • S.polynomial_rings_mem_lem_2 γ n E a := by
  rw [convex_measure_eq_of_zmod_lem_380, convex_measure_eq_of_zmod_lem_380, convex_measure_eq_lem_336]
  exact convex_measure_eq_lem_5068 fun α _ => S.core_arithmetic_eq_of_zmod_lem_86 γ t _ _

private theorem combinatorics_graph_eq_lem_6112 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    S.polynomial_rings_mem_lem_2 γ n E (a + b) = S.polynomial_rings_mem_lem_2 γ n E a ⊞₂ S.polynomial_rings_mem_lem_2 γ n E b := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 hE
  have deriv_norm_eventually_lem := (convex_measure_iff_lem_316.1 hE).1
  rw [convex_measure_eq_of_zmod_lem_380, convex_measure_eq_of_zmod_lem_380, convex_measure_eq_of_zmod_lem_380, ← flat.convex_measure_eq_lem_5844 (fun α _ => mem α _ (S.core_arithmetic_eq_lem_3954 hγ (deriv_norm_eventually_lem α) _))
    fun α _ => mem α _ (S.core_arithmetic_eq_lem_3954 hγ (deriv_norm_eventually_lem α) _)]
  exact convex_measure_eq_lem_5068 fun α _ => S.core_arithmetic_eq_lem_24700 hγ (deriv_norm_eventually_lem α) _ _

theorem combinatorics_graph_eq_lem_618 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) (α : σ) (j : Fin n) :
    S.polynomial_rings_mem_lem_2 γ n E (Pi.single (α, j) 1) = S.G γ n (j + 1) (E α) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 hE
  have deriv_norm_eventually_lem := (convex_measure_iff_lem_316.1 hE).1
  rw [convex_measure_eq_of_zmod_lem_380, flat.convex_measure_eq_lem_1656 (Finset.mem_univ α) (mem α _ (S.core_arithmetic_eq_lem_3954 hγ (deriv_norm_eventually_lem α) _)) fun β _ e => by
    rw [← S.complex_analytic_eq_zero_of_diff_lem γ (E β)]
    exact congrArg (S.poly_eq_lem_2 γ n · (E β)) (funext fun k => by simp [e]),
    S.core_arithmetic_eq_lem_2704 hγ (deriv_norm_eventually_lem α) j fun k e => by simp [e], Pi.single_eq_same, one_smul]

private theorem sum_eq_lem_1476 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (hE : MatrixLinearNs1134 fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    tensorLiouvilleDef_126 (S.polynomial_rings_mem_lem_2 γ n E a) (S.polynomial_rings_mem_lem_2 γ' n E b) = ∑ x, ∑ y, (a x : ℝ) * Heights.matrixMatrixDef_4 σ n (primeIntegralPrimeDef p γ γ') x y * b y := by
  obtain ⟨ℒ, flat, mem, -, matrix_linear_eq_zero_lem_1342⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 hE
  have deriv_norm_eventually_lem := (convex_measure_iff_lem_316.1 hE).1
  rw [convex_measure_eq_of_zmod_lem_380, convex_measure_eq_of_zmod_lem_380, flat.sum_mem_lem_946 (fun α _ => mem α _ (S.core_arithmetic_eq_lem_3954 hγ (deriv_norm_eventually_lem α) _))
    fun α _ => mem α _ (S.core_arithmetic_eq_lem_3954 hγ' (deriv_norm_eventually_lem α) _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e =>
    matrix_linear_eq_zero_lem_1342 α β _ _ e.symm (S.core_arithmetic_eq_lem_3954 hγ (deriv_norm_eventually_lem α) _) (S.core_arithmetic_eq_lem_3954 hγ' (deriv_norm_eventually_lem β) _), S.core_arithmetic_prop_of_sum_lem_28 hγ hγ' (deriv_norm_eventually_lem α)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e => by
    simp [Heights.matrixMatrixDef_4, e.symm]]
  simp [Heights.matrixMatrixDef_4]

private theorem convex_measure_eq_lem_280 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    ConvexMeasureConeNs14 (S.polynomial_rings_mem_lem_2 γ n E a) ∧ ConvexMeasureConeNs2 (fun ω α => E α ω) (S.polynomial_rings_mem_lem_2 γ n E a) :=
  let ⟨_, flat, mem, hN, _⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 hE
  hN _ (flat.core_arithmetic_mem_lem_430 fun α _ => mem α _ (S.core_arithmetic_eq_lem_3954 hγ ((convex_measure_iff_lem_316.1 hE).1 α) _))

private theorem convex_measure_eq_lem_164 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    S.polynomial_rings_mem_lem_2 γ n E a = S.polynomial_rings_mem_lem_2 γ n (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 hE
  exact flat.core_arithmetic_eq_lem_23568 (u := fun α => S.poly_eq_lem_2 γ n (fun j => a (α, j)) (E α)) i
    (fun α => mem α _ (S.core_arithmetic_eq_lem_3954 hγ ((convex_measure_iff_lem_316.1 hE).1 α) _)) fun α hα => by
      rw [show (fun j => a (α, j)) = 0 from funext fun j => ha (α, j) hα, complex_analytic_eq_zero_of_diff_lem]

private theorem convex_measure_eq_lem_3516 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.polynomial_rings_mem_lem_2 γ n E a = (S.poly_eq_lem_2 γ n (fun j => a (α, j)) (E α) ⊞₂ S.poly_eq_lem_2 γ n (fun j => a (β, j)) (E β)) ⊞₂
      core_arithmetic_prop_lem_1546 ((Finset.univ.erase α).erase β) fun δ => S.poly_eq_lem_2 γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 hE
  flat.convex_measure_eq_lem_4176 (u := fun δ => S.poly_eq_lem_2 γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.core_arithmetic_eq_lem_3954 hγ ((convex_measure_iff_lem_316.1 hE).1 δ) _)

private theorem convex_measure_eq_of_zmod_lem_318 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) {α β : σ} (e : α ≠ β)
    (u : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (ha : ∀ m, Heights.core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) m ≤ Heights.core_arithmetic_eq_of_matrix_lem_476 (fun j => a (β, j)) m) :
    S.polynomial_rings_mem_lem_2 γ n (Function.update E α fun ω => u * E α ω + χ * E β ω) a = S.polynomial_rings_mem_lem_2 γ n E a := by
  have two := CoreArithmeticNs2898.prime_integral_eq_lem hE e
  rw [S.convex_measure_eq_lem_3516 hγ (CoreArithmeticNs2898.matrix_linear_eq_lem_8256 hE e u χ) e, S.convex_measure_eq_lem_3516 hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, S.core_arithmetic_prop_of_zmod_lem_46 hγ χ ha _ _ (by simpa using CoreArithmeticNs2898.core_arithmetic_eq_lem_11714 two u 0),
    S.core_arithmetic_eq_of_zmod_lem_52 hγ _ u (convex_measure_iff_lem_102.1 two).1]
  refine congrArg _ (convex_measure_eq_lem_5068 fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

private theorem convex_measure_exists_lem_442 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (δ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, ConvexMeasureNs1140 p (δ α i)) ∧
      MatrixLinearExpansionNs Ξ (S.polynomial_rings_mem_lem_2 γ n E a) (core_arithmetic_prop_lem_1546 Finset.univ fun α => convexMeasureDef_818 D n (δ α) (E α)) := by
  have deriv_norm_eventually_lem := (convex_measure_iff_lem_316.1 hE).1
  have hp : 3 ≤ p := le_trans (by norm_num) S.val_fld_5902
  cases n with
  | zero =>
    refine ⟨0, 0, fun _ _ => CoreArithmeticNs2898.integrable_eq_zero_lem, convex_measure_iff_lem_106.2 (convex_measure_eq_lem_5068 fun α _ => ?_)⟩
    rw [convexMeasureDef_818, Finset.univ_eq_empty, convex_measure_eq_zero_lem_830, Finset.range_zero, convex_measure_eq_zero_lem_830]
  | succ m =>
    have one : ∀ α, matrix_linear_prop_of_mvpoly_poly_lem_16 ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => funext fun ω => by
      simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.one_apply]
    have zmod_eq_lem_246 : ∀ α i, zmodZmodDef_18 i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = zmodZmodDef_58 p i ∘ E α := fun α i => by
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀ : zmodZmodDef_58 p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [zmodZmodDef_58]
      have d₁ : zmodZmodDef_58 p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [zmodZmodDef_58, ZMod.val_one]
      funext ω
      simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.one_apply, apply_ite (zmodZmodDef_58 p 0), d₀, d₁]
    choose δ convex_measure_ne_zero_lem_166 sum_ne_zero_of_abs_lem using fun α => S.core_arithmetic_prop_lem_466 hγ (deriv_norm_eventually_lem α) fun j => a (α, j)
    have := artin_galois_eq_lem_7100 hE 1 isUnit_one δ convex_measure_ne_zero_lem_166 (fun α => S.poly_eq_lem_2 γ (m + 1) (fun j => a (α, j)) (E α))
      (fun α => by rw [one]; exact (S.core_arithmetic_prop_lem_2082 hγ _).eqv.polynomial_rings_exists_lem (deriv_norm_eventually_lem α)) (fun α => by rw [one]; exact sum_ne_zero_of_abs_lem α) hp
    simp only [zmod_eq_lem_246] at this
    exact ⟨_, δ, convex_measure_ne_zero_lem_166, this⟩

theorem convex_measure_prop_lem_1496 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    PolynomialRingsNs74 (S.polynomial_rings_mem_lem_2 γ n E a) := by
  obtain ⟨Ξ, δ, hδ, sum_ne_zero_of_abs_lem⟩ := S.convex_measure_exists_lem_442 hγ hE a
  have digits := CoreArithmeticNs2898.combinatorics_graph_lt_lem_636 hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => zmodZmodDef_58 p q.2 ∘ E q.1) digits
  have convex_measure_nonempty_lem_14 := convex_measure_eq_of_zmod_lem_282 D (le_trans (by norm_num) S.val_fld_5902) (E := fun q : σ × Fin n => zmodZmodDef_58 p q.2 ∘ E q.1) digits
    (fun q => δ q.1 q.2) fun q => hδ _ _
  rw [flat.core_arithmetic_eq_lem_576 fun q => mem _ q (hδ _ _)] at convex_measure_nonempty_lem_14
  rw [convex_measure_eq_lem_5068 (u := fun α => convexMeasureDef_818 D n (δ α) (E α)) fun α _ =>
    flat.core_arithmetic_eq_lem_24696 fun i hi => mem _ (α, ⟨i, hi⟩) (hδ α i)] at sum_ne_zero_of_abs_lem
  rwa [PolynomialRingsNs74, sum_ne_zero_of_abs_lem.schemes_curves_eq_lem_2.1, sum_ne_zero_of_abs_lem.schemes_curves_eq_lem_2.2.1]

theorem convex_measure_prop_lem_1608 (hγ : CombinatoricsGraphNs812 p γ) (le : ∀ μ, γ μ ≤ lam) : Heights.ZmodZmodStruct (S.polynomial_rings_mem_lem_2 γ n) (primeIntegralPrimeDef p γ γ) (primeIntegralPrimeDef_2 p γ) lam where
  add _ a b hE := S.combinatorics_graph_eq_lem_6112 hγ hE a b
  smul E t a _ := S.convex_measure_eq_of_zmod_lem_578 γ E t a
  gram _ a b hE := S.sum_eq_lem_1476 hγ hγ hE a b
  sub _ i _ hE ha := S.convex_measure_eq_lem_164 hγ hE i ha
  zmod_eq_lem_226 E a g hE := by
    rw [convex_measure_eq_of_zmod_lem_380, abs_eq_lem_178]
    exact convex_measure_eq_lem_5068 fun α _ => (S.core_arithmetic_prop_lem_2082 hγ _).eqv g _ ((convex_measure_iff_lem_316.1 hE).1 α)
  wittSubspaceDef_454 E a α β u χ e hu hE ha := by
    obtain ⟨u, rfl⟩ := hu
    exact S.convex_measure_eq_of_zmod_lem_318 hγ hE a e u χ ha
  zmod_fld_2 E Z f a hE ind ha := by
    rw [convex_measure_eq_of_zmod_lem_162, convex_measure_eq_of_zmod_lem_162]
    have eqv := (S.core_arithmetic_prop_lem_2082 hγ fun j => a ((), j)).eqv
    exact convex_measure_eq_lem_4232 eqv ((S.sum_eq_lem_508 hγ le _).convex_measure_eq_lem_996 eqv (mul_le_of_le_one_right' ha)) hE ind f
  mod E E' a hE h_exp_le_hyp_114 := by
    rw [convex_measure_eq_of_zmod_lem_162, convex_measure_eq_of_zmod_lem_162]
    simpa using TensorLiouvilleNs16 (S.core_arithmetic_prop_lem_2082 hγ _).eqv (val_iff_lem.1 (S.sum_eq_lem_508 hγ le fun j => a ((), j))) hE h_exp_le_hyp_114
  zmod_fld E Z a hE ind := by
    have mem := S.core_arithmetic_eq_lem_3954 hγ hE fun j => a ((), j)
    have sub := (S.abs_prop_lem_10 hE).2
    have prod := convex_measure_eq_lem_7626 ind (sub _ mem).1 (convex_measure_eq_lem_3042 hE.1) (sub _ (mem.box (S.core_arithmetic_eq_of_zmod_lem E))).1 (sub _ mem).2
      (convex_measure_eq_lem_6708 hE.1) (closed_abs_eq_lem_2 Z).1.zero (convex_measure_eq_lem_6708 ind.2.1)
    rw [Heights.convexMeasureDef_462, one_smul, convex_measure_eq_of_zmod_lem_162, ← S.core_arithmetic_eq_lem_7536 hγ hE]
    refine (congrArg _ (convex_measure_eq_zero_lem_1022 ind).1).trans ?_
    simpa using prod.2.1
  matrix_linear_mem_lem_128 _ _ _ _ := ConvexMeasureNs210.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' :=
    (convex_measure_eq_lem_7626 ind (S.convex_measure_eq_lem_280 hγ hE a).1 (S.convex_measure_eq_lem_280 hγ hE b).1 (S.combinatorics_graph_eq_lem_6112 hγ hE a b ▸ (S.convex_measure_eq_lem_280 hγ hE _).1)
      (S.convex_measure_eq_lem_280 hγ hE a).2 (S.convex_measure_eq_lem_280 hγ hE b).2 hy.2 hy'.2).1
  mean _ a hE := (S.convex_measure_eq_lem_280 hγ hE a).1.integrable_integral_eq_of_tendsto_lem
  tail _ a A hE := by
    obtain ⟨int, bound⟩ := (S.convex_measure_prop_lem_1496 hγ hE a).convex_measure_prop_lem_1822 2
    refine (Heights.CombinatoricsGraphNs638.integral_le_of_integrable_lem_12 _ A int).trans (bound.trans_eq ?_)
    norm_num [Nat.doubleFactorial]

theorem convex_measure_exists_of_abs_lem (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) {x : W.M.F}
    (hx : Cone {y | ∃ α j, j ≤ n ∧ y = S.G γ n j (E α)} x) : ∃ a, x = S.polynomial_rings_mem_lem_2 γ n E a := by
  have zero : 0 = S.polynomial_rings_mem_lem_2 γ n E 0 := (convex_measure_eq_zero_lem_840 fun α _ => S.complex_analytic_eq_zero_of_diff_lem γ (E α)).symm
  induction hx with
  | gen h =>
    obtain ⟨α, _ | j, hj, rfl⟩ := h
    · exact ⟨0, (S.convex_measure_eq_zero_lem_32 hγ ((convex_measure_iff_lem_316.1 hE).1 α)).trans zero⟩
    · exact ⟨_, (S.combinatorics_graph_eq_lem_618 hγ hE α ⟨j, hj⟩).symm⟩
  | zero => exact ⟨0, zero⟩
  | box _ _ ih ih' =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := ih'
    exact ⟨a + b, (S.combinatorics_graph_eq_lem_6112 hγ hE a b).symm⟩
  | smul c _ ih =>
    obtain ⟨a, rfl⟩ := ih
    exact ⟨c • a, (S.convex_measure_eq_of_zmod_lem_578 γ E c a).symm⟩

omit [Fintype σ] in
private theorem convex_measure_le_lem_548 {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) : Heights.matrixMatrixDef_4 σ n κ x y ≤ n * κ := by
  rw [Heights.matrixMatrixDef_4]
  split_ifs
  · have : min (x.2 : ℕ) y.2 + 1 ≤ n := (min_le_left _ _).trans_lt x.2.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hκ
  · positivity

theorem sum_le_lem_552 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (hE : MatrixLinearNs1134 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    dist (S.polynomial_rings_mem_lem_2 γ n E a) (S.polynomial_rings_mem_lem_2 γ' n E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * primeIntegralPrimeDef_4 p γ γ' := by
  have nonneg : 0 ≤ primeIntegralPrimeDef_4 p γ γ' := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have gram : ∀ x y, Heights.matrixMatrixDef_4 σ n (primeIntegralPrimeDef_4 p γ γ') x y =
      Heights.matrixMatrixDef_4 σ n (primeIntegralPrimeDef p γ γ) x y + Heights.matrixMatrixDef_4 σ n (primeIntegralPrimeDef p γ' γ') x y - 2 * Heights.matrixMatrixDef_4 σ n (primeIntegralPrimeDef p γ γ') x y := fun x y => by
    simp only [Heights.matrixMatrixDef_4, convex_measure_eq_lem_7548 hγ.1 hγ'.1]
    split_ifs <;> ring
  calc dist (S.polynomial_rings_mem_lem_2 γ n E a) (S.polynomial_rings_mem_lem_2 γ' n E a) ^ 2
      = ∑ x, ∑ y, (a x : ℝ) * Heights.matrixMatrixDef_4 σ n (primeIntegralPrimeDef_4 p γ γ') x y * a y := by
        rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, S.sum_eq_lem_1476 hγ hγ hE, S.sum_eq_lem_1476 hγ' hγ' hE, S.sum_eq_lem_1476 hγ hγ' hE]
        simp only [gram, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ x, ∑ y, (a x : ℝ) * (n * primeIntegralPrimeDef_4 p γ γ') * a y := by
        gcongr with x _ y _
        exact convex_measure_le_lem_548 nonneg x y
    _ = n * (∑ q, (a q : ℝ)) ^ 2 * primeIntegralPrimeDef_4 p γ γ' := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring

private theorem convex_measure_eq_lem_5276 {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) (𝒥 : ConvexMeasureNs280 W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, MatrixLinearNs1134 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (convexMeasureDef_566 η l) n (j + 1) E)
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (w : σ × Λ × Fin n → ℝ≥0) :
    𝒥.comb E w = core_arithmetic_prop_lem_1546 Finset.univ fun q => w q • S.G (convexMeasureDef_566 η q.2.1) n (q.2.2 + 1) (E q.1) := by
  classical
  obtain ⟨ℒ, flat, mem, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 hE
  have single : ∀ (q : σ × Λ × Fin n) (t : ℝ≥0),
      𝒥.comb E (Pi.single q t) = t • S.G (convexMeasureDef_566 η q.2.1) n (q.2.2 + 1) (E q.1) := fun ⟨α, l, j⟩ t => by
    rw [← h l j _ ((convex_measure_iff_lem_316.1 hE).1 α), show Pi.single (α, l, j) t = t • (Pi.single (α, l, j) 1 : _ → ℝ≥0) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], 𝒥.convex_measure_eq_of_zmod_lem_578 E t _ hE,
      𝒥.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => Pi.single_eq_of_ne
        (fun e => hq ⟨(), (congrArg Prod.fst e).symm⟩) _]
    congr 2
    funext q
    change (Pi.single (α, l, j) 1 : σ × Λ × Fin n → ℝ≥0) (α, q.2) = _
    simp [Pi.single_apply]
  have part : ∀ s : Finset (σ × Λ × Fin n), 𝒥.comb E (∑ q ∈ s, Pi.single q (w q)) =
      core_arithmetic_prop_lem_1546 s fun q => w q • S.G (convexMeasureDef_566 η q.2.1) n (q.2.2 + 1) (E q.1) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using 𝒥.convex_measure_eq_of_zmod_lem_578 E 0 0 hE
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, 𝒥.combinatorics_graph_eq_lem_6112 E _ _ hE, ih, single, convex_measure_eq_lem_5106 flat hq fun q _ =>
        mem q.1 _ (S.witt_prop_of_coeff_lem (measurable_subset_lem (hΛ _ q.2.1.2)) _ _ _)]
  rw [← part, Finset.univ_sum_single]

theorem sum_mem_lem_604 {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) (𝒥 : ConvexMeasureNs280 W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, MatrixLinearNs1134 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (convexMeasureDef_566 η l) n (j + 1) E)
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    Heights.absDef_114 𝒥 E a = S.polynomial_rings_mem_lem_2 (∑ l ∈ Λ, (lo η l).toNNReal • convexMeasureDef_566 η l) n E a := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 hE
  have deriv_norm_eventually_lem := (convex_measure_iff_lem_316.1 hE).1
  have pf : ∀ l : Λ, CombinatoricsGraphNs812 p (convexMeasureDef_566 η l) := fun l => measurable_subset_lem (hΛ l l.2)
  have term : ∀ α (l : Λ) (j : Fin n) (t : ℝ≥0), t • S.G (convexMeasureDef_566 η l) n (j + 1) (E α) ∈ ℒ := fun α l j t =>
    mem α _ (S.witt_prop_of_coeff_lem (pf l) t j _)
  rw [Heights.absDef_114, S.convex_measure_eq_lem_5276 hΛ 𝒥 h hE, flat.core_arithmetic_eq_lem_576 fun q : σ × Λ × Fin n => term q.1 q.2.1 q.2.2 _, polynomial_rings_mem_lem_2]
  refine convex_measure_eq_lem_5068 fun α _ => ?_
  rw [flat.core_arithmetic_eq_lem_576 fun q : Λ × Fin n => term α q.1 q.2 _, flat.core_arithmetic_eq_lem_3778 fun l _ j _ => term α l j _]
  refine convex_measure_eq_lem_5068 fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, S.sum_mem_lem_454 (fun (l : Λ) _ => (pf l).smul _) j.2 (deriv_norm_eventually_lem α), convex_measure_eq_lem_336]
  exact convex_measure_eq_lem_5068 fun l _ => by rw [S.matrix_linear_eq_lem_7334 (pf l) _ j.2 (deriv_norm_eventually_lem α), mul_smul]

end WittSubspaceNs1120
end PlacedTensorLiouville.MatrixLinearNs1650
