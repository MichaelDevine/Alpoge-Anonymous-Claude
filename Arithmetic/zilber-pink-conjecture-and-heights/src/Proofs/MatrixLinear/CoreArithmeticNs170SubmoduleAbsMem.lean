import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinear1608
import Proofs.MatrixLinear.LMatrixLinearMemPart3
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs806.CoreArithmeticNs170
open Matrix Module PureShimura.L PureShimura.PolynomialRingsNs280
variable {D D' E : PolynomialRingsNs280} {α : CombinatoricsGraphNs978 D'.n D.n ℚ} {U : MatrixLinearNs1520 D.n}

theorem submodule_abs_mem_lem_12 (h : MatrixLinearNs2806 D D' α) (x : IsPolynomialRingsEqPred490 D.n ℝ) : submoduleMatrixMatrixDef_2 α * ad D.L ℝ x = ad D'.L ℝ (submoduleMatrixMatrixDef_2 α *ᵥ x) * submoduleMatrixMatrixDef_2 α := by
  induction (matrix_linear_mem_lem_2534 : x ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    rw [matrix_eq_lem_1592, matrix_eq_lem_2154, matrix_eq_lem_2154, ← matrix_eq_lem_2850, h, matrix_eq_lem_2850]
  | zero => simp [sum_eq_zero_lem_176]
  | add x z _ _ a b => rw [mulVec_add, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7480, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => rw [mulVec_smul, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, Matrix.mul_smul, Matrix.smul_mul, a]
theorem matrix_linear_eq_lem_3882 (h : MatrixLinearNs2806 D D' α) (x x' : IsPolynomialRingsEqPred490 D.n ℚ) : α *ᵥ ad D.L ℚ x *ᵥ x' = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
theorem matrix_linear_eq_lem_10152 (h : MatrixLinearNs2806 D D' α) (y : IsPolynomialRingsEqPred490 D.n ℝ) (x : IsPolynomialRingsEqPred490 D.n ℚ) :
    ad D'.L ℝ (submoduleMatrixMatrixDef_2 α *ᵥ y) *ᵥ matrix_linear_prop_of_prime_lem_26 (α *ᵥ x) = submoduleMatrixMatrixDef_2 α *ᵥ ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x := by
  rw [← matrix_eq_lem_1592, mulVec_mulVec, ← submodule_abs_mem_lem_12 h, mulVec_mulVec]
theorem matrix_linear_eq_zero_lem_1210 (h : MatrixLinearNs2806 D D' α) {y : IsPolynomialRingsEqPred490 D.n ℝ} {x : IsPolynomialRingsEqPred490 D.n ℚ} (a : CoreArithmeticNs3214 D y x) : CoreArithmeticNs3214 D' (submoduleMatrixMatrixDef_2 α *ᵥ y) (α *ᵥ x) := by
  rw [CoreArithmeticNs3214, matrix_linear_eq_lem_10152 h, show _ *ᵥ matrix_linear_prop_of_prime_lem_26 x = 0 from a, mulVec_zero]
theorem combinatorics_graph_le_lem_412 {β : CombinatoricsGraphNs978 E.n D'.n ℚ} (h : MatrixLinearNs2806 D D' α) (h' : MatrixLinearNs2806 D' E β) : MatrixLinearNs2806 D E (β * α) := fun x => by
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', mulVec_mulVec, Matrix.mul_assoc]
theorem matrix_linear_eq_lem_14086 {β : CombinatoricsGraphNs978 D.n D'.n ℚ} (h : MatrixLinearNs2806 D D' α) (i : α * β = 1) (i' : β * α = 1) : MatrixLinearNs2806 D' D β := fun x => by
  have := congrArg (fun A => β * A * β) (h (β *ᵥ x))
  simp only [mulVec_mulVec, i, one_mulVec] at this
  rw [← Matrix.mul_assoc, i', Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, i, Matrix.mul_one] at this
  exact this.symm
theorem submodule_eq_lem_32 (h : MatrixLinearNs2806 D D' α) (d : D.deriv_sum_eq_of_coeff_lem U = U) : D'.deriv_sum_eq_of_coeff_lem (U.map α.mulVecLin) = U.map α.mulVecLin := by
  refine .trans ?_ (congrArg _ d)
  rw [PolynomialRingsNs280.deriv_sum_eq_of_coeff_lem, PolynomialRingsNs280.deriv_sum_eq_of_coeff_lem, Submodule.map_span]
  refine congrArg _ (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨x, a, rfl⟩, _, ⟨x', b, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, a, x', b, rfl⟩, matrix_linear_eq_lem_3882 h x x'⟩
  · rintro ⟨_, ⟨x, a, x', b, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, a, rfl⟩, _, ⟨x', b, rfl⟩, matrix_linear_eq_lem_3882 h x x'⟩
theorem complex_analytic_prop_lem_94 {n n' : ℕ} {β : CombinatoricsGraphNs978 n' n ℚ} (h : β.rank = n) (e : n = n') : ∃ β' : CombinatoricsGraphNs978 n n' ℚ, β * β' = 1 ∧ β' * β = 1 := by
  subst e
  obtain ⟨u, rfl⟩ := mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h.trans (finrank_fin_fun ℚ).symm)))
  exact ⟨_, u.mul_inv, u.inv_mul⟩

variable {T : MatrixLinearNs1490 D} {T' : MatrixLinearNs1490 D'} {σ : ℂ ≃+* ℂ} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {y'' : IsPolynomialRingsEqPred490 D'.n ℝ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ} {v : ℕ → CoreArithmeticNs1920 D'.n ℤ}
theorem matrix_linear_eq_lem_5942 (m : T.SchemesCurvesNs244 σ y y' u) {a : IsPolynomialRingsEqPred490 D.n ℚ} (h : ∀ x ∈ D.X, CoreArithmeticNs3214 D x a) : PolynomialRingsNs1332 u a a := by
  obtain ⟨d, A, -, p, e, -⟩ := core_arithmetic_exists_lem_586 a a
  refine ⟨d, A, A, p, e, e, fun N q => ((T.wf _ _ _ _ m).2.2.2.2 N q A).2 fun x s => ?_⟩
  rw [e, show matrix_linear_prop_of_prime_lem_26 ((d : ℚ) • a) = (d : ℝ) • matrix_linear_prop_of_prime_lem_26 a from funext fun i => by simp [matrix_linear_prop_of_prime_lem_26], mulVec_smul, show _ *ᵥ matrix_linear_prop_of_prime_lem_26 a = 0 from h x s,
    smul_zero]
theorem matrix_linear_prop_of_matrix_lem (m0 : MatrixLinearNs14) (matrix_linear_mem_lem_300 : IsMatrixLinearExistsPred630) (hx : IsMatrixLinearMemPred18) (matrixLinearDef_1292 : IsFinrankExistsPred54) (pa : Pair T T') (h : D.Hom D' α) (m : T.SchemesCurvesNs244 σ y y' u)
    (m' : T'.SchemesCurvesNs244 σ (submoduleMatrixMatrixDef_2 α *ᵥ y) y'' v) (c : IsCompl U (D.cen U)) (c' : ∀ a, a ∈ D.cen U ↔ ∀ x ∈ D.X, CoreArithmeticNs3214 D x a)
    (t : ∀ y ∈ D.X, D.CoreArithmeticNs236 U y ∧ y ∈ matrixLinearDef_666 U ∧ ∀ V, D.CoreArithmeticNs236 V y → V ≤ U) (s : ∀ a ∈ D.cen U, ∃ b, PolynomialRingsNs1332 v (α *ᵥ a) b) :
    ∃ β, MatrixLinearNs2806 D D' β ∧ β.rank = α.rank ∧ CoreArithmeticNs2200 u v α β ∧ CombinatoricsGraphNs26 u U U ∧ (∀ x ∈ U, CoreArithmeticNs3214 D' (y'' - submoduleMatrixMatrixDef_2 β *ᵥ y') (β *ᵥ x)) ∧
      (y'' = submoduleMatrixMatrixDef_2 β *ᵥ y' → D.Hom D' β ∧ ∀ N, 0 < N → ∀ x ∈ D.X, ∃ x', T.IsMatrixLinearExistsPred124 σ u N x x' ∧ T'.IsMatrixLinearExistsPred124 σ v N (submoduleMatrixMatrixDef_2 α *ᵥ x) (submoduleMatrixMatrixDef_2 β *ᵥ x')) := by
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ _ _ v m').1
  obtain ⟨a, a', -⟩ := T.wf _ _ _ _ m
  obtain ⟨U', β, r, k, f, l, q⟩ := matrixLinearDef_1292 D D' T T' σ U α y y' u (submoduleMatrixMatrixDef_2 α *ᵥ y) _ v pa
    ⟨(t y a).1, h.2 y a, fun x _ => ⟨fun x' _ => matrix_linear_eq_lem_3882 h.1 x x', matrix_linear_eq_lem_10152 h.1 y x⟩⟩ m m'
  obtain rfl := Submodule.eq_of_le_of_finrank_eq ((t y' a').2.2 U' r.1) f
  obtain ⟨β₁, li, b⟩ := ((matrix_linear_mem_lem_300 D D' u u' v v' α w w').2 _ _ β l k).2 _ c c fun a p => ⟨matrix_linear_eq_lem_5942 m ((c' a).1 p), s a p⟩
  obtain ⟨rk, logHeightFinrankDef_2⟩ := (matrix_linear_mem_lem_300 D D' u u' v v' α w w').1 β₁ li
  have b' : ∀ x ∈ matrixLinearDef_666 U', submoduleMatrixMatrixDef_2 β *ᵥ x = submoduleMatrixMatrixDef_2 β₁ *ᵥ x := (submodule_iff_lem_198 (W := LinearMap.eqLocus (submoduleMatrixMatrixDef_2 β).mulVecLin (submoduleMatrixMatrixDef_2 β₁).mulVecLin)).2
    fun x p => show submoduleMatrixMatrixDef_2 β *ᵥ matrix_linear_prop_of_prime_lem_26 x = submoduleMatrixMatrixDef_2 β₁ *ᵥ matrix_linear_prop_of_prime_lem_26 x by rw [matrix_eq_lem_1592, matrix_eq_lem_1592, b x p]
  have ws : ∀ x ∈ D.X, ∀ z ∈ D.X, x ∈ D.submoduleAbsDef U' z := fun x p z p' => ⟨p, sub_mem (t x p).2.1 (t z p').2.1⟩
  refine ⟨β₁, logHeightFinrankDef_2 h.1, rk, li, k, fun x p => ?_, fun e => ?_⟩
  · rw [CoreArithmeticNs3214, matrix_linear_eq_lem_7996, sub_mulVec, matrix_linear_eq_lem_10152 (logHeightFinrankDef_2 h.1), b x p, (r.2.2 x p).2, b' _ (r.1.1.2.2 x p), sub_self]
  · have e' : ∀ x ∈ D.submoduleAbsDef U' y', y'' + submoduleMatrixMatrixDef_2 β *ᵥ (x - y') = submoduleMatrixMatrixDef_2 β₁ *ᵥ x := fun x p => by
      rw [b' _ p.2, e, mulVec_sub, add_sub_cancel]
    refine ⟨⟨logHeightFinrankDef_2 h.1, fun x p => ?_⟩, fun N p x b => ?_⟩
    · have := hx D D' U' β y' y'' r x (ws x p _ a')
      rwa [e' x (ws x p _ a')] at this
    · obtain ⟨x', i, j⟩ := q N p x (ws x b _ a)
      rw [e' x' i, mulVec_sub, add_sub_cancel] at j
      exact ⟨x', j⟩

end PureShimura.MatrixLinearNs806.CoreArithmeticNs170
