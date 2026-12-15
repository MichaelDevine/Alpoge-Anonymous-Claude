import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs1292LinearRecurrenceNs94
import Proofs.MatrixLinear.MatrixLinearNs416CardLeMvpoly
import Proofs.MatrixLinear.MatrixLinearNs1796MatrixLinearIff

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.ArtinGaloisNs2742
open PureShimura Matrix
open CoreArithmeticNs3762 (matrixMatrixDef_106 coeff_deg_sum_mem_lem)
theorem tensor_liouville_eq_lem {F : ℕ → ℕ} (e2 : MatrixLinearNs826.IsPolynomialRingsEventuallyPred8) (g : PolynomialRingsNs712 F) (lin : MatrixLinearNs1292.SumStruct4 F) : MatrixLinearNs1772 (IsCombinatoricsGraphLePred60 F) := fun D R e s matrix_linear_eq_lem_2184 => by
  classical
  have := g.complex_analytic_eq_lem_4 s.1
  have n := s.2.1.1
  obtain ⟨sq, matrix_linear_eq_lem_13958, -⟩ := e2 D e matrix_linear_eq_lem_2184
  have cm := fun x => (matrix_linear_eq_lem_13958 x).1.trans (matrix_linear_eq_lem_13958 x).2.symm
  have polynomial_rings_eq_lem_2330 : ∀ i j, PolynomialRingsNs410 (F R) (e.map Complex.ofReal i j) := fun i j => (PolynomialRingsNs1402.MatrixLinearNs416.matrix_linear_eq_lem_2772 s (p := e.map Complex.ofReal)
    ((Matrix.map_mul (f := Complex.ofRealHom)).symm.trans (congrArg (Matrix.map · Complex.ofReal) sq)) (fun x => (cm x).symm) i j).up g.polynomial_rings_le_lem_1280
  refine ⟨fun i j => (polynomial_rings_eq_lem_2330 i j).up, ?_⟩
  generalize e.map Complex.ofReal = E at cm polynomial_rings_eq_lem_2330
  have c : Fintype.card (Fin D.n × Fin D.n) ≤ F R := by simpa using g.mul R n n
  let M : Matrix (Fin D.n × Fin D.n × Fin D.n) (Fin D.n × Fin D.n) ℂ := of fun q p =>
    (if p.1 = q.2.1 then (D.L.c q.1 p.2 q.2.2 : ℂ) else 0) - (if p.2 = q.2.2 then (D.L.c q.1 q.2.1 p.1 : ℂ) else 0)
  have hM : ∀ x, M *ᵥ x = 0 ↔ ∀ l, of x.curry * (D.L.c l).map Int.cast = (D.L.c l).map Int.cast * of x.curry := fun x => by
    simp [M, funext_iff, ← Matrix.ext_iff, mulVec, dotProduct, Fintype.sum_prod_type, sub_mul, mul_apply, sub_eq_zero, mul_comm (x _)]
  have z : ∀ (p : Prop) [Decidable p] i j k, PolynomialRingsNs410 R (if p then (D.L.c i j k : ℂ) else 0) ∧ (if p then (D.L.c i j k : ℂ) else 0) ∈ (⊥ : Top.CoreArithmeticNs2402) :=
    fun p _ i j k => by
      split_ifs
      exacts [⟨PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (s.2.1.2 i j k) (by omega), intCast_mem _ _⟩, ⟨PolynomialRingsNs274.polynomial_rings_le_lem_102 (by omega), zero_mem _⟩]
  have h := ((lin (F R) _ _ M 0 ⊥ (show 65536 ≤ F R by omega) c (fun _ _ => g.matrix_linear_le_lem_990 (z ..).1 (z ..).1) fun _ => PolynomialRingsNs274.polynomial_rings_le_lem_102 (by omega)).1
    fun _ => ⟨zero_mem _, fun _ => sub_mem (z ..).2 (z ..).2⟩).1 (Function.uncurry E) ((hM _).2 fun l => show E * _ = _ * E by
      simpa [ad, Pi.single_apply] using cm (Pi.single l 1))
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ {y | M *ᵥ y = 0 ∧ MatrixLinearNs1292.LinearRecurrenceNs128 (F (F R)) y ∧ ∀ j, y j ∈ (⊥ : Top.CoreArithmeticNs2402)}
  have k := ((Submodule.finrank_le (Submodule.span ℂ {y | M *ᵥ y = 0 ∧ MatrixLinearNs1292.LinearRecurrenceNs128 (F (F R)) y ∧ ∀ j, y j ∈ (⊥ : Top.CoreArithmeticNs2402)})).trans_eq
    (Module.finrank_fintype_fun_eq_card ℂ)).trans c
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (y2 ▸ h)
  have mv : ∀ a, (of y)ᵀ *ᵥ a = ∑ i, a i • y i := fun a => funext fun p => by simp [mulVec, dotProduct, mul_comm]
  obtain ⟨a, ha, polynomialRingsDef_692, -⟩ := ((lin (F (F R)) _ _ (of y)ᵀ (Function.uncurry E) ⊤ (show 65536 ≤ F (F R) by omega)
    ((Fintype.card_fin _).trans_le (by omega)) (fun p i => (core_arithmetic_le_lem_1694 i).2.1 p) fun p => (polynomial_rings_eq_lem_2330 p.1 p.2).up).1
      fun _ => ⟨trivial, fun _ => trivial⟩).2 a ((mv a).trans ha)
  choose q hq using fun i p => IntermediateField.mem_bot.1 ((core_arithmetic_le_lem_1694 i).2.2 p)
  have MatrixLinearNs996 : ((F (F R)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hY : ∀ i p, (((((F (F R)).factorial : ℚ) * q i p).num : ℤ) : ℂ) = (F (F R)).factorial * y i p := fun i p => by
    rw [← Rat.cast_intCast, Rat.coe_int_num_of_den_eq_one (combinatorics_graph_eq_lem_1642 (K.P.polynomial_rings_eq_of_coeff_lem_18 (algebraMap ℚ ℂ) (hq i p ▸ (core_arithmetic_le_lem_1694 i).2.1 p))), ← hq]
    simp
  have l := g.computable_abs_exists_lem (F (F R)) le_rfl
  refine ⟨_, fun i => a i / (F (F R)).factorial, fun i => of fun s t => (((F (F R)).factorial : ℚ) * q i (s, t)).num, fun i =>
    (g.combinatorics_graph_le_lem_2890 (polynomialRingsDef_692 i) (by simpa using PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (K := ℂ) (c := (F (F R)).factorial) (by simpa using l) (by omega))).up, fun i x => ?_,
    Matrix.ext fun s t => ?_⟩
  · rw [ad, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    refine congrArg _ (Matrix.ext fun s t => Int.cast_injective (α := ℂ) ?_)
    have := congrArg (((F (F R)).factorial : ℂ) * ·) (congrFun₂ ((hM _).1 (core_arithmetic_le_lem_1694 i).1 j) s t)
    simpa [mul_apply, hY, Finset.mul_sum, mul_assoc, mul_left_comm] using this
  · refine (congrFun ha (s, t)).symm.trans ?_
    rw [mv, Finset.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = _ / _ * ((((((F (F R)).factorial : ℚ) * q i (s, t)).num : ℤ) : ℚ) : ℂ)
    rw [Rat.cast_intCast, hY, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ MatrixLinearNs996]
    rfl
end PureShimuraBounds.M.ArtinGaloisNs2742
