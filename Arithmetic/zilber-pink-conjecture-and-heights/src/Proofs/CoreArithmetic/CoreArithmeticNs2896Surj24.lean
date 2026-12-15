import Proofs.CoreArithmetic.CoreArithmeticNs2896Box
import Proofs.MatrixLinear.CoreArithmeticNs484Ideal4
import Proofs.ComplexAnalytic.ComplexAnalyticNs128ComplexAnalyticEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.CoreArithmeticNs2896
open ArtinGaloisNs298 ArtinGaloisNs298.C MatrixLinearNs2372 CoreArithmeticNs1418 CoreArithmeticNs1418.P CoreArithmeticNs1418.CoreArithmeticNs484 Matrix Complex Finset
open ArtinGaloisNs298.C.CoreArithmeticNs1060 hiding matrix_det_prod_ne_zero_lem core_arithmetic_le_lem_6802
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10)
open OptimalSubvarieties (absDef_574 tau_2)
open MatrixLinearNs2726 (CoreArithmeticNs2252 IsMatrixLinearMemPred44 pull W)
open PureShimuraBounds.PolynomialRingsNs120 (V)
open scoped ContDiff
variable {g r a : ℕ}

def surjDef_24 (u : Fin a ⊕ Fin a → ℝ) : V a := fun j => ⟨idealDef_4 (u (.inl j)), polynomial_rings_le_lem_6 (u (.inr j)) - 7 / 12⟩
theorem core_arithmetic_exists_lem_784 (u : Fin a ⊕ Fin a → ℝ) : surjDef_24 u ∈ PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs2108 a := fun j => ⟨abs_lt_lem_166 _, by
  show _ < polynomial_rings_le_lem_6 _ - 7 / 12; linarith [matrix_linear_lt_lem_36 (u (.inr j))]⟩
theorem poly_surj_coeff_eq_lem {w : V a} (h : w ∈ PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs2108 a) : ∃ u, surjDef_24 u = w := by
  choose x hx using fun j => matrix_linear_exists_of_abs_lem (h j).1
  refine ⟨Sum.elim x fun j => Real.sinh (Real.log ((w j).im + 1 / 4)), funext fun j => Complex.ext ((one_mul _).symm.trans (hx j)) ?_⟩
  show polynomial_rings_le_lem_6 (Real.sinh _) - 7 / 12 = _
  rw [abs_lt_lem_54, Real.arsinh_sinh, Real.exp_log (by linarith [(h j).2])]
  ring
theorem abs_eq_lem_1230 {u v : Fin a ⊕ Fin a → ℝ} (h : surjDef_24 u = surjDef_24 v) : u = v := funext fun l => by
  rcases l with j | j
  · exact abs_exists_lem_38 (congrArg re (congrFun h j))
  · have e : polynomial_rings_le_lem_6 (u (.inr j)) - 7 / 12 = polynomial_rings_le_lem_6 (v (.inr j)) - 7 / 12 := congrArg im (congrFun h j)
    rw [abs_lt_lem_54, abs_lt_lem_54] at e
    exact Real.arsinh_injective (Real.exp_injective (by linarith))

theorem matrix_linear_mem_lem_1000 {J : Type} [Fintype J] (l : J) : (fun x : J → ℝ => (√(1 + x l * x l))⁻¹) ∈ complexAnalyticDef_34 J :=
  List.mem_map.2 ⟨l, mem_toList.2 (mem_univ l), rfl⟩
theorem core_arithmetic_eq_lem_12220 {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (e : I → J) {D : ℕ} {f : polynomialRingsDef_1176 I} (h : CoreArithmeticNs2090 (complexAnalyticDef_34 I) D f) :
    CoreArithmeticNs2090 (complexAnalyticDef_34 J) D fun x => f (x ∘ e) := by
  have p := (MatrixLinearNs2726.A.matrix_linear_eq_lem_5176.1 I (complexAnalyticDef_34 I) 0 D).2.2.1 J e
  have s : ∀ u ∈ (complexAnalyticDef_34 I).map (pull e), u ∈ complexAnalyticDef_34 J := fun u hu => by
    obtain ⟨_, h1, rfl⟩ := List.mem_map.1 hu
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 h1
    exact matrix_linear_mem_lem_1000 (e l)
  exact ⟨MatrixLinearNs2726.A.core_arithmetic_prop_lem_12 s (p _ h.1), MatrixLinearNs2726.A.core_arithmetic_prop_lem_12 s (p _ h.2)⟩
theorem core_arithmetic_mem_lem_114 {J : Type} [Fintype J] : ∀ f ∈ complexAnalyticDef_34 J, ContDiff ℝ ω f := fun f hf => by
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hf
  exact (ContDiff.sqrt (by fun_prop) fun x => (matrix_linear_lt_lem_398 _).ne').inv fun x => (Real.sqrt_pos.2 (matrix_linear_lt_lem_398 _)).ne'

def core_arithmetic_eq_lem_9530 (o : Fin a ⊕ Fin a ⊕ Fin a) (z : V a) : ℂ := o.elim (2 * z ·) (Sum.elim (-2 * z ·) fun j => I * (z j).im)

theorem core_arithmetic_le_lem_1452 {J : Type} [Fintype J] (e : Fin a ⊕ Fin a → J) (j : Fin a) : CoreArithmeticNs2090 (complexAnalyticDef_34 J) 3 fun x => surjDef_24 (x ∘ e) j :=
  ⟨MatrixLinearNs2726.A.up (show 2 ≤ 3 by norm_num) (Set.mem_of_eq_of_mem (funext fun _ => (one_mul _).symm) (submodule_mem_lem_254 matrix_linear_mem_lem_1000 1 (e (.inl j)))),
    sub_mem (matrix_linear_mem_lem_1348 matrix_linear_mem_lem_1000 (e (.inr j))) (MatrixLinearNs2726.A.matrix_linear_mem_lem_932 _)⟩
theorem core_arithmetic_le_lem_5354 (τ : ArtinGaloisNs1088 g) {z : V a} (h : z ∈ PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs2108 a) (o : Fin a ⊕ Fin a ⊕ Fin a) (c : Bool) : Box τ 0 (cond c 0 (core_arithmetic_eq_lem_9530 o z)) := by
  have matrixLinearDef_936 : (0 : ℝ) ≤ g := g.cast_nonneg
  refine ⟨0, by simp, by simp [funext_iff], fun i => by simp [sq_nonneg], le_trans (b := 2) ?_ (by nlinarith)⟩
  rcases c with _ | _
  · rcases o with j | j | j
    · simpa [core_arithmetic_eq_lem_9530, abs_mul] using (h j).1.le
    · simpa [core_arithmetic_eq_lem_9530, abs_mul] using (h j).1.le
    · simp [core_arithmetic_eq_lem_9530]
  · simp
theorem exp_eq_lem_30 (z : V a) (j : Fin a) : ex (core_arithmetic_eq_lem_9530 (.inl j) z / 2) = PureShimuraBounds.PolynomialRingsNs120.complexAnalyticDef_42 z j ∧ ex (core_arithmetic_eq_lem_9530 (.inr (.inl j)) z / 2) = (PureShimuraBounds.PolynomialRingsNs120.complexAnalyticDef_42 z j)⁻¹ ∧
    Real.exp (-Real.pi * (z j).im) = (ex (core_arithmetic_eq_lem_9530 (.inr (.inr j)) z / 2)).re := by
  rw [PureShimuraBounds.PolynomialRingsNs120.ComplexAnalyticNs128.exp_norm_eq_lem_50, ← exp_ofReal_re]
  refine ⟨congrArg exp ?_, congrArg exp ?_, congrArg (fun u => (exp u).re) ?_⟩ <;> simp only [core_arithmetic_eq_lem_9530, Sum.elim_inl, Sum.elim_inr]
  · ring
  · ring
  · push_cast
    linear_combination (-(Real.pi : ℂ) * (z j).im) * I_mul_I

theorem InjCardStruct8 (core_arithmetic_iff_lem_726 : IsConvexLtPred) (matrix_linear_mem_lem_244 : IsSumExistsPred40) (sum_eq_lem_1098 : IsDetNeZeroPred8) (adj : IsMatrixLinearEqZeroPred12) (h_step_hyp_3546 : NormStruct40) (core_arithmetic_eq_lem_3076 : IsDerivInjCardExistsPred) (ch : PolynomialRingsMapsNs) (artin_galois_eq_lem_6632 : CoreArithmeticNs2176) (nz : PolynomialRingsNs300) (coe : CoreArithmeticNs1244)
    (complex_analytic_subset_lem : ComplexAnalyticNs182) (artin_galois_exists_lem_670 : CoreArithmeticNs1770) (lim : CombinatoricsGraphNs804) {M b R B : ℕ} (tac_step_4 : CoreArithmeticNs1418.CoreArithmeticNs3170 (g + 1) M b) (hb : b ≤ R) (hr : g + r + a ≤ R) (hB : E 4 R ≤ B) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (CoreArithmeticNs2252 I)) (Y : (I → ℝ) → ArtinGaloisNs1088 (g + r)) (z : (I → ℝ) → V a) (s : polynomialRingsDef_1176 I),
      Fintype.card I ≤ B ∧ CardStruct90 L 14 B ∧ PureShimuraBounds.PolynomialRingsNs120.ComplexAnalyticNs128.ComplexAnalyticNs18 L z B ∧ (Function.Injective fun t => (Y t, z t)) ∧
      (∀ t, Y t ∈ absDef_574 g r ∧ s t ≠ 0) ∧ (∀ p, MatrixLinearExpansionNs R p → ∀ w ∈ PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs2108 a, ∃ t, Y t = p ∧ z t = w) ∧
      (∀ i j, CoreArithmeticNs2090 L B fun t => Y t i j) ∧ ∀ k, CoreArithmeticNs2090 L B fun t => s t * OptimalSubvarieties.co M (Y t) k := by
  classical
  have hM : MatrixLinearNs1324 g M := ⟨(abs_le_lem_1406 3 (by omega)).trans tac_step_4.low, dvd_trans ⟨16, rfl⟩ tac_step_4.dvd⟩
  obtain ⟨I₀, _, _, Y, core_arithmetic_le_lem_1694, -, h_val_hyp_172, IsWittSubspaceLtPred50, h_eventually_hyp_96, h_eq_hyp_5448⟩ := ch g r
  have MatrixLinearNs1918 : 65536 ≤ R := tac_step_4.matrix_linear_mem_of_mvpoly_poly_lem_134.mono hb
  have PolynomialRingsNs1248 : 65536 * R ≤ R * R := Nat.mul_le_mul_right R MatrixLinearNs1918
  have polynomial_rings_not_lem_24 := (core_arithmetic_le_lem_6802 tac_step_4 hb (Nat.zero_le _) (Nat.zero_le _)).2.1
  have artinGaloisDef_324 : Fintype.card (I₀ ⊕ Fin a ⊕ Fin a) ≤ 9 * (R * R) := by
    have := core_arithmetic_le_lem_1694.trans (Nat.mul_le_mul_left 2 (sq R ▸ Nat.pow_le_pow_left (show g + r ≤ R by omega) 2))
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have cN : Fintype.card (Option (complexAnalyticDef_106 r) ⊕ Fin a ⊕ Fin a ⊕ Fin a) ≤ R * R + 1 := by
    have h1 : Fintype.card (complexAnalyticDef_106 r) ≤ r * r := by simpa using Fintype.card_subtype_le fun p : Fin r × Fin r => p.1 ≤ p.2
    have h2 := Nat.mul_le_mul_left r (show r ≤ R by omega)
    have h3 := Nat.mul_le_mul_left a (show 3 ≤ R by omega)
    have h4 := Nat.mul_le_mul_right R (show r + a ≤ R by omega)
    rw [add_mul] at h4
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]; omega
  have y2 : IsMatrixLinearMemPred44 4 (complexAnalyticDef_34 (I₀ ⊕ Fin a ⊕ Fin a)) := matrix_linear_eq_lem_7716 matrix_linear_mem_lem_1000 fun f hf => let ⟨l, _, e⟩ := List.mem_map.1 hf; ⟨l, e⟩
  have matrix_linear_le_lem_1238 := fun i j => core_arithmetic_eq_lem_12220 (J := I₀ ⊕ Fin a ⊕ Fin a) .inl (IsWittSubspaceLtPred50 i j)
  have coreArithmeticDef_610 := core_arithmetic_le_lem_1452 (a := a) (J := I₀ ⊕ Fin a ⊕ Fin a) Sum.inr
  obtain ⟨L, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, matrix_linear_exists_lem_470, core_arithmetic_le_lem_6338, core_arithmetic_le_lem_4034⟩ := gen core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 sum_eq_lem_1098 adj h_step_hyp_3546 core_arithmetic_eq_lem_3076 artin_galois_eq_lem_6632 nz complex_analytic_subset_lem artin_galois_exists_lem_670 lim tac_step_4 hb artinGaloisDef_324 cN y2 (τ := fun x => tau_2 (Y (x ∘ Sum.inl)))
    (Z := fun k x => k.1.elim (fun o => abs_mem_lem_412 (o, k.2) (Y (x ∘ Sum.inl))) fun _ => 0)
    (U := fun k x => k.1.elim (fun o => core_arithmetic_eq_lem_20546 (o, k.2) (Y (x ∘ Sum.inl))) fun o => cond k.2 0 (core_arithmetic_eq_lem_9530 o (surjDef_24 (x ∘ Sum.inr))))
    (fun i j => matrix_linear_le_lem_1238 _ _) (by
      rintro ⟨o | o, _ | _⟩ i
      exacts [core_arithmetic_mem_lem_984 _ 0, card_abs_sum_mem_lem_2 univ fun j => core_arithmetic_eq_lem_24750 (matrix_linear_le_lem_1238 _ _) (core_arithmetic_mem_lem_984 0 (matrix_linear_eq_lem_120 o j)), core_arithmetic_mem_lem_984 _ 0, core_arithmetic_mem_lem_984 _ 0])
    (by
      rintro ⟨o | j | j | j, _ | _⟩
      exacts [card_abs_sum_mem_lem_2 univ fun i => sum_mem_lem_2050 (matrix_linear_eq_lem_120 o i) (card_abs_sum_mem_lem_2 univ fun j => core_arithmetic_eq_lem_24750 (matrix_linear_le_lem_1238 _ _) (core_arithmetic_mem_lem_984 0 (matrix_linear_eq_lem_120 o j))), core_arithmetic_mem_lem_984 _ 0,
        core_arithmetic_mem_lem_1240 (sum_mem_lem_2050 2 (coreArithmeticDef_610 j)) (by omega), core_arithmetic_mem_lem_984 _ 0, core_arithmetic_mem_lem_1240 (sum_mem_lem_2050 (-2) (coreArithmeticDef_610 j)) (by omega), core_arithmetic_mem_lem_984 _ 0,
        core_arithmetic_mem_lem_1240 (sum_mem_lem_2050 I (core_arithmetic_le_lem_1896 (coreArithmeticDef_610 j).2)) (by omega), core_arithmetic_mem_lem_984 _ 0])
    (fun x => (h_eventually_hyp_96 _).2.1) (by
      rintro ⟨o | o, c⟩ x
      exacts [box (h_eventually_hyp_96 _) (o, c), core_arithmetic_le_lem_5354 _ (core_arithmetic_exists_lem_784 _) o c])
    (by rintro (o | o) x <;> rfl) (by rintro (o | o) x <;> rfl) (.inl none)
    fun x => by simp only [Sum.elim_inl, core_arithmetic_eq_lem_20546, cond, show matrix_linear_eq_lem_120 (r := r) none = 0 from rfl, zero_dotProduct]
  refine ⟨_, inferInstance, inferInstance, L, fun x => Y (x ∘ Sum.inl), fun x => surjDef_24 (x ∘ Sum.inr),
    fun x => (P.MatrixLinearNs2180 M (mvpolyPolySuppDef_10 (tau_2 (Y (x ∘ Sum.inl)))))⁻¹, by omega, complex_analytic_eq_lem_494 core_arithmetic_le_lem_1308 hB,
    ⟨core_arithmetic_eq_lem_2402 sqrtNormIntegralDef hB, contDiff_pi.2 fun j => core_arithmetic_le_lem_1208 core_arithmetic_mem_lem_114 (coreArithmeticDef_610 j), Set.ext fun w => ⟨fun ⟨x, e⟩ => e ▸ core_arithmetic_exists_lem_784 _, fun h => ?_⟩,
      fun j => ⟨core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_20576 l1 (coreArithmeticDef_610 j)) (by omega), ?_, ?_, ?_⟩⟩, fun x x' h => funext fun l => ?_,
    fun x => ⟨⟨(h_eventually_hyp_96 _).1, show tau_2 (Y _) ∈ absDef_314 g from matrix_eq_lem_2478 (h_eventually_hyp_96 _).2.1.1 ▸ combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 (matrix_linear_exists_lem_470 x)⟩, inv_ne_zero (core_arithmetic_ne_zero_lem_236 sum_eq_lem_1098 hM (matrix_linear_exists_lem_470 x) 0)⟩,
    fun p hp w h => ?_, fun i j => core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_20576 l1 (matrix_linear_le_lem_1238 i j)) (by omega), fun k => ?_⟩
  · obtain ⟨u, e⟩ := poly_surj_coeff_eq_lem h
    exact ⟨Sum.elim 0 u, e⟩
  · exact Eq.mp (congrArg _ (funext fun x => (exp_eq_lem_30 _ j).1)) (core_arithmetic_mem_lem_1240 (core_arithmetic_le_lem_4034 (.inr (.inl j))) (show 1 ≤ B by omega))
  · exact Eq.mp (congrArg _ (funext fun x => (exp_eq_lem_30 _ j).2.1)) (core_arithmetic_mem_lem_1240 (core_arithmetic_le_lem_4034 (.inr (.inr (.inl j)))) (show 1 ≤ B by omega))
  · exact Set.mem_of_eq_of_mem (funext fun x => (exp_eq_lem_30 _ j).2.2) (core_arithmetic_mem_lem_1240 (core_arithmetic_le_lem_4034 (.inr (.inr (.inr j)))) (show 1 ≤ B by omega)).1
  · rcases l with l | l
    exacts [congrFun (h_val_hyp_172 (congrArg Prod.fst h)) l, congrFun (abs_eq_lem_1230 (congrArg Prod.snd h)) l]
  · obtain ⟨x, e⟩ := h_eq_hyp_5448 R (hM.1.trans (tac_step_4.le.1.trans hb)) p hp
    obtain ⟨u, e'⟩ := poly_surj_coeff_eq_lem h
    exact ⟨Sum.elim x u, e, e'⟩
  · refine Eq.mp (congrArg _ (funext fun x => ?_))
      (core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_24750 (core_arithmetic_le_lem_4034 (.inl k.1)) (core_arithmetic_le_lem_6338 (.inl k.1) (k.2, none, none))) (show 1 + 1 ≤ B by omega))
    simp only [coe g r M _ k (h_eventually_hyp_96 _).1, Sum.elim_inl, mvpolyPolyDef_182, mvpolyPolySumDef_62, Option.elim, one_mul, abs_mem_lem_412, core_arithmetic_eq_lem_20546, cond]
    ring

end MixedShimuraBounds.CoreArithmeticNs2896
