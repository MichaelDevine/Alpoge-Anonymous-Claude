import Proofs.MatrixLinear.UMatrixLinearEqPart4
import Proofs.MatrixLinear.AMatrixLinearEqPart3

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.U
open Matrix PureShimura.L
open W (artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs SchemesCurvesNs450 ConvexMeasureGenNs IsMultiplicativeSpectrumPoint IsPolynomialRingsNeZeroPred)
open N.A (CoreArithmeticNs2378 SchemesCurvesNs156 CoreArithmeticNs2402 Dual CoreArithmeticNs632 MatrixLinearNs466 matrixLinearDef_1292 submodule_iff_lem_102 tensor_liouville_eventually_of_submodule_lem submodule_le_lem_34 tensor_liouville_mem_lem_48 matrix_linear_le_lem_2160)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 wittSubspaceDef_836 CombinatoricsGraphNs324 ideal_eq_lem_78 artin_galois_exists_of_prod_lem)
open scoped N.CoreArithmeticNs3758
open N.A (IsSubmoduleLePred18 MatrixLinearNs442 ev submodule_matrix_mem_lem_30 CoreArithmeticNs100 CoreArithmeticNs1322 MatrixLinearNs1204 PolynomialRingsNs748)
open Module (finrank)
variable {n : ℕ} {D : PolynomialRingsNs280} {x u E w h : IsPolynomialRingsEqPred490 D.n ℝ} {P : matrixLinearDef_768 D.n} {T : ℝ} {S : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)}

theorem matrix_linear_dvd_lem_14 {f : Module.End ℝ (IsPolynomialRingsEqPred490 D.n ℝ)} (k : ∀ v ∈ abelianHeightsDef_72 D.n, f v ∈ abelianHeightsDef_72 D.n) : ∃ m : ℤ, LinearMap.trace ℝ _ f = m := by
  choose m hm using fun i => matrix_linear_eq_lem_2812 (P := 1) (k _ (matrix_linear_exists_lem_610 (P := 1) i)) i
  exact ⟨∑ i, m i, by simp only [LinearMap.trace_eq_matrix_trace ℝ (combinatoricsGraphDef_40 1), trace, diag, LinearMap.toMatrix_apply, hm, Int.cast_sum]⟩

theorem matrix_linear_iff_of_submodule_lem_24 (r : PolynomialRingsNs748 (N.CoreArithmeticNs3758.rho D) S) : ∃ π : Module.End ℝ (IsPolynomialRingsEqPred490 D.n ℝ), (∀ v ∈ abelianHeightsDef_72 D.n, π v ∈ abelianHeightsDef_72 D.n) ∧
    ∀ v, π v ∈ S ∧ (v ∈ S → π v = v) := by
  obtain ⟨S', c⟩ := S.exists_isCompl
  obtain ⟨q, hq⟩ : ∃ q : IsPolynomialRingsEqPred490 D.n ℤ →ₗ[ℤ] IsPolynomialRingsEqPred490 D.n ℝ, ∀ a, q a = 0 ↔ card_iff_lem_18 a ∈ S :=
    ⟨((LinearMap.ofIsCompl c 0 S'.subtype).toAddMonoidHom.comp (matrixLinearDef_154 _)).toIntLinearMap, fun a => by
      obtain ⟨s, p, t, p', e⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := card_iff_lem_18 a)))
      show LinearMap.ofIsCompl c 0 S'.subtype (card_iff_lem_18 a) = 0 ↔ _
      rw [← e, map_add, LinearMap.ofIsCompl_apply_left c ⟨s, p⟩, LinearMap.ofIsCompl_apply_right c ⟨t, p'⟩, add_mem_cancel_left p,
        LinearMap.zero_apply, zero_add]
      exact ⟨fun z => (show t = 0 from z) ▸ zero_mem _, fun z => Submodule.disjoint_def.1 c.1 t z p'⟩⟩
  obtain ⟨g, hg⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  obtain ⟨A, e⟩ : ∃ A : CoreArithmeticNs1920 D.n ℤ, ∀ a, A *ᵥ a = a - g (q.rangeRestrict a) :=
    ⟨LinearMap.toMatrix' (LinearMap.id - g ∘ₗ q.rangeRestrict), fun a => by rw [← toLin'_apply, toLin'_toMatrix']; rfl⟩
  refine ⟨(A.map (Int.cast : ℤ → ℝ)).mulVecLin, fun _ => matrix_linear_exists_lem_392 A, fun v => ⟨?_, fun m =>
    (submodule_iff_lem_198 (W := LinearMap.eqLocus _ LinearMap.id)).2 (fun b p => ?_) ((N.CoreArithmeticNs3758.matrix_linear_exists_of_submodule_lem_4 r).ge m)⟩⟩
  · rw [← (combinatoricsGraphDef_40 1).sum_repr v, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, matrix_linear_mem_lem_56, mulVecLin_apply, ← submodule_abs_exists_lem_46, e]
    exact Submodule.smul_mem _ _ ((hq _).1 ((map_sub _ _ _).trans (sub_eq_zero.2
      (congrArg Subtype.val (LinearMap.congr_fun hg (q.rangeRestrict _))).symm)))
  · obtain ⟨B, k⟩ := matrix_eq_lem_1448 (t := of fun i _ => b i) (q := ∏ i, (b i).den) fun i _ =>
      Finset.dvd_prod_of_mem (fun i => (b i).den) (Finset.mem_univ i)
    have linear_recurrence_eq_lem_486 : card_iff_lem_18 B.diag = ((∏ i, (b i).den : ℕ) : ℝ) • matrix_linear_prop_of_prime_lem_26 b := funext fun i => (matrix_eq_lem_2058 _ i).trans (congrFun₂ k i i)
    have linear_recurrence_eq_lem_500 := submodule_abs_exists_lem_46 A B.diag
    rw [e, show q.rangeRestrict B.diag = 0 from Subtype.ext ((hq _).2 (linear_recurrence_eq_lem_486 ▸ S.smul_mem _ p)), map_zero, sub_zero, linear_recurrence_eq_lem_486,
      mulVec_smul] at linear_recurrence_eq_lem_500
    exact (smul_right_injective _ (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (b i).den_ne_zero)) linear_recurrence_eq_lem_500).symm

variable (D) in
def PolynomialRingsNs1066 (x : IsPolynomialRingsEqPred490 D.n ℝ) (A : ℝ) (S : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop :=
  ∃ s : Set (IsPolynomialRingsEqPred490 D.n ℝ), (∀ v ∈ s, v ∈ abelianHeightsDef_72 D.n ∧ 𝐐[D, x] v v ≤ A) ∧ S = Submodule.span ℝ s
theorem PolynomialRingsNs1066.mono {A B : ℝ} (g : PolynomialRingsNs1066 D x A S) (l : A ≤ B) : PolynomialRingsNs1066 D x B S :=
  g.imp fun _ a => ⟨fun v m => (a.1 v m).imp_right l.trans', a.2⟩
theorem PolynomialRingsNs1066.map (t : 2 ≤ T) {f : Module.End ℝ (IsPolynomialRingsEqPred490 D.n ℝ)} {i j : ℕ} (g : PolynomialRingsNs1066 D x (T ^ i) S)
    (k : ∀ v ∈ abelianHeightsDef_72 D.n, f v ∈ abelianHeightsDef_72 D.n ∧ 𝐐[D, x] (f v) (f v) ≤ T ^ j * 𝐐[D, x] v v) (N : ℕ) :
    PolynomialRingsNs1066 D x (T ^ (i + j * N)) (S.map (f ^ N)) := by
  obtain ⟨s, a, rfl⟩ := g
  refine ⟨_, Set.forall_mem_image.2 fun v m => ?_, Submodule.map_span _ _⟩
  induction N with
  | zero => exact a v m
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact ⟨(k _ ih.1).1, (k _ ih.1).2.trans ((mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans_eq (by ring))⟩

def matrix_linear_eq_lem_9940 (n : ℕ) : ℕ := 1 + (4 * n + 5 + complexAnalyticDef_42 n + 1 + 1) * n * 4
theorem gen {a : Option (Fin D.n) → ℤ} {ψ : ℤ → ℝ} {γ : ℝ} (Z : MatrixLinearNs466 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D x) (combinatoricsGraphDef_40 P) a ψ h γ) (B : MatrixLinearNs1958 D x P T) (l : D.n ≤ n)
    (R : CoreArithmeticNs1322 (polynomial_rings_eq_lem_48 D x) x E w) (i : MatrixLinearNs442 w) (st : ∀ z ∈ CoreArithmeticNs632 (combinatoricsGraphDef_40 P) a 0, MatrixLinearNs1204 z (ev w 2)) (combinatoricsGraphDef_88 : PolynomialRingsNs748 (N.CoreArithmeticNs3758.rho D) (ev w 2)) (m : ℤ) :
    PolynomialRingsNs1066 D x (T ^ matrix_linear_eq_lem_9940 n) (IsSubmoduleLePred18 w m) := by
  have M := (card_prod_eq_lem_8 D).convexMeasureDef_606 x B.1
  have C := Z.C
  have t := B.2.1
  obtain ⟨φ, r⟩ := N.CoreArithmeticNs3758.IsMvpolyPolyCoeffNeZeroPred (D := D)
  choose π p1 p2 using fun m => matrix_linear_iff_of_submodule_lem_24 (N.A.matrix_linear_prop_lem_1524 M R i r (fun φ ψ u x z => (WittSubspaceNs26.matrix_linear_mem_lem_958 _ _).trans (by
    rw [matrix_linear_eq_lem_2948, matrix_linear_eq_lem_8452, show abs_ne_zero_lem_140 D (matrix_linear_prop_of_prime_lem_26 (ψ ∘ u)) x = 0 from z, map_zero, Rat.cast_zero])) combinatoricsGraphDef_88 m)
  have polynomial_rings_lt_lem_158 : CoreArithmeticNs632 (combinatoricsGraphDef_40 P) a 0 ≤ IsSubmoduleLePred18 w 0 := fun z k => (N.A.matrix_linear_iff_lem_746 M R i).2 (st z k)
  obtain ⟨s, hs⟩ : ∃ s : Finset (Fin D.n), ∀ j, j ∈ s ↔ 0 ≤ a (some j) := ⟨Finset.univ.filter fun j => 0 ≤ a (some j), by simp⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ j ∈ s, abs_ne_zero_lem_140 D (combinatoricsGraphDef_40 P j) w • mvpoly_poly_tot_deg_le_lem_236 P j := ⟨_, rfl⟩
  have u1 : u ∈ abelianHeightsDef_72 D.n := hu ▸ sum_mem fun j k => matrix_linear_mem_lem_1932 (by
    rw [N.A.matrix_linear_eq_lem_3210 M R i p2 (polynomial_rings_lt_lem_158 (submodule_le_lem_34 ((hs j).1 k) (tensor_liouville_mem_lem_48 j)))]
    exact matrix_linear_dvd_lem_14 fun v q => matrix_linear_exists_lem_448 (matrix_linear_exists_lem_610 j) (sub_mem (sub_mem (add_mem (add_mem (add_mem (p1 2 v q) (p1 1 v q)) (p1 0 v q))
      (p1 (-1) v q)) q) q)) (matrix_linear_mem_lem_484 _)
  have core_arithmetic_eq_lem_20322 : u - matrixDef_2 D • w ∈ CoreArithmeticNs632 (combinatoricsGraphDef_40 P) a 1 := by
    rw [N.A.sum_eq_lem_1270 C (matrix_linear_eq_lem_6460 (P := P)), ← Finset.sum_add_sum_compl s, hu, sub_add_cancel_left, neg_mem_iff]
    exact sum_mem fun j k => Submodule.smul_mem _ _ (submodule_le_lem_34 (by have := mt (hs j).2 (Finset.mem_compl.1 k); omega) (matrix_linear_mem_lem_468 Z j))
  have polynomial_rings_eq_lem_5644 := (R.polynomial_rings_eq_lem_5644 M).trans ((matrix_linear_le_lem_1386 (matrix_linear_mem_lem_2604 B.1)).trans (matrix_linear_le_lem_1394 l t))
  have matrix_linear_lt_lem_352 : (-4) ^ 2 ≤ T ^ 4 := by linarith [pow_le_pow_left₀ zero_le_two t 4]
  have h_step_hyp_35734 : 𝐐[D, x] w w ≤ T ^ (4 + (n + n)) := by
    rw [R.eq, matrix_linear_le_lem_2160]
    exact artin_galois_le_lem_212 t matrix_linear_lt_lem_352 ((C.mvpoly_poly_lin_indep_le_lem _ _).trans (artin_galois_le_lem_212 t polynomial_rings_eq_lem_5644 ((C.matrix_linear_eq_lem_3416 _ _).trans_le polynomial_rings_eq_lem_5644) (C.complex_analytic_le_lem_20 _))) (C.complex_analytic_le_lem_20 _)
  have wittMvpolyPolyDef_84 : 𝐐[D, x] u u ≤ T ^ (4 * n + 5 + complexAnalyticDef_42 n) := hu ▸ (C.card_sum_le_lem_124 fun j _ => (matrix_linear_le_lem_2160 _ _).trans_le (artin_galois_le_lem_212 t ((C.matrix_linear_eq_lem_6312 _ _).trans
    (artin_galois_le_lem_212 t (B.mvpoly_poly_eq_lem j) h_step_hyp_35734 (C.complex_analytic_le_lem_20 _))) ((B.det_sum_exists_lem l).2 j) (C.complex_analytic_le_lem_20 _))).trans ((artin_galois_le_lem_212 t (combinatorics_graph_le_lem_3122 t (Nat.cast_nonneg _)
      (matrix_linear_le_lem_1394 ((Finset.card_le_univ s).trans ((Fintype.card_fin _).trans_le l)) t)) le_rfl (by positivity)).trans (computable_le_lem_16 t (by omega)))
  obtain ⟨v1, v2, -⟩ := N.A.matrix_linear_ne_zero_lem_104 M R i
  have top : PolynomialRingsNs1066 D x (T ^ 1) ⊤ := ⟨_, Set.forall_mem_range.2 fun j => ⟨matrix_linear_exists_lem_610 j, B.mvpoly_poly_eq_lem j⟩, (combinatoricsGraphDef_40 P).span_eq.symm⟩
  have step : ∀ k : ℕ, k ≤ 4 → PolynomialRingsNs1066 D x (T ^ (1 + (4 * n + 5 + complexAnalyticDef_42 n + 1 + 1) * n * k)) (IsSubmoduleLePred18 w (k - 2)) := fun k q => by
    induction k with
    | zero => exact (v2 ((0 : ℕ) - 2) (by norm_num)).symm ▸ top
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) - 2 = k - 2 + 1 by omega, (N.A.matrix_linear_eq_lem_14030 M R i).1.IsAbsExistsPred156 (N.A.abs_lt_lem_14 i) matrix_linear_ne_zero_lem_652 (polynomial_rings_lt_lem_158 (submodule_le_lem_34 zero_le_one core_arithmetic_eq_lem_20322))
        (Z.F.witt_subspace_exists_lem_2 fun b v m => submodule_le_lem_34 (add_comm b 1).le (Z.F.matrix_linear_le_of_matrix_lem_2 _ _ _ core_arithmetic_eq_lem_20322 _ m)), add_sub_cancel]
      refine ((ih (by omega)).map t (j := 4 * n + 5 + complexAnalyticDef_42 n + 1 + 1) (fun v m => ?_) _).mono (computable_le_lem_16 t ?_)
      · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LieAlgebra.ad_apply]
        refine ⟨sub_mem (matrix_linear_exists_lem_448 u1 m) (matrix_linear_mem_lem_1932 ⟨(k - 2) * (matrix_linear_mem_lem_2370 D.L ℤ).det, by rw [Int.cast_mul, matrixDef_2]⟩ m), (C.tensor_liouville_eq_lem_36 _ _).trans ?_⟩
        have linear_recurrence_eq_lem_844 : (k : ℝ) ≤ 4 := by exact_mod_cast k.le_succ.trans q
        have d := core_arithmetic_eq_lem_14088 t wittMvpolyPolyDef_84 (((mul_pow ((k - 2 : ℤ) : ℝ) _ 2).trans_le (artin_galois_le_lem_212 t (le_trans (by
          push_cast; nlinarith [k.cast_nonneg (α := ℝ)]) matrix_linear_lt_lem_352) (B.det_sum_exists_lem l).1 (sq_nonneg _))).trans (computable_le_lem_16 t (by omega)))
        rw [matrix_linear_le_lem_2160]
        linarith [mul_le_mul_of_nonneg_right (core_arithmetic_eq_lem_14088 t d d) (C.complex_analytic_le_lem_20 v), C.mvpoly_poly_lin_indep_le_lem u v]
      · rw [Module.finrank_fin_fun, mul_add_one, add_assoc 1]
        gcongr
  rcases (by omega : 3 ≤ m ∨ m ≤ -2 ∨ (m + 2).toNat ≤ 4 ∧ m = (m + 2).toNat - 2) with q | q | ⟨q, e⟩
  · exact ⟨∅, by simp, (v1 m q).trans Submodule.span_empty.symm⟩
  · exact v2 m q ▸ top.mono (computable_le_lem_16 t (Nat.le_add_right _ _))
  · rw [e]
    exact (step _ q).mono (computable_le_lem_16 t (by rw [matrix_linear_eq_lem_9940]; gcongr))

theorem lin_indep_submodule_exists_lem_2 (m : x ∈ D.X) (l : D.n ≤ n) (t : 2 ≤ T) {e : ℕ} (g : PolynomialRingsNs1066 D x (T ^ e) S) (k : u ∈ S) : ∃ (m : ℕ) (N : Fin m → IsPolynomialRingsEqPred490 D.n ℤ),
    LinearIndependent ℤ N ∧ S = Submodule.span ℝ (Set.range fun j => card_iff_lem_18 (N j)) ∧
      ∀ j, 𝐐[D, x] (card_iff_lem_18 (N j) - u) (card_iff_lem_18 (N j) - u) ≤ T ^ (2 + (n + n + e) + 1 + 1) := by
  obtain ⟨s, a, rfl⟩ := g
  obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  obtain ⟨μ, b⟩ := det_exists_lem_6 m (fun j => (a _ (f1 j)).2) (Submodule.smul_mem _ (2 : ℝ)⁻¹ (f2.ge k))
  choose N hN using fun j => add_mem (matrix_linear_mem_lem_1932 (c := 2) ⟨2, by norm_num⟩ (sum_mem (t := Finset.univ) fun i _ =>
    matrix_linear_mem_lem_1932 ⟨μ i, rfl⟩ (a _ (f1 i)).1)) (a _ (f1 j)).1
  replace hN : ∀ j, card_iff_lem_18 (N j) = _ := hN
  have li : LinearIndependent ℝ fun j => card_iff_lem_18 (N j) := Fintype.linearIndependent_iff.2 fun g z => by
    have linear_recurrence_eq_lem_486 := Fintype.linearIndependent_iff.1 linear_recurrence_eq_lem_228 (fun i => (∑ j, g j) * (2 * μ i) + g i) (by
      simpa only [hN, smul_add, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ← Finset.sum_smul] using z)
    have linear_recurrence_eq_lem_500 : (∑ j, g j) * ((2 * ∑ i, μ i + 1 : ℤ) : ℝ) = 0 := by
      have := Finset.sum_eq_zero (s := Finset.univ) fun i _ => linear_recurrence_eq_lem_486 i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
      push_cast
      linarith
    simpa only [(mul_eq_zero.1 linear_recurrence_eq_lem_500).resolve_right (Int.cast_ne_zero.2 (by omega)), zero_mul, zero_add] using linear_recurrence_eq_lem_486
  have C := matrix_linear_le_lem_368 m
  refine ⟨_, N, .of_comp (matrixLinearDef_154 _).toIntLinearMap (li.restrict_scalars' ℤ), (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) ((finrank_span_eq_card li).trans (Fintype.card_fin _))).symm, fun j => ?_⟩
  · rw [hN]
    exact add_mem (Submodule.smul_mem _ _ (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (f1 i))))
      (Submodule.subset_span (f1 j))
  · have d := core_arithmetic_eq_lem_14088 t (artin_galois_le_lem_212 t (pow_le_pow_left₀ zero_le_two t 2) (b.trans (artin_galois_le_lem_212 t (combinatorics_graph_le_lem_3122 t (Nat.cast_nonneg _) (matrix_linear_le_lem_1394 ((Fintype.card_fin _).trans_le
      ((Submodule.finrank_le _).trans ((Module.finrank_fin_fun ℝ).trans_le l))) t)) le_rfl (by positivity))) (C.complex_analytic_le_lem_20 _))
      ((a _ (f1 j)).2.trans (computable_le_lem_16 t (by omega)))
    rw [hN, show (2 : ℝ) • ∑ i, (μ i : ℝ) • f i + f j - u = (2 : ℝ) • (∑ i, (μ i : ℝ) • f i - (2 : ℝ)⁻¹ • u) + f j by module]
    refine (C.core_arithmetic_eq_lem_16788 _ _).trans ?_
    rw [matrix_linear_le_lem_2160]
    linarith [core_arithmetic_eq_lem_14088 t d d]

def matrix_linear_le_of_mvpoly_poly_lem_2 {W : ℤ → Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)} (m0 : x ∈ D.X) (R : CoreArithmeticNs1322 (polynomial_rings_eq_lem_48 D x) x E w) (F : CoreArithmeticNs2402 W) (F' : Dual (abs_ne_zero_lem_140 D) W)
    (st : ∀ z ∈ W 0, MatrixLinearNs1204 z (ev w 2)) {m : ℕ} {ν : Fin m → IsPolynomialRingsEqPred490 D.n ℤ} (li : LinearIndependent ℤ ν)
    (hN : ∀ j, card_iff_lem_18 (ν j) ∈ CoreArithmeticNs100 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D x) x w 0) : D.MatrixLinearNs1498 :=
  ⟨m, ν, ∅, ⟨isCompact_empty, Set.empty_subset _⟩, li, N.CoreArithmeticNs3758.polynomialRingsDef_124 (card_prod_eq_lem_8 D) m0 R hN,
    ((card_prod_eq_lem_8 D).IsMatrixLinearPropPred m0 R F F' st).elim fun _ tac_step_4 => N.CoreArithmeticNs3758.nat_deg_exists_lem_2 (card_prod_eq_lem_8 D) m0 R hN tac_step_4 N.CoreArithmeticNs1438.core_arithmetic_eq_lem_16762, 0, fun _ _ _ h => h.elim⟩

theorem matrix_linear_exists_lem_564 : IsSubmoduleLogSumExistsPred := fun n => by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 + (n + n + matrix_linear_eq_lem_9940 n) + 1 + 1 := ⟨_, rfl⟩
  refine ⟨2 * δ + 3 * n + 14, by omega, fun D l T C y x h s τ κ C0 g polynomial_rings_iff_lem_218 => ?_⟩
  obtain ⟨P, a, ψ, Z, B, rfl⟩ := log_exists_lem_38 g
  have M := (card_prod_eq_lem_8 D).convexMeasureDef_606 x B.1
  have C := Z.C
  have t := B.2.1
  have matrixLinearDef_936 := mul_pos (Nat.cast_pos.2 C0) (Real.log_pos (show (1 : ℝ) < T by linarith))
  obtain ⟨φ, r⟩ := N.CoreArithmeticNs3758.IsMvpolyPolyCoeffNeZeroPred (D := D)
  obtain ⟨_, e, b, -, O, F, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (card_prod_eq_lem_8 D).matrixDef_10 r Z.F Z.D
    (fun b => submodule_eq_lem_358 (P := P) a b ▸ fun φ _ m => submodule_iff_lem_144 (matrix_linear_iff_lem_1258.1 m φ)) B.1
  obtain ⟨st, combinatoricsGraphDef_88⟩ := polynomial_rings_eq_lem_3516 Finset.univ (by simp)
  have R := O.det_eq_lem_342 M F Finset.univ
  have IsSumEqZeroPred24 := F.IsSumEqZeroPred24 Finset.univ
  have e1 : ∑ i, e i ∈ CoreArithmeticNs632 (combinatoricsGraphDef_40 P) a 1 := sum_mem fun i _ => submodule_le_lem_34 (mvpoly_poly_eq_lem_1986 i).1 (mvpoly_poly_eq_lem_1986 i).2.2.1
  replace polynomial_rings_eq_lem_4406 := polynomial_rings_eq_lem_4406.1
  rw [Finset.sum_add_distrib, ← map_sum] at polynomial_rings_eq_lem_4406
  generalize ∑ i, e i = E, N.A.MatrixLinearNs718.submoduleAbsDef e (polynomial_rings_eq_lem_48 D x ∘ e) Finset.univ = w at R IsSumEqZeroPred24 st combinatoricsGraphDef_88 e1 polynomial_rings_eq_lem_4406
  have linear_recurrence_eq_lem_476 : ∀ j, polynomial_rings_eq_lem_48 D x (κ j) = -κ j := fun j => matrix_linear_iff_lem_396.1 (polynomial_rings_iff_lem_218.pos j).2.2.1
  obtain ⟨ε, f1, f2⟩ := N.A.matrixLinearDef_1116 M (τ := τ) linear_recurrence_eq_lem_476 (fun j => by
    have := (polynomial_rings_iff_lem_218.pos j).2.2.2
    rwa [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this) polynomial_rings_iff_lem_218.matrix_linear_eq_lem_5210
  rw [← polynomial_rings_iff_lem_218.sum] at f1 f2
  have key : ∀ g, N.MatrixLinearNs34 D g → g *ᵥ x = x → g *ᵥ h = h → g *ᵥ ∑ j, ε j = E := fun g u p q => by
    refine N.A.matrix_linear_eq_of_mvpoly_poly_lem_8 C Z.F Z.D ?_ e1 (Z.polynomial_rings_eq_lem_776 matrixLinearDef_936 ?_) polynomial_rings_eq_lem_4406
    · rw [mulVec_sum]
      exact sum_mem fun j _ => (Z.nat_deg_exists_lem_2 (by rw [← mulVec_smul, ← (f1 j).1, matrix_linear_eq_lem_9224 u, q]) (polynomial_rings_iff_lem_218.pos j).1).1
    · have := congrArg (g *ᵥ ·) f2
      simpa only [matrix_linear_eq_lem_9224 u, q, mulVec_zero, mulVec_sub, mulVec_add, ← matrix_linear_eq_lem_11328 u, p] using this
  have e0 := key 1 ⟨by simp, fun _ => by simp⟩ (one_mulVec _) (one_mulVec _)
  rw [one_mulVec] at e0
  rw [e0] at key
  have sq : ∀ v, polynomial_rings_eq_lem_48 D x v = -v → ⁅⁅v, x⁆, x⁆ = -v := fun v p => by
    rw [← lie_skew, ← lie_skew v, lie_neg, neg_neg]
    exact matrix_linear_iff_lem_1210.1 p
  have abs_ne_zero_lem_140 : polynomial_rings_eq_lem_48 D x (∑ j, κ j) = -∑ j, κ j := by simp only [map_sum, linear_recurrence_eq_lem_476, Finset.sum_neg_distrib]
  have e2 : E - polynomial_rings_eq_lem_48 D x E = ⁅∑ j, κ j, x⁆ := by
    rw [← e0, map_sum, ← Finset.sum_sub_distrib, sum_lie]
    exact Finset.sum_congr rfl fun j _ => (f1 j).2
  obtain rfl : w = (2 : ℝ) • ∑ j, κ j := by
    have convexMeasureDef_642 := (R.convexMeasureDef_642 M (submodule_matrix_mem_lem_30.2 R.top)).2
    have l1 := congrArg (polynomial_rings_eq_lem_48 D x) convexMeasureDef_642
    have sqrtNormIntegralDef := sq _ abs_ne_zero_lem_140
    rw [C.lie, C.lie, M.fix, C.sq, ← lie_skew _ E] at l1
    rw [← e2, sub_lie, convexMeasureDef_642, l1] at sqrtNormIntegralDef
    rw [R.eq]
    linear_combination (norm := module) (-2 : ℝ) • sqrtNormIntegralDef
  have G := gen Z B l R IsSumEqZeroPred24 st combinatoricsGraphDef_88
  have submoduleDef_184 : ∀ v, v ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 ↔ ⁅∑ j, κ j, v⁆ = v := fun v => by
    rw [submodule_matrix_mem_lem_30, smul_lie, smul_right_inj (two_ne_zero' ℝ)]
  have p : (0 : ℝ) < T ^ (2 + (δ + n) + 1) := by positivity
  obtain ⟨m, ν, li, sp, norm_sum_eq_lem_28⟩ := lin_indep_submodule_exists_lem_2 B.1 l t ((N.A.matrix_linear_ne_zero_lem_104 M R IsSumEqZeroPred24).2.2 ▸ G 2)
    (Submodule.smul_mem _ (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) (submodule_matrix_mem_lem_30.2 R.top))
  rw [← hδ] at norm_sum_eq_lem_28
  have matrixDef_400 := (matrix_linear_le_lem_1386 (matrix_linear_mem_lem_2604 B.1)).trans (matrix_linear_le_lem_1394 l t)
  have t2 := pow_le_pow_left₀ zero_le_two t 2
  have nm : ∀ j, card_iff_lem_18 (ν j) ∈ ev _ 2 := fun j => sp.ge (Submodule.subset_span ⟨j, rfl⟩)
  have cn := fun j => (artin_galois_le_lem_212 t t2 (artin_galois_le_lem_212 t (norm_sum_eq_lem_28 j) matrixDef_400 (C.complex_analytic_le_lem_20 _)) (mul_nonneg (C.complex_analytic_le_lem_20 _) (C.complex_analytic_le_lem_20 _))).trans_lt
    ((pow_lt_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul (T : ℝ) (2 + (δ + n) + 1) 2))
  have artinGaloisDef_94 : ∀ j, 𝐐[D, x] (card_iff_lem_18 (ν j)) (card_iff_lem_18 (ν j)) ≤ T ^ (2 * δ + 3 * n + 8 + 1 + 1) := fun j => by
    have d := core_arithmetic_eq_lem_14088 t (i := 2 * δ + 3 * n + 8) ((norm_sum_eq_lem_28 j).trans (computable_le_lem_16 t (by omega))) ((artin_galois_le_lem_212 t (artin_galois_le_lem_212 t t2 (combinatorics_graph_le_lem_3122 t p.le le_rfl) (sq_nonneg _))
      ((R.polynomial_rings_eq_lem_5644 M).trans matrixDef_400) (C.complex_analytic_le_lem_20 _)).trans (computable_le_lem_16 t (by omega)))
    have := C.core_arithmetic_eq_lem_16788 (card_iff_lem_18 (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E) ((-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E)
    rw [sub_add_cancel, matrix_linear_le_lem_2160, mul_pow, neg_sq] at this
    linarith [core_arithmetic_eq_lem_14088 t d d]
  refine ⟨fun j => (Z.nat_deg_exists_lem_2 (f1 j).1 (polynomial_rings_iff_lem_218.pos j).1).2 fun z => (polynomial_rings_iff_lem_218.pos j).2.1 (neg_eq_zero.1 ?_), fun μ => ?_,
    ⟨matrix_linear_le_of_mvpoly_poly_lem_2 B.1 R Z.F Z.D st li fun j => (N.A.matrix_linear_ne_zero_lem_42 M R p (nm j) (by linarith [cn j])).1, ⟨⟨B.1, (matrix_linear_iff_lem_1196 (matrix_linear_mem_lem_2604 B.1)).2 abs_ne_zero_lem_140⟩, ?_,
      by simpa only [Pi.one_apply, one_smul] using polynomial_rings_iff_lem_218.IsConvexMeasureLtPred44 1, fun v => (submoduleDef_184 v).symm.trans (SetLike.ext_iff.1 sp v)⟩,
        fun j => (matrix_linear_eq_zero_lem_976 _ _).trans_le ((artinGaloisDef_94 j).trans (computable_le_lem_16 t (by omega)))⟩, fun α s0 u core_arithmetic_eq_lem_20322 ⟨q, q0, witt_subspace_eq_lem_336, d⟩ wittMvpolyPolyDef_84 u4 => ?_⟩
  · rw [← sq _ (linear_recurrence_eq_lem_476 j), ← (f1 j).2, z, map_zero, sub_zero, zero_lie]
  · obtain ⟨S, s1, s2⟩ := G ⌈2 * μ⌉
    refine ⟨card_iff_lem_18 ⁻¹' S, fun v m => (matrix_linear_eq_zero_lem_976 _ _).trans_le ((s1 _ m).2.trans (computable_le_lem_16 t (by omega))), (N.A.matrix_linear_eq_zero_lem_1324 IsSumEqZeroPred24 μ).trans ?_⟩
    rw [s2, Set.image_preimage_eq_of_subset (f := card_iff_lem_18) fun v m => (s1 v m).1]
  · have linear_recurrence_eq_lem_486 := (submoduleDef_184 E).1 (submodule_matrix_mem_lem_30.2 R.top)
    have linear_recurrence_eq_lem_500 := C.matrix_linear_eq_lem_7938 abs_ne_zero_lem_140 (linear_recurrence_eq_lem_486.trans (one_smul ℝ E).symm)
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    show ⁅∑ j, κ j, ⁅∑ j, κ j, ⁅∑ j, κ j, x⁆⁆⁆ = ⁅∑ j, κ j, x⁆
    simp only [← e2, lie_sub, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, neg_one_smul, lie_neg, neg_neg]
  replace wittMvpolyPolyDef_84 : artin_galois_iff_lem_86 α *ᵥ x = x := wittMvpolyPolyDef_84
  have a1 := key _ u.1 wittMvpolyPolyDef_84 u4
  have a2 : ∀ v, 𝐐[D, x] (v + artin_galois_iff_lem_86 α *ᵥ v) (v + artin_galois_iff_lem_86 α *ᵥ v) ≤ 4 * 𝐐[D, x] v v := fun v => by
    have := matrix_linear_exists_lem_320 u.1 x v v
    rw [wittMvpolyPolyDef_84] at this
    linarith [C.core_arithmetic_eq_lem_16788 v (artin_galois_iff_lem_86 α *ᵥ v)]
  have a3 : artin_galois_iff_lem_86 α *ᵥ (2 : ℝ) • ∑ j, κ j = (2 : ℝ) • ∑ j, κ j := by rw [R.eq, mulVec_smul, matrix_linear_eq_lem_9224 u.1, ← matrix_linear_eq_lem_11328 u.1, wittMvpolyPolyDef_84, a1]
  have PolynomialRingsNs1206 : E ≠ 0 := fun z => (polynomial_rings_iff_lem_218.pos ⟨0, s0⟩).2.1 (neg_eq_zero.1 (by
    have linear_recurrence_eq_lem_486 := (polynomial_rings_iff_lem_218.pos ⟨0, s0⟩).2.2.2
    have linear_recurrence_eq_lem_500 := congrArg (⁅κ ⟨0, s0⟩, ·⁆) e2
    simp only [z, map_zero, sub_zero, lie_zero, sum_lie, lie_sum] at linear_recurrence_eq_lem_500
    replace linear_recurrence_eq_lem_500 := linear_recurrence_eq_lem_500.trans (Finset.sum_eq_single ⟨0, s0⟩ (fun j _ v => (polynomial_rings_iff_lem_218.matrix_linear_eq_lem_5210 ⟨0, s0⟩ j v.symm).2) (by simp))
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at linear_recurrence_eq_lem_486
    rw [← sq _ (linear_recurrence_eq_lem_476 _), ← show ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, x⁆⁆⁆ = ⁅κ ⟨0, s0⟩, x⁆ from linear_recurrence_eq_lem_486, ← linear_recurrence_eq_lem_500, lie_zero, zero_lie]))
  obtain ⟨j⟩ : Nonempty (Fin m) := not_isEmpty_iff.1 fun _ => PolynomialRingsNs1206 (by
    simpa only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] using sp.le (submodule_matrix_mem_lem_30.2 R.top))
  obtain ⟨V, hV⟩ := add_mem (matrix_linear_mem_lem_1932 (c := q) ⟨q, rfl⟩ (matrix_linear_mem_lem_484 (ν j))) (matrix_linear_mem_lem_1806 d (matrix_linear_mem_lem_484 (ν j)))
  replace hV : card_iff_lem_18 V = (q : ℝ) • (card_iff_lem_18 (ν j) + artin_galois_iff_lem_86 α *ᵥ card_iff_lem_18 (ν j)) := hV.trans (smul_add _ _ _).symm
  have q' : (0 : ℝ) < q := Nat.cast_pos.2 q0
  have v1 : card_iff_lem_18 V ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 := hV ▸ Submodule.smul_mem _ _ (add_mem (nm j) (submodule_matrix_mem_lem_30.2 (by
    rw [← mulVec_smul, ← submodule_matrix_mem_lem_30.1 (nm j), matrix_linear_eq_lem_9224 u.1, a3])))
  obtain ⟨v2, v3⟩ := N.A.matrix_linear_ne_zero_lem_42 M R (s := 2 * q * T ^ (2 + (δ + n) + 1)) (by positivity) v1 (by
    obtain ⟨z, hz⟩ : ∃ z, z = card_iff_lem_18 (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E := ⟨_, rfl⟩
    have := cn j
    rw [← hz] at this
    rw [show card_iff_lem_18 V - _ = (q : ℝ) • (z + artin_galois_iff_lem_86 α *ᵥ z) by rw [hV, hz, mulVec_sub, mulVec_smul, a1]; module, matrix_linear_le_lem_2160]
    nlinarith [mul_lt_mul_of_pos_left this (pow_pos q' 2),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (a2 z) (C.complex_analytic_le_lem_20 x)) (sq_nonneg (q : ℝ))])
  refine ⟨matrix_linear_le_of_mvpoly_poly_lem_2 B.1 R Z.F Z.D st (ν := fun _ : Fin 1 => V) (linearIndependent_unique_iff.2 fun z => v3 PolynomialRingsNs1206
    ((congrArg card_iff_lem_18 z).trans (map_zero (matrixLinearDef_154 _)))) fun _ => v2, (0 : Fin 1), ?_, ?_⟩
  · show artin_galois_iff_lem_86 α *ᵥ card_iff_lem_18 V = card_iff_lem_18 V
    rw [hV, mulVec_smul, mulVec_add, mulVec_mulVec, ← card_exists_lem_12, core_arithmetic_eq_lem_20322, show artin_galois_iff_lem_86 1 = 1 from matrix_eq_lem_870, one_mulVec, add_comm]
  have matrix_linear_le_lem_1238 : card_iff_lem_18 V ∈ CoreArithmeticNs632 (combinatoricsGraphDef_40 P) a (- -1) := (Z.D _ _).2 fun z k => (C.symm _ _).trans (((N.A.matrix_linear_eq_lem_14030 M R IsSumEqZeroPred24).2 0 z).1
    ((N.A.matrix_linear_iff_lem_746 M R IsSumEqZeroPred24).2 (st z k)) _ (N.A.submodule_ne_zero_lem_22 (by norm_num) (submodule_matrix_mem_lem_30.1 v1)))
  have primeSpectrumIdealPrimeDef_4 := deriv_norm_integral_le_lem_2 Z matrix_linear_le_lem_1238 fun i k => (Z.abelian_heights_eq_lem_3072 i none (by have := Z.z.1; omega)).trans_eq (by rw [Z.z.1, Z.z.2.1, sub_zero])
  have v6 : 𝐐[D, x] (card_iff_lem_18 V) (card_iff_lem_18 V) ≤ T ^ (2 * δ + 3 * n + 14) := by
    rw [hV, matrix_linear_le_lem_2160]
    exact (artin_galois_le_lem_212 t (pow_le_pow_left₀ q'.le (Nat.cast_le.2 witt_subspace_eq_lem_336) 2) ((a2 _).trans (artin_galois_le_lem_212 t (i := 2) (by linarith) (artinGaloisDef_94 j) (C.complex_analytic_le_lem_20 _)))
      (C.complex_analytic_le_lem_20 _)).trans (computable_le_lem_16 t (by omega))
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), inv_pow, le_inv_mul_iff₀ (by positivity)] at primeSpectrumIdealPrimeDef_4
  refine le_trans ?_ (primeSpectrumIdealPrimeDef_4.trans v6)
  rw [matrix_linear_eq_zero_lem_976]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero) ((matrix_linear_le_lem_368 ((card_prod_eq_lem_8 D).mem _ _ B.1)).complex_analytic_le_lem_20 _)

theorem matrix_linear_eq_lem_10970 : IsMatrixLinearEqPred962 := fun _ _ => matrix_linear_exists_lem_564

end PureShimura.CoreArithmeticNs3740.U
