import Proofs.ComplexAnalytic.QComplexAnalyticEq
import Proofs.ArtinGalois.CoreArithmeticNs1968MatrixLinearNs1736
import Proofs.ArtinGalois.CoreArithmeticNs1734MatrixMem252

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.Q
open Matrix Complex PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K PureShimura.L Filter Topology
variable {D : PolynomialRingsNs280} {s : PolynomialRingsNs1658} {E : MatrixLinearNs718 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : CoreArithmeticNs1920 s.s.N ℂ} {x y : IsPolynomialRingsEqPred490 D.n ℝ}
  {Z Z' a : IsPolynomialRingsEqPred490 s.s.N ℂ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs s.l} {U : MatrixLinearNs1520 D.n} {t : IsPolynomialRingsEqPred490 D.n ℤ}

theorem complex_analytic_eq_lem_12 (h : AbelianHeightsNs112 s.H s.μ Λ Z) : AbelianHeightsNs112 s.H s.μ Λ (-Z) := fun i e => h i (neg_ne_zero.1 e)
theorem core_arithmetic_eq_lem_20374 (h : AbelianHeightsNs112 s.H s.μ Λ Z) (k : AbelianHeightsNs112 s.H s.μ Λ Z') : AbelianHeightsNs112 s.H s.μ Λ (Z + Z') :=
  LinearRecurrenceNs128.add (H := s.H) (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ Λ}) h k
theorem complex_analytic_mem_lem_22 (h : IsMultiplicativeSpectrumPoint s.H Λ q) (k : a ∈ contDef_50 s Λ) : q *ᵥ a ∈ contDef_50 s Λ := 
  show LinearRecurrenceNs128 s.H Λ (q *ᵥ a) from h.matrix_linear_eq_lem_120 (show LinearRecurrenceNs128 s.H Λ a from k) fun _ b _ c => Λ.add_mem b c
theorem complex_analytic_iff_lem_54 (k : a ∈ contDef_50 s Λ) : AbelianHeightsNs112 s.H s.μ Λ (MatrixLinearNs16 s.H s.μ ℂ *ᵥ a) :=
  matrix_linear_eq_lem_9566 (by rw [mulVec_mulVec, CoreArithmeticNs170]) (complex_analytic_mem_lem_22 (linear_recurrence_eq_lem_772 Λ.zero_mem _) k)
theorem complex_analytic_iff_lem_8 : MatrixLinearNs1736 s Λ a ↔ ∀ Z, AbelianHeightsNs112 s.H s.μ Λ Z → MatrixLinearNs16 s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ a ∈ contDef_50 s Λ :=
  forall₂_congr fun Z _ => forall_congr' fun i => by
    rw [MatrixLinearNs16, mulVec_diagonal]; split_ifs with h <;> simp [h]
theorem complex_analytic_eq_lem_488 (h : IsArtinGaloisNeZeroPred6 s.H Λ q) (f : CoreArithmeticNs3732 s.H s.μ q) (k : MatrixLinearNs1736 s Λ a) : MatrixLinearNs1736 s Λ (q *ᵥ a) := complex_analytic_iff_lem_8.2 fun Z l i n => by
  by_contra c
  obtain ⟨P, e⟩ := (((CombinatoricsGraphNs8.polynomial_rings_eq_lem_6.smul (-1)).ex (.const (q *ᵥ a))).matrix_linear_prop_of_mvpoly_poly_lem_16 (MatrixLinearNs16 s.H s.μ ℂ)).ev i
  simp only [neg_one_smul] at e
  refine n ((e Z).symm.trans (one_smul ℂ Z ▸ congrFun ((AnalyticOnNhd.eval_linearMap (LinearMap.toSpanSingleton ℂ _ Z)
    P).eq_of_eventuallyEq analyticOnNhd_const (Eventually.mono (nhdsWithin_univ (0 : ℂ) ▸ complex_analytic_eventually_of_cont_lem
      (g := fun z : ℂ => ex s.H (-(z • Z)) * q) ((cont_eq_lem_214.comp (by fun_prop)).mul continuous_const).continuousWithinAt (by
        simpa only [zero_smul, neg_zero, core_arithmetic_eq_zero_lem_780, one_mul] using (tac_step_4 s).ideal_det_abs_le_lem h f)) fun z u => (e (z • Z)).trans ?_)) 1))
  have b := linear_recurrence_eq_lem_954 ((tac_step_4 s).linear_recurrence_eq_lem_116 (complex_analytic_eq_lem_12 (complex_analytic_eq_lem_994 l z))) h
  obtain ⟨W, ⟨w, g⟩, -⟩ := (tac_step_4 s).matrix_linear_mem_of_mvpoly_poly_lem_134 b u
  have := complex_analytic_iff_lem_54 (complex_analytic_mem_lem_22 (linear_recurrence_eq_lem_954 b ((tac_step_4 s).linear_recurrence_eq_lem_116 w)).2 (complex_analytic_iff_lem_8.1 k W w))
  rw [mulVec_mulVec, mulVec_mulVec, ((tac_step_4 s).matrix_iff_lem_112.1 g).1, mulVec_mulVec, mul_assoc, mul_assoc, (complex_analytic_eq_zero_lem_18 (complex_analytic_eq_zero_lem_60 w)).2, mul_one,
    ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact by_contra fun n => c (this i n).2
theorem complex_analytic_eq_lem_206 (p : PolynomialRingsNs8 s E Z x) (p' : PolynomialRingsNs8 s E Z' x) (l : AbelianHeightsNs112 s.H s.μ ⊤ Z) (l' : AbelianHeightsNs112 s.H s.μ ⊤ Z') : Z = Z' := by
  obtain ⟨q, -, f, e⟩ := complex_analytic_exists_lem_66 (matrix_iff_lem_108.2 p) (matrix_iff_lem_108.2 p')
  obtain ⟨-, ⟨S, h⟩, -⟩ := mvpoly_poly_eq_lem_294.1 (matrix_iff_lem_108.2 p)
  have := (tac_step_4 s).matrix_linear_eq_zero_lem_1332 f
  have k : (q * (ex s.H (-Z) * E) : Matrix _ _ ℂ) = ex s.H (-Z' + Z) * (ex s.H (-Z) * E) := e.symm.trans (by
    rw [← Matrix.mul_assoc, ← (tac_step_4 s).artin_galois_eq_lem_10166 (core_arithmetic_eq_lem_20374 (complex_analytic_eq_lem_12 l') l) (complex_analytic_eq_lem_12 l), add_neg_cancel_right])
  rwa [← h.sum_eq_lem_1098 (tac_step_4 s).h, mulVec_mulVec _ q, k, ← mulVec_mulVec, h.sum_eq_lem_1098, (tac_step_4 s).linear_recurrence_eq_lem_610 (core_arithmetic_eq_lem_20374 (complex_analytic_eq_lem_12 l') l), mulVec_add, (tac_step_4 s).matrix_linear_eq_zero_lem_1294, zero_add, matrix_linear_eq_zero_lem_504 (core_arithmetic_eq_lem_20374 (complex_analytic_eq_lem_12 l') l),
    neg_add_eq_zero, eq_comm] at this
theorem combinatorics_graph_iff_lem_90 : Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 U : Set (IsPolynomialRingsEqPred490 D.n ℝ))) = core_arithmetic_le_lem U := le_antisymm (Submodule.span_le.2
  (Set.image_subset_iff.2 fun _ a => convex_measure_iff_lem_52.2 fun φ => matrix_linear_iff_lem_1258.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)))
  (Submodule.span_mono (Set.image_subset_iff.2 fun _ a => ⟨_, submodule_iff_lem_144 a, rfl⟩))
theorem submodule_mem_lem_322 (G : GeneralPosition D U t y) {v : IsPolynomialRingsEqPred490 D.n ℂ} (m : v ∈ core_arithmetic_le_lem U) : v ∈ convexMeasureDef_320 D U t y := by
  have k : ∀ (b : IsPolynomialRingsEqPred490 D.n ℝ) (W : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)), (∀ u ∈ U, mvpoly_poly_eq_lem_10 (ad D.L ℝ b *ᵥ matrix_linear_prop_of_prime_lem_26 u) ∈ W) → ∀ v ∈ core_arithmetic_le_lem U,
      ad D.L ℂ (mvpoly_poly_eq_lem_10 b) *ᵥ v ∈ W := fun b W h v m => (Submodule.span_le (p := W.comap (ad D.L ℂ (mvpoly_poly_eq_lem_10 b)).mulVecLin)).2
    (Set.image_subset_iff.2 fun u a => by
      rw [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158]; exact h u a) m
  refine ⟨(congrArg (ad D.L ℂ · *ᵥ v) (funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248])).trans (k (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t)) ⊥ (fun u a => by
    rw [matrix_linear_eq_lem_6016, G.2.2.1 u a]; exact funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26]) v m), fun x n => ?_⟩
  have := k x _ fun u a => combinatorics_graph_iff_lem_90.le (Submodule.subset_span ⟨_, (matrix_linear_le_lem_94 (abelian_heights_eq_lem_404 G.1) n).2.2 u a, rfl⟩)
  rw [combinatorics_graph_iff_lem_90, ComplexAnalyticNs6.WittSubspaceNs1056.matrix_eq_lem_818]
  exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (this v m)) (this _ (this v m)))
theorem matrix_linear_iff_lem_66 (p : PolynomialRingsNs8 s E 0 x) (v : IsPolynomialRingsEqPred490 D.n ℂ) : MatrixLinearNs16 s.H s.μ ℂ *ᵥ E *ᵥ D.pm x *ᵥ v = MatrixLinearNs16 s.H s.μ ℂ *ᵥ E *ᵥ v ∧
    (MatrixLinearNs16 s.H s.μ ℂ *ᵥ E *ᵥ v = 0 → D.pm x *ᵥ v = 0) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := mvpoly_poly_eq_lem_294.1 p
  obtain ⟨a, b⟩ := (matrix_linear_iff_lem_258 (h.IsCoreArithmeticLtPred24 m)).1 u
  rw [← matrix_linear_eq_zero_lem_1454.2.1, matrix_linear_iff_lem_392, matrix_linear_eq_zero_lem_1454.2.2] at a
  refine ⟨by rw [core_arithmetic_eq_lem_25652, (h.matrix_linear_eq_lem_6418 _ _).2, mulVec_mulVec, b], fun e => (smul_eq_zero.1 ((ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_lem_19226
    (connectedComponentIn_subset _ _ m) v).symm.trans ((h.ker _).1 ?_ x m))).resolve_left (neg_ne_zero.2 I_ne_zero)⟩
  rw [core_arithmetic_eq_lem_25652, (h.matrix_linear_eq_lem_6418 _ _).2, ← a, ← mulVec_mulVec, e, mulVec_zero]
theorem deriv_sum_eq_zero_lem (A : IsPolynomialRingsEqPred386 s U t y Λ E) (l : AbelianHeightsNs112 s.H s.μ Λ Z) (p : PolynomialRingsNs8 s E Z x) (n : x ∈ D.submoduleAbsDef U y) (b : IsPolynomialRingsEqPred490 D.n ℂ) :
    D.pm x *ᵥ b ∈ core_arithmetic_le_lem U ↔ MatrixLinearNs16 s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ E *ᵥ b ∈ contDef_50 s Λ := by
  have k := matrix_linear_iff_lem_66 (matrix_iff_lem_108.2 p)
  simp only [← mulVec_mulVec] at k
  refine ⟨fun c i e => (complex_analytic_iff_lem_54 (complex_analytic_mem_lem_22 ((tac_step_4 s).linear_recurrence_eq_lem_116 (complex_analytic_eq_lem_12 l)).2 (A.2.2.le ⟨_, submodule_mem_lem_322 A.1 c, rfl⟩)) i (by
    rwa [(k b).1])).2, fun c => ?_⟩
  obtain ⟨b', g, e⟩ := A.2.2.ge (complex_analytic_mem_lem_22 ((tac_step_4 s).linear_recurrence_eq_lem_116 l).2 c)
  rw [sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans ((k (b - b')).2 (by
    rw [mulVec_sub, mulVec_sub, mulVec_sub, e, mulVec_mulVec _ (ex s.H (-Z)) (ex s.H Z), (tac_step_4 s).core_arithmetic_eq_lem_22888 l, one_mulVec,
      mulVec_mulVec _ (MatrixLinearNs16 _ _ _) (MatrixLinearNs16 _ _ _), CoreArithmeticNs170, sub_self])))]
  exact combinatorics_graph_iff_lem_90.le (g.2 x n)
theorem complex_analytic_exists_lem_56 (A : IsPolynomialRingsEqPred386 s U t y Λ E) (h : IsArtinGaloisNeZeroPred6 s.H Λ q) (f : CoreArithmeticNs3732 s.H s.μ q) : IsPolynomialRingsEqPred386 s U t y Λ (q * E) :=
  ⟨A.1, complex_analytic_eq_lem_24 A.2.1 h.1 f, Set.Subset.antisymm (Set.forall_mem_image.2 fun b m => mulVec_mulVec b q E ▸
    complex_analytic_mem_lem_22 h.2 (A.2.2.le ⟨b, m, rfl⟩)) fun a m => (A.2.2.ge (complex_analytic_mem_lem_22 (linear_recurrence_eq_lem_872 h).2 m)).imp fun b e => ⟨e.1, by
      rw [← mulVec_mulVec, e.2, mulVec_mulVec, mul_nonsing_inv _ (det_eq_of_matrix_lem_126 h), one_mulVec]⟩⟩
theorem prod_mem_of_submodule_lem_12 (p : PolynomialRingsNs8 s E 0 y) : ∃ n, AbelianHeightsNs112 s.H (-s.μ) ⊤ n ∧ CoreArithmeticNs3732 s.H s.μ (ex s.H n) ∧ ex s.H n *ᵥ coeff_eq_lem_2 s = E *ᵥ mvpoly_poly_eq_lem_10 y ∧
    n = -I • (coeff_eq_lem_2 s - E *ᵥ mvpoly_poly_eq_lem_10 y) := by
  have u := (mvpoly_poly_eq_lem_294.1 p).2.2
  have l : AbelianHeightsNs112 s.H (-s.μ) ⊤ (-I • (coeff_eq_lem_2 s - E *ᵥ mvpoly_poly_eq_lem_10 y)) := fun i e => matrix_linear_eq_lem_9566 (Λ := ⊤) (core_arithmetic_le_lem_5026.1 u) (fun _ _ => trivial) i
    (right_ne_zero_of_mul e)
  have e : ex s.H (-I • (coeff_eq_lem_2 s - E *ᵥ mvpoly_poly_eq_lem_10 y)) *ᵥ coeff_eq_lem_2 s = E *ᵥ mvpoly_poly_eq_lem_10 y := by
    have w := u.wt matrix_linear_eq_zero_lem_1454.1
    generalize coeff_eq_lem_2 s = c at w ⊢
    rw [IsPolyCoeffNatDegNeZeroPred, smul_mulVec] at w
    have w' : ad s.H.L ℂ (-I • (c - E *ᵥ mvpoly_poly_eq_lem_10 y)) *ᵥ c = -(c - E *ᵥ mvpoly_poly_eq_lem_10 y) := by
      rw [matrix_eq_lem_1910, mulVec_smul, neg_smul, neg_neg, w]
    rw [ex, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w', mulVec_neg, matrix_linear_eq_zero_lem_1314, smul_mulVec,
      matrix_linear_eq_zero_lem_986, smul_zero, neg_zero, smul_zero, add_zero, neg_sub, add_sub_cancel]
  have a := (tac_step_4 s).mvpoly_poly_eq_lem_14.linear_recurrence_eq_lem_116 l
  exact ⟨_, l, (matrix_linear_iff_lem_928 a.1.2 (mul_nonsing_inv _ (det_eq_of_matrix_lem_126 a))).2 (e.symm ▸ u), e, rfl⟩
theorem artin_galois_eq_lem_7100 (ch : N.PolynomialRingsMapsNs) (p : PolynomialRingsNs8 s E 0 y) (e : E *ᵥ mvpoly_poly_eq_lem_10 y = coeff_eq_lem_2 s) (m : x ∈ D.X) :
    AbelianHeightsNs112 s.H s.μ ⊤ (E *ᵥ D.co y x) ∧ PolynomialRingsNs8 s E (E *ᵥ D.co y x) x := by
  obtain ⟨k, ⟨S, h⟩, u⟩ := mvpoly_poly_eq_lem_294.1 p
  obtain ⟨c1, c2, -⟩ := ((ch D).1 y k).2 x m
  have l : AbelianHeightsNs112 s.H s.μ ⊤ (E *ᵥ D.co y x) := matrix_linear_eq_lem_9566 (by
    rw [← matrix_linear_eq_zero_lem_1454.2.2, ← e, ← (h.matrix_linear_eq_lem_6418 _ _).2, ← core_arithmetic_eq_lem_25652, c1]) fun _ _ => trivial
  refine ⟨l, (h.matrix_linear_iff_lem_826 u k (complex_analytic_eq_zero_lem_18 (complex_analytic_eq_zero_lem_60 l)).1 (complex_analytic_eq_zero_lem_18 (complex_analytic_eq_zero_lem_60 l)).2).2 ?_⟩
  rw [N.IsTensorLiouvilleMemPred2, mvpoly_poly_eq_lem_922, h.polynomial_rings_eq_lem_2330 k, sub_self, add_zero, show S *ᵥ _ = D.e2 (D.co y x) *ᵥ S *ᵥ E *ᵥ mvpoly_poly_eq_lem_10 y by
    simp only [ex, PolynomialRingsNs280.e2, Ring.inverse_eq_inv', add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h.as,
      mulVec_add, mulVec_smul], h.polynomial_rings_eq_lem_2330 k]
  exact c2
theorem sum_exists_of_lin_indep_lem (ch : N.PolynomialRingsMapsNs) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (A : IsPolynomialRingsEqPred386 s U t y Λ E) : ∃ k, IsArtinGaloisNeZeroPred6 s.H Λ k ∧ CoreArithmeticNs3732 s.H s.μ k ∧ (k * E) *ᵥ mvpoly_poly_eq_lem_10 y = coeff_eq_lem_2 s ∧
    ∀ x ∈ D.X, x ∈ D.submoduleAbsDef U y ↔ AbelianHeightsNs112 s.H s.μ Λ ((k * E) *ᵥ D.co y x) := by
  obtain ⟨n, l, f, e, d⟩ := prod_mem_of_submodule_lem_12 A.2.1
  have n1 : LinearRecurrenceNs128 s.H Λ (tac_step_4 s).h := fun i b => (show s.H.wt i = 0 from (tac_step_4 s).linear_recurrence_eq_lem_362 i b) ▸ Λ.zero_mem
  have polynomial_rings_not_lem_24 : LinearRecurrenceNs128 s.H Λ (E *ᵥ mvpoly_poly_eq_lem_10 y) := A.2.2.le ⟨_, submodule_mem_lem_322 A.1 (combinatorics_graph_iff_lem_90.le (Submodule.subset_span ⟨y, A.1.1.2.2, rfl⟩)), rfl⟩
  have convexMeasureDef_106 : LinearRecurrenceNs128 s.H Λ n := by rw [d, sub_eq_add_neg]; exact ((n1.smul I).add polynomial_rings_not_lem_24.mvpoly_poly_eq_lem_14).smul _
  have a := (tac_step_4 s).mvpoly_poly_eq_lem_14.linear_recurrence_eq_lem_116 (Λ := Λ) fun i b => ⟨(l i b).1, convexMeasureDef_106 i b⟩
  have B := complex_analytic_exists_lem_56 A (linear_recurrence_eq_lem_872 a) (det_eq_lem f (det_eq_of_matrix_lem_126 a))
  have c : ((ex s.H n)⁻¹ * E) *ᵥ mvpoly_poly_eq_lem_10 y = coeff_eq_lem_2 s := by
    rw [← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (det_eq_of_matrix_lem_126 a), one_mulVec]
  refine ⟨_, linear_recurrence_eq_lem_872 a, det_eq_lem f (det_eq_of_matrix_lem_126 a), c, fun x m => ?_⟩
  have c1 := (((ch D).1 y B.2.1.1).2 x m).1
  have w := deriv_sum_eq_zero_lem B (Z := 0) (fun _ e => (e rfl).elim) B.2.1 ⟨B.2.1.1, by simp⟩ (D.co y x)
  rw [c1, neg_zero, core_arithmetic_eq_zero_lem_780, one_mulVec, matrix_linear_eq_zero_lem_504 (artin_galois_eq_lem_7100 ch B.2.1 c m).1] at w
  rw [(core_arithmetic_le_lem_6338 D U y (abelian_heights_eq_lem_404 A.1.1)).2.2.2.2.2.1 x m]
  exact ⟨fun b i e => ⟨((artin_galois_eq_lem_7100 ch B.2.1 c m).1 i e).1, w.1 b.1 i e⟩, fun b => ⟨w.2 fun i e => (b i e).2, _, c1⟩⟩
variable (s Λ) in
def matrixLinearDef_298 : Submodule ℂ (IsPolynomialRingsEqPred490 s.s.N ℂ) := Pi.spanSubset ℂ {i | s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
theorem complex_analytic_iff_lem_16 : Z ∈ matrixLinearDef_298 s Λ ↔ AbelianHeightsNs112 s.H s.μ Λ Z := Pi.mem_spanSubset_iff.trans (forall_congr' fun _ => not_imp_comm)

theorem complex_analytic_eq_lem_48 (ch : N.PolynomialRingsMapsNs) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (matrix_linear_le_of_matrix_lem_2 : IsPolyExistsPred36) : IsPolynomialRingsEventuallyPred30 := fun D s U t y Λ E A => by
  obtain ⟨k, a, f, c, w⟩ := sum_exists_of_lin_indep_lem ch core_arithmetic_le_lem_6338 A
  have B := complex_analytic_exists_lem_56 A a f
  have o := abelian_heights_eq_lem_404 A.1.1
  have m := A.2.1.1
  refine ⟨?_, ?_, ((complex_analytic_eventually_of_cont_lem (g := fun x => ex s.H (-((k * E) *ᵥ D.co y x)) * k) ((((cont_eq_lem_214.comp (continuous_const.matrix_mulVec
    continuous_id).neg).mul continuous_const).continuousAt.comp_continuousWithinAt ((((ch D).1 y m).1 y m).mono
      fun _ h => h.1))) ?_).and self_mem_nhdsWithin).mono fun x b => abelianHeightsDef_4 (linear_recurrence_eq_lem_954 ((tac_step_4 s).linear_recurrence_eq_lem_116 (complex_analytic_eq_lem_12 ((w x b.2.1).1 b.2))) a)
        b.1 (by rw [Matrix.mul_assoc]; exact matrix_iff_lem_108.2 (artin_galois_eq_lem_7100 ch B.2.1 c b.2.1).2)⟩
  · obtain ⟨γ, g, h⟩ := matrix_linear_le_of_matrix_lem_2 D s E y A.2.1 Λ 0 U y o fun Z v l b => (complex_analytic_eq_lem_812 (E := k * E) (linear_recurrence_eq_lem_872 a) (det_eq_lem f (det_eq_of_matrix_lem_126 a)) Z v l (by
      rwa [nonsing_inv_mul_cancel_left _ _ (det_eq_of_matrix_lem_126 a)])).mono fun z ⟨W, d, e⟩ => ⟨1, one_mem _, _, (w _ e.1).2
        (complex_analytic_eq_lem_206 e (artin_galois_eq_lem_7100 ch B.2.1 c e.1).2 (complex_analytic_eq_lem_270 d) (artin_galois_eq_lem_7100 ch B.2.1 c e.1).1 ▸ d), (CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248 _).symm⟩
    obtain rfl : γ = 1 := Units.ext (Matrix.ext fun i j => sub_eq_zero.1 (zero_dvd_iff.1 ((core_arithmetic_iff_lem_334.1 g).2 i j)))
    simpa only [CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248, Set.image_id'] using h
  · have z := deriv_sum_eq_zero_lem A (Z := 0) (fun _ e => (e rfl).elim) A.2.1 ⟨m, by simp⟩
    simp only [neg_zero, core_arithmetic_eq_zero_lem_780, one_mulVec] at z
    rw [← (core_arithmetic_le_lem_6338 D U y o).2.2.2.2.2.2.1, show matrixDef_2 s Λ = Module.finrank ℂ (matrixLinearDef_298 s Λ) from Pi.dim_spanSubset.symm]
    refine (LinearEquiv.ofBijective (((MatrixLinearNs16 s.H s.μ ℂ).mulVecLin ∘ₗ E.mulVecLin).restrict (p := D.slice U y) (q := matrixLinearDef_298 s Λ)
      fun v b => complex_analytic_iff_lem_16.2 (complex_analytic_iff_lem_54 (A.2.2.le ⟨v, submodule_mem_lem_322 A.1 b.1, rfl⟩))) ⟨(injective_iff_map_eq_zero _).2 ?_,
        fun ⟨Z, l⟩ => ?_⟩).finrank_eq.symm
    · rintro ⟨_, b, v, rfl⟩ e
      exact Subtype.ext ((matrix_linear_iff_lem_66 A.2.1 v).2 ((matrix_linear_iff_lem_66 A.2.1 v).1.symm.trans (congrArg Subtype.val e)))
    obtain ⟨b, g, rfl⟩ := A.2.2.ge fun i e => (complex_analytic_iff_lem_16.1 l i e).2
    exact ⟨⟨_, combinatorics_graph_iff_lem_90.le (g.2 y ⟨m, by simp⟩), b, rfl⟩, Subtype.ext ((matrix_linear_iff_lem_66 A.2.1 b).1.trans (matrix_linear_eq_zero_lem_504 (complex_analytic_iff_lem_16.1 l)))⟩
  simpa only [complex_analytic_eq_lem_206 (artin_galois_eq_lem_7100 ch B.2.1 c m).2 B.2.1 (artin_galois_eq_lem_7100 ch B.2.1 c m).1 fun _ e => (e rfl).elim, neg_zero, core_arithmetic_eq_zero_lem_780, one_mul]
    using (tac_step_4 s).ideal_det_abs_le_lem a f

theorem complex_analytic_eq_lem_1014 (ch : N.PolynomialRingsMapsNs) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) : IsArtinGaloisIffPred64 := fun D s U t y Λ E A a => by
  obtain ⟨k, b, f, c, w⟩ := sum_exists_of_lin_indep_lem ch core_arithmetic_le_lem_6338 A
  have B := complex_analytic_exists_lem_56 A b f
  obtain ⟨-, ⟨S, h⟩, -⟩ := mvpoly_poly_eq_lem_294.1 A.2.1
  refine ⟨fun m => ⟨?_, fun Z l i _ => complex_analytic_mem_lem_22 ((tac_step_4 s).linear_recurrence_eq_lem_116 (complex_analytic_eq_lem_12 l)).2 m i⟩, fun ⟨e, n⟩ => A.2.2.le
    ⟨S *ᵥ a, ⟨by rw [h.as, e, mulVec_zero], fun x m => combinatorics_graph_iff_lem_90.ge ((deriv_sum_eq_zero_lem B ((w x m.1).1 m) (artin_galois_eq_lem_7100 ch B.2.1 c m.1).2 m _).2 ?_)⟩,
      h.sum_eq_lem_1098 a⟩⟩
  · obtain ⟨v, g, rfl⟩ := A.2.2.ge m
    rw [← h.matrix_linear_eq_lem_13958, g.1, mulVec_zero]
  rw [← mulVec_mulVec (S *ᵥ a), h.sum_eq_lem_1098]
  exact complex_analytic_iff_lem_8.1 (complex_analytic_eq_lem_488 b f n) _ ((w x m.1).1 m)
theorem CombinatoricsGraphNs8.det {N n : ℕ} {ι : Type} {M : IsPolynomialRingsEqPred490 N ℂ → ι → CoreArithmeticNs1920 n ℂ} (h : ∀ i a, CombinatoricsGraphNs8 (M · i a)) : CombinatoricsGraphNs8 fun Z i => (M Z i).det := fun i =>
  (congrArg (· ∈ _) (funext fun Z => by simp only [det_apply', Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]; rfl)).mp
    (sum_mem fun (σ : Equiv.Perm (Fin n)) (_ : σ ∈ Finset.univ) => mul_mem (intCast_mem _ (Equiv.Perm.sign σ))
      (prod_mem fun a (_ : a ∈ Finset.univ) => h i (σ a) a))
theorem ideal_matrix_iff_lem (l : AbelianHeightsNs112 s.H s.μ Λ Z) : (computable_eq_lem_48 s.H s.μ (q * ex s.H (-Z))).adjugate *ᵥ MatrixLinearNs16 s.H s.μ ℂ *ᵥ (q * ex s.H (-Z)) *ᵥ (tac_step_4 s).h =
    (computable_eq_lem_48 s.H s.μ q).adjugate *ᵥ MatrixLinearNs16 s.H s.μ ℂ *ᵥ q *ᵥ (tac_step_4 s).h + (computable_eq_lem_48 s.H s.μ q).det • -Z := by
  rw [computable_eq_lem_48, mul_assoc, mul_assoc, (tac_step_4 s).matrix_exists_lem_12 (complex_analytic_eq_lem_12 l), ← mul_assoc, ← computable_eq_lem_48, ← mulVec_mulVec, (tac_step_4 s).linear_recurrence_eq_lem_610 (complex_analytic_eq_lem_12 l),
    mulVec_add, mulVec_add, mulVec_add, ← congrArg (q *ᵥ ·) (matrix_linear_eq_zero_lem_504 (complex_analytic_eq_lem_12 l)), mulVec_mulVec (-Z), mulVec_mulVec (-Z),
    ← mul_assoc, ← matrix_linear_eq_lem_8450.1, ← mulVec_mulVec (-Z), matrix_linear_eq_zero_lem_504 (complex_analytic_eq_lem_12 l), mulVec_mulVec (-Z), adjugate_mul, smul_mulVec, one_mulVec]
theorem submodule_iff_lem_20 : IsMvpolyPolyExistsPred252 := by
  intro s Λ q T a hT deriv_norm_integral_le_lem_2 b m
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ (IsPolynomialRingsEqPred490 s.s.N ℂ), ∀ z, z ∈ contDef_50 s Λ ↔ z ∈ W := ⟨Pi.spanSubset ℂ {i | s.H.wt i ∈ Λ}, fun _ =>
    (Pi.mem_spanSubset_iff.trans (forall_congr' fun _ => not_imp_comm)).symm⟩
  have lw : ∀ Z, AbelianHeightsNs112 s.H s.μ Λ Z → Z ∈ W := fun Z l => (hW Z).1 fun i e => (l i e).2
  have core_arithmetic_eq_lem_10620 : ∀ F, CombinatoricsGraphNs8 F → (∀ Z ∈ T, F Z ∈ W) → ∀ Z, AbelianHeightsNs112 s.H s.μ Λ Z → F Z ∈ W := fun F f k Z l => (hW _).1 fun i n => by
    obtain ⟨P, e⟩ := f.ev i
    exact by_contra fun c => n ((e Z).symm.trans (deriv_norm_integral_le_lem_2 P (fun Z t => (e Z).trans (by_contra fun n =>
      c ((hW _).2 (k Z t) i n))) Z l))
  have A : IsArtinGaloisNeZeroPred6 s.H ⊤ q := ⟨a, fun _ _ _ => trivial⟩
  have core_arithmetic_eq_lem_16174 : ∀ v, CombinatoricsGraphNs8 fun Z => MatrixLinearNs16 s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ v := fun v => by
    simpa only [neg_one_smul] using ((CombinatoricsGraphNs8.polynomial_rings_eq_lem_6.smul (-1)).ex (.const v)).matrix_linear_prop_of_mvpoly_poly_lem_16 (MatrixLinearNs16 s.H s.μ ℂ)
  replace hT : ∀ Z ∈ T, AbelianHeightsNs112 s.H s.μ Λ Z ∧ ∃ Z' F, AbelianHeightsNs112 s.H s.μ Λ Z' ∧ IsArtinGaloisNeZeroPred6 s.H ⊤ F ∧ CoreArithmeticNs3732 s.H s.μ F ∧
      ex s.H (-Z) * q⁻¹ = F * ex s.H (-Z') := fun Z t => by
    obtain ⟨l, Z', l', f⟩ := hT Z t
    have c := linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_954 ((tac_step_4 s).linear_recurrence_eq_lem_116 (complex_analytic_eq_lem_270 (complex_analytic_eq_lem_12 l'))) A) ((tac_step_4 s).linear_recurrence_eq_lem_116 (complex_analytic_eq_lem_270 l))
    exact ⟨l, Z', _, l', linear_recurrence_eq_lem_872 c, det_eq_lem f (det_eq_of_matrix_lem_126 c), by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv (complex_analytic_eq_zero_lem_18 (complex_analytic_eq_zero_lem_60 l)).2, mul_assoc,
        nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 ((tac_step_4 s).linear_recurrence_eq_lem_116 (complex_analytic_eq_lem_12 l')))]⟩
  have s1 := core_arithmetic_eq_lem_10620 (fun Z => (computable_eq_lem_48 s.H s.μ (ex s.H (-Z) * q⁻¹)).adjugate *ᵥ MatrixLinearNs16 s.H s.μ ℂ *ᵥ (ex s.H (-Z) * q⁻¹) *ᵥ (tac_step_4 s).h) (by
    simp only [← cramer_eq_adjugate_mulVec, ← mulVec_mulVec]
    refine CombinatoricsGraphNs8.det (M := fun Z i => updateCol _ i _) fun i c j => ?_
    simp only [updateCol_apply]
    split_ifs
    · exact core_arithmetic_eq_lem_16174 _ c
    · refine (congrArg (· ∈ _) (funext fun Z => ?_)).mp (((core_arithmetic_eq_lem_16174 (q⁻¹ *ᵥ MatrixLinearNs16 s.H s.μ ℂ *ᵥ Pi.single j 1)).add
        (.const ((1 - MatrixLinearNs16 s.H s.μ ℂ) *ᵥ Pi.single j 1))) c)
      simp only [mulVec_mulVec, ← add_mulVec]
      simp only [mulVec_single_one, computable_eq_lem_48, mul_assoc, col_apply]) fun Z t => by
    obtain ⟨-, Z', F, l, -, f, e⟩ := hT Z t
    simp only [e, ideal_matrix_iff_lem l, (tac_step_4 s).matrix_linear_eq_zero_lem_1332 f, mulVec_zero, zero_add]
    exact W.smul_mem _ (neg_mem (lw _ l))
  refine complex_analytic_iff_lem_8.2 fun Z l => (hW _).2 (core_arithmetic_eq_lem_10620 _ (core_arithmetic_eq_lem_16174 b) (fun Z t => ?_) Z l)
  obtain ⟨l, Z', F, l', c, f, e⟩ := hT Z t
  have u := (isUnit_iff_isUnit_det _).1 ((tac_step_4 s).ideal_det_abs_le_lem c f)
  have sum_le_lem_864 : ∀ v, MatrixLinearNs16 s.H s.μ ℂ *ᵥ F *ᵥ MatrixLinearNs16 s.H s.μ ℂ *ᵥ v = MatrixLinearNs16 s.H s.μ ℂ *ᵥ F *ᵥ v := fun v => by
    rw [mulVec_mulVec, mulVec_mulVec, ((tac_step_4 s).matrix_iff_lem_112.1 f).1, mulVec_mulVec]
  have s2 : ∀ V, AbelianHeightsNs112 s.H s.μ Λ V → (computable_eq_lem_48 s.H s.μ F).adjugate *ᵥ V ∈ W := fun V k => by
    have d : MatrixLinearNs16 s.H s.μ ℂ *ᵥ ad s.H.L ℂ V *ᵥ F *ᵥ (tac_step_4 s).h = V := by
      obtain ⟨X, rfl⟩ := mulVec_surjective_iff_isUnit.2 c.1.1 V
      rw [← MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 c.1.2, ← sum_le_lem_864, matrix_eq_lem_1910, ArtinGaloisNs636.linear_recurrence_eq_lem_392, show MatrixLinearNs16 s.H s.μ ℂ *ᵥ -(PolynomialRingsNs1498 s.H s.μ ℂ *ᵥ X) = MatrixLinearNs16 s.H s.μ ℂ *ᵥ X from
        funext fun i => by
        simp only [MatrixLinearNs16, PolynomialRingsNs1498, mulVec_diagonal, Pi.neg_apply]; split_ifs with h <;> simp [h], sum_le_lem_864, matrix_linear_eq_zero_lem_504 k]
    have := W.closed_of_finiteDimensional.mem_of_tendsto (b := 𝓝[≠] (0 : ℂ)) ((show Continuous fun z : ℂ =>
      (computable_eq_lem_48 s.H s.μ (ex s.H (z • V) * F)).adjugate *ᵥ (V + z • (2 : ℂ)⁻¹ • MatrixLinearNs16 s.H s.μ ℂ *ᵥ ad s.H.L ℂ V ^ 2 *ᵥ F *ᵥ (tac_step_4 s).h) by
        have := cont_eq_lem_214 (s := s)
        unfold computable_eq_lem_48; fun_prop).continuousWithinAt (x := 0)) (eventually_nhdsWithin_of_forall fun z n => by
      have := s1 _ (complex_analytic_eq_lem_12 (core_arithmetic_eq_lem_20374 (complex_analytic_eq_lem_994 k z) (complex_analytic_eq_lem_12 l)))
      simp only [neg_neg, (tac_step_4 s).artin_galois_eq_lem_10166 (complex_analytic_eq_lem_994 k z) (complex_analytic_eq_lem_12 l), mul_assoc, e] at this
      rw [← mul_assoc, ideal_matrix_iff_lem l', W.add_mem_iff_left (W.smul_mem _ (neg_mem (lw _ l')))] at this
      refine (W.smul_mem_iff n).1 ((congrArg (· ∈ W) ((congrArg _ ?_).trans (mulVec_smul _ _ _))).mp this)
      simp only [← mulVec_mulVec, ex, Ring.inverse_eq_inv', matrix_linear_eq_zero_lem_1314, smul_pow, add_mulVec, one_mulVec, smul_mulVec,
        mulVec_add, mulVec_smul, (tac_step_4 s).matrix_linear_eq_zero_lem_1332 f, d]
      module)
    simpa only [zero_smul, core_arithmetic_eq_zero_lem_780, one_mul, add_zero, SetLike.mem_coe] using this
  obtain ⟨v, n, k⟩ := (Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 fun v n => by
      have g := complex_analytic_iff_lem_54 ((hW v).2 n)
      rw [Submodule.mem_comap, mulVecLin_apply, ← add_sub_cancel (MatrixLinearNs16 s.H s.μ ℂ *ᵥ v) v, mulVec_add, ← show computable_eq_lem_48 s.H s.μ F *ᵥ
        (v - MatrixLinearNs16 s.H s.μ ℂ *ᵥ v) = v - MatrixLinearNs16 s.H s.μ ℂ *ᵥ v by
          simp only [computable_eq_lem_48, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_sub, matrix_linear_eq_zero_lem_504 g]; abel,
        mulVec_mulVec (_ - _), adjugate_mul, smul_mulVec, one_mulVec]
      exact add_mem (s2 _ g) (W.smul_mem _ (sub_mem n (lw _ g))))
    (Submodule.equivMapOfInjective (computable_eq_lem_48 s.H s.μ F).adjugate.mulVecLin (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 (by rw [det_adjugate]; exact u.pow _))) W).finrank_eq.symm).ge
    ((hW _).1 (complex_analytic_mem_lem_22 ((tac_step_4 s).linear_recurrence_eq_lem_116 (complex_analytic_eq_lem_12 l')).2 m))
  rw [← nonsing_inv_mul_cancel_right q (ex s.H (-Z)) (det_eq_of_matrix_lem_126 A), e, ← mulVec_mulVec, ← mulVec_mulVec, ← k, ← sum_le_lem_864, mulVec_mulVec,
    mulVec_mulVec, ← matrix_linear_eq_lem_8450.2, mulVecLin_apply, mulVec_mulVec, mul_assoc, mul_adjugate, mul_smul_comm, mul_one, smul_mulVec]
  exact W.smul_mem _ (lw _ (complex_analytic_iff_lem_54 ((hW v).2 n)))

variable {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {P : ArtinGaloisNs1088 e}
theorem complex_analytic_exists_lem_6 {c x h} (a : ArtinGaloisNs1958 P c x h) : ∃ E, PolynomialRingsNs8 e.toPolynomialRingsNs1658 E 0 P.y ∧ P.E = h * E := by
  obtain ⟨-, -, Q, ⟨d, -, α, k, b, -, g⟩, -, E, o, f⟩ := a
  obtain ⟨⟨i, m, -⟩, r, -⟩ := c.fr _ _ _ o
  have := complex_analytic_eq_lem_962 (s := e.toPolynomialRingsNs1658) (E' := E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem α) ⟨m, by rwa [neg_zero, core_arithmetic_eq_zero_lem_780, Matrix.one_mul]⟩ (core_arithmetic_eq_lem_25606 k) (by
    rw [Matrix.mul_assoc, ← K.matrix_eq_lem_2252, core_arithmetic_eq_lem_13728 k, K.matrix_mem_lem_142, Matrix.mul_one])
  rw [b, ← core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_21856 k, matrix_linear_ne_zero_lem_240] at this
  exact ⟨_, this, by rw [← g, f, Matrix.mul_assoc]⟩
theorem complex_analytic_eq_lem_80 {b γ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l} (B : ComplexAnalyticNs18 P b γ) (G : GeneralPosition D U t P.y) (A : IsMvpolyPolyMatrixExistsPred106 U t Λ P) : IsPolynomialRingsEqPred386 e.toPolynomialRingsNs1658 U t P.y Λ P.E := by
  obtain ⟨h, -, -, f, m, c, x, a, -⟩ := B.2.1
  obtain ⟨E, o, r⟩ := complex_analytic_exists_lem_6 a
  exact ⟨G, r ▸ complex_analytic_eq_lem_24 o (polynomial_rings_prop_lem_392 (Λ := ⊤) ⟨(core_arithmetic_exists_lem_1322 e.hH.1 _).matrix_linear_prop_lem_1686 m, fun _ _ _ => trivial⟩ _).1 (IsCoreArithmeticEqPred1214 f _), A⟩
theorem complex_analytic_eq_lem_442 : IsArtinGaloisEqPred976 := fun _ _ gt matrix_linear_le_lem_368 det_deriv_eq_lem_6 mvpoly_poly_eq_lem_1152 D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c₁, h, h₁⟩ := matrix_linear_le_lem_368 D C g IsCoreArithmeticExistsPred526
  obtain ⟨c₂, -, h₂⟩ := det_deriv_eq_lem_6 D C g IsCoreArithmeticExistsPred526
  obtain ⟨c₃, -, h₃⟩ := mvpoly_poly_eq_lem_1152 g.toPolynomialRingsNs1658
  refine ⟨c₁ + c₂ + c₃, by omega, fun p _ e o c U t Λ P b γ η j ϱ G A B r a a' t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 => ?_⟩
  obtain ⟨n, n0, k⟩ := h₂ p e o (by omega) U t Λ P b γ η j G A B r a a'
  have u := h₁ p e o (by omega) P b γ η j t B r (matrix_linear_eq_lem_8956 G.1.2.2 fun z m => by rw [matrix_eq_lem_1910, G.2.2.1 z m, neg_zero]) a
  have w := gt D _ U t _ Λ _ (complex_analytic_eq_lem_80 B G A)
  refine h₃ p e.toLoc (congrArg CoreArithmeticNs3436.toPolynomialRingsNs1658 o) (by omega) Λ b j ϱ n n0 B.2.2.2.2.2 t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 r.2.2 fun z m =>
    (w z).2 ⟨?_, k z m⟩
  replace m := ((w _).1 m).1
  clear k n0
  induction n with
  | zero => rwa [pow_zero, one_mulVec] at m
  | succ n ih => exact ih ((u _).2 (by rwa [mulVec_mulVec z, ← pow_succ']))

end PureShimura.CoreArithmeticNs1968.Q
