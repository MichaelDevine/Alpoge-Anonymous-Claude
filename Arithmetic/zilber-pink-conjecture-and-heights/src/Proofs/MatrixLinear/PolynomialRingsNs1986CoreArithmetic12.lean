import Proofs.PolynomialRings.CInjCardExists
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsSumExists
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.MatrixLinear.NCoreArithmetic830
import Proofs.MatrixLinear.MatrixLinearNs1036MvpolyPolyTot
import Proofs.CoreArithmetic.SAbsLe1282
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.C.PolynomialRingsNs1986
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 MvPolynomial Metric PureShimura.MatrixLinearNs806.MatrixLinearNs1610
open PureShimuraBounds (A ContainsSpecialLinear ArtinGaloisNs818 ConvexMeasureNs1340 PolynomialRingsNs712 IsCombinatoricsGraphLePred60)
open PureShimuraBounds.ArtinGaloisNs2270 (core_arithmetic_le_lem_90 IsAbelianHeightsLePred24 IsIdealAbsExistsPred up)
open MixedShimura.N (ArtinGaloisNs2300 PolynomialRingsNs756 polynomial_rings_eq_lem_7224 mvpoly_poly_eq_of_lin_indep_lem_2 matrix_linear_mem_lem_2132)
open MixedShimura.J (combinatoricsGraphDef_306 polynomial_rings_eq_lem_4406 matrix_linear_eq_lem_12758)
open PureShimura.N.PolynomialRingsNs328 (sumDef_200)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r g' r' M k e N R R' : ℕ} {B : CoreArithmeticNs3622 g} {B' : CoreArithmeticNs3622 g'} {F : ℕ → ℕ} {S : WittSubspaceNs1120} {D : PolynomialRingsNs280}

theorem core_arithmetic_prop_lem_12 {σ τ : Type} (s : σ → τ ⊕ ℂ) (P : MvPolynomial σ ℂ) : ∃ P' : MvPolynomial τ ℂ, P'.totalDegree ≤ P.totalDegree ∧
    ∀ w w', (∀ i, (s i).elim w id = w' i) → eval w P' = eval w' P := by
  refine ⟨bind₁ (fun i => (s i).elim MvPolynomial.X C) P, (OptimalSubvarieties.MatrixLinearNs1036.mvpoly_poly_tot_deg_le_lem_230 (b := 1) le_rfl fun i => ?_).trans_eq (mul_one _), fun w w' h =>
    (eval₂Hom_bind₁ (RingHom.id ℂ) w _ P).trans (congrArg (eval · P) (funext fun i => .trans ?_ (h i)))⟩
  · cases s i
    exacts [(totalDegree_X _).le, (totalDegree_C _).trans_le zero_le_one]
  · cases s i
    exacts [eval_X _, eval_C _]
theorem matrix_linear_le_lem_2262 (h : ArtinGaloisNs818 D R) (l : R ≤ R') : ArtinGaloisNs818 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem matrix_linear_le_lem_362 (h : MatrixLinearNs2200 B R) (l : R ≤ R') : MatrixLinearNs2200 B R' :=
  ⟨matrix_linear_le_lem_2262 h.1 l, matrix_linear_le_lem_2262 h.2.1 l, matrix_linear_le_lem_2262 h.2.2.1 l, fun i j k =>
    let ⟨P, a, b, c, d⟩ := h.2.2.2 i j k; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem matrix_linear_eq_lem_7808 (a : CoreArithmeticStruct268) {y} (h : ConvexMeasureNs1340 D R y) (b : ContainsSpecialLinear R) (l : R ≤ R') : ConvexMeasureNs1340 D R' y := by
  obtain ⟨P, s, m, χ, w⟩ := h
  have p : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) b)
  have q : (R : ℝ) ≤ R' := Nat.cast_le.2 l
  exact ⟨P, fun i j => ⟨(s i j).1.trans (Int.ofNat_le.2 l), (s i j).2.trans (Int.ofNat_le.2 l)⟩, m, χ,
    (a.G.f.val_fld_214 _ Unit _ _ χ (one_div_pos.2 p) w).1 _ (one_div_pos.2 (p.trans_le q)) (one_div_le_one_div_of_le p q)⟩
theorem matrix_linear_lt_lem_354 (a : CoreArithmeticStruct268) (combinatoricsGraphDef_88 : MatrixLinearNs2372.N.IsAbelianHeightsExistsPred208) (matrixLinearDef_1292 : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R) (l : g + r ≤ R) {T : MatrixLinearNs2372.ArtinGaloisNs1088 (g + r)} (h : ArtinGaloisNs298.IsAbsLePred72 T) : OptimalSubvarieties.IsSubmoduleMatrixAbsLePred (1 / F R) T := by
  have p : (0 : ℝ) < MatrixLinearNs2372.N.zmodZmodDef g := by unfold MatrixLinearNs2372.N.zmodZmodDef; positivity
  have q : (MatrixLinearNs2372.N.zmodZmodDef g : ℝ) ≤ F R := Nat.cast_le.2 ((ArtinGaloisNs298.S.abs_le_lem_1282 b (le_self_add.trans l)).trans (core_arithmetic_le_lem_354 (m := 0) matrixLinearDef_1292 b le_rfl))
  exact ⟨h.1, (a.G.f.val_fld_578 _).2.1 _ _ _ (one_div_pos.2 (p.trans_le q)) (one_div_le_one_div_of_le p q) ((combinatoricsGraphDef_88 g).2 _ h.2.1), h.2.2⟩
theorem core_arithmetic_le_lem_6802 (matrixLinearDef_1292 : PolynomialRingsNs712 F) (b : ContainsSpecialLinear k) (h1 : g + r ≤ k) (h2 : B.E.n ≤ k) : ∃ m, (∀ U (T : MatrixLinearNs2372.ArtinGaloisNs1088 (g + r)), OptimalSubvarieties.finrankSubmoduleDef_2 U T < m ∧ OptimalSubvarieties.finrankSubmoduleDef_8 U T < m) ∧
    (m + m + 2) * 3 ≤ F k ∧ Fintype.card (MixedShimura.N.MatrixLinearNs1568 B r) ≤ F k ∧ m * m * (F (F k) * k) ≤ F (F (F k)) := by
  have m1 : 4 * ((g + r) * (g + r)) + 1 ≤ A 3 k := PureShimuraBounds.ArtinGaloisNs2270.ad b (core_arithmetic_le_lem_90 b (IsAbelianHeightsLePred24 b (by norm_num)) (core_arithmetic_le_lem_90 b (j := 0) h1 h1)) (IsAbelianHeightsLePred24 b (by norm_num))
  have log_sum_prod_exists_lem := core_arithmetic_le_lem_90 b (PureShimuraBounds.ArtinGaloisNs2270.ad b (j := 0) h1 h1) (PureShimuraBounds.ArtinGaloisNs2270.ad b (j := 0) h1 h1)
  have l1 := (core_arithmetic_le_lem_4074 matrixLinearDef_1292 k).le
  have sqrtNormIntegralDef := (core_arithmetic_le_lem_4074 matrixLinearDef_1292 (F k)).le
  have polynomial_rings_eq_lem_4406 : ContainsSpecialLinear (F (F k)) := b.trans (l1.trans sqrtNormIntegralDef)
  have abelian_heights_eq_lem_2914 := ((up m1).trans (matrixLinearDef_1292.le k)).trans sqrtNormIntegralDef
  refine ⟨4 * ((g + r) * (g + r)) + 1, fun U T => ?_, (up (core_arithmetic_le_lem_90 b (PureShimuraBounds.ArtinGaloisNs2270.ad b (PureShimuraBounds.ArtinGaloisNs2270.ad b m1 m1) (IsAbelianHeightsLePred24 b (a := 2) (by norm_num)))
    (IsAbelianHeightsLePred24 b (a := 3) (by norm_num)))).trans (matrixLinearDef_1292.le k), le_trans ?_
    ((up (PureShimuraBounds.ArtinGaloisNs2270.ad b (core_arithmetic_le_lem_90 b log_sum_prod_exists_lem log_sum_prod_exists_lem) (core_arithmetic_le_lem_90 b (IsIdealAbsExistsPred h2) (IsIdealAbsExistsPred h2)))).trans (matrixLinearDef_1292.le k)),
    (up (core_arithmetic_le_lem_90 polynomial_rings_eq_lem_4406 (core_arithmetic_le_lem_90 polynomial_rings_eq_lem_4406 (j := 0) abelian_heights_eq_lem_2914 abelian_heights_eq_lem_2914) (core_arithmetic_le_lem_90 polynomial_rings_eq_lem_4406 (j := 0) le_rfl (l1.trans sqrtNormIntegralDef)))).trans (matrixLinearDef_1292.le _)⟩
  · have abelianHeightsDef_526 : OptimalSubvarieties.finrankSubmoduleDef_2 U T ≤ (g + r) * (g + r) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
    have r1 : OptimalSubvarieties.finrankSubmoduleDef_8 U T ≤ 4 * ((g + r) * (g + r)) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, le_refl]

structure MatrixLinearNs898 (j : B.P r → B'.P r') : Prop where
  mem : ∀ x ∈ B.X r, j x ∈ B'.X r'
  inj : Function.Injective j
  co : ∀ i', ∃ o : _ ⊕ ℂ, ∀ x ∈ B.X r, diff_deriv_eq_lem (j x) i' = o.elim (diff_deriv_eq_lem x) id
  back : ∀ i, ∃ i', ∀ x ∈ B.X r, diff_deriv_eq_lem (j x) i' = diff_deriv_eq_lem x i
theorem matrix_linear_mem_lem_1228 {x : ℂ → B.P r} (h : ArtinGaloisNs2220 x) : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h.1.2 t m, h.2.2.1 t m⟩
theorem MatrixLinearNs898.abs_ne_zero_of_mvpoly_poly_lem_22 {j : B.P r → B'.P r'} (h : MatrixLinearNs898 j) {x : ℂ → B.P r} (u : ArtinGaloisNs2220 x) : ArtinGaloisNs2220 fun t => j (x t) := by
  have o : MatrixLinearNs2372.ComplexAnalyticNs154 fun t => diff_deriv_eq_lem (j (x t)) := fun i => by
    obtain ⟨(c | c) | c, w⟩ := h.co i
    exacts [(u.1.1 c).congr fun t m => w _ (matrix_linear_mem_lem_1228 u t m), (u.2.1 c).congr fun t m => w _ (matrix_linear_mem_lem_1228 u t m),
      (differentiableOn_const c).congr fun t m => w _ (matrix_linear_mem_lem_1228 u t m)]
  exact ⟨⟨fun i => o (.inl i), fun t m => (h.mem _ (matrix_linear_mem_lem_1228 u t m)).1⟩, fun i => o (.inr i), fun t m => (h.mem _ (matrix_linear_mem_lem_1228 u t m)).2,
    u.2.2.2.imp fun t m => ⟨m.1, h.inj.ne m.2⟩⟩
theorem cont_matrix_exists_lem : MatrixLinearNs898 fun x : B.P r => x := ⟨fun _ => id, fun _ _ => id, fun i => ⟨.inl i, fun _ _ => rfl⟩, fun i => ⟨i, fun _ _ => rfl⟩⟩
variable (a : CoreArithmeticStruct268) (b : CoreArithmeticStruct38)
include a b
theorem matrix_linear_mem_lem_1454 {B₂ : CoreArithmeticNs3622 (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : MatrixLinearNs806.MatrixLinearStruct24 e) {s : B.P r} (hs : s ∈ B.X r) : MatrixLinearNs898 (combinatoricsGraphDef_306 e s) := by
  have k : ∀ i, ∀ x ∈ B.X r, diff_deriv_eq_lem (combinatoricsGraphDef_306 e s x) (.inr (e i)) = Sum.elim (B.D.co B.D.y₀ s.2) (B.D.co B.D.y₀ x.2) i := fun i x m => by
    change B₂.D.co B₂.D.y₀ (tendstoDef_18 e s.2 x.2) (e i) = _
    rw [core_arithmetic_iff_lem_954 q, core_arithmetic_eq_lem_5822 q b.ch sumDef_200 hs.2 sumDef_200 m.2, core_arithmetic_eq_lem_24196]
  have k' : ∀ i j, ∀ x ∈ B.X r, diff_deriv_eq_lem (combinatoricsGraphDef_306 e s x) (.inl (OptimalSubvarieties.convex_measure_eq_lem_4402 g r g r i, OptimalSubvarieties.convex_measure_eq_lem_4402 g r g r j)) = Matrix.fromBlocks s.1 0 0 x.1 i j :=
    fun i j x _ => by simp [diff_deriv_eq_lem, OptimalSubvarieties.matrix_linear_eq_lem_166, combinatoricsGraphDef_306, OptimalSubvarieties.zmodDef_96]
  refine ⟨fun x m => ⟨((a.l.val_fld_366 g r g r).1 _ _).1.2 ⟨hs.1, m.1⟩, (q.2.1 _ _).2 ⟨hs.2, m.2⟩⟩, fun x y h => Prod.ext
    ((matrix_linear_eq_lem_12758 s.1 x.1).symm.trans ((congrArg (fun z => polynomial_rings_eq_lem_4406 z.1) h).trans (matrix_linear_eq_lem_12758 _ _))) ((core_arithmetic_exists_lem_1236 (e := e) s.2 x.2).symm.trans
      ((congrArg (fun z i => z.2 (e (.inr i))) h).trans (core_arithmetic_exists_lem_1236 (e := e) s.2 y.2))), ?_, ?_⟩
  · rintro (⟨i, j⟩ | i)
    · obtain ⟨i | i, rfl⟩ := (OptimalSubvarieties.convex_measure_eq_lem_4402 g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (OptimalSubvarieties.convex_measure_eq_lem_4402 g r g r).surjective j
      exacts [⟨.inr _, k' _ _⟩, ⟨.inr 0, k' _ _⟩, ⟨.inr 0, k' _ _⟩, ⟨.inl (.inl (i, j)), k' _ _⟩]
    · obtain ⟨i | i, rfl⟩ := e.surjective i
      exacts [⟨.inr (B.D.co B.D.y₀ s.2 i), k _⟩, ⟨.inl (.inr i), k _⟩]
  · rintro (⟨i, j⟩ | i)
    exacts [⟨_, k' (.inr i) (.inr j)⟩, ⟨_, k (.inr i)⟩]

variable (l1 : IsFinrankIffPred4) (rel : MvpolyPolyStruct108) (matrixLinearDef_1292 : PolynomialRingsNs712 F) {κ β : Type} {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ} {𝔉 : IsPolynomialRingsEqPred490 B.D.n ℝ → Prop}
include l1 rel matrixLinearDef_1292
theorem matrix_linear_prop_of_matrix_lem (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) {j : B.P r → B'.P r'} (matrix_linear_ne_zero_lem_760 : MatrixLinearNs898 j) (matrixLinearDef_962 : ContainsSpecialLinear k) (raw : coreArithmeticDef_90 r M B θ 𝔉 (F k) (F (F k))) (h1 : g' + r' ≤ k)
    (h2 : B'.E.n ≤ k) {T : Finset (B.P r)} {l : B.P r → B'.L r'} {f : β → MvPolynomial (OptimalSubvarieties.tensorLiouvilleDef_74 g r M × κ) ℂ} (e0 : 0 < e) (e1 : e ≤ k)
    (n1 : 1 ≤ N) (hf : ∀ i, CoreArithmeticNs1418.PolynomialRingsNs232 Set.univ (F k) (f i)) (hT : ∀ p ∈ T, ArtinGaloisNs298.IsAbsLePred72 p.1 ∧ 𝔉 p.2 ∧ p ∈ B.X r ∧ ConvexMeasureNs1540 (l p) (j p) ∧
      (∀ i, eval (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ p) (f i) = 0) ∧ ∃ v, ArtinGaloisNs2300 (l p) (k * N ^ k) v) (hc : F (F (F k)) * (N : ℝ) ^ (1 / (e : ℝ)) < T.card) :
    ∃ p ∈ T, ∃ p' ∈ T, ∃ x : ℂ → B.P r, ArtinGaloisNs2220 x ∧ x 0 = p ∧ j p ∈ submoduleAbsDef (l p') (j p') ∧
      (∀ t ∈ ball (0 : ℂ) 1, ∀ i, eval (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ (x t)) (f i) = 0) ∧ ∀ 𝔨, ArtinGaloisNs1668 𝔨 (j p) → (∀ t ∈ ball (0 : ℂ) 1, j (x t) ∈ submoduleAbsDef 𝔨 (j p)) →
        MatrixLinearNs2372.IsMvpolyPolyMatrixExistsPred142 (1 + finrankDef_12 (𝔨 ⊓ l p') (j p)) fun t => diff_deriv_eq_lem (x t) := by
  obtain ⟨m, hm, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := core_arithmetic_le_lem_6802 matrixLinearDef_1292 matrixLinearDef_962 h1 h2
  obtain ⟨μ, T', s1, s2, witt_subspace_eq_lem_2272⟩ := OptimalSubvarieties.N.sum_le_of_card_lem_18 (fun _ : Fin m × Fin m => ((F (F k) * k : ℕ) : ℝ)) (fun μ p => polynomial_rings_eq_lem_7224 (l p) (j p) = (μ.1.1, μ.2.1))
    (fun p _ => ⟨(⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), rfl⟩) (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; exact_mod_cast abelian_heights_eq_lem_2914) (by positivity)) hc)
  obtain ⟨L, Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := rel g' r' B' (μ.1.1, μ.2.1)
  choose o ho using matrix_linear_ne_zero_lem_760.co
  choose w hw using matrix_linear_ne_zero_lem_760.back
  choose Q' u1 core_arithmetic_eq_lem_20322 using fun i => core_arithmetic_prop_lem_12 (τ := MixedShimura.N.MatrixLinearNs1568 B' r' ⊕ OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n)
    (Sum.elim (fun i => .inl (.inl i)) fun i => (o i).map .inr id) (Q i)
  have wittMvpolyPolyDef_84 : ∀ d, ∀ x ∈ B.X r, (∀ i, eval (Sum.elim d (diff_deriv_eq_lem x)) (Q' i) = 0) ↔ PolynomialRingsNs756 (μ.1.1, μ.2.1) d (j x) := fun d x m =>
    (forall_congr' fun i => by
      rw [core_arithmetic_eq_lem_20322 i _ (Sum.elim d (diff_deriv_eq_lem (j x))) (Sum.rec (fun _ => rfl) fun c => by
        rw [Sum.elim_inr, Sum.elim_inr, ho c x m]; cases o c <;> rfl)]).trans (core_arithmetic_exists_lem_182 d _ (matrix_linear_ne_zero_lem_760.mem x m))
  choose! v core_arithmetic_eq_lem_15176 using fun p m => (hT p m).2.2.2.2.2
  have linear_recurrence_eq_lem_476 : 0 < k := lt_of_lt_of_le (by norm_num) matrixLinearDef_962
  have linear_recurrence_eq_lem_486 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 linear_recurrence_eq_lem_476
  have linear_recurrence_eq_lem_500 : (1 : ℝ) ≤ (k * e : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos linear_recurrence_eq_lem_476 e0)
  obtain ⟨_, hp, p', hp', x, d, r1, r2, rfl, matrix_linear_le_lem_238, matrix_linear_le_lem_1950, val_fld_864⟩ := raw (k * e) _ L β (k * N ^ k) T' v f Q' (Nat.mul_pos linear_recurrence_eq_lem_476 e0)
    ((up (core_arithmetic_le_lem_90 matrixLinearDef_962 (j := 0) le_rfl e1)).trans (matrixLinearDef_1292.le k)) log_sum_prod_exists_lem (one_le_mul_of_one_le_of_one_le linear_recurrence_eq_lem_486 (one_le_pow₀ (Nat.one_le_cast.2 n1))) hf
    (fun i => (u1 i).trans ((witt_subspace_eq_lem_336 i).trans (le_trans (by have := μ.1.2; have := μ.2.2; dsimp only; omega) m1))) (fun p m =>
      let ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, _⟩ := hT p (s1 m)
      ⟨t1, t2, matrix_linear_eq_lem_12402, (wittMvpolyPolyDef_84 _ p matrix_linear_le_lem_2088).2 (s2 p m ▸ (mvpoly_poly_eq_of_lin_indep_lem_2 a b (core_arithmetic_eq_lem_15176 p (s1 m)) matrix_linear_lt_lem_352 (matrix_linear_ne_zero_lem_760.mem p matrix_linear_le_lem_2088)).2 matrix_linear_lt_lem_352), (core_arithmetic_eq_lem_15176 p (s1 m)).IsMvpolyPolyCardExistsPred10⟩) (lt_of_le_of_lt (by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        show (k : ℝ) * (1 / (k * e : ℕ)) = 1 / e by push_cast; field_simp, Nat.cast_mul (F _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le linear_recurrence_eq_lem_486
        ((div_le_one (by linarith)).2 linear_recurrence_eq_lem_500)).trans_eq (Real.rpow_one _)) (by positivity)) (Nat.cast_nonneg _)) witt_subspace_eq_lem_2272)
  obtain ⟨t1, t2⟩ := matrix_linear_mem_lem_2132 a b l1 sqrtNormIntegralDef (core_arithmetic_eq_lem_15176 p' (s1 hp')) (hT p' (s1 hp')).2.2.2.1 (matrix_linear_ne_zero_lem_760.abs_ne_zero_of_mvpoly_poly_lem_22 r1) r2 matrix_linear_le_lem_238 matrix_linear_le_lem_1950 fun t m =>
    (s2 p' hp').symm ▸ (wittMvpolyPolyDef_84 _ _ (matrix_linear_mem_lem_1228 r1 t m)).1 (val_fld_864 t m).2
  exact ⟨_, s1 hp, p', s1 hp', x, r1, rfl, t1, fun t m => (val_fld_864 t m).1, fun 𝔨 n s i => (t2 𝔨 n s (w ∘ i)).imp fun P h => ⟨h.1, fun t m =>
    (congrArg (eval · P) (funext fun c => (hw (i c) _ (matrix_linear_mem_lem_1228 r1 t m)).symm)).trans (h.2 t m)⟩⟩
omit a b l1 rel in
theorem matrix_linear_le_lem_32 (rw : IsPolynomialRingsEqPred1010 F S) (lv : ArtinGaloisNs298.ConvexMeasureSitesNs 6 g M) {i : MatrixLinearNs1568 g M} (scheme_eq_lem_284 : CombinatoricsGraphNs938 i R) : R + R ≤ F R ∧ F R ≤ F (F R) ∧ R ≤ F (F (F R)) ∧
    (F (F (F (F (F R)))) : ℝ) ≤ IsCombinatoricsGraphLePred60 F R ∧ coreArithmeticDef_90 i.r M i.B ((S.C i.B.D).θ M) (ConvexMeasureNs1340 i.B.D (F (F (F R)))) (F (F (F R))) (F (F (F (F R)))) := by
  have l : R ≤ F (F (F R)) := core_arithmetic_le_lem_5572 (m := 0) (n := 3) matrixLinearDef_1292 (by norm_num) R
  exact ⟨(up (PureShimuraBounds.ArtinGaloisNs2270.ad scheme_eq_lem_284.2.1.1 (j := 0) le_rfl le_rfl)).trans (matrixLinearDef_1292.le R), (core_arithmetic_le_lem_4074 matrixLinearDef_1292 _).le, l, Nat.cast_le.2 (core_arithmetic_le_lem_5572 (m := 5) (n := 99) matrixLinearDef_1292 (by norm_num) R),
    rw g M lv _ _ _ ⟨scheme_eq_lem_284.1.1.1.trans l, scheme_eq_lem_284.1.1.2.trans l⟩ (matrix_linear_le_lem_2262 scheme_eq_lem_284.2.1 l)⟩
variable (combinatoricsGraphDef_88 : MatrixLinearNs2372.N.IsAbelianHeightsExistsPred208) (rw : IsPolynomialRingsEqPred1010 F S) (dt : IsPolynomialRingsExistsPred352 F)
include combinatoricsGraphDef_88 rw dt
theorem combinatorics_graph_eq_lem_5450 (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) : IsNcardAbsExistsPred44 (IsCombinatoricsGraphLePred60 F) S := fun g M lv i _ R scheme_eq_lem_284 e β N T l f e0 e1 n1 hf hT hc => by
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560⟩ := matrix_linear_le_lem_32 matrixLinearDef_1292 rw lv scheme_eq_lem_284
  have abs_lt_lem_418 := scheme_eq_lem_284.2.1.1
  have h1 := scheme_eq_lem_284.1.1.2
  have h2 := scheme_eq_lem_284.2.2.2.1.2.1.1
  exact matrix_linear_prop_of_matrix_lem a b l1 rel matrixLinearDef_1292 sqrtNormIntegralDef cont_matrix_exists_lem (abs_lt_lem_418.trans (by omega)) witt_subspace_le_lem_560 (by omega) (by omega) e0 (by omega) n1
    (fun k => ⟨(hf k).1.imp fun _ h => ⟨h.1.trans witt_subspace_eq_lem_2272, h.2⟩, (hf k).2⟩) (fun p m =>
      let ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ := hT p m
      ⟨t1, matrix_linear_eq_lem_7808 a t2 abs_lt_lem_418 witt_subspace_eq_lem_2272, ⟨t1.1, t2.choose_spec.2.1⟩, matrix_linear_le_lem_2088, matrix_linear_eq_lem_12402, dt g _ _ _ (by omega) (matrix_linear_le_lem_362 scheme_eq_lem_284.2 (by omega)) N _ p n1 (matrix_linear_lt_lem_354 a combinatoricsGraphDef_88 matrixLinearDef_1292 abs_lt_lem_418 h1 t1)
        (matrix_linear_eq_lem_7808 a t2 abs_lt_lem_418 (by omega)) matrix_linear_le_lem_2088 matrix_linear_lt_lem_352⟩) ((mul_le_mul_of_nonneg_right witt_subspace_eq_lem_3180 (by positivity)).trans_lt hc)
theorem core_arithmetic_dvd_of_card_lem (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) (matrix_linear_exists_lem_470 : C.IsPolynomialRingsLePred136 F) : IsMvpolyPolyLePred68 (IsCombinatoricsGraphLePred60 F) S := fun g M lv i _ R scheme_eq_lem_284 B₂ e₂ s q polynomialRingsDef_692 mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 e β N T l f e0 e1 n1 hf hT hc => by
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560⟩ := matrix_linear_le_lem_32 matrixLinearDef_1292 rw lv scheme_eq_lem_284
  have abs_lt_lem_418 := scheme_eq_lem_284.2.1.1
  have h1 := scheme_eq_lem_284.1.1.2
  have h2 := polynomialRingsDef_692.2.2.1.2.1.1
  exact matrix_linear_prop_of_matrix_lem a b l1 rel matrixLinearDef_1292 sqrtNormIntegralDef (matrix_linear_mem_lem_1454 a b q ⟨mvpolyPolyDef_950.1, core_arithmetic_eq_lem_9840.choose_spec.2.1⟩) (abs_lt_lem_418.trans (by omega)) witt_subspace_le_lem_560 (by omega) (by omega) e0 (by omega) n1
    (fun k => ⟨(hf k).1.imp fun _ h => ⟨h.1.trans witt_subspace_eq_lem_2272, h.2⟩, (hf k).2⟩) (fun p m =>
      let ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ := hT p m
      ⟨t1, matrix_linear_eq_lem_7808 a t2 abs_lt_lem_418 witt_subspace_eq_lem_2272, ⟨t1.1, t2.choose_spec.2.1⟩, matrix_linear_le_lem_2088, matrix_linear_eq_lem_12402, dt _ _ _ _ (by omega) (matrix_linear_le_lem_362 polynomialRingsDef_692 (by omega)) N _ (combinatoricsGraphDef_306 e₂ s p) n1
        (((a.l.val_fld_366 g _ g _).1 _ _).2.1 _ (matrix_linear_lt_lem_354 a combinatoricsGraphDef_88 matrixLinearDef_1292 abs_lt_lem_418 h1 mvpolyPolyDef_950) (matrix_linear_lt_lem_354 a combinatoricsGraphDef_88 matrixLinearDef_1292 abs_lt_lem_418 h1 t1)) (matrix_linear_exists_lem_470.1 _ _ _ e₂ R _ _ q scheme_eq_lem_284.2.1 scheme_eq_lem_284.2.1 core_arithmetic_eq_lem_9840 t2) matrix_linear_le_lem_2088 matrix_linear_lt_lem_352⟩)
    ((mul_le_mul_of_nonneg_right witt_subspace_eq_lem_3180 (by positivity)).trans_lt hc)
theorem sum_eq_zero_lem_174 (fx : IsComplexAnalyticExistsPred72) : IsAbsSumExistsPred20 (IsCombinatoricsGraphLePred60 F) S := fun g M lv i _ R scheme_eq_lem_284 l V T ⟨𝒢, hf, hV⟩ hT hc => by
  subst hV
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560⟩ := matrix_linear_le_lem_32 matrixLinearDef_1292 rw lv scheme_eq_lem_284
  have abs_lt_lem_418 := scheme_eq_lem_284.2.1.1
  have h1 := scheme_eq_lem_284.1.1.2
  have h2 := scheme_eq_lem_284.2.2.2.1.2.1.1
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hc)
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, -⟩ := hT p hp
  obtain ⟨N, sz⟩ := (fx g _ _).1 l p (((l1 g _ _).2 _ _).1 matrix_linear_le_lem_2088).1
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := dt g _ _ _ (by omega) (matrix_linear_le_lem_362 scheme_eq_lem_284.2 (by omega)) N l p (sz.2.elim fun _ h => h.2.1.trans_le h.1) (matrix_linear_lt_lem_354 a combinatoricsGraphDef_88 matrixLinearDef_1292 abs_lt_lem_418 h1 t1)
    (matrix_linear_eq_lem_7808 a t2 abs_lt_lem_418 (by omega)) matrix_linear_le_lem_2088 sz
  obtain ⟨m, hm, m1, -⟩ := core_arithmetic_le_lem_6802 (B := i.B) (r := i.r) (k := F (F R)) matrixLinearDef_1292 (abs_lt_lem_418.trans (by omega)) (by omega) (by omega)
  obtain ⟨L, Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := rel g i.r i.B (polynomial_rings_eq_lem_7224 l p)
  choose Q' u1 core_arithmetic_eq_lem_20322 using fun c => core_arithmetic_prop_lem_12 (τ := Empty ⊕ OptimalSubvarieties.EuclideanPlaneR2 (g + i.r) ⊕ Fin i.B.D.n)
    (Sum.elim (fun c => .inr (v c : ℂ)) fun c => .inl (.inr c)) (Q c)
  have wittMvpolyPolyDef_84 : ∀ d, ∀ x ∈ i.B.X i.r, (∀ c, eval (Sum.elim d (diff_deriv_eq_lem x)) (Q' c) = 0) ↔ ConvexMeasureNs1540 l x := fun d x m =>
    ((forall_congr' fun c => by rw [core_arithmetic_eq_lem_20322 c _ (Sum.elim (fun c => (v c : ℂ)) (diff_deriv_eq_lem x)) (Sum.rec (fun _ => rfl) fun _ => rfl)]).trans
      (core_arithmetic_exists_lem_182 _ x m)).trans (mvpoly_poly_eq_of_lin_indep_lem_2 a b core_arithmetic_eq_lem_15176 matrix_linear_le_lem_2088 m)
  obtain ⟨_, hp, -, -, x, d, r1, -, rfl, -, -, val_fld_864⟩ := witt_subspace_le_lem_560 1 Empty L 𝒢 1 T (fun _ => Empty.elim) Subtype.val Q' one_pos
    (le_trans (le_trans (by norm_num) abs_lt_lem_418) witt_subspace_eq_lem_2272) (by simp) le_rfl (fun k => ⟨(hf _ k.2).1.imp fun _ h => ⟨h.1.trans witt_subspace_eq_lem_2272, h.2⟩, (hf _ k.2).2⟩)
    (fun c => (u1 c).trans ((witt_subspace_eq_lem_336 c).trans (le_trans (Nat.mul_le_mul_right 3 (Nat.add_le_add_right
      (Nat.add_le_add (hm _ _).1.le (hm _ _).2.le) 2)) m1))) (fun p m =>
      let ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := hT p m
      ⟨t1, matrix_linear_eq_lem_7808 a t2 abs_lt_lem_418 witt_subspace_eq_lem_2272, fun k => matrix_linear_lt_lem_352.2 _ k.2, (wittMvpolyPolyDef_84 _ p matrix_linear_lt_lem_352.1).2 matrix_linear_le_lem_2088, fun c => c.elim⟩) (by
      rw [Real.one_rpow, mul_one]
      exact ((Nat.cast_le.2 (core_arithmetic_le_lem_4074 matrixLinearDef_1292 _).le).trans witt_subspace_eq_lem_3180).trans_lt (Nat.cast_lt.2 hc))
  exact ⟨x, r1, hp, fun t m => ⟨⟨matrix_linear_mem_lem_1228 r1 t m, fun P k => (val_fld_864 t m).1 ⟨P, k⟩⟩, (wittMvpolyPolyDef_84 _ _ (matrix_linear_mem_lem_1228 r1 t m)).1 (val_fld_864 t m).2⟩⟩
omit rel matrixLinearDef_1292 rw dt in
theorem complex_analytic_eq_lem_220 (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) (F : ℕ → ℕ) (S : WittSubspaceNs1120) : IsMatrixLinearEqPred1772 F S := fun rel matrixLinearDef_1292 rw matrix_linear_exists_lem_470 dt =>
  ⟨combinatorics_graph_eq_lem_5450 a b l1 rel matrixLinearDef_1292 combinatoricsGraphDef_88 rw dt sqrtNormIntegralDef, core_arithmetic_dvd_of_card_lem a b l1 rel matrixLinearDef_1292 combinatoricsGraphDef_88 rw dt sqrtNormIntegralDef matrix_linear_exists_lem_470⟩
end MixedShimuraBounds.C.PolynomialRingsNs1986
