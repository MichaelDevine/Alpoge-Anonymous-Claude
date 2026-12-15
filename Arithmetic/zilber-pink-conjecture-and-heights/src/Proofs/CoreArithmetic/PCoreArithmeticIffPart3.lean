import Proofs.MatrixLinear.PMatrixLinearNs1360

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048.P
open Matrix Finset Complex Filter Topology PureShimura.L
open MatrixLinearNs826 (CoreArithmeticNs812)
open ComplexAnalyticNs6.WittSubspaceNs1056 (core_arithmetic_mem_lem_1270)
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} {μ : MatrixLinearNs186 K} {n : ℕ} (c : MatrixLinearNs44 μ n) {y : IsPolynomialRingsEqPred490 D.n ℝ} {ι : Type}

theorem core_arithmetic_iff_lem_378 (D : PolynomialRingsNs280) : ∃ e : CoreArithmeticNs1920 D.n ℂ, ∀ x, (MatrixLinearNs650 D x ↔ e *ᵥ x = 0) ∧ e * ad D.L ℂ x = ad D.L ℂ (e *ᵥ x) ∧
    ad D.L ℂ x * e = ad D.L ℂ (e *ᵥ x) := by
  obtain ⟨e, matrix_linear_eq_lem_2184⟩ := MatrixLinearNs826.MatrixLinearNs1796.ex D
  refine ⟨_, fun x => ⟨⟨fun h => MatrixLinearNs826.MatrixLinearNs1796.polyIdealPrimeDef matrix_linear_eq_lem_2184 CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 (neg_ne_zero.2 I_ne_zero) MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_mem_lem_1326
    (fun w m => m.self_of_nhdsWithin CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62) x (eventually_mem_nhdsWithin.mono fun z m => by
      simp [show ad D.L ℂ (mvpoly_poly_eq_lem_10 z) *ᵥ x = 0 from h z m]), fun h y hy => ?_⟩, (MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_eq_lem_10350 D e matrix_linear_eq_lem_2184).2.1 x⟩⟩
  rw [PolynomialRingsNs280.artinGaloisDef_152, ← MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_mem_lem_260 matrix_linear_eq_lem_2184 hy, ← ((MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_eq_lem_10350 D e matrix_linear_eq_lem_2184).2.1 _).2, ← mulVec_mulVec, h, mulVec_zero]
theorem core_arithmetic_eq_lem_11772 [Fintype ι] (a : ι → μ.M) {u u' : μ.M} (h : ∀ y, c.MatrixLinearNs2330 y → (∀ i, a i ∈ μ.O y) → ∃ z, PolynomialRingsNs1928 μ y u z ∧ PolynomialRingsNs1928 μ y u' z) :
    u = u' := by
  obtain ⟨y, m, p⟩ := mvpoly_poly_coeff_eq_zero_lem_46 (Sum.elim a (Sum.elim c.t fun q : Fin n × Fin K.N => c.δ q.1 (μ.v q.2)))
  exact polynomial_rings_ne_zero_lem_304 m (((matrix_linear_eventually_lem_54 (c := c) ⟨m, fun b => ⟨p (.inr (.inl b)), fun z o => c.sp b z ▸ sum_mem fun q _ =>
    mul_mem (p (.inr (.inr (b, q)))) (matrix_linear_mem_lem_930 m o _)⟩⟩).and (matrix_linear_eventually_lem_172 m fun i => p (.inl i))).mono fun x q => h x q.1 q.2)
variable {c} in
theorem core_arithmetic_eq_zero_lem_564 (idealSubmoduleDef : IsMvpolyPolyAbsExistsPred4) (r : c.MatrixLinearNs2330 y) {x : IsPolynomialRingsEqPred490 D.n ℂ} (h : MatrixLinearNs650 D x) (w : List (Fin n)) (b : Fin n) :
    (μ.val y ∘ c.row w b) ⬝ᵥ x = 0 := (matrix_linear_prop_lem_1022 r w b _).2.symm.trans
  ((congrArg _ ((coeff_sum_eq_lem_40 c _ _ _).symm.trans ((idealSubmoduleDef D K μ n c).1 _ h _ _))).trans (PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 r.1).2)
theorem MatrixLinearNs1360.ad (hy : y ∈ D.X) {ζ : IsPolynomialRingsEqPred490 D.n μ.M} {z} (h : ∀ i, PolynomialRingsNs1928 μ y (ζ i) (z i)) : MatrixLinearNs1360 μ y (ad D.L μ.M ζ) (ad D.L ℂ z) :=
  MatrixLinearNs1360.cont_eq_lem_14 hy (fun _ _ _ => PolynomialRingsNs1928.int hy _) h
theorem artin_galois_mem_lem_476 (hy : y ∈ D.X) {p : IsPolynomialRingsEqPred490 D.n ℂ} (e : D.artinGaloisDef_152 y *ᵥ p = I • p) (z : IsPolynomialRingsEqPred490 D.n ℂ) :
    D.pm y *ᵥ (ad D.L ℂ (-I • mvpoly_poly_eq_lem_10 y + p) *ᵥ z + z) = 0 := by
  have a : D.pm y *ᵥ ad D.L ℂ p *ᵥ z = 0 := eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 D.mem)
    (funext fun j => (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (by
      change ComplexAnalyticNs6.ComplexAnalyticNs104.matrixLinearDef_2 D _ _ = 0
      rw [ComplexAnalyticNs6.ComplexAnalyticNs104.complex_analytic_eq_lem_216, ComplexAnalyticNs6.ComplexAnalyticNs104.complex_analytic_eq_lem_522, mulVec_mulVec, CombinatoricsGraphNs1064.P.matrixLinearDef_184 hy e, zero_mulVec]
      simp)))
  rw [matrix_linear_eq_lem_7480, add_mulVec, add_right_comm, mulVec_add, a, add_zero, matrix_linear_eq_zero_lem_1314, smul_mulVec, ComplexAnalyticNs6.WittSubspaceNs1056.matrix_eq_lem_818]
  simp only [PolynomialRingsNs280.artinGaloisDef_152, mulVec_add, mulVec_smul, ComplexAnalyticNs6.WittSubspaceNs1056.convexMeasureDef_696 (core_arithmetic_mem_lem_1270 hy)]
  match_scalars <;> ring_nf <;> simp

theorem det_prop_of_matrix_card_lem_6 (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (idealSubmoduleDef : IsMvpolyPolyAbsExistsPred4) {ζ : IsPolynomialRingsEqPred490 D.n μ.M} (h0 : ∀ b, c.row [] b ⬝ᵥ ζ = 0)
    (h1 : ∀ i b, c.row [i] b ⬝ᵥ ζ = if i = b then -1 else 0) :
    (∀ u e, c.row u e ᵥ* ad D.L μ.M ζ ^ 3 = c.row u e ᵥ* ad D.L μ.M ζ) ∧ (∀ e, c.row [] e ᵥ* ad D.L μ.M ζ = -c.row [] e) ∧
      ∀ v, (∀ u e, u.length ≤ 1 → c.row u e ⬝ᵥ v = 0) → ∀ u e, c.row u e ⬝ᵥ ad D.L μ.M ζ *ᵥ v = c.row u e ⬝ᵥ v := by
  obtain ⟨ε, hε⟩ := core_arithmetic_iff_lem_378 D
  have convexMeasureDef_652 := fun y (r : c.MatrixLinearNs2330 y) u e k => (⟨coeff_le_lem_120 r u e k, rfl⟩ : PolynomialRingsNs1928 μ y _ ((μ.val y ∘ c.row u e) k))
  have pt : ∀ y, c.MatrixLinearNs2330 y → (∀ i, ζ i ∈ μ.O y) → MatrixLinearNs1360 μ y (ad D.L μ.M ζ) (ad D.L ℂ (μ.val y ∘ ζ)) ∧ ∃ p, D.artinGaloisDef_152 y *ᵥ p = I • p ∧
      ad D.L ℂ (-I • mvpoly_poly_eq_lem_10 y + p) ^ 3 = ad D.L ℂ (-I • mvpoly_poly_eq_lem_10 y + p) ∧ ε * ad D.L ℂ (μ.val y ∘ ζ) = ε * ad D.L ℂ (-I • mvpoly_poly_eq_lem_10 y + p) :=
    fun y r o => by
      have d := fun u e => (PolynomialRingsNs1928.sum_eq_lem_42 r.1 (convexMeasureDef_652 y r u e) fun i => ⟨o i, rfl⟩).2.symm
      obtain ⟨p, p1, -, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := matrix_linear_exists_lem_288 artinGaloisDef_260 idealSubmoduleDef r (fun b => (d _ b).trans (h0 b ▸ (PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 r.1).2)) fun i b => (d _ b).trans (by
        rw [h1]; split_ifs; exacts [((PolynomialRingsNs1928.mvpoly_poly_eq_lem r.1).mvpoly_poly_eq_lem_14 r.1).2, (PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 r.1).2])
      refine ⟨MatrixLinearNs1360.ad r.1 fun i => ⟨o i, rfl⟩, p, p1, ((isUnit_iff_isUnit_det _).2 core_arithmetic_ne_zero_lem_70.1).mul_right_cancel ?_, ?_⟩
      · rw [← matrix_linear_le_lem_512, ← (SemiconjBy.pow_right (core_arithmetic_ne_zero_lem_70.2 _) 3).eq, ← core_arithmetic_ne_zero_lem_70.2, matrix_linear_eq_zero_lem_1314, _root_.smul_pow, matrix_linear_eq_lem_2648 (core_arithmetic_mem_lem_1270 r.1), smul_neg, ← neg_smul]
        congr 2
        rw [pow_three, ComplexAnalyticNs6.WittSubspaceNs1056.artinGaloisDef_232]; ring
      · rw [(hε _).1, mulVec_sub, sub_eq_zero] at core_arithmetic_iff_lem_736
        rw [(hε _).2.1, (hε _).2.1]; exact congrArg _ core_arithmetic_iff_lem_736
  have kl : ∀ y, c.MatrixLinearNs2330 y → ∀ u e x x', ε *ᵥ x = ε *ᵥ x' → (μ.val y ∘ c.row u e) ⬝ᵥ x = (μ.val y ∘ c.row u e) ⬝ᵥ x' :=
    fun y r u e x x' h => sub_eq_zero.1 ((dotProduct_sub _ _ _).symm.trans (core_arithmetic_eq_zero_lem_564 idealSubmoduleDef r ((hε _).1.2 (by
      rw [mulVec_sub, h, sub_self])) u e))
  have cm := fun x => (hε x).2.1.trans (hε x).2.2.symm
  refine ⟨fun u e => funext fun j => core_arithmetic_eq_lem_11772 c ζ fun y r o => ?_, fun e => funext fun j => core_arithmetic_eq_lem_11772 c ζ fun y r o => ?_,
    fun v h u e => core_arithmetic_eq_lem_11772 c (Sum.elim ζ v) fun y r o => ?_⟩
  · obtain ⟨a, p, -, p2, core_arithmetic_ne_zero_lem_70⟩ := pt y r o
    refine ⟨_, pow_three (ad D.L μ.M ζ) ▸ PolynomialRingsNs1928.sum_eq_lem_42 r.1 (convexMeasureDef_652 y r u e) fun k => a.mul r.1 (a.mul r.1 a) k j,
      (congrArg (PolynomialRingsNs1928 μ y _) (kl y r u e _ _ (funext fun k => congrFun (congrFun (?_ : ε * _ = ε * _) k) j))).mp
        (PolynomialRingsNs1928.sum_eq_lem_42 r.1 (convexMeasureDef_652 y r u e) fun k => a k j)⟩
    rw [← mul_assoc, core_arithmetic_ne_zero_lem_70, cm, mul_assoc, ← mul_assoc ε, core_arithmetic_ne_zero_lem_70, cm, mul_assoc, core_arithmetic_ne_zero_lem_70, cm, ← mul_assoc, ← mul_assoc, ← pow_three', p2]
  · obtain ⟨a, p, p1, -, core_arithmetic_ne_zero_lem_70⟩ := pt y r o
    refine ⟨_, PolynomialRingsNs1928.sum_eq_lem_42 r.1 (convexMeasureDef_652 y r [] e) fun k => a k j, (congrArg (PolynomialRingsNs1928 μ y _) ?_).mp (PolynomialRingsNs1928.mvpoly_poly_eq_lem_14 r.1 (convexMeasureDef_652 y r [] e j))⟩
    have := (((idealSubmoduleDef D K μ n c).2 y r).1 _).1.2 (artin_galois_mem_lem_476 r.1 p1 (Pi.single j 1)) [] e le_rfl
    rw [dotProduct_add, dotProduct_single_one, mulVec_single_one] at this
    exact (eq_neg_of_add_eq_zero_left this).symm.trans (kl y r [] e _ _ (funext fun k => congrFun (congrFun core_arithmetic_ne_zero_lem_70.symm k) j))
  · obtain ⟨a, p, p1, -, core_arithmetic_ne_zero_lem_70⟩ := pt y r fun i => o (.inl i)
    have matrix_linear_eventually_lem_124 := fun i => (⟨o (.inr i), rfl⟩ : PolynomialRingsNs1928 μ y (v i) ((μ.val y ∘ v) i))
    refine ⟨_, PolynomialRingsNs1928.sum_eq_lem_42 r.1 (convexMeasureDef_652 y r u e) fun k => PolynomialRingsNs1928.sum_eq_lem_42 r.1 (a k) matrix_linear_eventually_lem_124, (congrArg (PolynomialRingsNs1928 μ y _) (kl y r u e _ _ ?_)).mp
      (PolynomialRingsNs1928.sum_eq_lem_42 r.1 (convexMeasureDef_652 y r u e) matrix_linear_eventually_lem_124)⟩
    have := (hε _).1.1 ((((idealSubmoduleDef D K μ n c).2 y r).1 (μ.val y ∘ v)).2.1.1 fun u e l =>
      (PolynomialRingsNs1928.sum_eq_lem_42 r.1 (convexMeasureDef_652 y r u e) matrix_linear_eventually_lem_124).2.symm.trans (h u e l ▸ (PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 r.1).2))
    rw [mulVec_sub, sub_eq_zero] at this
    change _ = ε *ᵥ ad D.L ℂ _ *ᵥ _
    rw [mulVec_mulVec, core_arithmetic_ne_zero_lem_70, cm, ← mulVec_mulVec, this, mulVec_mulVec _ (ad _ _ _) ε, ← cm, ← mulVec_mulVec, matrix_linear_eq_lem_7480, add_mulVec,
      mulVec_mulVec _ (ad _ _ p), CombinatoricsGraphNs1064.P.matrixLinearDef_184 r.1 p1, zero_mulVec, add_zero, matrix_linear_eq_zero_lem_1314, smul_mulVec,
      show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ _ = _ from ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_lem_9828 (core_arithmetic_mem_lem_1270 r.1) _, smul_smul]
    simp

end PureShimura.MatrixLinearNs2048.P
