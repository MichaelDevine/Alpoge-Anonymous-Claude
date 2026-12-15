import Proofs.CoreArithmetic.MixedShimuraBoundsAbsExistsPred10
import Proofs.MatrixLinear.ECoreArithmeticEq
import Proofs.MatrixLinear.ProjectiveVarietiesMatrixEq2276

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace MixedShimuraBounds.E
open Matrix Complex PureShimura PureShimura.L MixedShimura PureShimuraBounds.K PureShimuraBounds.PolynomialRingsNs274 MixedShimura.ProjectiveVarieties
open MixedShimura.S hiding matrix_linear_mem_of_finrank_submodule_lem MatrixLinearNs2040 complex_analytic_lt_lem_8
open PureShimuraBounds (A PolynomialRingsNs410 PolynomialRingsNs712 IsCombinatoricsGraphLePred60)
variable {s : Sc} {n m : ℕ} {D : SchemesCurvesNs262 n} {L' : MatrixMatrixSumStruct m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} {y : IsPolynomialRingsEqPred490 n ℝ}

theorem matrix_linear_eq_zero_lem_430 (a : MatrixLinearNs42 D L' α β) (h : ConvexMeasureNs26 D y) {d : IsPolynomialRingsEqPred490 n ℚ} (d0 : d ∈ G D ℚ 0) (q : α *ᵥ d = 0)
    (k : (CoreArithmeticNs20 D ℚ - β * α)ᵀ *ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ d = 0) : d = 0 := by
  have c : ∀ z ∈ G D ℚ 0, α *ᵥ z = 0 → matrix_det_eq_lem_2 ℝ z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_det_eq_lem_2 ℝ d = 0 := fun z p q => by
    have := congrArg (dotProduct z) k
    rw [dotProduct_mulVec, vecMul_transpose, sub_mulVec, ← mulVec_mulVec, q, (matrix_linear_eq_zero_lem_1528 p).1, mulVec_zero, sub_zero] at this
    rw [← matrix_eq_lem_2404, matrix_linear_eq_of_matrix_lem_546]
    simpa [dotProduct, MixedShimura.matrix_det_eq_lem_2] using congrArg (Rat.cast : ℚ → ℝ) this
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun (a.submoduleDef_248 (d := matrix_det_eq_lem_2 ℝ d) h (matrix_linear_mem_lem_1398 (Rat.castHom ℝ) d0)
    ((matrix_linear_eq_of_matrix_lem_546 α d).trans (funext fun i => by simp [q])) (c D.w (polynomial_rings_lt_lem_158 (R := ℚ)) (a.matrix_linear_iff_lem_906 (R := ℚ))) (c d d0 q)) i)
theorem matrix_linear_exists_lem_1474 [u : PolynomialRingsNs1906 s D.L 0] [LinearRecurrenceNs138 ℚ s D.w 0] [CoreArithmeticNs1070 s m 0] [LinearRecurrenceNs138 ℚ s α 0] [LinearRecurrenceNs138 ℚ s β 20] (a : MatrixLinearNs42 D L' α β) (h : ConvexMeasureNs26 D y) :
    ∃ β', LinearRecurrenceNs138 ℚ s β' 50 ∧ MatrixLinearNs42 D L' α β' ∧ ∀ x z, ad D.L ℚ (β' *ᵥ x) *ᵥ β' *ᵥ z = β' *ᵥ ad L' ℚ x *ᵥ z := by
  have := u.dim
  have submoduleDef_248 := @matrix_linear_eq_zero_lem_430 _ _ _ _ _ _ _ a h
  have witt_subspace_eq_lem_336 : α * (CoreArithmeticNs20 D ℚ - β * α) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, a.inv, Matrix.one_mul]; exact sub_eq_zero.2 (a.matrix_linear_eq_zero_lem_960 (R := ℚ))
  have core_arithmetic_exists_lem_182 : CoreArithmeticNs20 D ℚ * (CoreArithmeticNs20 D ℚ - β * α) = CoreArithmeticNs20 D ℚ - β * α := by rw [mul_sub, ← Matrix.mul_assoc, a.matrix_linear_eq_lem_4104, matrix_linear_eq_lem_8814]
  have matrix_linear_ne_zero_lem_334 : (CoreArithmeticNs20 D ℚ - β * α)ᵀ * (CoreArithmeticNs20 D ℚ - β * α)ᵀ = (CoreArithmeticNs20 D ℚ - β * α)ᵀ := by
    rw [← transpose_mul, sub_mul, core_arithmetic_exists_lem_182, Matrix.mul_assoc, witt_subspace_eq_lem_336, Matrix.mul_zero, sub_zero]
  have : LinearRecurrenceNs138 ℚ s (CoreArithmeticNs20 D ℚ - β * α) 24 := ⟨core_arithmetic_le_lem s _⟩
  generalize CoreArithmeticNs20 D ℚ - β * α = Q at *
  have q0 : ∀ v, Q *ᵥ v ∈ G D ℚ 0 ∧ α *ᵥ Q *ᵥ v = 0 := fun v =>
    ⟨by rw [← core_arithmetic_exists_lem_182, ← mulVec_mulVec]; exact matrix_abs_lt_lem_2 _, by rw [mulVec_mulVec, witt_subspace_eq_lem_336, zero_mulVec]⟩
  obtain ⟨N, _, core_arithmetic_exists_lem_1208, d⟩ : ∃ N, LinearRecurrenceNs138 ℚ s N 30 ∧ Qᵀ * matrix_linear_mem_lem_2370 D.L ℚ * Q = Qᵀ * N ∧ ∀ v, Q *ᵥ v = 0 → v ⬝ᵥ N *ᵥ v = v ⬝ᵥ v :=
    ⟨Qᵀ * matrix_linear_mem_lem_2370 D.L ℚ * Q + (1 - Qᵀ), ⟨core_arithmetic_le_lem s _⟩, by linear_combination (norm := noncomm_ring) matrix_linear_ne_zero_lem_334 * (1 - matrix_linear_mem_lem_2370 D.L ℚ * Q), fun v e => by
      simp [add_mulVec, sub_mulVec, ← mulVec_mulVec, e, dotProduct_mulVec v Qᵀ, vecMul_transpose]⟩
  replace d : N * N⁻¹ = 1 := mul_nonsing_inv _ (Ne.isUnit fun e => by
    obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 e
    refine v0 (dotProduct_self_eq_zero.1 ((d v (submoduleDef_248 (q0 v).1 (q0 v).2 ?_)).symm.trans (by rw [e, dotProduct_zero])))
    rw [mulVec_mulVec, mulVec_mulVec, core_arithmetic_exists_lem_1208, ← mulVec_mulVec, e, mulVec_zero])
  have a' : MatrixLinearNs42 D L' α ((1 - Q * N⁻¹ * Qᵀ * matrix_linear_mem_lem_2370 D.L ℚ) * β) := ⟨by simp [← Matrix.mul_assoc, Matrix.mul_sub, witt_subspace_eq_lem_336, a.inv],
    by simp [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, core_arithmetic_exists_lem_182, a.matrix_linear_eq_lem_4104], a.ker, a.hom⟩
  refine ⟨_, ⟨core_arithmetic_le_lem s _⟩, a', fun x z => sub_eq_zero.1 (submoduleDef_248 (sub_mem (matrix_linear_eq_zero_lem_640 (j := 0) (k := 0) (a'.matrix_linear_iff_lem_572 x) (a'.matrix_linear_iff_lem_572 z)) (a'.matrix_linear_iff_lem_572 _)) ?_ ?_)⟩
  · rw [← matrix_linear_eq_of_matrix_lem_182 α, ← matrix_linear_eq_of_matrix_lem_182 (_ * β), mulVec_sub, a'.matrix_linear_eq_lem_2952, a'.matrix_linear_mem_lem_1938, a'.matrix_linear_mem_lem_1938, a'.matrix_linear_mem_lem_1938, sub_self]
  rw [mulVec_sub, mulVec_sub, sub_eq_zero]
  refine .trans (dotProduct_eq _ 0 fun v => ?_) ?_
  · rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, ← neg_inj, ← matrix_eq_lem_1636, matrix_eq_lem_1910, ← matrix_linear_eq_of_matrix_lem_182 (_ * β),
      (a.matrix_linear_iff_lem_946 (q0 v).1).1 (q0 v).2 _ (a'.matrix_linear_iff_lem_572 x)]
    simp
  · rw [← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, show Qᵀ * matrix_linear_mem_lem_2370 D.L ℚ * (1 - Q * N⁻¹ * Qᵀ * matrix_linear_mem_lem_2370 D.L ℚ) = 0 by
      linear_combination (norm := noncomm_ring) -(core_arithmetic_exists_lem_1208 * N⁻¹ + Qᵀ * d) * Qᵀ * matrix_linear_mem_lem_2370 D.L ℚ - matrix_linear_ne_zero_lem_334 * matrix_linear_mem_lem_2370 D.L ℚ, zero_mulVec]

theorem polynomial_rings_iff_lem_290 (x : CoreArithmeticStruct268) {F : ℕ → ℕ} (γ : PolynomialRingsNs712 F) : IsPolynomialRingsExistsPred364 (IsCombinatoricsGraphLePred60 F) := by
  intro n D μ₀ h₀ g r B 𝔲 e f R ⟨matrix_linear_le_lem_2338, convexMeasureDef_662, ⟨sd, _⟩, c1, c2, _⟩
  obtain ⟨y₀, v, t, h, core_arithmetic_eq_lem_15176, ht, rfl⟩ := id h₀
  obtain ⟨s, b, l⟩ : ∃ s : Sc, s.R = R ∧ s.convex_measure_le_lem_54 60 ≤ IsCombinatoricsGraphLePred60 F R := ⟨coreArithmeticDef_2880 sd.1, rfl, core_arithmetic_le_lem_2526 γ (by omega) R⟩
  subst b
  obtain ⟨u, _⟩ := idealIdealDef (s := s) matrix_linear_le_lem_2338 le_rfl
  have := u.dim
  have : CoreArithmeticNs1070 s B.D.n 0 := ⟨sd.2.1.1⟩
  have : LinearRecurrenceNs138 ℚ s e.α 0 := artinGaloisDef_934 c1
  have : ∀ i, LinearRecurrenceNs138 ℚ s (core_arithmetic_eq_lem_60 e (Pi.single i 1)) 0 := fun i => artinGaloisDef_934 fun _ _ => c2 i _ _
  have matrix_linear_eq_lem_12938 : ∀ z, LinearRecurrenceNs138 ℚ s z 56 → ∀ i j, PureShimuraBounds.AbelianHeightsNs252 (IsCombinatoricsGraphLePred60 F s.R) (core_arithmetic_eq_lem_60 e z i j) := fun z _ i j => by
    have := core_arithmetic_prop_of_sum_lem_68 CoreArithmeticNs186.norm_le_lem_130 (polynomial_rings_le_lem_1476 (polynomial_rings_exists_lem_10 s 60 (q := (∑ k, z k • core_arithmetic_eq_lem_60 e (Pi.single k 1)) i j)) l)
    simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ'] at this
    exact ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le this.2), this.1⟩
  have : LinearRecurrenceNs138 ℚ s (e.α * e.αᵀ) 2 := ⟨core_arithmetic_le_lem s _⟩
  have : LinearRecurrenceNs138 ℚ s (CoreArithmeticNs20 D ℚ * (e.αᵀ * (e.α * e.αᵀ)⁻¹)) 20 := ⟨core_arithmetic_le_lem s _⟩
  obtain ⟨β, _, a, hm⟩ := matrix_linear_exists_lem_1474 (s := s) (L' := B.D.L) (α := e.α) (β := CoreArithmeticNs20 D ℚ * (e.αᵀ * (e.α * e.αᵀ)⁻¹)) ⟨by
    obtain ⟨c, hc⟩ := coeffSumDef_2 e
    rw [← Matrix.mul_assoc, absDef_20 fun _ => (matrix_linear_iff_lem_1118 e).2, ← Matrix.mul_assoc]
    exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (PosDef.mul_conjTranspose_self _ fun p q o => by
      simpa [hc] using congrArg (· ᵥ* c) o).isUnit), by rw [← Matrix.mul_assoc, matrix_linear_eq_lem_8814], fun _ => matrix_linear_iff_lem_1118 e, fun z => (e.matrix_linear_le_of_matrix_lem_2 z).2.1⟩ h
  have k : ∀ y ∈ LinearRecurrenceNatNs8 D y₀, mvpolyPolyMvpolyDef_246 D y v t ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D (mvpolyPolyMvpolyDef_246 D y₀ v t) ∧ (e.σ (mvpolyPolyMvpolyDef_246 D y v t)).2 = mvpolyPolyMvpolyDef_106 ℝ e.α *ᵥ y := fun y q => by
    have m := (matrix_linear_iff_lem_266 h core_arithmetic_eq_lem_15176 ht).2 ⟨y, q, v, core_arithmetic_eq_lem_15176, t, ht, rfl⟩
    refine ⟨m, funext fun i => ofReal_injective (congrFun ((polynomial_rings_nonempty_lem e m).2.1.trans (?_ : _ = mvpoly_poly_eq_lem_10 _)) i)⟩
    rw [mulVec_smul, ← a.matrix_linear_eq_zero_lem_960 (R := ℂ), ← mulVec_mulVec, (matrix_linear_eq_lem_2600 (LinearRecurrenceNatNs8.convex_measure_le_lem_18 q) core_arithmetic_eq_lem_15176 ht).1, mulVec_sub, mulVec_smul, mulVec_smul, a.matrix_linear_iff_lem_906, matrix_linear_eq_of_matrix_lem_1158,
      ← matrix_eq_lem_1014 ofRealHom]
    rw [smul_zero, sub_zero, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]; rfl
  obtain ⟨m, o'⟩ := k y₀ (mem_connectedComponentIn h)
  obtain ⟨y, q, o, -⟩ := a.combinatorics_graph_eq_lem_462 h ((connectedComponentIn_eq (o' ▸ (polynomial_rings_nonempty_lem e m).1.2)).le (mem_connectedComponentIn B.D.mem))
  obtain ⟨μ, m, o⟩ : ∃ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D (mvpolyPolyMvpolyDef_246 D y₀ v t), (e.σ μ).2 = B.D.y₀ := ⟨_, (k y q).1, (k y q).2.trans o⟩
  have matrix_linear_le_of_matrix_lem_2 := fun p q => (matrix_linear_eq_lem_4314 e x h₀ p q).1.symm
  have matrix_linear_le_lem_2338 : ∀ {k} (M : Matrix (Fin n) (Fin k) ℚ) (c : IsPolynomialRingsEqPred490 k ℚ), ∑ i, c i • core_arithmetic_eq_lem_60 e (M *ᵥ Pi.single i 1) = core_arithmetic_eq_lem_60 e (M *ᵥ c) := fun M c => by
    simp only [← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ']
  have z0 : ∀ p, (CoreArithmeticNs20 D ℚ - β * e.α) *ᵥ p ∈ G D ℚ 0 := fun p => by
    rw [sub_mulVec, ← mulVec_mulVec]; exact sub_mem (matrix_abs_lt_lem_2 p) (a.matrix_linear_iff_lem_572 _)
  have matrix_linear_mem_lem_1776 : ∀ p, ∀ q ∈ G D ℚ 0, core_arithmetic_eq_lem_60 e ((CoreArithmeticNs20 D ℚ - β * e.α) *ᵥ p) * core_arithmetic_eq_lem_60 e q = core_arithmetic_eq_lem_60 e q * core_arithmetic_eq_lem_60 e ((CoreArithmeticNs20 D ℚ - β * e.α) *ᵥ p) := fun p q o => by
    rw [← sub_eq_zero, matrix_linear_le_of_matrix_lem_2, e.inj.2.2.2 _ (z0 p) (by
      rw [sub_mulVec, mulVec_sub, matrix_linear_eq_lem_1908, mulVec_mulVec, ← Matrix.mul_assoc, a.inv, Matrix.one_mul, sub_self]) q o, map_zero]
  refine ⟨n, ⟨fun i => core_arithmetic_eq_lem_60 e (β *ᵥ Pi.single i 1), fun i => core_arithmetic_eq_lem_60 e ((CoreArithmeticNs20 D ℚ - β * e.α) *ᵥ Pi.single i 1), IsCardProdExistsPred12 μ, OptimalSubvarieties.tau_2 (e.σ μ).1,
    Fintype.linearIndependent_iff.2 fun c o => congrFun (?_ : c = 0), fun i j => ?_, fun _ => (matrix_linear_exists_lem_734 e x _).2.1, fun _ => (matrix_linear_exists_lem_734 e x _).2.1,
    fun _ => ⟨fun _ => matrix_linear_mem_lem_1776 _ _ (a.matrix_linear_iff_lem_572 _), fun _ => matrix_linear_mem_lem_1776 _ _ (z0 _)⟩, (polynomial_rings_nonempty_lem e m).1.1.2, (((x.G.f.val_fld_574 g).1 _ (polynomial_rings_nonempty_lem e m).1.1.2).2.2.2.2 _).2 (matrix_eq_zero_lem_182 fun φ => ?_)⟩,
    (le_of_add_le_left convexMeasureDef_662).trans ((s.up (i := 0)).trans l), (absDef s _ _).trans l, fun i => matrix_linear_eq_lem_12938 _ ⟨core_arithmetic_le_lem s _⟩, fun i => matrix_linear_eq_lem_12938 _ ⟨core_arithmetic_le_lem s _⟩⟩
  · rw [matrix_linear_le_lem_2338] at o
    have := congrArg (e.α *ᵥ ·) (f (β *ᵥ c - absDef_436 D ℚ (β *ᵥ c) • D.w) (sub_mem (S := Submodule ℚ _) (a.matrix_linear_iff_lem_572 c) ((G D ℚ 0).smul_mem _ polynomial_rings_lt_lem_158)) ?_)
    · simpa [mulVec_sub, mulVec_smul, matrix_linear_iff_lem_906 e, a.inv] using this
    rintro p (q | q) <;> rw [matrix_linear_eq_lem_7996, matrix_linear_eq_zero_lem_1314, sub_mulVec, smul_mulVec, show ad D.L ℚ D.w *ᵥ p = _ from q]
    · have i : _ ∈ G D ℚ 1 := sub_mem (matrix_linear_eq_zero_lem_640 (j := 0) (k := 1) (a.matrix_linear_iff_lem_572 c) q) ((G D ℚ 1).smul_mem (absDef_436 D ℚ (β *ᵥ c)) q)
      rw [Nat.cast_one, one_smul]
      refine e.inj.2.1 _ ((sum_eq_lem_26 e x i).trans ?_) (matrix_linear_eq_zero_lem_952 e i)
      rw [matrix_linear_eq_of_matrix_lem_182, ← IsIntegralExistsPred e x h₀ _ (matrix_linear_eq_zero_lem_806 q).1, o]
      simpa using (matrix_linear_eq_lem_9470 x 0 0 0 0 0).symm
    · rw [matrix_linear_eq_lem_6646 (normSumDef_16 h) _ q, smul_smul, mul_comm, Nat.cast_ofNat, sub_self]
  · rw [matrix_linear_le_of_matrix_lem_2, hm, ← matrix_linear_le_lem_2338]
    simp [ad, Pi.single_apply]
  · have p : ∀ {k} (c : IsPolynomialRingsEqPred490 k ℝ) (M : Fin k → MatrixLinearNs2372.AbelianHeightsNs14 g ℚ), (∑ i, c i • mvpolyPolyMvpolyDef_106 ℝ (M i)).map φ = ∑ i, (φ ∘ c) i • M i := fun c M =>
      (map_sum φ.mapMatrix _ _).trans (Finset.sum_congr rfl fun i _ => matrix_linear_eq_of_matrix_lem_24 φ _ _)
    refine .trans ?_ (matrix_exists_lem_46 (e := e) x m φ).symm
    rw [Matrix.map_add _ φ.map_add, Finset.smul_sum]
    simp only [smul_smul]
    refine (congrArg₂ _ (p ((2 : ℝ) • B.D.y₀) _) (p _ _)).trans ?_
    rw [matrix_linear_le_lem_2338, matrix_linear_le_lem_2338, ← o, ← sumDef_444 e m, matrix_linear_eq_zero_lem_1356, ← map_add, sub_mulVec, mulVec_mulVec, add_sub_cancel, (polynomial_rings_eq_lem_3520 e x _).1]
end MixedShimuraBounds.E
