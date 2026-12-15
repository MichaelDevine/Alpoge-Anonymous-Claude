import Proofs.SchemesCurves.CoreArithmeticNs1734CoprimeEq
import Proofs.MatrixLinear.MMatrixLinearEq
import Proofs.MatrixLinear.MCoreArithmeticNs2062
import Proofs.MatrixLinear.LTMatrixLinear828
import Proofs.ArtinGalois.ALinearRecurrenceNs94
import Proofs.MatrixLinear.GTau2
import Proofs.MatrixLinear.MatrixLinearNs1452SumEq624

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.M
open Matrix PureShimura.L PureShimura.Lie PureShimura.LT PureShimura.LT.A Complex
variable {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} {x : IsPolynomialRingsEqPred490 D.n ℂ}

theorem matrix_linear_eq_lem_12938 (y : IsPolynomialRingsEqPred490 D.n ℂ) : B D.L (mvpoly_poly_eq_lem_10 D.y₀) (B D.L (mvpoly_poly_eq_lem_10 D.y₀) (B D.L (mvpoly_poly_eq_lem_10 D.y₀) y)) = -B D.L (mvpoly_poly_eq_lem_10 D.y₀) y := by
  simpa only [pow_three, ← mulVec_mulVec, neg_mulVec, artin_galois_eq_lem_5694] using congrArg (· *ᵥ y) (matrix_linear_eq_lem_2648 D.mem)
theorem polynomial_rings_eq_lem_6746 (s : Top.IsMvpolyPolyMvpolyExistsPred18 D) {W : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)} (w : Lie.Sub D.L W) (g : ∀ σ, ∀ x ∈ W, S σ x ∈ W)
    (p : ∀ y, B D.L (mvpoly_poly_eq_lem_10 D.y₀) y ∈ W) (x : IsPolynomialRingsEqPred490 D.n ℂ) : x ∈ W := by
  obtain ⟨E, q, -⟩ := s
  obtain ⟨N, s, p', le⟩ : ∃ N : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ), Lie.Sub D.L N ∧ (∀ y, B D.L (mvpoly_poly_eq_lem_10 D.y₀) y ∈ N) ∧
      ∀ W, Lie.Sub D.L W → (∀ y, B D.L (mvpoly_poly_eq_lem_10 D.y₀) y ∈ W) → N ≤ W :=
    ⟨sInf {W | Lie.Sub D.L W ∧ ∀ y, B D.L (mvpoly_poly_eq_lem_10 D.y₀) y ∈ W}, fun x a y b => Submodule.mem_sInf.2 fun W h =>
      h.1 x (Submodule.mem_sInf.1 a W h) y (Submodule.mem_sInf.1 b W h), fun y => Submodule.mem_sInf.2 fun W h => h.2 y,
      fun W a b => sInf_le ⟨a, b⟩⟩
  have i : ∀ y ∈ N, ∀ x, B D.L y x ∈ N := fun y m x => by
    have k : B D.L (x + B D.L (mvpoly_poly_eq_lem_10 D.y₀) (B D.L (mvpoly_poly_eq_lem_10 D.y₀) x)) y ∈ N := (le _ (deriv_sum_eq_of_coeff_lem s s _) (fun y => ⟨p' y,
      show B D.L _ (B D.L (mvpoly_poly_eq_lem_10 D.y₀) y) ∈ N by
        rw [IsDerivExistsPred14, det_sum_eq_of_matrix_lem _ (mvpoly_poly_eq_lem_10 D.y₀), map_add (B D.L (mvpoly_poly_eq_lem_10 D.y₀)) x, matrix_linear_eq_lem_12938, add_neg_cancel, neg_zero, map_zero, LinearMap.zero_apply, zero_add]
        exact p' _⟩) m).2
    rw [map_add, LinearMap.add_apply] at k
    rw [det_sum_eq_of_matrix_lem]
    exact neg_mem ((add_mem_cancel_right (s _ (p' _) y m)).1 k)
  have u : ⨆ j, q.U j ≤ (W.restrictScalars ℚ).comap (matrixLinearDef_828 D.n) := iSup_le fun j t m => by
    obtain ⟨-, IsMatrixSumEqPred2, -, σ, a⟩ := q.core_arithmetic_eq_lem_18274 j
    obtain ⟨l, a⟩ := Function.ne_iff.1 a
    have all := (q.P j).matrix_linear_le_lem_378.1.con {i | S σ ((q.P j).e i) ∈ N} ⟨l, (N.smul_mem_iff (mul_ne_zero I_ne_zero
      (Int.cast_ne_zero.2 a))).1 ((congrArg (· ∈ N) ((q.P j).matrix_linear_eq_lem_5466 σ l)).mp (p' _))⟩ fun l a k z => by
        have e : B D.L (B D.L ((q.P j).e l) ((q.P j).f l)) ((q.P j).e k) = _ := ((q.P j).rel k l).1
        have := i _ (i _ a (S σ ((q.P j).f l))) (S σ ((q.P j).e k))
        rw [← matrix_eq_lem_1498, ← matrix_eq_lem_1498, e, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ] at this
        exact (N.smul_mem_iff (Int.cast_ne_zero.2 fun e => z ((congrFun₂ IsMatrixSumEqPred2 l k).symm.trans e))).1 this
    refine (q.P j).gen.2 ⟨w, fun τ l => ?_⟩ (Submodule.subset_span ⟨t, m, rfl⟩)
    have := g τ _ (g σ.symm _ (le W w p (all.ge trivial : l ∈ _)))
    rwa [artin_galois_eq_lem_2466] at this
  refine Submodule.span_le.2 ?_ ((matrix_linear_mem_of_submodule_lem_112 (U := ⊤) (y := x)).2 fun _ => trivial)
  rintro _ ⟨t, -, rfl⟩
  exact u (q.sum.1.ge (trivial : t ∈ ⊤))
theorem artin_galois_eq_zero_lem_410 (x : IsPolynomialRingsEqPred490 D.n ℂ) : Lie.Sub D.L (LinearMap.ker (B D.L x)) := fun y a z b => show B D.L x (B D.L y z) = 0 by
  rw [IsDerivExistsPred14, a, b, map_zero, map_zero, LinearMap.zero_apply, add_zero]
theorem core_arithmetic_le_lem_4224 (s : Top.IsMvpolyPolyMvpolyExistsPred18 D) : E.ArtinGaloisNs452 D := fun a h => by
  have r : ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 a) * ad D.L ℝ D.y₀ = 0 := mvpoly_poly_coeff_eq_lem_76 fun u v => by
    have := CombinatoricsGraphNs1064.G.has_deriv_eq_of_matrix_lem_6 (ad D.L ℝ v) (u ᵥ* ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 a)) D.y₀ 0
    have := this.unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => by
      change _ ⬝ᵥ _ = (0 : ℝ)
      rw [← dotProduct_mulVec, matrix_eq_lem_1910, ← matrix_linear_eq_zero_lem_1314, h _ (cont_mem_lem_18 (s • v) (mem_connectedComponentIn D.mem)), neg_zero,
        dotProduct_zero]))
    rw [zero_smul, NormedSpace.exp_zero, one_mulVec, ← dotProduct_mulVec] at this
    rw [← mulVec_mulVec, matrix_eq_lem_1910 D.y₀, mulVec_neg, dotProduct_neg, this, neg_zero, zero_mulVec, dotProduct_zero]
  have := matrix_linear_eq_zero_lem_210 D.mem (ext_iff_mulVec.2 fun x => (polynomial_rings_eq_lem_6746 s (artin_galois_eq_zero_lem_410 (matrixLinearDef_828 _ a)) (fun σ x m => ?_) (fun y => ?_) x).trans
    (zero_mulVec x).symm)
  · exact funext fun i => (algebraMap ℚ ℂ).injective ((congrFun this i).trans (map_zero _).symm)
  · change B D.L _ _ = 0
    rw [← show S σ (matrixLinearDef_828 _ a) = _ from matrix_linear_eq_lem_2016 σ a, ← matrix_eq_lem_1498, m, map_zero]
  · change ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ y = 0
    rw [matrix_linear_eq_lem_13572, matrix_eq_lem_400, matrix_eq_lem_400, mulVec_mulVec, ← show _ = (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 a)).map ofReal * (ad D.L ℝ D.y₀).map ofReal from
      Matrix.map_mul (f := ofRealHom), r, Matrix.map_zero _ (map_zero _), zero_mulVec]

theorem artin_galois_eq_lem_4490 {n : ℕ} (φ : ℂ →ₗ[ℚ] ℚ) (A : CoreArithmeticNs1920 n ℚ) (y : IsPolynomialRingsEqPred490 n ℂ) : φ ∘ (A.map (algebraMap ℚ ℂ) *ᵥ y) = A *ᵥ (φ ∘ y) :=
  funext fun i => by
    simp only [mulVec, dotProduct, Function.comp_apply, map_sum, map_apply, ← Algebra.smul_def, map_smul, smul_eq_mul]
theorem submodule_le_lem_132 {t : IsPolynomialRingsEqPred490 D.n ℚ} (m : t ∈ 𝔱) : matrixLinearDef_828 _ t ∈ core_arithmetic_le_lem 𝔱 := Submodule.subset_span ⟨t, m, (matrix_linear_eq_lem_13572 t).symm⟩
theorem submodule_le_lem_38 {W : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)} (h : ∀ t ∈ 𝔱, matrixLinearDef_828 _ t ∈ W) : core_arithmetic_le_lem 𝔱 ≤ W :=
  Submodule.span_le.2 fun _ ⟨t, m, e⟩ => ((matrix_linear_eq_lem_13572 t).trans e : matrixLinearDef_828 _ t = _) ▸ h t m
theorem matrix_linear_iff_lem_426 {y : IsPolynomialRingsEqPred490 D.n ℝ} (m : y ∈ matrixLinearDef_666 𝔱) : mvpoly_poly_eq_lem_10 y ∈ core_arithmetic_le_lem 𝔱 :=
  convex_measure_iff_lem_52.2 fun φ => matrix_linear_iff_lem_1258.1 m (φ.comp (ofRealAm.toLinearMap.restrictScalars ℚ))
theorem combinatorics_graph_iff_lem_90 : Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 𝔱 : Set (IsPolynomialRingsEqPred490 D.n ℝ))) = core_arithmetic_le_lem 𝔱 :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨_, m, e⟩ => e ▸ matrix_linear_iff_lem_426 m) (Submodule.span_mono fun _ ⟨_, m, e⟩ => ⟨_, submodule_iff_lem_144 m, e⟩)
theorem artin_galois_eq_zero_lem_990 (σ : LinearRecurrenceNs94) (m : x ∈ core_arithmetic_le_lem 𝔱) : S σ x ∈ core_arithmetic_le_lem 𝔱 :=
  convex_measure_iff_lem_52.2 fun φ => convex_measure_iff_lem_52.1 m (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
section
variable (b : CoreArithmeticNs3762.ContainsSpecialLinear D D.y₀ 𝔱)
include b
theorem artin_galois_eq_zero_lem_244 : ∀ x ∈ core_arithmetic_le_lem 𝔱, ∀ y ∈ core_arithmetic_le_lem 𝔱, B D.L x y = 0 := fun _ a y m => submodule_le_lem_38 (W := LinearMap.ker ((B D.L).flip y))
  (fun t k => submodule_le_lem_38 (W := LinearMap.ker (B D.L (matrixLinearDef_828 _ t))) (fun u l => (matrix_linear_eq_lem_12662 t u).symm.trans (by
    rw [(b.2.1 t).1 k u l, map_zero])) m) a
theorem artin_galois_mem_lem_1238 (h : ∀ t ∈ 𝔱, B D.L (matrixLinearDef_828 _ t) (B D.L (matrixLinearDef_828 _ t) x) = 0) : x ∈ core_arithmetic_le_lem 𝔱 := convex_measure_iff_lem_52.2 fun φ => (b.2.1 _).2 fun t m => by
  have := (mvpolyPolySumDef_28 (x := x) (l := 0) D.mem (t := matrix_linear_prop_of_prime_lem_26 t) (inj_ne_zero_lem_10 ((inj_eq_lem_266 _ _).trans
    ((artin_galois_eq_zero_lem_244 b _ (matrix_linear_iff_lem_426 b.1.2.2) _ (matrix_linear_iff_lem_426 (submodule_iff_lem_144 m))).trans (funext fun _ => ofReal_zero.symm))))).2 (matrix_linear_eq_lem_13572 t ▸ h t m :)
  rw [← matrix_linear_eq_lem_13572, matrix_linear_eq_lem_13454] at this
  rw [matrix_eq_lem_1910, ← artin_galois_eq_lem_4490, this]
  exact funext fun _ => neg_eq_zero.2 (map_zero φ)
theorem artin_galois_eq_zero_lem_710 (s : Top.IsMvpolyPolyMvpolyExistsPred18 D) (w : ∀ h ∈ core_arithmetic_le_lem 𝔱, ∃ c : ℂ, B D.L h x = c • x) (n : x ∉ core_arithmetic_le_lem 𝔱) (z : IsPolynomialRingsEqPred490 D.n ℂ) :
    B D.L x (B D.L x (B D.L x z)) = 0 := by
  by_cases h : ∀ y σ, B D.L (S σ x) (B D.L (mvpoly_poly_eq_lem_10 D.y₀) y) = 0
  · have m : ∀ {y}, y ∈ ⨅ σ, LinearMap.ker (B D.L (S σ x)) ↔ ∀ σ, B D.L (S σ x) y = 0 := Submodule.mem_iInf _
    exact m.1 (polynomial_rings_eq_lem_6746 s (fun y u z v => m.2 fun σ => artin_galois_eq_zero_lem_410 _ y (m.1 u σ) z (m.1 v σ)) (fun σ y u => m.2 fun τ => by
      rw [← artin_galois_eq_lem_2548 σ (S τ x), ← matrix_eq_lem_1498, artin_galois_eq_lem_6302, m.1 u, map_zero]) (fun y => m.2 (h y)) _) (.refl ℂ)
  obtain ⟨y, σ, d⟩ : ∃ y σ, B D.L (S σ x) (B D.L (mvpoly_poly_eq_lem_10 D.y₀) y) ≠ 0 := by simpa only [not_forall] using h
  refine by_contra fun k => artin_galois_exists_lem_728 (σ := σ) k ?_
  rw [matrix_eq_lem_1498, matrix_eq_lem_1498, matrix_eq_lem_1498]
  let := primeDef_224 D.L ℂ; let := la D.L ℂ
  have := matrix_linear_eq_lem_12496 D.L ℂ D.mem
  let H : LieSubalgebra ℂ (IsPolynomialRingsEqPred490 D.n ℂ) := ⟨core_arithmetic_le_lem 𝔱, fun {x y} u v => (congrArg (· ∈ core_arithmetic_le_lem 𝔱) (artin_galois_eq_zero_lem_244 b x u y v)).mpr (zero_mem _)⟩
  have := matrix_linear_eq_lem_7380 (H := H) (artin_galois_eq_zero_lem_244 b) fun y k => artin_galois_mem_lem_1238 b fun t m => k _ (submodule_le_lem_132 m)
  refine convexMeasureDef_696 (H := H) (fun h m => ?_) (fun m => n (artin_galois_eq_lem_2466 σ x ▸ artin_galois_eq_zero_lem_990 σ.symm m)) (matrix_linear_iff_lem_426 b.1.2.2) matrix_linear_eq_lem_12938 d _
  obtain ⟨c, e⟩ := w _ (artin_galois_eq_zero_lem_990 σ.symm m)
  exact ⟨σ c, show B D.L h _ = _ by rw [← artin_galois_eq_lem_8172, ← e, matrix_eq_lem_1498, artin_galois_eq_lem_2548]⟩
theorem matrix_linear_eq_of_mvpoly_poly_lem : ∃ (v : Fin D.n → IsPolynomialRingsEqPred490 D.n ℂ) (c : Fin D.n → CoreArithmeticNs1920 D.n ℤ) (T : Set (Fin D.n)), IsUnit (of v)ᵀ ∧
    (∀ i j, IsAlgebraic ℚ (v i j)) ∧ (∀ i j, B D.L (v i) (v j) = ∑ k, (c i k j : ℂ) • v k) ∧
    (∀ i ∈ T, v i ∈ core_arithmetic_le_lem 𝔱 ∧ (c i).IsDiag) ∧ ∀ j, j ∈ T ↔ ∀ i ∈ T, c i j j = 0 := by
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ : ∃ K : IntermediateField ℚ ℂ, IsAlgClosed K ∧ ∀ a ∈ K, IsAlgebraic ℚ a :=
    ⟨_, (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed, fun _ => mem_algebraicClosure_iff.1⟩
  let ι : IsPolynomialRingsEqPred490 D.n K →ₗ[K] IsPolynomialRingsEqPred490 D.n ℂ := (Algebra.linearMap K ℂ).compLeft _
  have core_arithmetic_le_lem_4728 : ∀ x y, ι (ad D.L K x *ᵥ y) = B D.L (ι x) (ι y) := fun x y =>
    ((congrArg (· *ᵥ ι y) (submodule_matrix_mem_lem (L := D.L) (R := ℂ) x)).trans (funext fun i => ((algebraMap K ℂ).map_mulVec _ y i).symm)).symm
  have core_arithmetic_le_lem_2850 : ∀ x, ι x = 0 → x = 0 := fun x e => funext fun i => Subtype.ext (congrFun e i)
  have core_arithmetic_le_lem_3670 : ∀ t : IsPolynomialRingsEqPred490 D.n ℚ, ι (fun i => (t i : K)) = matrixLinearDef_828 _ t := fun t => funext fun i => map_ratCast (algebraMap K ℂ) (t i)
  let := primeDef_224 D.L K; let := la D.L K
  have := matrix_linear_eq_lem_12496 D.L K D.mem
  let H : LieSubalgebra K (IsPolynomialRingsEqPred490 D.n K) := ⟨((core_arithmetic_le_lem 𝔱).restrictScalars K).comap ι, fun {x y} u v =>
    show ι (ad D.L K x *ᵥ y) ∈ core_arithmetic_le_lem 𝔱 by rw [core_arithmetic_le_lem_4728, artin_galois_eq_zero_lem_244 b _ u _ v]; exact zero_mem _⟩
  obtain ⟨v, c, T, e, t1, t2⟩ := matrix_sum_iff_of_finrank_lem (H := H) (fun x u y v => core_arithmetic_le_lem_2850 _ ((core_arithmetic_le_lem_4728 x y).trans (artin_galois_eq_zero_lem_244 b _ u _ v)))
    (fun y k => artin_galois_mem_lem_1238 b fun t m => by
      rw [← core_arithmetic_le_lem_3670, ← core_arithmetic_le_lem_4728, ← core_arithmetic_le_lem_4728, show ad D.L K _ *ᵥ ad D.L K _ *ᵥ y = 0 from k _ (show ι _ ∈ core_arithmetic_le_lem 𝔱 from core_arithmetic_le_lem_3670 t ▸ submodule_le_lem_132 m), map_zero])
    (Module.finrank_fin_fun K)
  refine ⟨fun i => ι (v i), c, T, (algebraMap K ℂ).mapMatrix.isUnit_map (a := (of v)ᵀ) (mulVec_surjective_iff_isUnit.1 fun y =>
    ⟨v.repr y, by rw [mulVec_transpose, vecMul_eq_sum]; exact v.sum_repr y⟩), fun i j => linear_recurrence_eq_lem_500 _ (v i j).2, fun i j => ?_, t1, t2⟩
  rw [← core_arithmetic_le_lem_4728, show ad D.L K (v i) *ᵥ v j = _ from e i j]
  simp only [map_sum, Int.cast_smul_eq_zsmul, map_zsmul]
end

section
variable {n : ℕ} {L L₀ : MatrixMatrixSumStruct n} {P : CoreArithmeticNs1920 n ℂ} (u : IsUnit P)
theorem core_arithmetic_lt_lem_20 : Function.Injective (Int.castRingHom ℂ).mapMatrix (α := CoreArithmeticNs1920 n ℤ) := Matrix.map_injective Int.cast_injective
theorem matrix_exists_lem_136 (R : Type) [CommRing R] (i : Fin n) : ad L R (Pi.single i 1) = (Int.castRingHom R).mapMatrix (L.c i) :=
  (Fintype.linearCombination_apply_single R _ i 1).trans (one_smul _ _)
include u
theorem artin_galois_eq_of_matrix_lem_34 {c : Fin n → CoreArithmeticNs1920 n ℤ} (h : ∀ i, P * (Int.castRingHom ℂ).mapMatrix (c i) = ad L ℂ (Pᵀ i) * P) :
    ∃ L₀ : MatrixMatrixSumStruct n, L₀.c = c ∧ ∀ x, P * ad L₀ ℂ x = ad L ℂ (P *ᵥ x) * P := by
  have l : ∀ x : IsPolynomialRingsEqPred490 n ℂ, P * ∑ i, x i • (Int.castRingHom ℂ).mapMatrix (c i) = ad L ℂ (P *ᵥ x) * P := fun x => by
    rw [show P *ᵥ x = ∑ i, x i • Pᵀ i by rw [← vecMul_transpose, vecMul_eq_sum], sum_mem_lem_2116, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, h, matrix_linear_eq_zero_lem_1314, smul_mul_assoc]
  have k : ∀ i j, P *ᵥ (fun k => (c i k j : ℂ)) = ad L ℂ (Pᵀ i) *ᵥ Pᵀ j := fun i j => funext fun k => congrFun₂ (h i) k j
  refine ⟨⟨c, fun i j k' => Int.cast_injective (α := ℂ) ?_, fun i j => core_arithmetic_lt_lem_20 (u.mul_left_cancel ?_)⟩, rfl, l⟩
  · have := mulVec_injective_iff_isUnit.2 u ((k i j).trans ((matrix_eq_lem_1910 _ _).trans
      ((congrArg (-·) (k j i).symm).trans (mulVec_neg _ _).symm)))
    exact (congrFun this k').trans (Int.cast_neg _).symm
  · have := l fun k => c i k j
    simp only [Int.cast_smul_eq_zsmul] at this
    simp only [map_sum, map_zsmul, this, k, matrix_linear_eq_lem_4996, map_sub, map_mul, mul_sub, sub_mul, ← mul_assoc, h]
    simp only [mul_assoc, h]
theorem artin_galois_eq_lem_6246 (h : ∀ x, P * ad L₀ ℂ x = ad L ℂ (P *ᵥ x) * P) : matrix_linear_mem_lem_2370 L₀ ℂ = Pᵀ * matrix_linear_mem_lem_2370 L ℂ * P := mvpoly_poly_coeff_eq_lem_76 fun x y => by
  obtain ⟨Q, e⟩ := u.exists_right_inv
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Pᵀ, vecMul_transpose, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, ← mul_one (ad L ℂ _ * _), ← e,
    ← mul_assoc, mul_assoc _ _ P, ← h, ← mul_assoc, ← h, trace_mul_comm _ Q, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
end

theorem artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554 := fun D 𝔱 s b => ⟨core_arithmetic_le_lem_4224 s, by
  obtain ⟨v, c, T, u, al, e, t1, t2⟩ := matrix_linear_eq_of_mvpoly_poly_lem b
  have p : ∀ x, (of v)ᵀ *ᵥ x = ∑ j, x j • v j := fun x => by rw [mulVec_transpose, vecMul_eq_sum]; rfl
  obtain ⟨L₀, rfl, l⟩ := artin_galois_eq_of_matrix_lem_34 (L := D.L) u (c := c) fun i => Matrix.ext fun k j => congrFun ((p _).trans (e i j).symm) k
  have p1 : ∀ i, (of v)ᵀ *ᵥ Pi.single i 1 = v i := fun i => mulVec_single_one _ i
  replace al : ∀ i j, IsAlgebraic ℚ ((of v)ᵀ i j) := fun i j => al j i
  generalize (of v)ᵀ = P at u p l p1 al
  have matrix_linear_le_of_matrix_lem_2 : ∀ x y, P *ᵥ ad L₀ ℂ x *ᵥ y = B D.L (P *ᵥ x) (P *ᵥ y) := fun x y => by rw [artin_galois_eq_lem_5694, mulVec_mulVec, mulVec_mulVec, l]
  have inj : ∀ x, P *ᵥ x = 0 → x = 0 := fun x z => mulVec_injective_iff_isUnit.2 u (z.trans (mulVec_zero P).symm)
  have ev : ∀ i ∈ T, ∀ j, B D.L (v i) (v j) = (L₀.c i j j : ℂ) • v j := fun i m j => (e i j).trans
    (Finset.sum_eq_single j (fun k _ d => by rw [(t1 i m).2 d, Int.cast_zero, zero_smul]) fun d => (d (Finset.mem_univ j)).elim)
  have sup : ∀ x, P *ᵥ x ∈ core_arithmetic_le_lem 𝔱 → ∀ j ∉ T, x j = 0 := fun x m j n => by_contra fun d => n ((t2 j).2 fun i k => by
    have := congrFun (inj (fun j => x j * L₀.c i j j) (by
      rw [← artin_galois_eq_zero_lem_244 b _ (t1 i k).1 _ m, p, p, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ev i k, mul_smul])) j
    exact Int.cast_eq_zero.1 ((mul_eq_zero.1 this).resolve_left d))
  obtain ⟨r, H, rfl, st⟩ := MatrixLinearNs1452.matrix_linear_eq_lem_8694 _ L₀ ⟨T, fun i m => (t1 i m).2, t2⟩ (fun z => by
    have d := ((isUnit_iff_isUnit_det P).1 u).ne_zero
    have := (algebraMap ℚ ℂ).map_det (matrix_linear_mem_lem_2370 L₀ ℚ)
    rw [z, map_zero, show (algebraMap ℚ ℂ).mapMatrix (matrix_linear_mem_lem_2370 L₀ ℚ) = matrix_linear_mem_lem_2370 L₀ ℂ from Matrix.ext fun _ _ => map_intCast (algebraMap ℚ ℂ) _,
      artin_galois_eq_lem_6246 u l, det_mul, det_mul, det_transpose] at this
    exact mul_ne_zero (mul_ne_zero d (det_ne_zero_lem_14 D.mem)) d this.symm) fun j => (em (j ∈ T)).imp (fun m => (t1 j m).2) fun n =>
      core_arithmetic_lt_lem_20 (ext_iff_mulVec.2 fun z => by
        rw [map_pow, map_zero, zero_mulVec, ← matrix_exists_lem_136, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
        refine inj _ ?_
        rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, p1]
        refine artin_galois_eq_zero_lem_710 b s (fun h m => ?_) (fun m => by simpa using sup (Pi.single j 1) (p1 j ▸ m) j n) _
        obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 u h
        refine ⟨∑ i, x i * L₀.c i j j, ?_⟩
        rw [p, map_sum, LinearMap.sum_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, LinearMap.smul_apply, mul_smul]
        exact (em (i ∈ T)).elim (fun k => by rw [ev i k]) fun k => by rw [sup x m i k, zero_smul, zero_smul])
  refine ⟨r, H, P, st, u, al, l, fun x m => ?_⟩
  rw [combinatorics_graph_iff_lem_90, p]
  refine sum_mem fun j _ => (eq_or_ne (H.wt j) 0).elim (fun z => Submodule.smul_mem _ _ (t1 j ((t2 j).2 fun i _ => ?_)).1)
    fun n => by rw [m j n, zero_smul]; exact zero_mem _
  have a := H.L.alt i j j
  obtain rfl | d := eq_or_ne j i
  · omega
  obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 (H.matrix_linear_eq_lem_7380 j i z)
  have := congrFun e j
  rw [matrix_exists_lem_136, mulVec_single_one, Pi.smul_apply, Pi.single_eq_of_ne d, smul_zero] at this
  exact a.trans (neg_eq_zero.2 this.symm)⟩

end PureShimura.CoreArithmeticNs1734.M
