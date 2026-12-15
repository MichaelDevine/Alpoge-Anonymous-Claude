import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticExists
import Proofs.MatrixLinear.AbMatrixLinearNs2738
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearMem
import Proofs.MatrixLinear.MatrixLinearNs812MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura.MatrixLinearNs2530
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs1216 PureShimura.MatrixLinearNs1216.Ab PureShimura.MatrixLinearNs806.MatrixLinearNs160
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746)
open MatrixLinearNs2372.ComplexAnalyticNs108.G (artin_galois_le_lem_50 norm_le_lem_362 matrix_eq_lem_338 matrix_eq_lem_958 core_arithmetic_le_lem_288 matrix_linear_lt_of_matrix_lem_10 matrixLinearDef_486)
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {D : PolynomialRingsNs280}

theorem mvpolyPolyMvpolyDef (κ : Type) [Fintype κ] : ∃ c : ℕ, ∀ (S : Set (κ → ℤ)) (X : ℝ), 2 ≤ X → (∀ s ∈ S, ∀ k, |(s k : ℝ)| ≤ X) →
    (∀ x : κ → ℚ, (∀ s ∈ S, (fun k => (s k : ℚ)) ⬝ᵥ x = 0) → x = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ X ^ c ∧ ∀ (l : ℤ) (w : κ → ℤ), (∀ s ∈ S, l ∣ s ⬝ᵥ w) → ∀ k, l ∣ m * w k := by
  classical
  obtain ⟨c, hc⟩ := core_arithmetic_le_lem_288 (Fintype.card κ).factorial (Fintype.card κ)
  refine ⟨c, fun S X hX b h => ?_⟩
  obtain ⟨f, f1, -, linear_recurrence_eq_lem_228⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)
  have t : Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S) = ⊤ := by_contra fun q => by
    obtain ⟨φ, schemesCurvesDef_408, h_mvpoly_poly_hyp_26⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
    have e : ∀ y, y ⬝ᵥ (fun i => φ fun j => if i = j then 1 else 0) = φ y := fun y => (φ.pi_apply_eq_sum_univ y).symm
    exact schemesCurvesDef_408 (LinearMap.ext fun y => by
      rw [← e, h _ fun s m => (e _).trans (h_mvpoly_poly_hyp_26 (Submodule.subset_span ⟨s, m, rfl⟩)), dotProduct_zero]; rfl)
  let e := Fintype.equivFinOfCardEq (show Fintype.card κ = Module.finrank ℚ (Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)) by
    rw [t, finrank_top, Module.finrank_fintype_fun_eq_card])
  choose s m q using f1
  let A : Matrix κ κ ℤ := of fun i => s (e i)
  have d : A.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := A.map (Int.cast : ℤ → ℚ))).1 (by
    convert linear_recurrence_eq_lem_228.comp e e.injective using 1
    exact funext fun i => q (e i)))).ne_zero ((Int.cast_det A).symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 d, ?_, fun l w k i => ?_⟩
  · have := det_le (A := A.map (Int.cast : ℤ → ℝ)) (abv := AbsoluteValue.abs) fun i j => b _ (m (e i)) j
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
    exact (this.trans_eq (nsmul_eq_mul _ _)).trans (hc X hX)
  · have : A.det * w i = (A.adjugate *ᵥ (A *ᵥ w)) i := by rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl
    exact (show l ∣ A.det * w i from this ▸ Finset.dvd_sum fun j _ => (k _ (m (e j))).mul_left _).trans
      (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _)
theorem matrix_linear_eq_lem_11430 {R : Type} [CommRing R] (x s : CoreArithmeticNs1920 n R) :
    (x * s).trace = (fun k : Fin n × Fin n => s k.2 k.1) ⬝ᵥ fun k => x k.1 k.2 := by
  simp [trace, mul_apply, dotProduct, Fintype.sum_prod_type, mul_comm]
theorem matrix_linear_eq_lem_12982 {R : Type} [CommRing R] (u x : CoreArithmeticNs1920 n R) (a b : Fin n) :
    (u * (single a b 1 * x - x * single a b 1)).trace = (x * u - u * x) b a := by
  rw [mul_sub, trace_sub, ← mul_assoc, trace_mul_cycle, ← mul_assoc, ← trace_sub, ← sub_mul, trace_mul_single]
  simp
theorem matrix_eq_lem_1324 (a b : CoreArithmeticNs1920 n ℤ) : matrixMatrixDef_106 (a * b) = matrixMatrixDef_106 a * matrixMatrixDef_106 b := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem polynomial_rings_ne_zero_of_matrix_abs_lem (W K : CoreArithmeticNs1920 n ℤ) : ∃ c : ℕ, ∀ (τ : Type) (x : τ → CoreArithmeticNs1920 n ℤ) (B : ℝ), 2 ≤ B → (∀ i, AbelianHeightsNs314 B (x i)) →
    (∀ u : CoreArithmeticNs1920 n ℚ, (∀ i, Commute (matrixMatrixDef_106 (x i)) u) → (∀ z, (∀ i, Commute (matrixMatrixDef_106 (x i)) z) → (u * (matrixMatrixDef_106 W * zᵀ * matrixMatrixDef_106 K)).trace = 0) → u = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ (l : ℕ) (w : CoreArithmeticNs1920 n ℤ), (∀ z, (∀ i, Commute (matrixMatrixDef_106 (x i)) (matrixMatrixDef_106 z)) → (w * (W * zᵀ * K)).trace = 0) →
      (∀ i, CoreArithmeticNs1746 l (x i * w - w * x i)) → ∀ a b, (l : ℤ) ∣ m * w a b := by
  obtain ⟨c, hc⟩ := mvpolyPolyMvpolyDef (Fin n × Fin n)
  obtain ⟨c₁, H⟩ := MatrixLinearNs790.Z.matrix_linear_mem_lem_1776 (Fin n)
  obtain ⟨a, ha⟩ := core_arithmetic_le_lem_288 (2 * Fintype.card (Fin n)) 1
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : Fin n × Fin n => max ‖W p.1 p.2‖ ‖K p.1 p.2‖
  obtain ⟨k, hk⟩ := core_arithmetic_le_lem_288 (Fintype.card (Fin n) * Fintype.card (Fin n) * C * C) ((a + 2) * c₁)
  refine ⟨(k + a + 1) * c, fun τ x B hB hx nd => ?_⟩
  have mvpoly_poly_eq_lem_1986 := one_le_two.trans hB
  let S : Set (CoreArithmeticNs1920 n ℤ) := {s | ∃ i a b, s = single a b 1 * x i - x i * single a b 1}
  have s1 : ∀ s ∈ S, AbelianHeightsNs314 (B ^ a) s := by
    rintro _ ⟨i, a, b, rfl⟩
    have : AbelianHeightsNs314 1 (single a b (1 : ℤ)) := fun i j => by rw [single_apply]; split_ifs <;> simp
    exact artin_galois_le_lem_50 (matrix_eq_lem_338 (norm_le_lem_362 this (hx i)) (norm_le_lem_362 (hx i) this)) (le_trans (le_of_eq (by ring)) (ha B hB))
  have s2 : ∀ u : CoreArithmeticNs1920 n ℚ, (∀ s ∈ S, (u * matrixMatrixDef_106 s).trace = 0) ↔ ∀ i, Commute (matrixMatrixDef_106 (x i)) u := fun u => by
    have e : ∀ i a b, (u * matrixMatrixDef_106 (single a b 1 * x i - x i * single a b 1)).trace = (matrixMatrixDef_106 (x i) * u - u * matrixMatrixDef_106 (x i)) b a := fun i a b => by
      rw [← matrix_linear_eq_lem_12982, matrixMatrixDef_106, Matrix.map_sub _ Int.cast_sub, ← matrixMatrixDef_106, ← matrixMatrixDef_106, matrix_eq_lem_1324, matrix_eq_lem_1324, show matrixMatrixDef_106 (single a b 1) = single a b 1 from
        Matrix.ext fun i j => by simp [single_apply]]
    exact ⟨fun h i => sub_eq_zero.1 (Matrix.ext fun b a => (e i a b).symm.trans (h _ ⟨i, a, b, rfl⟩)), by
      rintro h _ ⟨i, a, b, rfl⟩
      rw [e, (h i).eq, sub_self, Matrix.zero_apply]⟩
  have matrix_linear_le_lem_2338 := (H (Submodule.span ℚ (matrixMatrixDef_106 '' S)) (B ^ a) (by positivity) (Submodule.span_mono (Set.forall_mem_image.2 fun z hz =>
    ⟨Submodule.subset_span ⟨z, hz, rfl⟩, z, rfl, s1 z hz⟩))).1
  obtain ⟨m, m0, m1, log_sum_prod_exists_lem⟩ := hc ((fun s k => s k.2 k.1) '' (S ∪ {s | ∃ z, (∀ i, Commute (matrixMatrixDef_106 (x i)) (matrixMatrixDef_106 z)) ∧ AbelianHeightsNs314 ((B ^ a + 2) ^ c₁) z ∧
      s = W * zᵀ * K})) (B ^ (k + a + 1)) (hB.trans (le_self_pow₀ mvpoly_poly_eq_lem_1986 (by omega))) (by
    rintro _ ⟨s, h | ⟨z, -, h, rfl⟩, rfl⟩ p
    · exact (s1 s h _ _).trans (pow_le_pow_right₀ mvpoly_poly_eq_lem_1986 (by omega))
    · exact (norm_le_lem_362 (norm_le_lem_362 (fun i j => (le_max_left _ _).trans (hC (i, j))) (matrix_eq_lem_958 (artin_galois_le_lem_50 h (MatrixLinearNs790.Z.up hB (by positivity) le_rfl _))))
        (fun i j => (le_max_right _ _).trans (hC (i, j))) _ _).trans ((le_trans (le_of_eq (by ring)) (hk B hB)).trans
          (pow_le_pow_right₀ mvpoly_poly_eq_lem_1986 (by omega)))) fun u h => by
    have h : ∀ s ∈ _, (of (Function.curry u) * matrixMatrixDef_106 s).trace = 0 := fun s m => (matrix_linear_eq_lem_11430 _ _).trans (h _ ⟨s, m, rfl⟩)
    refine funext fun p => congrFun₂ (nd _ ((s2 _).1 fun s m => h s (.inl m)) fun z hz => ?_) p.1 p.2
    have e : ∀ z : CoreArithmeticNs1920 n ℚ, (of (Function.curry u) * (matrixMatrixDef_106 W * zᵀ * matrixMatrixDef_106 K)).trace = ((matrixMatrixDef_106 K * of (Function.curry u) * matrixMatrixDef_106 W)ᵀ * z).trace :=
      fun z => by rw [← trace_transpose (_ * z), transpose_mul, transpose_transpose, trace_mul_comm zᵀ, ← mul_assoc, trace_mul_cycle, mul_assoc,
        mul_assoc, mul_assoc]
    refine (e z).trans (MatrixLinearNs790.Z.matrix_linear_eq_zero_of_submodule_matrix_lem_6 ?_ (matrix_linear_le_lem_2338 fun y hy => MatrixLinearNs790.Z.matrix_linear_eq_zero_of_submodule_matrix_lem_6 (Set.forall_mem_image.2 ((s2 z).2 hz)) hy))
    rintro _ ⟨v, z, rfl, b⟩
    refine (e _).symm.trans (Eq.trans ?_ (h _ (.inr ⟨z, (s2 _).1 fun s m => v _ (Submodule.subset_span ⟨s, m, rfl⟩), b, rfl⟩)))
    rw [matrix_eq_lem_1324, matrix_eq_lem_1324]; rfl
  refine ⟨m, m0, m1.trans_eq (pow_mul _ _ _).symm, fun l w o d a b => log_sum_prod_exists_lem l (fun k => w k.1 k.2) ?_ (a, b)⟩
  rintro _ ⟨s, ⟨i, a, b, rfl⟩ | ⟨z, h, -, rfl⟩, rfl⟩ <;> rw [← matrix_linear_eq_lem_11430]
  · exact matrix_linear_eq_lem_12982 w (x i) a b ▸ d i b a
  · exact o z h ▸ dvd_zero _

section
variable {R : Type} [CommRing R]
variable (D) in
def core_arithmetic_eq_lem_20328 (S v : CoreArithmeticNs1920 D.n R) : CoreArithmeticNs1920 D.n R := ∑ i, ∑ j, S i j • ⁅ad D.L R (Pi.single i 1), ⁅ad D.L R (Pi.single j 1), v⁆⁆
theorem sum_eq_lem_2232 (P Q v : CoreArithmeticNs1920 D.n R) : core_arithmetic_eq_lem_20328 D (P * Qᵀ) v = ∑ k, ⁅ad D.L R (Pᵀ k), ⁅ad D.L R (Qᵀ k), v⁆⁆ := by
  have e : ∀ a : IsPolynomialRingsEqPred490 D.n R, ad D.L R a = ∑ i, a i • ad D.L R (Pi.single i 1) := fun a => by
    conv_lhs => rw [pi_eq_sum_univ' a, sum_mem_lem_2116]
    simp only [matrix_linear_eq_zero_lem_1314]
  simp only [core_arithmetic_eq_lem_20328, e (Pᵀ _), e (Qᵀ _), sum_lie, lie_sum, smul_lie, lie_smul, mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul,
    transpose_apply]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_comm.trans ?_
  simp only [mul_comm]
theorem matrix_eq_lem_1672 (c : R) (S v : CoreArithmeticNs1920 D.n R) : core_arithmetic_eq_lem_20328 D (c • S) v = c • core_arithmetic_eq_lem_20328 D S v := by
  simp only [core_arithmetic_eq_lem_20328, Finset.smul_sum, Matrix.smul_apply, smul_eq_mul, mul_smul]
theorem matrix_linear_eq_lem_2202 {S : Type} [CommRing S] (f : R →+* S) (P v : CoreArithmeticNs1920 D.n R) : (core_arithmetic_eq_lem_20328 D P v).map f = core_arithmetic_eq_lem_20328 D (P.map f) (v.map f) := by
  have e : ∀ (R : Type) [CommRing R] i, ad D.L R (Pi.single i 1) = (D.L.c i).map Int.cast := fun R _ i => by
    rw [matrix_linear_eq_lem_13338, matrixDef_478, Fintype.linearCombination_apply_single, one_smul]
  ext a b
  simp [core_arithmetic_eq_lem_20328, Ring.lie_def, e, Matrix.sum_apply, mul_apply]
theorem matrix_eq_lem_2590 (g P : CoreArithmeticNs1920 n R) (k : Fin n) : (g * P)ᵀ k = g *ᵥ Pᵀ k := rfl
theorem matrix_linear_eq_lem_6492 {g g' K : CoreArithmeticNs1920 D.n R} (h : MatrixLinearNs2814 D.L g) (e : g * g' = 1) (k : K * matrix_linear_mem_lem_2370 D.L R = 1) (P v : CoreArithmeticNs1920 D.n R) :
    core_arithmetic_eq_lem_20328 D (g * P * g' * K) (g * v * g') = g * core_arithmetic_eq_lem_20328 D (P * K) v * g' := by
  have e' := mul_eq_one_comm.1 e
  have a : g' * K = K * gᵀ := by
    rw [← one_mul (g' * K), ← k, ← h.matrix_linear_mem_lem_2370 e, ← mul_one (K * gᵀ), ← mul_eq_one_comm.1 k]
    simp only [mul_assoc, ← mul_assoc g g', e, one_mul]
  have b : ∀ A B : CoreArithmeticNs1920 D.n R, ⁅g * A * g', g * B * g'⁆ = g * ⁅A, B⁆ * g' := fun A B => by
    simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, ← mul_assoc g' g, e', one_mul]
  rw [mul_assoc _ g', a, ← mul_assoc, mul_assoc g P, ← mul_one g, sum_eq_lem_2232, mul_one, ← mul_one (P * K), ← transpose_one, sum_eq_lem_2232,
    transpose_one, mul_one, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [matrix_eq_lem_2590, h.matrix_linear_eq_lem_11628 e, ← b, ← b, ← h.matrix_linear_eq_lem_11628 e ((1 : CoreArithmeticNs1920 D.n R) i), ← transpose_one, ← matrix_eq_lem_2590, mul_one]
end
theorem matrix_linear_eq_lem_6312 : (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ * matrix_linear_mem_lem_2370 D.L ℚ = 1 := nonsing_inv_mul _ (det_ne_zero_lem_14 D.mem).isUnit

theorem matrix_linear_eq_lem_9284 (m0 : MatrixLinearNs14) (linear_recurrence_eq_lem_476 : K) (matrix_linear_eq_lem_11420 : IsMatrixLinearEqPred1416) : IsWittSubspaceEqPred1356 := by
  rintro D C s v w h ⟨V, N, p, q, t, hp, e⟩ σ u m
  obtain ⟨u', wf, -⟩ := (m0 D (matrixLinearDef_1564 C) σ s s u m).1
  obtain ⟨p', hp', c⟩ := ((linear_recurrence_eq_lem_476 D u u' wf V V (matrix_linear_eq_lem_11420 D C σ s u V m t)).2.2.2.2 le_rfl).2 N p N hp ⟨hp.1, fun a => ⟨_, hp.2 a⟩⟩
  have : matrixMatrixDef_106 p' = matrixMatrixDef_106 p := mulVec_injective (funext fun x => sub_eq_zero.1 (matrix_linear_le_lem_2470 hp ⟨sub_mem ((matrix_linear_iff_lem_776.1 hp').2 x).1
    ((matrix_linear_iff_lem_776.1 hp).2 x).1, by
      have := sub_mem ((matrix_linear_iff_lem_776.1 hp).2 x).2 ((matrix_linear_iff_lem_776.1 hp').2 x).2
      rwa [sub_mulVec, sub_mulVec, sub_sub_sub_cancel_left] at this⟩))
  have c := (matrix_linear_iff_lem_904 wf.c wf.c).1 c
  have k := matrix_linear_eq_lem_6492 wf.h wf.i (K := injDef_100 (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹) (by rw [matrix_eq_lem_1720, ← matrix_linear_eq_of_matrix_lem_1010, matrix_linear_eq_lem_6312, matrix_eq_lem_186]) (injDef_100 (matrixMatrixDef_106 p)) (injDef_100 (matrixMatrixDef_106 v))
  rw [c, this, (matrix_linear_iff_lem_904 wf.c wf.c).1 (h σ u m), mul_assoc _ _ (artinGaloisDef_8 u'), mul_assoc _ _ (artinGaloisDef_8 u'), wf.i, mul_one, mul_one, ← matrix_linear_eq_of_matrix_lem_1010,
    ← show injDef_100 _ = core_arithmetic_eq_lem_20328 D (injDef_100 _) (injDef_100 _) from matrix_linear_eq_lem_2202 (algebraMap ℚ MatrixLinearNs2008) _ _] at k
  rw [matrix_linear_iff_lem_904 wf.c wf.c, show matrixMatrixDef_106 w = q • core_arithmetic_eq_lem_20328 D _ _ from e, map_smul, mul_smul_comm, smul_mul_assoc]
  conv_rhs => rw [k, mul_assoc, wf.symm.i, mul_one]

theorem matrix_linear_eq_of_det_lem_80 {K A A' : CoreArithmeticNs1920 n ℝ} (k : IsUnit K.det) (h : Aᵀ * K = -(K * A')) (u v : CoreArithmeticNs1920 n ℝ) :
    matrixLinearDef_486 K⁻¹ K ⁅A', u⁆ v = -matrixLinearDef_486 K⁻¹ K u ⁅A, v⁆ := by
  have h' : K⁻¹ * Aᵀ = -(A' * K⁻¹) := by
    rw [← mul_nonsing_inv_cancel_right K Aᵀ k, h, neg_mul, mul_neg, mul_assoc K, nonsing_inv_mul_cancel_left _ _ k]
  have := trace_mul_comm A' (u * K⁻¹ * vᵀ * K)
  rw [← sub_eq_zero, ← trace_sub] at this
  rw [eq_neg_iff_add_eq_zero, MatrixLinearNs2372.ComplexAnalyticNs108.G.matrix_eq_lem_1482, MatrixLinearNs2372.ComplexAnalyticNs108.G.matrix_eq_lem_1482, ← trace_add, ← this, Ring.lie_def, Ring.lie_def, transpose_sub,
    transpose_mul, transpose_mul]
  congr 1
  linear_combination (norm := noncomm_ring) u * K⁻¹ * vᵀ * h - u * h' * vᵀ * K
section
variable {V : MatrixLinearNs1520 D.n} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {N : ℕ} {p : CoreArithmeticNs1920 D.n ℤ} (hp : D.MatrixLinearNs80 V N p) {v z : CoreArithmeticNs1920 D.n ℝ}
include hp
theorem matrix_linear_eq_zero_lem_1342 (h : ∀ a ∈ matrixLinearDef_666 V, complexAnalyticDef_62 a a z = 0) : matrixLinearDef_486 (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹ (matrix_linear_mem_lem_2370 D.L ℝ) (core_arithmetic_eq_lem_20328 D (submoduleDef_244 p * (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹) v) z = 0 := by
  rw [← mul_one (submoduleDef_244 p * _), ← transpose_one, sum_eq_lem_2232, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun k _ => by
    rw [matrix_linear_eq_of_det_lem_80 det_eq_lem_170 (matrix_linear_eq_lem_290 _), matrix_eq_lem_2590, show ⁅_, z⁆ = 0 from h _ (submoduleAbsDef_2 hp _), map_zero, neg_zero]
theorem nat_deg_exists_lem_2 (o : D.ArtinGaloisNs1668 V y) (h : core_arithmetic_eq_lem_20328 D (submoduleDef_244 p * (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹) v = 0) : ∀ a ∈ matrixLinearDef_666 V, complexAnalyticDef_62 a a v = 0 := by
  have M := WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 o.1
  have k := (WittSubspaceNs26.matrix_mem_lem_114 o.1).1
  have mu := M.det_pos.ne'.isUnit
  obtain ⟨B, eB⟩ : ∃ B : CoreArithmeticNs1920 D.n ℝ, B * Bᵀ = (D.exp_norm_exists_lem_6 y)⁻¹ := ⟨CFC.sqrt _, (congrArg _ (CFC.sqrt_nonneg _).posSemidef.1).trans
    (CFC.sqrt_mul_sqrt_self _ M.inv.posSemidef.nonneg)⟩
  have c0 : Commute (ad D.L ℝ y) (submoduleDef_244 p) := sub_eq_zero.1 ((matrix_linear_iff_lem_208 hp o y).2 o.2.2)
  have c1 : matrixDef_210 D.L y * submoduleDef_244 p = submoduleDef_244 p * matrixDef_210 D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  have e : submoduleDef_244 p * B * (submoduleDef_244 p * B)ᵀ = (N : ℝ) • (submoduleDef_244 p * (D.exp_norm_exists_lem_6 y)⁻¹) := by
    rw [transpose_mul, mul_assoc, ← mul_assoc B, eB, ← mul_nonsing_inv_cancel_right _ (submoduleDef_244 p)ᵀ mu, show (submoduleDef_244 p)ᵀ * _ = _ * submoduleDef_244 p from matrix_linear_le_lem_512 hp o,
      mul_assoc (D.exp_norm_exists_lem_6 y), nonsing_inv_mul_cancel_left _ _ mu, ← mul_assoc, show submoduleDef_244 p * submoduleDef_244 p = _ • submoduleDef_244 p from polynomialRingsDef_1072 hp o, smul_mul_assoc]
  have s := sum_eq_lem_2232 (matrixDef_210 D.L y * (submoduleDef_244 p * B)) (submoduleDef_244 p * B) v
  rw [mul_assoc, e, matrix_linear_eq_lem_5840 o.1, mul_smul_comm, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, c1, mul_assoc _ _ (matrixDef_210 D.L y), matrix_linear_eq_lem_4560 k, mul_one,
    smul_neg, ← neg_smul, matrix_eq_lem_1672, h, smul_zero] at s
  have s := congrArg (matrixLinearDef_486 (D.exp_norm_exists_lem_6 y)⁻¹ (D.exp_norm_exists_lem_6 y) · v) s
  have j : ∀ b, (ad D.L ℝ b)ᵀ * D.exp_norm_exists_lem_6 y = -(D.exp_norm_exists_lem_6 y * ad D.L ℝ (matrixDef_210 D.L y *ᵥ b)) := fun b => by
    rw [(matrix_linear_eq_lem_8440 k).matrix_linear_eq_lem_11628 (matrix_linear_eq_lem_4560 k), show D.exp_norm_exists_lem_6 y = -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L y) from rfl, mul_neg, ← mul_assoc, matrix_linear_eq_lem_290]
    simp only [neg_mul, mul_assoc, ← mul_assoc (matrixDef_210 D.L y) (matrixDef_210 D.L y), matrix_linear_eq_lem_4560 k, one_mul]
  simp only [map_zero, LinearMap.zero_apply, map_sum, LinearMap.sum_apply, matrix_eq_lem_2590 (matrixDef_210 D.L y), matrix_linear_eq_of_det_lem_80 mu (j _), Finset.sum_neg_distrib,
    zero_eq_neg] at s
  have t : ∀ i, ⁅ad D.L ℝ ((submoduleDef_244 p * B)ᵀ i), v⁆ = 0 := fun i => by_contra fun q => (matrix_linear_lt_of_matrix_lem_10 M.inv M q).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => (eq_or_ne ⁅ad D.L ℝ ((submoduleDef_244 p * B)ᵀ i), v⁆ 0).elim
      (fun z => by rw [z]; simp) fun z => (matrix_linear_lt_of_matrix_lem_10 M.inv M z).le).1 s i (Finset.mem_univ i))
  intro a m
  have : ((N : ℝ) * N) • a = ∑ i, ((submoduleDef_244 p * B)ᵀ *ᵥ (D.exp_norm_exists_lem_6 y *ᵥ a)) i • (submoduleDef_244 p * B)ᵀ i := by
    rw [mul_smul, ← core_arithmetic_ne_zero_lem_70 hp o m, ← smul_mulVec, show MatrixLinearNs2372.matrixMatrixDef_80 p = submoduleDef_244 p from rfl, ← nonsing_inv_mul_cancel_right _ (submoduleDef_244 p) mu, ← smul_mul_assoc,
      ← e, nonsing_inv_mul_cancel_right _ _ mu, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_eq_sum]
    simp only [op_smul_eq_smul]
  have := congrArg (fun b => ⁅ad D.L ℝ b, v⁆) this
  simp only [sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, sum_lie, smul_lie, t, smul_zero, Finset.sum_const_zero] at this
  exact (smul_eq_zero.1 this).resolve_left (mul_self_ne_zero.2 (tensorLiouvilleDef_20 hp).ne')
theorem matrix_linear_le_lem_54 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) {A : MatrixLinearNs1520 D.n} (o : D.ArtinGaloisNs1668 A y) (o' : D.ArtinGaloisNs1668 A y') (t : D.CoreArithmeticNs236 V y) (le : V ≤ A)
    (h : matrixLinearDef_666 A ⊓ D.pp y ≤ matrixLinearDef_666 V) : matrixLinearDef_666 A ⊓ D.pp y' ≤ matrixLinearDef_666 V := by
  have k := (WittSubspaceNs26.matrix_mem_lem_114 o.1).1
  have le' := matrix_linear_iff_lem_238.2 le
  have id : V ≤ V ⊓ matrixLinearDef_916 D A V := t.2 _ (fun u a w b => ⟨t.1.2.1 u a.1 w b.1, MatrixLinearNs1450.submodule_iff_lem_46.2 fun x c => by
      rw [matrix_linear_eq_lem_128]
      exact add_mem (t.1.2.1 _ (MatrixLinearNs1450.submodule_iff_lem_46.1 a.2 x c) w b.1) (t.1.2.1 u a.1 _ (MatrixLinearNs1450.submodule_iff_lem_46.1 b.2 x c))⟩) (by
    rintro _ ⟨a, c, rfl⟩
    refine submodule_eq_lem_226.ge ⟨a, matrix_linear_iff_lem_1258.2 fun φ => MatrixLinearNs1450.submodule_iff_lem_46.2 fun x m => ?_⟩
    have log_sum_prod_exists_lem := WittSubspaceNs26.matrix_linear_mem_lem_2298 o (o.2.2 x m)
    have z : ad D.L ℝ y *ᵥ (matrix_linear_prop_of_prime_lem_26 x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x) = 0 := by
      rw [mulVec_add, matrix_linear_eq_lem_10982 (x := ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x) o.1 ⟨_, rfl⟩, add_neg_cancel]
    rw [← matrix_iff_lem_134, ← matrix_eq_lem_2154, ← add_sub_cancel_right (matrix_linear_prop_of_prime_lem_26 x) (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x), matrix_linear_eq_lem_7996, sub_mulVec]
    refine matrix_linear_iff_lem_1258.1 (sub_mem (h ⟨matrix_linear_iff_lem_510 o.2.1 _ (add_mem (submodule_iff_lem_144 m) log_sum_prod_exists_lem) _ (le' a), _, (matrix_linear_eq_lem_128 _ (matrix_linear_prop_of_prime_lem_26 x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x) c).trans ?_⟩)
      (matrix_linear_iff_lem_510 t.1.2.1 _ (h ⟨log_sum_prod_exists_lem, _, rfl⟩) _ a)) φ
    rw [z, sum_eq_zero_lem_176, zero_mulVec, zero_add]; rfl)
  obtain ⟨a, a1, a2⟩ := (core_arithmetic_le_lem_6338 D A y' o').2.2.1
  have matrixDef_726 : ∀ b ∈ matrixLinearDef_666 V, ad D.L ℝ y' *ᵥ b ∈ matrixLinearDef_666 V := fun b m => by
    have := matrix_linear_iff_lem_1038.1 a2 b (le' m)
    rw [matrix_eq_lem_1910, neg_eq_zero, matrix_linear_eq_lem_7996, sub_mulVec, sub_eq_zero] at this
    exact this ▸ matrix_linear_mem_of_submodule_lem_100 (fun x c w d => submodule_iff_lem_144 (MatrixLinearNs1450.submodule_iff_lem_46.1 (id d).2 x c)) a a1 b m
  rintro b ⟨m, q⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ad D.L ℝ y' *ᵥ ((N : ℝ) • ad D.L ℝ y' *ᵥ b - submoduleDef_244 p *ᵥ ad D.L ℝ y' *ᵥ b) := ⟨_, rfl⟩
  have abelianHeightsDef_260 : w ∈ matrixLinearDef_666 A := hw ▸ WittSubspaceNs26.matrix_linear_mem_lem_2298 o' (sub_mem (Submodule.smul_mem _ _ (WittSubspaceNs26.matrix_linear_mem_lem_2298 o' m)) (le' (submoduleAbsDef_2 hp _)))
  have complexAnalyticDef_38 : ad D.L ℝ y *ᵥ w = 0 := polynomial_rings_dvd_of_mvpoly_poly_lem t.1 (h ⟨WittSubspaceNs26.matrix_linear_mem_lem_2298 o abelianHeightsDef_260, _, rfl⟩) fun z c => by
    rw [matrix_eq_lem_1636, hw, matrix_eq_lem_1636, sub_dotProduct, smul_dotProduct, show (submoduleDef_244 p *ᵥ _) ⬝ᵥ _ = _ from core_arithmetic_eq_lem_192 hp _ (matrixDef_726 _ (WittSubspaceNs26.matrix_linear_mem_lem_2298 t.1 c)),
      smul_eq_mul, sub_self, neg_zero, neg_zero]
  have complexAnalyticDef_128 : w = 0 := by_contra fun z => by
    have u := (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 o.1).dotProduct_mulVec_pos z
    have u' := (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 o'.1).dotProduct_mulVec_pos z
    rw [star_trivial, WittSubspaceNs26.matrix_linear_mem_lem_2632, matrixDef_210, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec] at u u'
    rw [complexAnalyticDef_38, mulVec_zero, smul_zero, add_zero] at u
    rw [matrix_linear_eq_lem_10982 o'.1 ⟨_, hw.symm⟩, mulVec_add, mulVec_smul, mulVec_neg, dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul] at u'
    linarith
  rw [complexAnalyticDef_128, mulVec_sub, mulVec_smul, matrix_linear_eq_lem_10982 o'.1 q, eq_comm, sub_eq_zero] at hw
  exact neg_mem_iff.1 (((matrixLinearDef_666 V).smul_mem_iff (tensorLiouvilleDef_20 hp).ne').1 (hw ▸ matrixDef_726 _ (submoduleAbsDef_2 hp _)))
end

theorem matrix_eq_lem_902 (φ : ℝ →ₗ[ℚ] ℚ) (A : CoreArithmeticNs1920 n ℚ) (z : CoreArithmeticNs1920 n ℝ) : (submoduleMatrixMatrixDef_2 A * z).map φ = A * z.map φ :=
  Matrix.ext fun i j => congrFun (matrix_iff_lem_134 φ A (zᵀ j)) i
theorem matrix_eq_lem_2338 (φ : ℝ →ₗ[ℚ] ℚ) (A : CoreArithmeticNs1920 n ℚ) (z : CoreArithmeticNs1920 n ℝ) : (z * submoduleMatrixMatrixDef_2 A).map φ = z.map φ * A := transpose_injective (by
  rw [← transpose_map, transpose_mul, transpose_mul]
  exact matrix_eq_lem_902 φ Aᵀ zᵀ)
theorem submodule_matrix_iff_lem_26 (A : CoreArithmeticNs1920 n ℤ) : submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 A) = submoduleDef_244 A := Matrix.ext fun _ _ => Rat.cast_intCast _
variable {τ : Type} {x : τ → CoreArithmeticNs1920 D.n ℤ} {y a : IsPolynomialRingsEqPred490 D.n ℝ} {z : CoreArithmeticNs1920 D.n ℝ}
theorem matrix_linear_eq_lem_4056 (h : ∀ i, Commute (submoduleDef_244 (x i)) z) (φ : ℝ →ₗ[ℚ] ℚ) (i : τ) : Commute (matrixMatrixDef_106 (x i)) (z.map φ) := by
  rw [Commute, SemiconjBy, ← matrix_eq_lem_902, ← matrix_eq_lem_2338, submodule_matrix_iff_lem_26, (h i).eq]
theorem matrix_linear_eq_lem_3062 {u : CoreArithmeticNs1920 D.n ℚ} (h : ∀ i, Commute (matrixMatrixDef_106 (x i)) u) (i : τ) : Commute (submoduleDef_244 (x i)) (submoduleMatrixMatrixDef_2 u) := by
  rw [Commute, SemiconjBy, ← submodule_matrix_iff_lem_26, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, (h i).eq]
theorem matrix_linear_mem_lem_1560 (h : ∀ i, Commute (submoduleDef_244 (x i)) z) : ∀ u ∈ submoduleDef_294 (Set.range x), u * z = z * u := fun u m => sub_eq_zero.1
  (matrix_linear_mem_of_submodule_lem_68 (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z) ⊥ (by rintro _ ⟨i, rfl⟩; exact sub_eq_zero.2 (h i).eq) u m)
theorem matrix_linear_prop_lem_1830 {g g' : CoreArithmeticNs1920 D.n ℝ} (e : g' * g = 1) (s : ∀ i, g * submoduleDef_244 (x i) * g' ∈ submoduleDef_294 (Set.range x)) (h : ∀ i, Commute (submoduleDef_244 (x i)) z) (i : τ) :
    Commute (submoduleDef_244 (x i)) (g' * z * g) := by
  have := congrArg (g' * · * g) (matrix_linear_mem_lem_1560 h _ (s i))
  simpa only [Commute, SemiconjBy, mul_assoc, ← mul_assoc g' g, e, one_mul, mul_one] using this
variable (x) in
def coreArithmeticDef_72 : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ) where
  carrier := {a | ∀ z, (∀ i, Commute (submoduleDef_244 (x i)) z) → ⁅ad D.L ℝ a, z⁆ = 0}
  zero_mem' z _ := by rw [sum_eq_zero_lem_176, zero_lie]
  add_mem' u v z h := by rw [matrix_linear_eq_lem_7480, add_lie, u z h, v z h, add_zero]
  smul_mem' c _ u z h := by rw [matrix_linear_eq_zero_lem_1314, smul_lie, u z h, smul_zero]
variable (x) in
def matrix_linear_eq_lem_2192 : MatrixLinearNs1520 D.n := ((coreArithmeticDef_72 x).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _)
theorem matrix_iff_lem_120 : a ∈ matrixLinearDef_666 (matrix_linear_eq_lem_2192 x) ↔ a ∈ coreArithmeticDef_72 x := ⟨fun h => submodule_iff_lem_198.2 (fun _ h => h) h, fun h => matrix_linear_iff_lem_1258.2 fun φ z c =>
  Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ψ => by
    have e : ad D.L ℚ (φ ∘ a) = (ad D.L ℝ a).map φ := Matrix.ext fun i j => by
      simp [ad, Matrix.sum_apply, mul_comm (a _), ← zsmul_eq_mul, mul_comm (φ _)]
    have := congrArg (·.map φ) (sub_eq_zero.1 (h _ (matrix_linear_eq_lem_3062 (matrix_linear_eq_lem_4056 c ψ))))
    simp only [matrix_eq_lem_902, matrix_eq_lem_2338, ← e] at this
    change (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (φ ∘ a)) * z - z * ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (φ ∘ a))).map ψ i j = 0
    rw [Matrix.map_sub _ ψ.map_sub, matrix_eq_lem_2154, matrix_eq_lem_902, matrix_eq_lem_2338, this, sub_self, Matrix.zero_apply]⟩
theorem matrix_linear_mem_lem_1074 (s : ∀ z, (∀ i, Commute (submoduleDef_244 (x i)) z) → ∀ i, Commute (submoduleDef_244 (x i)) ⁅ad D.L ℝ y, z⁆) (h : a ∈ coreArithmeticDef_72 x) : ad D.L ℝ y *ᵥ a ∈ coreArithmeticDef_72 x :=
  fun z c => by rw [matrix_linear_eq_lem_4996, ← Ring.lie_def, lie_lie, h z c, h _ (s z c), lie_zero, sub_self]
theorem matrix_linear_eq_zero_lem_182 (m : y ∈ D.X) (st : Stab (complexAnalyticDef_62 y y) (Set.range x)) : D.ArtinGaloisNs1668 (matrix_linear_eq_lem_2192 x) y :=
  ⟨m, fun u h w k => show matrix_linear_prop_of_prime_lem_26 _ ∈ coreArithmeticDef_72 x from matrix_linear_eq_lem_6016 u w ▸ matrix_linear_mem_lem_1074 (fun z c i => (show ⁅ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 u), z⁆ = 0 from h z c) ▸ Commute.zero_right _) k,
    fun u h => matrix_iff_lem_120.2 (matrix_linear_mem_lem_1074 (fun z c i => by
      have e := matrix_linear_mem_lem_1560 c _ (st _ (submodule_mem_lem_328 ⟨i, rfl⟩))
      have f := (c i).eq
      rw [core_arithmetic_eq_lem_20202] at e
      rw [Commute, SemiconjBy, Ring.lie_def]
      linear_combination (norm := noncomm_ring) -e + ad D.L ℝ y * f - f * ad D.L ℝ y) h)⟩

theorem matrix_linear_eq_lem_398 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) : IsPrimeIffPred24 := fun D => by
  obtain ⟨c, hc⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem (matrix_linear_mem_lem_2370 D.L ℤ).adjugate (matrix_linear_mem_lem_2370 D.L ℤ)
  refine ⟨c, fun U y N v n x B o _ hB hx st => ?_⟩
  have h := matrix_linear_eq_zero_lem_182 o.1 st
  obtain ⟨V, h1, h2, h3⟩ : ∃ V, D.Sub V ∧ matrixLinearDef_666 (matrix_linear_eq_lem_2192 x) ⊓ D.pp y ≤ matrixLinearDef_666 V ∧ ∀ U', D.Sub U' → matrixLinearDef_666 (matrix_linear_eq_lem_2192 x) ⊓ D.pp y ≤ matrixLinearDef_666 U' → V ≤ U' :=
    ⟨sInf {U' | D.Sub U' ∧ matrixLinearDef_666 (matrix_linear_eq_lem_2192 x) ⊓ D.pp y ≤ matrixLinearDef_666 U'}, submodule_mem_lem_366 fun _ => And.left, fun x a => submodule_iff_lem_170.2 fun _ b => b.2 a,
      fun U' a b => sInf_le ⟨a, b⟩⟩
  have h4 := h3 _ h.2.1 inf_le_left
  have t : D.CoreArithmeticNs236 V y := ⟨⟨h.1, h1, fun x a => h2 ⟨h.2.2 x (h4 a), _, rfl⟩⟩, fun U' a b => h3 U' a ((le_inf h2 inf_le_right).trans b)⟩
  have h5 : ∀ a ∈ matrixLinearDef_666 V, a ∈ coreArithmeticDef_72 x := fun a m => matrix_iff_lem_120.1 (matrix_linear_iff_lem_238.2 h4 m)
  refine ⟨V, t, fun a m => ⟨h5 a, fun k => h2 ⟨matrix_iff_lem_120.2 k, m⟩⟩, or_iff_not_imp_left.2 fun nz => ?_⟩
  obtain ⟨N', d⟩ := (core_arithmetic_le_lem_6338 D V y t.1).1
  obtain ⟨p, hp⟩ := submodule_exists_lem_24 d
  have δ0 : ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℝ) ≠ 0 := (Int.cast_det _).trans_ne (det_ne_zero_lem_14 (R := ℝ) D.mem)
  have h_step_hyp_40694 : ∀ u z : CoreArithmeticNs1920 D.n ℝ, (u * (submoduleDef_244 (matrix_linear_mem_lem_2370 D.L ℤ).adjugate * zᵀ * submoduleDef_244 (matrix_linear_mem_lem_2370 D.L ℤ))).trace =
      (matrix_linear_mem_lem_2370 D.L ℤ).det * matrixLinearDef_486 (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹ (matrix_linear_mem_lem_2370 D.L ℝ) u z := fun u z => by
    rw [← mul_nonsing_inv_cancel_right _ (submoduleDef_244 (matrix_linear_mem_lem_2370 D.L ℤ).adjugate) det_eq_lem_170, show submoduleDef_244 _ * matrix_linear_mem_lem_2370 D.L ℝ = _ from (matrix_eq_lem_284 _ (matrix_linear_mem_lem_2370 D.L ℤ)).symm,
      adjugate_mul, show submoduleDef_244 (_ • 1) = _ • submoduleDef_244 1 from map_zsmul (Int.castRingHom ℝ).mapMatrix _ _, matrix_eq_lem_2916, MatrixLinearNs2372.ComplexAnalyticNs108.G.matrix_eq_lem_1482]
    simp only [smul_mul_assoc, mul_smul_comm, trace_smul, one_mul, mul_assoc]
    exact zsmul_eq_mul _ _
  have polynomialRingsDef_244 : submoduleMatrixMatrixDef_2 (core_arithmetic_eq_lem_20328 D (matrixMatrixDef_106 p * (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹) (matrixMatrixDef_106 v)) = core_arithmetic_eq_lem_20328 D (submoduleDef_244 p * (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹) (submoduleDef_244 v) := by
    rw [inv_eq_left_inv (show submoduleMatrixMatrixDef_2 (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ * matrix_linear_mem_lem_2370 D.L ℝ = 1 by
      rw [show matrix_linear_mem_lem_2370 D.L ℝ = submoduleMatrixMatrixDef_2 (matrix_linear_mem_lem_2370 D.L ℚ) from (submodule_matrix_iff_lem_26 (matrix_linear_mem_lem_2370 D.L ℤ)).symm, ← matrix_eq_lem_2850, matrix_linear_eq_lem_6312, matrix_eq_lem_870]), ← submodule_matrix_iff_lem_26, ← submodule_matrix_iff_lem_26, ← matrix_eq_lem_2850]
    exact matrix_linear_eq_lem_2202 (Rat.castHom ℝ) _ _
  obtain ⟨m, m0, m1, log_sum_prod_exists_lem⟩ := hc _ x B hB hx fun u a b => by_contra fun z => by
    have k := matrix_linear_eq_lem_4560 (WittSubspaceNs26.matrix_mem_lem_114 o.1).1
    have f := sum_eq_lem_32 (δ := 1) ((nonsing_inv_mul _ det_eq_lem_170).trans (one_smul _ _).symm) o.1 (submoduleMatrixMatrixDef_2 u) (submoduleMatrixMatrixDef_2 u)
    have q := matrix_linear_prop_lem_1830 k (fun i => matrix_linear_mem_lem_1356 o.1 st (submodule_mem_lem_328 ⟨i, rfl⟩)) (matrix_linear_eq_lem_3062 a)
    refine mul_ne_zero δ0 (f.trans_ne (mul_pos one_pos (matrix_linear_lt_of_matrix_lem_10 (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 o.1).inv (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 o.1) fun e =>
      z (Matrix.ext fun i j => Rat.cast_eq_zero.1 (congrFun₂ e i j)))).ne') ((h_step_hyp_40694 _ _).symm.trans
        ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ψ => Eq.trans ?_ (b _ (matrix_linear_eq_lem_4056 q ψ))))
    rw [← transpose_map, ← matrix_eq_lem_902, ← matrix_eq_lem_2338, ← matrix_eq_lem_902, submodule_matrix_iff_lem_26, submodule_matrix_iff_lem_26]
    exact map_sum ψ _ _
  generalize hC : core_arithmetic_eq_lem_20328 D (matrixMatrixDef_106 p * (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹) (matrixMatrixDef_106 v) = C at polynomialRingsDef_244
  obtain ⟨r, w, e⟩ := MatrixLinearNs812.deriv_val_exists_of_mvpoly_poly_lem fun k : _ × _ => C k.1 k.2
  generalize hs : ∑ b : _ × _, C b.1 b.2 * r b = s at e
  have s0 : s ≠ 0 := fun z => nz (nat_deg_exists_lem_2 hp t.1 (polynomialRingsDef_244.symm.trans (Matrix.ext fun i j => Rat.cast_eq_zero.2 (by rw [e (i, j), z, zero_mul]))))
  have primeSpectrumIdealPrimeSpectrumDef_10 : matrixMatrixDef_106 (of (Function.curry w)) = s⁻¹ • C := Matrix.ext fun i j => (eq_inv_mul_iff_mul_eq₀ s0).2 (e (i, j)).symm
  have pr : ∑ b, w b * r b = 1 := Int.cast_injective (α := ℚ) (mul_left_cancel₀ s0 (by
    rw [Int.cast_one, mul_one, Int.cast_sum, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun b _ => by rw [e b, Int.cast_mul, mul_assoc]).trans hs))
  refine ⟨_, m, ⟨V, N', p, s⁻¹, t, hp, primeSpectrumIdealPrimeSpectrumDef_10.trans (congrArg _ hC.symm)⟩, m0, m1, fun l _ k => Int.natCast_dvd_natCast.1 ?_⟩
  rw [← mul_one (m : ℤ), ← pr, Finset.mul_sum]
  refine Finset.dvd_sum fun b _ => ((log_sum_prod_exists_lem l _ (fun z q => Int.cast_injective (α := ℝ) ?_) (fun i => matrix_zmod_eq_zero_lem_2 (k i)) b.1 b.2).mul_right _).trans
    (mul_assoc _ _ _).dvd
  rw [← card_abs_le_lem_106, show MatrixLinearNs2372.matrixMatrixDef_80 _ = _ from matrix_eq_lem_284 _ _, matrix_eq_lem_284, matrix_eq_lem_284, show submoduleDef_244 zᵀ = (submoduleDef_244 z)ᵀ from rfl, h_step_hyp_40694, ← submodule_matrix_iff_lem_26 (of _), primeSpectrumIdealPrimeSpectrumDef_10,
    show submoduleMatrixMatrixDef_2 (s⁻¹ • C) = ((s⁻¹ : ℚ) : ℝ) • submoduleMatrixMatrixDef_2 C from Matrix.ext fun i j => Rat.cast_mul _ _, map_smul, LinearMap.smul_apply, polynomialRingsDef_244,
    matrix_linear_eq_zero_lem_1342 hp fun a m => h5 a m _ (submodule_matrix_iff_lem_26 z ▸ matrix_linear_eq_lem_3062 q), smul_zero, mul_zero, Int.cast_zero]

theorem matrix_linear_eq_lem_11502 (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) : IsCoreArithmeticIffPred56 := fun D y γ m => by
  have g := (((lv D 3).1 γ).1 m).1
  have tt : ∀ V, D.CoreArithmeticNs236 V y → D.CoreArithmeticNs236 (V.map (submoduleDef_162 γ).mulVecLin) (arithmeticAction γ y) := fun V t =>
    WittSubspaceNs26.matrix_linear_eq_lem_8040 γ ▸ (complex_analytic_eq_lem_634 D D _ V y ((lv D 1).2 γ g) t.1).2.2.2.2 t
  have eq : ∀ V : MatrixLinearNs1520 D.n, V.map (submoduleDef_162 γ).mulVecLin ≤ V → V.map (submoduleDef_162 γ).mulVecLin = V := fun V h => Submodule.eq_of_le_of_finrank_eq h
    (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (matrix_linear_eq_lem_8980 γ).1)) V).finrank_eq.symm
  refine ⟨fun n x V t st h s => eq V ?_, ?_⟩
  · have o := matrix_linear_eq_zero_lem_182 t.1.1 st
    have le : V ≤ matrix_linear_eq_lem_2192 x := t.2 _ o.2.1 fun a k => matrix_iff_lem_120.2 ((h a k.2).1 k.1)
    have e := eq (matrix_linear_eq_lem_2192 x) (by
      rintro _ ⟨a, k, rfl⟩ z c
      have := congrArg (artinGaloisDef_1108 ℝ γ * · * artinGaloisDef_1108 ℝ γ⁻¹) (show ⁅ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 a), artinGaloisDef_1108 ℝ γ⁻¹ * z * artinGaloisDef_1108 ℝ γ⁆ = 0 from k _ (matrix_linear_prop_lem_1830 (matrix_linear_eq_lem_8980 γ).2 (fun i => by
        have := s i
        rwa [matrix_eq_lem_284, matrix_eq_lem_284] at this) c))
      change ⁅ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_162 γ *ᵥ a)), z⁆ = 0
      rw [MatrixLinearNs812.matrix_linear_exists_lem_1176, show arithmeticAction γ (matrix_linear_prop_of_prime_lem_26 a) = artinGaloisDef_1108 ℝ γ *ᵥ matrix_linear_prop_of_prime_lem_26 a from rfl, MatrixLinearNs2814.matrix_linear_eq_lem_11628 (matrix_linear_eq_lem_11240 g) (matrix_linear_eq_lem_8980 γ).1]
      simpa only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, ← mul_assoc (artinGaloisDef_1108 ℝ γ) (artinGaloisDef_1108 ℝ γ⁻¹), (matrix_linear_eq_lem_8980 γ).1, one_mul, mul_one, mul_zero,
        zero_mul] using this)
    obtain ⟨N, d⟩ := (core_arithmetic_le_lem_6338 D V y t.1).1
    obtain ⟨p, hp⟩ := submodule_exists_lem_24 d
    exact (tt V t).2 V t.1.2.1 ((inf_le_inf_right _ (matrix_linear_iff_lem_238.2 ((Submodule.map_mono le).trans e.le))).trans
      (matrix_linear_le_lem_54 hp core_arithmetic_le_lem_6338 o (e ▸ (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g o).1) t le fun a k => (h a k.2).2 (matrix_iff_lem_120.1 k.1)))
  · rintro v w ⟨V, N, p, q, t, hp, e⟩
    refine ⟨_, N, _, q, tt V t, matrix_linear_eq_lem_64 g hp, show matrixMatrixDef_106 _ = q • core_arithmetic_eq_lem_20328 D (matrixMatrixDef_106 _ * _) (matrixMatrixDef_106 _) from ?_⟩
    simp only [matrix_eq_lem_1324]
    rw [matrix_linear_eq_lem_6492 (matrix_linear_eq_lem_11240 g) (matrix_linear_eq_lem_8980 γ).1 matrix_linear_eq_lem_6312, show matrixMatrixDef_106 w = q • core_arithmetic_eq_lem_20328 D _ _ from e, mul_smul_comm, smul_mul_assoc]
end MixedShimura.MatrixLinearNs2530
