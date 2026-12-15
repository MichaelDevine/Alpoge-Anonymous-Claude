import Proofs.CoreArithmetic.CoreArithmeticNs2568CoreArithmeticInj
import Proofs.CoreArithmetic.KCoreArithmeticEqPart12
import Proofs.MatrixLinear.LMatrixLinear1410
import Proofs.CoreArithmetic.LArtinGalois720
import Proofs.CombinatoricsGraph.PSumEq18

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.Ab
open Matrix
open L (MatrixLinearNs2814 artinGaloisDef_1108 card_abs_eq_lem_4)
open PolynomialRingsNs1684 (CoreArithmeticNs3878 matrixMatrixDef_106)
open W (coreArithmeticDef_224 CoreArithmeticNs40 IsPolynomialRingsNeZeroPred)
open PolynomialRingsNs606 (ConvexMeasureCellNs8 IsSumExistsPred4 MatrixLinearNs1300 abelianHeightsDef_396 PolynomialRingsNs64 norm_ne_zero_of_deriv_inj_lem polynomialRingsDef_842 finrank_card_le_of_norm_lem IsInjSumExistsPred10 IsCardExistsPred118 IsPolynomialRingsExistsPred204)
open CombinatoricsGraphNs1064 (IsDiffAbsExistsPred)
variable {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {M N d d' : ℕ} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {a g : MatrixLinearNs1452 D.n} {γ : matrixLinearDef_768 D.n}
  {Ξ h_step_hyp_16826 : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {δ : MatrixLinearNs1452 D.n × MatrixLinearNs1452 D.n}

theorem matrix_linear_eq_of_matrix_lem_776 (g h : MatrixLinearNs1452 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : coreArithmeticDef_224 (g * h).1 y = coreArithmeticDef_224 g.1 (coreArithmeticDef_224 h.1 y) :=
  (congrArg (· *ᵥ y) (L.matrix_eq_lem_2850 g.1 h.1)).trans (mulVec_mulVec _ _ _).symm
theorem matrix_linear_eq_lem_4254 (y : IsPolynomialRingsEqPred490 D.n ℝ) : coreArithmeticDef_224 (1 : MatrixLinearNs1452 D.n).1 y = y := (congrArg (· *ᵥ y) L.matrix_eq_lem_870).trans (one_mulVec y)
theorem matrix_linear_eq_lem_7718 (g : MatrixLinearNs1452 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : coreArithmeticDef_224 g⁻¹.1 (coreArithmeticDef_224 g.1 y) = y := by rw [← matrix_linear_eq_of_matrix_lem_776, inv_mul_cancel, matrix_linear_eq_lem_4254]
theorem matrix_eq_lem_1108 (γ : matrixLinearDef_768 D.n) : submoduleMatrixMatrixDef_2 (submoduleZmodDef_2 γ).1 = artinGaloisDef_1108 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrix_linear_eq_lem_8148 (γ : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : coreArithmeticDef_224 (submoduleZmodDef_2 γ).1 y = arithmeticAction γ y := congrArg (· *ᵥ y) (matrix_eq_lem_1108 γ)
theorem prime_spectrum_ideal_norm_ideal_le_lem_2 (h : D.Hom D g.1) : D.MatrixLinearNs62 D g.1 := ⟨(rank_of_isUnit _ g.isUnit).trans (Fintype.card_fin _), rfl, h⟩
def MatrixLinearNs1216 (D : PolynomialRingsNs280) : Subgroup (MatrixLinearNs1452 D.n) where
  carrier := {g | D.Hom D g.1}
  one_mem' := ⟨fun x => by simp, fun y m => Set.mem_of_eq_of_mem (matrix_linear_eq_lem_4254 y) m⟩
  mul_mem' a b := ⟨MatrixLinearNs2814.mul a.1 b.1, fun y m => Set.mem_of_eq_of_mem (matrix_linear_eq_of_matrix_lem_776 _ _ y) (a.2 _ (b.2 y m))⟩
  inv_mem' {g} a := ⟨MatrixLinearNs2814.core_arithmetic_eq_lem_90 a.1 g.mul_inv, fun y m => by
    obtain ⟨z, b, rfl⟩ := (L.bij_subset_lem (prime_spectrum_ideal_norm_ideal_le_lem_2 a)).2 m
    exact Set.mem_of_eq_of_mem (matrix_linear_eq_lem_7718 g z) b⟩
theorem core_arithmetic_eq_lem_5852 : Q D ≤ MatrixLinearNs1216 D := inf_le_right.trans ((Subgroup.closure_le _).2 subset_rfl)
theorem core_arithmetic_le_lem_6248 (h : M ∣ N) : D.core_arithmetic_eq_of_matrix_lem_476 N ≤ D.core_arithmetic_eq_of_matrix_lem_476 M :=
  Subgroup.closure_mono fun _ a => ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩
theorem polynomial_rings_mem_lem_578 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (m : y ∈ D.X) : arithmeticAction γ y ∈ D.X := (((card_abs_eq_lem_4 D M).1 γ).1 h).1.2.le ⟨y, m, rfl⟩

def SchemesCurvesNs450 (δ : MatrixLinearNs1452 D.n × MatrixLinearNs1452 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := coreArithmeticDef_224 δ.1.1 y = y ∧ coreArithmeticDef_224 δ.2.1 y = y
def matrixDef_2 (δ : MatrixLinearNs1452 D.n × MatrixLinearNs1452 D.n) : Fin 2 → CoreArithmeticNs1920 D.n ℚ := ![δ.1.1, δ.2.1]
theorem SchemesCurvesNs450.val_lt_lem_128 (h : SchemesCurvesNs450 δ y) (g : MatrixLinearNs1452 D.n) : SchemesCurvesNs450 (g * δ.1 * g⁻¹, g * δ.2 * g⁻¹) (coreArithmeticDef_224 g.1 y) :=
  ⟨by rw [matrix_linear_eq_of_matrix_lem_776, matrix_linear_eq_of_matrix_lem_776, matrix_linear_eq_lem_7718, h.1], by rw [matrix_linear_eq_of_matrix_lem_776, matrix_linear_eq_of_matrix_lem_776, matrix_linear_eq_lem_7718, h.2]⟩
theorem convex_measure_iff_lem_118 {v : IsPolynomialRingsEqPred490 D.n ℚ} : v ∈ polynomialRingsDef_842 (matrixDef_2 δ) ↔ ∀ j, matrixDef_2 δ j *ᵥ v = v := by
  simp only [polynomialRingsDef_842, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
theorem matrix_linear_eq_lem_7994 {α : CoreArithmeticNs1920 D.n ℚ} (h : ∀ v ∈ U, α *ᵥ v = v) (m : y ∈ matrixLinearDef_666 U) : coreArithmeticDef_224 α y = y :=
  (L.submodule_iff_lem_198 (W := LinearMap.eqLocus (submoduleMatrixMatrixDef_2 α).mulVecLin .id)).2 (fun v a => (L.matrix_eq_lem_1592 _ v).trans (congrArg matrix_linear_prop_of_prime_lem_26 (h v a))) m
theorem matrix_linear_iff_lem_556 : y ∈ matrixLinearDef_666 (polynomialRingsDef_842 (matrixDef_2 δ)) ↔ SchemesCurvesNs450 δ y :=
  ⟨fun h => ⟨matrix_linear_eq_lem_7994 (fun _ a => convex_measure_iff_lem_118.1 a 0) h, matrix_linear_eq_lem_7994 (fun _ a => convex_measure_iff_lem_118.1 a 1) h⟩, fun h => L.matrix_linear_iff_lem_1258.2 fun φ => convex_measure_iff_lem_118.2
    (Fin.forall_fin_two.2 ⟨(L.matrix_iff_lem_134 φ _ y).symm.trans (congrArg (φ ∘ ·) h.1), (L.matrix_iff_lem_134 φ _ y).symm.trans (congrArg (φ ∘ ·) h.2)⟩)⟩
theorem submodule_iff_lem_142 (h : SchemesCurvesNs450 δ x) : y ∈ D.submoduleAbsDef (polynomialRingsDef_842 (matrixDef_2 δ)) x ↔ y ∈ D.X ∧ SchemesCurvesNs450 δ y :=
  and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (matrix_linear_iff_lem_556.2 h)).trans matrix_linear_iff_lem_556
theorem matrix_linear_eq_lem_426 (h : x ∈ D.X) : D.ArtinGaloisNs1668 ⊤ x := ⟨h, fun _ _ _ _ => trivial, fun _ _ => L.matrix_linear_mem_lem_2534⟩
theorem matrix_linear_ne_lem : matrixLinearDef_666 ⊤ ⊓ D.pp x = D.pp x := inf_eq_right.2 fun _ _ => L.matrix_linear_mem_lem_2534
theorem artin_galois_exists_of_abs_lem (s : IsPolynomialRingsNeZeroPred D) (h : a ∈ MatrixLinearNs1216 D) (a1 : a ≠ 1) (n : D.ArtinGaloisNs1668 U x) (f : ∀ v ∈ U, a.1 *ᵥ v = v) : D.finrankDef_12 U x < matrixLinearDef_510 D.L D.y₀ := by
  by_contra c
  have t := matrix_linear_eq_lem_426 n.1
  have t0 := matrix_linear_eq_lem_426 (CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 (D := D))
  have de : D.finrankDef_12 ⊤ D.y₀ = matrixLinearDef_510 D.L D.y₀ := by rw [PolynomialRingsNs280.finrankDef_12, matrix_linear_ne_lem]; rfl
  have b := L.finrank_le_lem_46 t0 n.1
  have e : matrixLinearDef_666 U ⊓ D.pp x = D.pp x := Submodule.eq_of_le_of_finrank_le inf_le_right (by
    have := L.finrank_eq_lem_152 t
    rw [matrix_linear_ne_lem] at this
    rw [this, L.finrank_eq_lem_152 n]; omega)
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J, J = ad D.L ℝ x := ⟨_, rfl⟩
  have CoreArithmeticNs2978 : J ^ 3 = -J := matrix_eq_zero_lem_168 ▸ (CombinatoricsGraphNs1064.P.IsConvexMeasureExistsPred2 n.1).1
  have convexMeasureDef_456 : submoduleMatrixMatrixDef_2 a.1 * J = J := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec]
    exact matrix_linear_eq_lem_7994 f (inf_eq_right.1 e ⟨_, by rw [matrix_eq_zero_lem_168]; rfl⟩)
  have dec : ∀ z, ∃ k p, z = k + J *ᵥ p ∧ ad D.L ℝ k * J = J * ad D.L ℝ k := fun z => ⟨z + J *ᵥ J *ᵥ z, -(J *ᵥ z),
    by rw [mulVec_neg, add_neg_cancel_right], (sub_eq_zero.1 (by
      rw [matrix_eq_zero_lem_168, ← L.matrix_linear_eq_lem_4996, ← matrix_eq_zero_lem_168, mulVec_add, mulVec_mulVec, mulVec_mulVec, ← pow_three', CoreArithmeticNs2978, neg_mulVec, add_neg_cancel, L.sum_eq_zero_lem_176])).symm⟩
  obtain ⟨C, hC⟩ : ∃ C : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ), ∀ c, c ∈ C ↔ ad D.L ℝ c * J = 0 :=
    ⟨LinearMap.ker (LinearMap.mulRight ℝ J ∘ₗ L.matrixDef_478 D.L ℝ), fun _ => Iff.rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : MatrixLinearNs1520 D.n, ∀ c, c ∈ I ↔ matrix_linear_prop_of_prime_lem_26 c ∈ C :=
    ⟨(C.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  rcases s.2 I (fun z c m => by
    obtain ⟨k, p, e1, e2⟩ := dec (matrix_linear_prop_of_prime_lem_26 z)
    rw [hI, hC] at m ⊢
    rw [← L.matrix_linear_eq_lem_6016, e1, L.matrix_linear_eq_lem_7480, add_mulVec, L.matrix_eq_lem_1910 (J *ᵥ p), mulVec_mulVec, m, zero_mulVec, neg_zero, add_zero, L.matrix_linear_eq_lem_4996, sub_mul,
      mul_assoc, mul_assoc, e2, ← mul_assoc (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 c)), m, mul_zero, zero_mul, sub_zero]) with rfl | rfl
  · refine a1 (Units.ext (ext_of_mulVec_single fun i => (sub_eq_zero.1 ((hI _).2 ((hC _).2 ?_))).trans (one_mulVec _).symm))
    obtain ⟨k, p, e1, e2⟩ := dec (matrix_linear_prop_of_prime_lem_26 (Pi.single i 1))
    rw [show ∀ u v : IsPolynomialRingsEqPred490 D.n ℚ, matrix_linear_prop_of_prime_lem_26 (u - v) = matrix_linear_prop_of_prime_lem_26 u - matrix_linear_prop_of_prime_lem_26 v from fun _ _ => funext fun _ => Rat.cast_sub _ _, ← L.matrix_eq_lem_1592, e1, mulVec_add,
      mulVec_mulVec, convexMeasureDef_456, add_sub_add_right_eq_sub, L.matrix_linear_eq_lem_7996, sub_mul, e2, sub_eq_zero, ← convexMeasureDef_456, ← mul_assoc, ← L.submodule_abs_mem_lem_16 h, mul_assoc, e2,
      mul_assoc]
  · have core_arithmetic_eq_lem_9840 := (hC x).1 (L.submodule_iff_lem_198.2 (fun c m => (hI c).1 m) L.matrix_linear_mem_lem_2534)
    rw [← matrix_eq_zero_lem_168] at core_arithmetic_eq_lem_9840
    rw [pow_three, core_arithmetic_eq_lem_9840, mul_zero, zero_eq_neg, matrix_eq_zero_lem_168] at CoreArithmeticNs2978
    have b' := L.finrank_le_lem_46 t t0.1
    have z := L.finrank_eq_lem_152 t0
    rw [PolynomialRingsNs280.finrankDef_12.eq_1 D ⊤ x, matrix_linear_ne_lem, PolynomialRingsNs280.pp, CoreArithmeticNs2978, mulVecLin_zero, LinearMap.range_zero, finrank_bot] at b'
    rw [matrix_linear_ne_lem, Nat.le_zero.1 b', mul_zero, Submodule.finrank_eq_zero, PolynomialRingsNs280.pp, LinearMap.range_eq_bot] at z
    exact s.1 (L.matrix_linear_eq_zero_lem_210 D.mem (ext_of_mulVec_single fun i => by rw [zero_mulVec]; exact LinearMap.congr_fun z _))

theorem matrix_linear_le_lem_714 : IsSumExistsPred4 D Γ ∅ 0 := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, le_rfl, fun i => i.elim0, fun _ m => m.elim⟩
theorem matrix_linear_eq_lem_12632 (h : IsSumExistsPred4 D Γ Ξ d) (s : h_step_hyp_16826 ⊆ Ξ) (l : d ≤ d') : IsSumExistsPred4 D Γ h_step_hyp_16826 d' :=
  let ⟨m, U, x, e, a, b, c⟩ := h; ⟨m, U, x, e, a.trans l, b, fun y n => c y (s n)⟩
theorem matrix_linear_eq_lem_208 (h : MatrixLinearNs1300 D Γ U x d) : IsSumExistsPred4 D Γ (abelian_heights_le_lem_94 Γ (D.submoduleAbsDef U x)) d :=
  ⟨1, fun _ => U, fun _ => x, fun _ => d, by simp, fun _ => h, fun _ m => ⟨0, m⟩⟩
theorem matrix_linear_eq_lem_5198 (h : IsSumExistsPred4 D Γ Ξ d) (h' : IsSumExistsPred4 D Γ h_step_hyp_16826 d') : IsSumExistsPred4 D Γ (Ξ ∪ h_step_hyp_16826) (d + d') := by
  obtain ⟨m, U, x, e, a, b, c⟩ := h
  obtain ⟨m', U', x', e', a', b', c'⟩ := h'
  refine ⟨m + m', Fin.append U U', Fin.append x x', Fin.append e e', ?_, Fin.addCases (fun i => ?_) fun i => ?_, fun y n => n.elim
    (fun n => (c y n).elim fun i k => ⟨i.castAdd m', ?_⟩) fun n => (c' y n).elim fun i k => ⟨i.natAdd m, ?_⟩⟩ <;>
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  all_goals first | exact k | exact add_le_add a a' | apply b | apply b'
theorem card_abs_exists_lem_20 {ι : Type} (s : Finset ι) {F : ι → Set (IsPolynomialRingsEqPred490 D.n ℝ)} (h : ∀ i ∈ s, IsSumExistsPred4 D Γ (F i) d) :
    IsSumExistsPred4 D Γ {y | ∃ i ∈ s, y ∈ F i} (s.card * d) := by
  induction s using Finset.cons_induction with
  | empty => exact matrix_linear_eq_lem_12632 matrix_linear_le_lem_714 (by simp) (Nat.zero_le _)
  | cons i s n k =>
    refine matrix_linear_eq_lem_12632 (matrix_linear_eq_lem_5198 (k fun j m => h j (Finset.mem_cons_of_mem m)) (h i (Finset.mem_cons_self _ _))) (fun y ⟨j, m, b⟩ => ?_)
      (by rw [Finset.card_cons, add_one_mul])
    exact (Finset.mem_cons.1 m).elim (fun e => .inr (e ▸ b)) fun m => .inl ⟨j, m, b⟩

variable (D) in
def AbelianHeightsNs16 (W : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Subgroup (matrixLinearDef_768 D.n) where
  carrier := {γ | γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ arithmeticAction γ '' W = W}
  one_mem' := ⟨one_mem _, L.core_arithmetic_eq_lem_248 W⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [L.core_arithmetic_eq_lem_24950, b.2, a.2]⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, (congrArg _ a.2.symm).trans (by rw [← L.core_arithmetic_eq_lem_24950, inv_mul_cancel, L.core_arithmetic_eq_lem_248])⟩

variable (cn : IsDiffAbsExistsPred)
include cn
theorem artin_galois_le_lem_2804 (h : g ∈ MatrixLinearNs1216 D) {S : CoreArithmeticNs1920 D.n ℤ} (e : g.1 = matrixMatrixDef_106 (1 + 3 • S)) : g ∈ (D.core_arithmetic_eq_of_matrix_lem_476 3).map submoduleZmodDef_2 := by
  have k := congrArg det (MatrixLinearNs2814.matrix_linear_mem_lem_2370 h.1 g.mul_inv)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (L.det_ne_zero_lem_14 D.mem), e, matrixMatrixDef_106, ← Int.cast_det, ← Int.cast_mul] at k
  have k' := Int.cast_injective (α := ℚ) (k.trans Int.cast_one.symm)
  obtain ⟨γ, e'⟩ := (isUnit_iff_isUnit_det _).2 ⟨⟨_, _, k', k'⟩, rfl⟩
  obtain rfl : submoduleZmodDef_2 γ = g := Units.ext (by rw [e, ← e']; rfl)
  exact ⟨γ, Subgroup.subset_closure ⟨MatrixLinearNs826.K.artin_galois_eq_lem_3544 cn (matrix_eq_lem_1108 γ ▸ MatrixLinearNs826.K.matrix_linear_mem_lem_54 (prime_spectrum_ideal_norm_ideal_le_lem_2 h)),
    fun i j => ⟨S i j, by rw [e', add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩⟩, rfl⟩
theorem abs_sum_le_of_matrix_det_lem (m : x ∈ D.X) (MatrixLinearNs996 : 0 < N) : ∃ t : Finset (MatrixLinearNs1452 D.n), t.card ≤ (3 * N ^ 2) ^ (D.n * D.n) ∧
    ∀ a ∈ MatrixLinearNs1216 D, CoreArithmeticNs3878 N a.1 → coreArithmeticDef_224 a.1 x = x → a ∈ t := by
  haveI : NeZero (3 * N ^ 2) := ⟨by positivity⟩
  choose! A B hA hB using fun (a : MatrixLinearNs1452 D.n) (h : CoreArithmeticNs3878 N a.1) => h.2.2
  have inj : Set.InjOn (fun a i j => (A a i j : ZMod (3 * N ^ 2))) {a ∈ MatrixLinearNs1216 D | CoreArithmeticNs3878 N a.1 ∧ coreArithmeticDef_224 a.1 x = x} := fun a u b v e => by
    choose S hS using fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)
    have WittSubspaceWeightNs10 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs996.ne'
    have e1 : b.1 = a.1 + (3 * N : ℚ) • matrixMatrixDef_106 (of S) := smul_right_injective _ WittSubspaceWeightNs10 (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (hS i j)
      simp only [smul_add, ← hA a u.2.1, ← hA b v.2.1]
      simp only [matrixMatrixDef_106, Matrix.add_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul]
      push_cast at this
      linear_combination this)
    obtain ⟨γ, l, e2⟩ := artin_galois_le_lem_2804 cn (mul_mem (inv_mem u.1) v.1) (S := B a * of S) (by
      change _ = (Int.castRingHom ℚ).mapMatrix _
      rw [map_add, map_one, map_nsmul, map_mul, Units.val_mul, e1, mul_add, Units.inv_mul]
      change _ = 1 + 3 • (matrixMatrixDef_106 _ * matrixMatrixDef_106 _)
      rw [hB a u.2.1, coe_units_inv, mul_smul_comm, smul_mul_assoc, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat])
    have := congrArg Subtype.val (CombinatoricsGraphNs1064.P.ncard_supp_eq_zero_of_lin_indep_lem card_abs_eq_lem_4 dvd_rfl m ⟨γ, l⟩ (by
      rw [← matrix_linear_eq_lem_8148, e2, matrix_linear_eq_of_matrix_lem_776, v.2.2]
      exact (congrArg _ u.2.2.symm).trans (matrix_linear_eq_lem_7718 a x)))
    exact inv_mul_eq_one.1 (e2.symm.trans ((congrArg submoduleZmodDef_2 this).trans (map_one _)))
  have fin := Set.Finite.of_injOn (Set.mapsTo_univ _ _) inj Set.finite_univ
  refine ⟨fin.toFinset, (Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fin.coe_toFinset.symm ▸ inj)).trans_eq ?_, fun a u v w => fin.mem_toFinset.2 ⟨u, v, w⟩⟩
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]

variable (up : IsCardExistsPred118) (polynomial_rings_iff_lem_218 : IsPolynomialRingsExistsPred204) {w r Δ : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (E : CoreArithmeticNs40 D 3 w z Δ) (lv : ConvexMeasureCellNs8 D Γ M)
include up polynomial_rings_iff_lem_218 E lv
section
variable (n : D.ArtinGaloisNs1668 U x) (pr : D.finrankDef_12 U x < matrixLinearDef_510 D.L D.y₀) (dg : abelianHeightsDef_396 D (D.core_arithmetic_eq_of_matrix_lem_476 3) U x d)
include n pr dg
theorem card_prop_lem_58 (h : g ∈ MatrixLinearNs1216 D) (s : Finset (matrixLinearDef_768 D.n)) (c : ∀ γ ∈ AbelianHeightsNs16 D (D.submoduleAbsDef U x), ∃ a ∈ s, a ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ g * submoduleZmodDef_2 (γ * a⁻¹) * g⁻¹ ∈ Γ.map submoduleZmodDef_2) :
    IsSumExistsPred4 D Γ (abelian_heights_le_lem_94 Γ (coreArithmeticDef_224 g.1 '' D.submoduleAbsDef U x)) (s.card * ((Δ + D.n) ^ (2 * D.n) * d)) := by
  obtain ⟨Γ', h'⟩ : ∃ Γ' : Subgroup (matrixLinearDef_768 D.n), ∀ γ, γ ∈ Γ' ↔ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ g * submoduleZmodDef_2 γ * g⁻¹ ∈ Γ.map submoduleZmodDef_2 :=
    ⟨D.core_arithmetic_eq_of_matrix_lem_476 3 ⊓ ((Γ.map submoduleZmodDef_2).comap (MulAut.conj g).toMonoidHom).comap submoduleZmodDef_2, fun _ => Iff.rfl⟩
  obtain ⟨q, q0, hq⟩ := MatrixLinearNs826.K.conj cn card_abs_eq_lem_4 (prime_spectrum_ideal_norm_ideal_le_lem_2 h)
  have l' : ConvexMeasureCellNs8 D Γ' (M * q) := ⟨Nat.mul_pos lv.1 q0, lv.2.1.mul_right q, fun β b => (h' β).2 ⟨core_arithmetic_le_lem_6248 (lv.2.1.mul_right q) b, by
    obtain ⟨β', b', e⟩ := hq M β b
    rw [← matrix_eq_lem_1108, ← matrix_eq_lem_1108, ← L.matrix_eq_lem_2850, ← L.matrix_eq_lem_2850] at e
    exact ⟨β', lv.2.2.1 b', eq_mul_inv_of_mul_eq (Units.ext (Matrix.map_injective Rat.cast_injective e))⟩⟩, fun β b => ((h' β).1 b).1⟩
  have u := up D w r z Δ Γ' _ U x d s E l' n dg fun γ a b =>
    (c γ ⟨a, b⟩).imp fun t k => ⟨k.1, (h' _).2 ⟨mul_mem a (inv_mem k.2.1), k.2.2⟩⟩
  obtain ⟨n', e1, e2, -⟩ := L.matrix_linear_eq_lem_10740 D D _ U x (prime_spectrum_ideal_norm_ideal_le_lem_2 h) n
  rw [show coreArithmeticDef_224 g.1 '' D.submoduleAbsDef U x = _ from e1, mul_left_comm, ← mul_assoc]
  refine matrix_linear_eq_lem_208 ⟨n', e2 ▸ pr, show PolynomialRingsNs64 (norm_ne_zero_of_deriv_inj_lem D Γ) (D.submoduleAbsDef _ _) (D.finrankDef_12 _ _) _ from ?_⟩
  rw [e2, ← e1]
  intro k f hf
  obtain ⟨t, t0, e⟩ := u k _ fun i => (polynomial_rings_iff_lem_218 D).2.2 _ Γ Γ' k _ (prime_spectrum_ideal_norm_ideal_le_lem_2 h) (lv.2.2.2.trans (core_arithmetic_le_lem_6248 (one_dvd 3)))
    (l'.2.2.2.trans (core_arithmetic_le_lem_6248 (one_dvd 3))) (fun γ b => ((h' γ).1 b).2.imp fun γ' k => ⟨k.1, congrArg Units.val (mul_eq_of_eq_mul_inv k.2)⟩) (hf i)
  refine ⟨t, t0, Set.forall_mem_image.2 fun y m => ?_⟩
  have := e y m
  simp only [← mul_div_assoc, ← Finset.sum_div] at this
  refine (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ ?_)
  rw [show CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 g.1 = (submoduleMatrixMatrixDef_2 g.1).map Complex.ofReal from Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm]
  exact (MatrixLinearNs826.K.IsAbsPropPred42 cn (MatrixLinearNs826.K.matrix_linear_mem_lem_54 (prime_spectrum_ideal_norm_ideal_le_lem_2 h)) m.1).1
theorem core_arithmetic_prop_lem_3652 (Ω : Finset (MatrixLinearNs1452 D.n ⧸ Γ.map submoduleZmodDef_2)) : ∀ 𝒜 : Set (MatrixLinearNs1452 D.n), (∀ g ∈ 𝒜, g ∈ MatrixLinearNs1216 D ∧ ∀ γ ∈ AbelianHeightsNs16 D (D.submoduleAbsDef U x), ↑(submoduleZmodDef_2 γ * g) ∈ Ω) →
    IsSumExistsPred4 D Γ {y | ∃ g ∈ 𝒜, y ∈ coreArithmeticDef_224 g⁻¹.1 '' D.submoduleAbsDef U x} (Ω.card * ((Δ + D.n) ^ (2 * D.n) * d)) := by
  classical
  refine Ω.strongInductionOn fun Ω ih 𝒜 h => ?_
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨g, m⟩
  · exact matrix_linear_eq_lem_12632 matrix_linear_le_lem_714 (by simp) (Nat.zero_le _)
  obtain ⟨P, hP⟩ : ∃ P : MatrixLinearNs1452 D.n ⧸ Γ.map submoduleZmodDef_2 → Prop, ∀ o, P o ↔ ∃ γ ∈ AbelianHeightsNs16 D (D.submoduleAbsDef U x), ↑(submoduleZmodDef_2 γ * g) = o := ⟨_, fun _ => Iff.rfl⟩
  choose! c c1 c2 using fun o => (hP o).1
  have a := card_prop_lem_58 cn up polynomial_rings_iff_lem_218 E lv n pr dg (inv_mem (h g m).1) ((Ω.filter P).image fun o => (c o)⁻¹) fun γ b => by
    have p := (hP _).2 ⟨_, inv_mem b, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨(h g m).2 _ (inv_mem b), p⟩), inv_mem (c1 _ p).1, ?_⟩
    simpa only [map_mul, map_inv, inv_inv, _root_.mul_inv_rev, mul_assoc] using QuotientGroup.eq.1 (c2 _ p).symm
  have b := ih (Ω.filter (¬ P ·)) (Finset.filter_ssubset.2 ⟨_, (h g m).2 1 (one_mem _), not_not.2 ((hP _).2 ⟨1, one_mem _, rfl⟩)⟩)
    {a ∈ 𝒜 | ¬ P a} fun a u => ⟨(h a u.1).1, fun γ v => Finset.mem_filter.2 ⟨(h a u.1).2 γ v, fun p => u.2 ((hP _).2
      ⟨_, mul_mem (inv_mem v) (c1 _ p), QuotientGroup.eq.2 (by
        simpa only [map_mul, map_inv, inv_inv, _root_.mul_inv_rev, mul_assoc] using QuotientGroup.eq.1 (c2 _ p))⟩)⟩⟩
  refine matrix_linear_eq_lem_12632 (matrix_linear_eq_lem_5198 a b) (fun y ⟨a, u, v⟩ => (em (P a)).imp (fun p => ?_) fun p => ⟨a, ⟨u, p⟩, v⟩) ?_
  · obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := QuotientGroup.eq.1 (c2 _ p).symm
    rw [← (c1 _ p).2] at v
    obtain ⟨_, ⟨y, v, rfl⟩, rfl⟩ := v
    exact ⟨β, mvpoly_poly_eq_lem_1986, _, ⟨y, v, rfl⟩, by rw [← matrix_linear_eq_lem_8148, ← matrix_linear_eq_lem_8148, ← matrix_linear_eq_of_matrix_lem_776, ← matrix_linear_eq_of_matrix_lem_776, polynomial_rings_eq_lem_4406, mul_assoc, mul_inv_cancel_right]⟩
  · rw [← add_mul, ← Finset.card_filter_add_card_filter_not (s := Ω) P]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right Finset.card_image_le _)
end
omit E lv

theorem matrix_linear_eq_lem_414 (fx : IsInjSumExistsPred10) : IsCardAbsExistsPred6 := by
  intro n
  obtain ⟨c, hc⟩ := fx n 2
  refine ⟨4 * c + (4 * (n * n) + 4 * (n * n) + (4 * (n * n) + 4 * (n * n) + ((1 + n) * (2 * n) + 4 * c))),
    fun D k r z Δ N M I Γ 𝒢 nn E lv h => ?_⟩
  classical
  choose h s s1 s2 using h
  have h1 := fun δ g m => (h δ g m).2.2.1 δ.1 (by simp)
  have h2 := fun δ g m => (h δ g m).2.2.1 δ.2 (by simp)
  rcases N.eq_zero_or_pos with rfl | MatrixLinearNs996
  · exact matrix_linear_eq_lem_12632 matrix_linear_le_lem_714 (fun y ⟨δ, g, m, _⟩ => (h1 δ g m).2.1.false) (Nat.zero_le _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + N + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : Δ + 3 * N ^ 2 + 2 ≤ Y ^ 4 := by
    have : 2 ^ 2 * Y ^ 2 ≤ Y ^ 2 * Y ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    have := Nat.pow_le_pow_left (show N ≤ Y by omega) 2
    have := Nat.le_self_pow two_ne_zero Y
    rw [show Y ^ 4 = Y ^ 2 * Y ^ 2 by ring]; omega
  have core_arithmetic_ne_zero_lem_70 : Δ + D.n ≤ Y ^ (1 + n) := by
    have := Nat.mul_le_mul_left Y (Nat.lt_pow_self (n := n) (show 1 < Y by omega))
    have := Nat.le_mul_of_pos_left n (show 0 < Y by omega)
    rw [pow_add, pow_one, Nat.mul_succ] at *; omega
  have fd : ∀ m (x : Fin m → _) (δ : Fin m → _), (∀ i, x i ∈ D.X ∧ SchemesCurvesNs450 (δ i) (x i) ∧ (𝒢 (δ i)).Nonempty) →
      (Function.Injective fun i => abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 (3 * N ^ 2)) (D.submoduleAbsDef (polynomialRingsDef_842 (matrixDef_2 (δ i))) (x i))) → ∃ d : Fin m → ℕ, ∑ i, d i ≤ Y ^ (4 * c) ∧
        ∀ i, D.ConvexMeasureNs1540 (polynomialRingsDef_842 (matrixDef_2 (δ i))) (x i) ∧ abelianHeightsDef_396 D (D.core_arithmetic_eq_of_matrix_lem_476 3) (polynomialRingsDef_842 (matrixDef_2 (δ i))) (x i) (d i) := fun m x δ a b =>
    (hc D k r z Δ N _ m x (fun i => matrixDef_2 (δ i)) nn E (by positivity) dvd_rfl (fun i => let ⟨u, v, g, t⟩ := a i; ⟨u, Fin.forall_fin_two.2
      ⟨⟨core_arithmetic_eq_lem_5852 (h1 _ g t).1, (h1 _ g t).2, v.1⟩, core_arithmetic_eq_lem_5852 (h2 _ g t).1, (h2 _ g t).2, v.2⟩⟩) b).imp fun d e =>
      ⟨e.1.trans (p1 _ _ _ _ p2 le_rfl), fun i => ⟨(e.2 i).1, fun k f u => (e.2 i).2 k f fun j =>
        ⟨(u j).1, fun γ v => (u j).2 γ (core_arithmetic_le_lem_6248 (dvd_mul_right _ _) v)⟩⟩⟩
  have pt : ∀ x ∈ D.X, IsSumExistsPred4 D Γ {y | ∃ δ, SchemesCurvesNs450 δ x ∧ ∃ g ∈ 𝒢 δ, y ∈ coreArithmeticDef_224 g⁻¹.1 '' D.submoduleAbsDef (polynomialRingsDef_842 (matrixDef_2 δ)) x}
      (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * I * (Y ^ ((1 + n) * (2 * n)) * Y ^ (4 * c)))) := by
    intro x m
    obtain ⟨t, t1, t2⟩ := abs_sum_le_of_matrix_det_lem cn m MatrixLinearNs996
    replace t1 := t1.trans (p1 _ 4 _ _ (by omega) (Nat.mul_le_mul nn nn))
    replace t1 := (Finset.card_product t t).trans_le (Nat.mul_le_mul t1 t1)
    replace t2 : ∀ δ, SchemesCurvesNs450 δ x → ∀ g ∈ 𝒢 δ, δ ∈ t ×ˢ t := fun δ f g u => Finset.mem_product.2
      ⟨t2 _ (core_arithmetic_eq_lem_5852 (h1 _ g u).1) (h1 _ g u).2 f.1, t2 _ (core_arithmetic_eq_lem_5852 (h2 _ g u).1) (h2 _ g u).2 f.2⟩
    refine matrix_linear_eq_lem_12632 (card_abs_exists_lem_20 ((t ×ˢ t).filter fun δ => SchemesCurvesNs450 δ x ∧ (𝒢 δ).Nonempty)
      (F := fun δ => {y | ∃ g ∈ 𝒢 δ, y ∈ coreArithmeticDef_224 g⁻¹.1 '' D.submoduleAbsDef (polynomialRingsDef_842 (matrixDef_2 δ)) x}) fun δ u => ?_)
      (fun y ⟨δ, f, g, u, v⟩ => ⟨δ, Finset.mem_filter.2 ⟨t2 δ f g u, f, g, u⟩, g, u, v⟩)
      (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans t1))
    obtain ⟨f, g₀, u₀⟩ := (Finset.mem_filter.1 u).2
    obtain ⟨d, d1, d2⟩ := fd 1 (fun _ => x) (fun _ => δ) (fun _ => ⟨m, f, g₀, u₀⟩) (Function.injective_of_subsingleton _)
    have norm_sum_eq_lem_28 := L.abelian_heights_eq_lem_404 (d2 0).1
    refine matrix_linear_eq_lem_12632 (core_arithmetic_prop_lem_3652 cn up polynomial_rings_iff_lem_218 E lv norm_sum_eq_lem_28 (artin_galois_exists_of_abs_lem E.pos.1 (core_arithmetic_eq_lem_5852 (h1 _ _ u₀).1) (h _ _ u₀).2.1 norm_sum_eq_lem_28 fun _ a => convex_measure_iff_lem_118.1 a 0) (d2 0).2
      ((t ×ˢ t).biUnion fun δ => (s δ).image (↑)) _ fun g u => ⟨core_arithmetic_eq_lem_5852 (h δ g u).1, fun γ v => ?_⟩) subset_rfl
      (Nat.mul_le_mul ((Finset.card_biUnion_le_card_mul _ _ I fun δ _ => Finset.card_image_le.trans (s1 δ)).trans
        (Nat.mul_le_mul_right _ t1)) (Nat.mul_le_mul (p1 _ _ _ _ core_arithmetic_ne_zero_lem_70 (by omega)) (by simpa using d1)))
    have u' := (h δ g u).2.2.2 _ ⟨γ, v.1, rfl⟩
    obtain ⟨a, a1, a2⟩ := s2 _ _ u'
    obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := v.2.ge ((submodule_iff_lem_142 f).2 ⟨m, f⟩)
    have := ((submodule_iff_lem_142 f).1 core_arithmetic_le_lem_1694).2.val_lt_lem_128 (submoduleZmodDef_2 γ)
    rw [matrix_linear_eq_lem_8148, y2] at this
    exact Finset.mem_biUnion.2 ⟨_, t2 _ this _ u', Finset.mem_image.2 ⟨a, a1, QuotientGroup.eq.2 a2⟩⟩
  obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Set (Set (IsPolynomialRingsEqPred490 D.n ℝ)), ∀ S, S ∈ 𝒮 ↔ ∃ x δ, (x ∈ D.X ∧ SchemesCurvesNs450 δ x ∧ (𝒢 δ).Nonempty) ∧
      abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 (3 * N ^ 2)) (D.submoduleAbsDef (polynomialRingsDef_842 (matrixDef_2 δ)) x) = S := ⟨_, fun _ => Iff.rfl⟩
  choose! ξ η x1 core_arithmetic_le_lem_5742 using fun S => (hS S).1
  have cd : ∀ T : Finset (Set (IsPolynomialRingsEqPred490 D.n ℝ)), ↑T ⊆ 𝒮 → T.card ≤ Y ^ (4 * c) := fun T u => by
    have v := fun i => u (T.equivFin.symm i).2
    obtain ⟨d, d1, d2⟩ := fd _ _ _ (fun i => x1 _ (v i)) fun i j e =>
      T.equivFin.symm.injective (Subtype.ext ((core_arithmetic_le_lem_5742 _ (v i)).symm.trans (e.trans (core_arithmetic_le_lem_5742 _ (v j)))))
    refine le_trans (by simp) ((Finset.card_nsmul_le_sum _ d 1 fun i _ => Nat.pos_of_ne_zero fun z => ?_).trans d1)
    have := (d2 i).2 0
    rw [z, zero_mul] at this
    obtain ⟨a, a0, e⟩ := this (fun _ _ => 1) fun _ => ((polynomial_rings_iff_lem_218 D).1 _).IsAbelianHeightsLePred24 1
    exact a0 (funext (Fin.forall_fin_one.2 (by simpa using e _ ((submodule_iff_lem_142 (x1 _ (v i)).2.1).2 ⟨(x1 _ (v i)).1, (x1 _ (v i)).2.1⟩))))
  have fin : 𝒮.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i (Y ^ (4 * c) + 1)
    (cd T a).not_gt (b ▸ Nat.lt_succ_self _)
  refine matrix_linear_eq_lem_12632 (card_abs_exists_lem_20 fin.toFinset fun S u => pt _ (x1 S (fin.mem_toFinset.1 u)).1) ?_
    ((Nat.mul_le_mul_right _ (cd _ fin.coe_toFinset.le)).trans_eq (by rw [← hY]; simp only [pow_add]; ac_rfl))
  rintro _ ⟨δ, g, u, x, m, f1, f2, rfl⟩
  have f : SchemesCurvesNs450 δ x := ⟨f1, f2⟩
  have v := (hS _).2 ⟨x, δ, ⟨m, f, g, u⟩, rfl⟩
  obtain ⟨γ, a, y, b, e⟩ := (core_arithmetic_le_lem_5742 _ v).le ⟨1, one_mem _, _, (submodule_iff_lem_142 (x1 _ v).2.1).2 ⟨(x1 _ v).1, (x1 _ v).2.1⟩, (CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248 _).symm⟩
  have := ((submodule_iff_lem_142 f).1 b).2.val_lt_lem_128 (submoduleZmodDef_2 γ)
  rw [matrix_linear_eq_lem_8148, ← e] at this
  exact ⟨_, fin.mem_toFinset.2 v, _, this, _, (h δ g u).2.2.2 _ ⟨γ, core_arithmetic_le_lem_6248 (dvd_mul_right _ _) a, rfl⟩, _,
    (submodule_iff_lem_142 this).2 ⟨matrix_linear_eq_lem_8148 γ x ▸ polynomial_rings_mem_lem_578 a m, f.val_lt_lem_128 _⟩, by rw [_root_.mul_inv_rev, matrix_linear_eq_of_matrix_lem_776, matrix_linear_eq_lem_7718]⟩
end PureShimura.CoreArithmeticNs2568.Ab
