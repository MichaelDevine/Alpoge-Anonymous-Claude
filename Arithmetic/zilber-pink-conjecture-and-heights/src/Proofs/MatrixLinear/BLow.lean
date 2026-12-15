import Proofs.MatrixLinear.BMatrixSumEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.B
open Matrix Polynomial
open IsNilpotent (exp exp_eq_sum)
open L (MatrixLinearNs2814)
open scoped TensorProduct nonZeroDivisors
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K]

theorem low {σ : Type} [Infinite K] {Q : MvPolynomial σ K} (h : ∀ y : σ → K, ∃ Y : σ → K[X], (∀ i, (Y i).eval 0 = y i) ∧
    ∀ c, MvPolynomial.eval (c • fun i => (Y i).eval c) Q = 0) : Q = 0 := by
  have ev : ∀ (Y : σ → K[X]) c P, (MvPolynomial.aeval Y P).eval c = MvPolynomial.eval (fun i => (Y i).eval c) P := fun Y c P => by
    induction P using MvPolynomial.induction_on <;> simp [*]
  have sc : ∀ (k : ℕ) (P : MvPolynomial σ K), P.IsHomogeneous k → ∀ (c : K) x, MvPolynomial.eval (c • x) P = c ^ k * MvPolynomial.eval x P :=
    fun k P a c x => by
      rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d m => ?_
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [show ∑ i ∈ d.support, d i = k from by_contra fun c => MvPolynomial.mem_support_iff.1 m (a.coeff_eq_zero c), mul_left_comm]
  suffices k : ∀ k, MvPolynomial.homogeneousComponent k Q = 0 by
    rw [← MvPolynomial.sum_homogeneousComponent Q]; exact Finset.sum_eq_zero fun i _ => k i
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    refine MvPolynomial.funext fun y => ?_
    obtain ⟨Y, sumDef_200, e⟩ := h y
    have z : ∑ j ∈ Finset.range (Q.totalDegree + 1), X ^ j * MvPolynomial.aeval Y (MvPolynomial.homogeneousComponent j Q) = 0 :=
      Polynomial.funext fun c => by
        rw [eval_finsetSum, eval_zero, ← e c]
        conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent Q, map_sum]
        exact Finset.sum_congr rfl fun j _ => by
          rw [eval_mul, eval_pow, eval_X, ev, sc j _ (MvPolynomial.homogeneousComponent_isHomogeneous j Q)]
    have := congrArg (coeff · k) z
    simp only [finsetSum_coeff, coeff_X_pow_mul', coeff_zero] at this
    rw [Finset.sum_eq_single k (fun j _ o => by
      split_ifs with l
      exacts [by rw [ih j (l.lt_of_ne o), map_zero, coeff_zero], rfl]) (fun o => by
      rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by simpa using o), map_zero, coeff_zero, ite_self]), if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_eval_zero, ev, funext sumDef_200] at this
    exact this.trans (map_zero _).symm

inductive CombinatoricsGraphNs812 : (K → IsPolynomialRingsEqPred490 n K) → Prop
  | const (v) : CombinatoricsGraphNs812 fun _ => v
  | add {f g} : CombinatoricsGraphNs812 f → CombinatoricsGraphNs812 g → CombinatoricsGraphNs812 fun c => f c + g c
  | x {f} : CombinatoricsGraphNs812 f → CombinatoricsGraphNs812 fun c => c • f c
variable {f : K → IsPolynomialRingsEqPred490 n K} {A B g π : CoreArithmeticNs1920 n K}
theorem CombinatoricsGraphNs812.matrixDef (h : CombinatoricsGraphNs812 f) (A : CoreArithmeticNs1920 n K) : CombinatoricsGraphNs812 fun c => A *ᵥ f c := by
  induction h with
  | const v => exact .const _
  | add _ _ a b => simpa only [mulVec_add] using a.add b
  | x _ a => simpa only [mulVec_smul] using a.x
theorem CombinatoricsGraphNs812.pow (h : CombinatoricsGraphNs812 f) (k : ℕ) : CombinatoricsGraphNs812 fun c => c ^ k • f c := by
  induction k with
  | zero => simpa only [pow_zero, one_smul] using h
  | succ k ih => simpa only [pow_succ', mul_smul] using ih.x
theorem CombinatoricsGraphNs812.matrix_linear_eq_of_mvpoly_poly_lem_274 (h : CombinatoricsGraphNs812 f) : ∃ Y : IsPolynomialRingsEqPred490 n K[X], ∀ c, f c = fun i => (Y i).eval c := by
  induction h with
  | const v => exact ⟨fun i => C (v i), fun c => funext fun i => eval_C.symm⟩
  | add _ _ a b => exact a.elim fun Y a => b.elim fun Z b => ⟨Y + Z, fun c => funext fun i => by simp [a, b]⟩
  | x _ a => exact a.elim fun Y a => ⟨fun i => X * Y i, fun c => funext fun i => by simp [a]⟩
theorem matrix_linear_eq_lem_1386 (s : CoreArithmeticNs1920 n K) (φ : K → K) : ∃ P : K[X], ∀ (μ : K) v, s *ᵥ v = μ • v → aeval s P *ᵥ v = φ μ • v := by
  classical
  refine ⟨Lagrange.interpolate (polynomial_rings_eq_lem_3774 (s := s)).toFinset id φ, fun μ v h => ?_⟩
  by_cases o : v = 0
  · rw [o, mulVec_zero, smul_zero]
  · exact (poly_abs_eq_lem_6 h _).trans (congrArg (· • v) (Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (polynomial_rings_eq_lem_3774.mem_toFinset.2 ⟨v, o, h⟩)))

variable [CharZero K]
theorem det_eq_zero_lem_4 (M : CoreArithmeticNs1920 n K) (N : IsPolynomialRingsEqPred490 n K →ₗ[K] CoreArithmeticNs1920 n K) (h : ∀ y, ∃ f, CombinatoricsGraphNs812 f ∧ f 0 = y ∧ ∀ c, (M + N (c • f c)).det = 0) (w) :
    (M + N w).det = 0 := by
  have e : ∀ w, MvPolynomial.eval w (M.map MvPolynomial.C + ∑ i, MvPolynomial.X (R := K) i • (N (Pi.single i 1)).map MvPolynomial.C).det =
      (M + N w).det := fun w => by
    rw [RingHom.map_det, show N w = ∑ i, w i • N (Pi.single i 1) by simp only [← _root_.map_smul, ← map_sum, ← pi_eq_sum_univ']]
    exact congrArg det (Matrix.ext fun a b => by simp [Matrix.sum_apply])
  refine (e w).symm.trans ((congrArg (MvPolynomial.eval w) (low fun y => ?_)).trans (map_zero _))
  obtain ⟨f, a, b, c⟩ := h y
  obtain ⟨Y, d⟩ := a.matrix_linear_eq_of_mvpoly_poly_lem_274
  exact ⟨Y, fun i => (congrFun (d 0) i).symm.trans (congrFun b i), fun x => (e _).trans (by rw [← d]; exact c x)⟩
theorem matrix_linear_eq_lem_6384 {k : K} (linear_recurrence_eq_lem_476 : k ≠ 0) (h : A * B - B * A = k • B) : IsNilpotent B := by
  have e : ∀ j : ℕ, A * B ^ j - B ^ j * A = (j * k) • B ^ j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.cast_succ, add_one_mul, add_smul, ← smul_mul_assoc, ← ih, ← mul_smul_comm, ← h]; noncomm_ring
  by_contra c
  exact Set.infinite_of_injective_forall_mem (f := fun j : ℕ => (j * k : K)) (fun _ _ e => Nat.cast_injective (mul_right_cancel₀ linear_recurrence_eq_lem_476 e))
    (fun j => Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (e j), fun z => c ⟨j, z⟩⟩)
    (Module.End.finite_hasEigenvalue (LinearMap.mulLeft K A - LinearMap.mulRight K A))
theorem matrixLinearDef_1608 (h : IsNilpotent B) : ∃ S : K → CoreArithmeticNs1920 n K, (∀ c, exp (c • B) = 1 + c • S c) ∧ S 0 = B ∧ ∀ f, CombinatoricsGraphNs812 f → CombinatoricsGraphNs812 fun c => S c *ᵥ f c := by
  obtain ⟨k, h⟩ := h
  refine ⟨fun c => ∑ i ∈ Finset.range (k + 1), c ^ i • ((((i + 1).factorial : ℚ))⁻¹ • B ^ (i + 1)), fun c => ?_, ?_, fun f a => ?_⟩
  · rw [exp_eq_sum (k := k + 1 + 1) (by rw [_root_.smul_pow, pow_eq_zero_of_le (by omega) h, smul_zero]), Finset.sum_range_succ', add_comm,
      Finset.smul_sum]
    exact congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun i _ => by rw [_root_.smul_pow, smul_comm, pow_succ' c, mul_smul])
  · simp [Finset.sum_range_succ']
  · generalize k + 1 = m
    induction m with
    | zero => simpa using CombinatoricsGraphNs812.const 0
    | succ m ih =>
      simpa only [Finset.sum_range_succ, add_mulVec, smul_mulVec] using
        ih.add ((a.matrixDef ((((m + 1).factorial : ℚ))⁻¹ • B ^ (m + 1))).pow m)
theorem matrixLinearDef_900 {S : Set K} (fin : S.Finite) (h : ∀ μ ∈ S, ∀ m : ℕ, 0 < m → μ ^ m ≠ 1) :
    ∃ φ : K → K, (∀ μ ν, μ ≠ 0 → ν ≠ 0 → φ (μ * ν) = φ μ + φ ν) ∧ ∀ μ ∈ S, μ ≠ 0 → φ μ ≠ 0 := by
  haveI := (fin.preimage Units.val_injective.injOn).to_subtype
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) (fun u : (Units.val ⁻¹' S : Set Kˣ) =>
    TensorProduct.mk ℤ ℚ (Additive Kˣ) 1 (.ofMul u.1)) fun u z => by
      obtain ⟨s, e⟩ := (IsLocalizedModule.eq_zero_iff ℤ⁰ _).1 z
      obtain ⟨m, a, b⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_iff_zpow_eq_one.2 ⟨s.1, nonZeroDivisors.ne_zero s.2,
        show u.1 ^ s.1 = 1 from e⟩)
      exact h _ u.2 m a ((Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val b))
  have e := Units.val_injective.extend_apply (fun u : Kˣ => (l (TensorProduct.mk ℤ ℚ (Additive Kˣ) 1 (.ofMul u)) : K)) 0
  refine ⟨_, fun μ ν a b => ?_, fun μ m a => (e (.mk0 μ a)).trans_ne (Rat.cast_ne_zero.2 (hl ⟨.mk0 μ a, m⟩))⟩
  obtain ⟨μ, rfl⟩ := a.isUnit
  obtain ⟨ν, rfl⟩ := b.isUnit
  rw [← Units.val_mul, e, e, e, ofMul_mul, map_add, map_add, Rat.cast_add]

variable (hk : (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0) (i : π * π = π) (s : πᵀ * matrix_linear_mem_lem_2370 L K = matrix_linear_mem_lem_2370 L K * π)
include hk s
theorem sum_eq_lem_62 {x : IsPolynomialRingsEqPred490 n K} (h : π * (ad L K x * π) = ad L K x * π) : π * ad L K x = ad L K x * π := by
  refine ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_172 (K := K) hk).isUnit).mul_left_cancel ?_
  have t := congrArg transpose h
  have a := PureShimura.L.matrix_linear_eq_lem_290 (L := L) x
  simp only [transpose_mul] at t
  linear_combination (norm := noncomm_ring) -s * ad L K x + πᵀ * a + t * matrix_linear_mem_lem_2370 L K - πᵀ * (ad L K x)ᵀ * s - πᵀ * a * π +
    s * ad L K x * π + matrix_linear_mem_lem_2370 L K * h
include i
theorem artin_galois_prop_of_val_lem_6 (sub : ∀ u, π * (ad L K (π *ᵥ u) * π) = ad L K (π *ᵥ u) * π) {a h : IsPolynomialRingsEqPred490 n K} (a1 : π *ᵥ a = a)
    (a2 : ∀ b, ad L K a *ᵥ b = 0 → π *ᵥ b = b) (t : PolynomialRingsNs64 (ad L K h)) (h1 : π * (ad L K h * π) = ad L K h * π)
    (matrixLinearDef_184 : ∀ x y, ad L K h *ᵥ x = 0 → ad L K h *ᵥ y = 0 → ad L K x *ᵥ y = 0) {z : IsPolynomialRingsEqPred490 n K} (hz : ad L K h *ᵥ z = 0) : π *ᵥ z = z := by
  have c : ∀ {x}, π * (ad L K x * π) = ad L K x * π → ∀ v, π *ᵥ ad L K x *ᵥ v = ad L K x *ᵥ π *ᵥ v := fun e v => by
    rw [mulVec_mulVec, sum_eq_lem_62 hk s e, mulVec_mulVec]
  have i' : ∀ v, π *ᵥ (v - π *ᵥ v) = 0 := fun v => by rw [mulVec_sub, mulVec_mulVec, i, sub_self]
  have matrix_deriv_coeff_eq_lem := c (sub a)
  rw [a1] at matrix_deriv_coeff_eq_lem
  by_contra o
  replace o := sub_ne_zero.2 (Ne.symm o)
  have h2 : π *ᵥ h = h := (sub_eq_zero.1 ((a2 _ (by
    rw [mulVec_sub, ← matrix_deriv_coeff_eq_lem, PureShimura.L.matrix_eq_lem_1910, mulVec_neg, c h1, a1, sub_self])).symm.trans (i' h))).symm
  let ConvexMeasureNs1758 (y) := ∃ f, CombinatoricsGraphNs812 f ∧ f 0 = y ∧ ∀ c : K, ∃ w, w ≠ 0 ∧ π *ᵥ w = 0 ∧ ad L K (π *ᵥ (h + c • f c)) *ᵥ w = 0
  have st : ∀ y, ∃ x, ad L K h *ᵥ x = 0 ∧ ∀ y', ConvexMeasureNs1758 y' → ConvexMeasureNs1758 (y' + (y - x)) := fun y => by
    refine Submodule.iSup_induction (motive := fun y => ∃ x, ad L K h *ᵥ x = 0 ∧ ∀ y', ConvexMeasureNs1758 y' → ConvexMeasureNs1758 (y' + (y - x))) _
      (t.ge (Submodule.mem_top (x := y))) (fun k w m => ?_) ⟨0, mulVec_zero _, fun _ a => by rwa [sub_self, add_zero]⟩
      fun _ _ ⟨x, p, q⟩ ⟨x', p', q'⟩ => ⟨x + x', by rw [mulVec_add, p, p', add_zero], fun y' a => by
        rw [add_sub_add_comm, ← add_assoc]; exact q' _ (q _ a)⟩
    replace m : ad L K h *ᵥ w = k • w := Module.End.mem_eigenspace_iff.1 m
    by_cases linear_recurrence_eq_lem_476 : k = 0
    · exact ⟨w, by rw [m, linear_recurrence_eq_lem_476, zero_smul], fun _ a => by rwa [sub_self, add_zero]⟩
    refine ⟨0, mulVec_zero _, fun _ ⟨f, f1, f2, linear_recurrence_eq_lem_228⟩ => ?_⟩
    have u1 : ad L K h *ᵥ π *ᵥ (-k⁻¹ • w) = k • π *ᵥ (-k⁻¹ • w) := by rw [← c h1, mulVec_smul, m, smul_comm, mulVec_smul]
    have core_arithmetic_eq_lem_20322 : ad L K (π *ᵥ (-k⁻¹ • w)) *ᵥ h = π *ᵥ w := by
      rw [PureShimura.L.matrix_eq_lem_1910, u1, mulVec_smul, smul_smul, mul_neg, mul_inv_cancel₀ linear_recurrence_eq_lem_476, neg_one_smul, neg_neg]
    have wittMvpolyPolyDef_84 := sum_eq_lem_62 hk s (sub (-k⁻¹ • w))
    generalize π *ᵥ (-k⁻¹ • w) = u at u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84
    have matrixLinearDef_216 := matrix_linear_eq_lem_6384 linear_recurrence_eq_lem_476 ((PureShimura.L.matrix_linear_eq_lem_4996 h u).symm.trans (by rw [u1, PureShimura.L.matrix_linear_eq_zero_lem_1314]))
    obtain ⟨S, s1, s2, witt_subspace_eq_lem_2272⟩ := matrixLinearDef_1608 matrixLinearDef_216
    refine ⟨_, (f1.add (witt_subspace_eq_lem_2272 _ ((CombinatoricsGraphNs812.const h).add f1.x))).add (.const (w - π *ᵥ w)), by
      simp only [f2, s2, zero_smul, add_zero, core_arithmetic_eq_lem_20322, sub_zero, add_assoc, add_sub_cancel], fun c => ?_⟩
    obtain ⟨v, v1, v2, v3⟩ := linear_recurrence_eq_lem_228 c
    have artinGaloisDef_260 := matrix_linear_eq_lem_4632 (L := L) (x := c • u) (by rw [PureShimura.L.matrix_linear_eq_zero_lem_1314]; exact matrixLinearDef_216.smul c)
    have cm := artin_galois_eq_of_matrix_lem_90 (W := π) (matrixLinearDef_216.smul c) (matrixLinearDef_216.smul c) (by rw [mul_smul_comm, smul_mul_assoc, wittMvpolyPolyDef_84])
    rw [PureShimura.L.matrix_linear_eq_zero_lem_1314] at artinGaloisDef_260
    refine ⟨_, fun e => v1 (mulVec_injective_of_isUnit artinGaloisDef_260.1 (e.trans (mulVec_zero _).symm)), by
      rw [mulVec_mulVec, cm, ← mulVec_mulVec, v2, mulVec_zero], ?_⟩
    beta_reduce
    rw [smul_add, smul_add, ← add_assoc, ← add_assoc, mulVec_add π, mulVec_smul π, i', smul_zero, add_zero, ← smul_mulVec,
      show ∀ x, x + (c • S c) *ᵥ x = exp (c • ad L K u) *ᵥ x from fun x => by rw [s1, add_mulVec, one_mulVec], mulVec_mulVec _ π, cm,
      ← mulVec_mulVec, ← MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 artinGaloisDef_260.2, v3, mulVec_zero]
  let N := LinearMap.mulRight K (1 - π) ∘ₗ PureShimura.L.matrixDef_478 L K ∘ₗ π.mulVecLin
  have matrixDef_726 : ∀ x v, (π + N x) *ᵥ v = π *ᵥ v + ad L K (π *ᵥ x) *ᵥ (v - π *ᵥ v) := fun x v => by
    rw [add_mulVec, show N x = ad L K (π *ᵥ x) * (1 - π) from rfl, ← mulVec_mulVec, sub_mulVec, one_mulVec]
  obtain ⟨v, v1, v2⟩ := exists_mulVec_eq_zero_iff.2 (det_eq_zero_lem_4 (π + N h) N (fun y => by
    obtain ⟨x, p, q⟩ := st y
    obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228⟩ := q x ⟨_, .const x, rfl, fun d => ⟨_, o, i' z, matrixLinearDef_184 _ _ (by
      rw [← c h1, mulVec_add, mulVec_smul, p, PureShimura.L.matrix_linear_eq_zero_lem_986, smul_zero, add_zero, mulVec_zero]) (by
      rw [mulVec_sub, ← c h1, hz, mulVec_zero, sub_zero])⟩⟩
    refine ⟨f, f1, f2.trans (add_sub_cancel _ _), fun d => exists_mulVec_eq_zero_iff.1 ((linear_recurrence_eq_lem_228 d).imp fun w e => ⟨e.1, ?_⟩)⟩
    rw [add_assoc, ← map_add, matrixDef_726, e.2.1, sub_zero, e.2.2, add_zero]) (a - h))
  rw [add_assoc, ← map_add, add_sub_cancel, matrixDef_726, a1] at v2
  have := congrArg (π *ᵥ ·) v2
  simp only [mulVec_add, matrix_deriv_coeff_eq_lem, i', mulVec_zero, add_zero] at this
  rw [mulVec_mulVec, i] at this
  rw [this, zero_add, sub_zero] at v2
  exact v1 ((a2 v v2).symm.trans this)

theorem matrix_linear_prop_of_matrix_lem (sub : ∀ u, π * (ad L K (π *ᵥ u) * π) = ad L K (π *ᵥ u) * π) {a : IsPolynomialRingsEqPred490 n K} (a1 : π *ᵥ a = a)
    (a2 : ∀ b, ad L K a *ᵥ b = 0 → π *ᵥ b = b) (u : Lie.MatrixLinearNs34 L g) (t : PolynomialRingsNs64 g) (g1 : π * (g * π) = g * π)
    (mvpoly_poly_eq_lem_1152 : ∀ m : ℕ, 0 < m → ∀ x, g ^ m *ᵥ x = x → g *ᵥ x = x) (matrixLinearDef_184 : ∀ x y, g *ᵥ x = x → g *ᵥ y = y → ad L K x *ᵥ y = 0)
    {z : IsPolynomialRingsEqPred490 n K} (hz : g *ᵥ z = z) : π *ᵥ z = z := by
  have n0 : ∀ (μ : K) v, v ≠ 0 → g *ᵥ v = μ • v → μ ≠ 0 := fun μ v o e c =>
    o (mulVec_injective_of_isUnit u.1 (by rw [e, c, zero_smul, mulVec_zero]))
  obtain ⟨φ, f1, f2⟩ := matrixLinearDef_900 ((polynomial_rings_eq_lem_3774 (s := g)).subset (Set.diff_subset (t := {1}))) fun μ ⟨⟨v, o, e⟩, m1⟩ m m0 c => m1
    (smul_left_injective K o ((e.symm.trans (mvpoly_poly_eq_lem_1152 m m0 v (by simpa [c] using poly_abs_eq_lem_6 e (X ^ m)))).trans (one_smul K v).symm))
  have linear_recurrence_eq_lem_96 : φ 1 = 0 := left_eq_add.1 (mul_one (1 : K) ▸ f1 1 1 one_ne_zero one_ne_zero :)
  obtain ⟨P, hδ⟩ := matrix_linear_eq_lem_1386 g φ
  have p : π * (aeval g P * π) = aeval g P * π := by
    clear hδ
    induction P using Polynomial.induction_on with
    | C a => rw [aeval_C, ← Algebra.smul_def, mul_smul_comm, i]
    | add p q a b => rw [map_add, add_mul, mul_add, a, b]
    | monomial k a e => rw [pow_succ, ← mul_assoc (C a), map_mul, aeval_X, mul_assoc _ g, ← g1, ← mul_assoc _ π, ← mul_assoc π, e]
  generalize aeval g P = δ at hδ p
  obtain ⟨h, rfl⟩ := tot_deg_ne_zero_lem_2 hk (δ := δ) (matrix_linear_eq_lem_1640 t (f := PureShimura.L.matrixDef_478 L K ∘ₗ δ.mulVecLin)
    (f' := (LinearMap.mulLeft K δ - LinearMap.mulRight K δ) ∘ₗ PureShimura.L.matrixDef_478 L K) fun μ v o h => matrix_linear_eq_lem_6996 t fun ν w o' h' => by
      show ad L K (δ *ᵥ v) *ᵥ w = (δ * ad L K v - ad L K v * δ) *ᵥ w
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hδ μ v h, hδ ν w h', hδ (μ * ν) _ (by
        rw [MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 u.2, h, h', PureShimura.L.matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, mul_smul]), f1 μ ν (n0 _ _ o h) (n0 _ _ o' h'), PureShimura.L.matrix_linear_eq_zero_lem_1314,
        smul_mulVec, mulVec_smul, add_smul, add_sub_cancel_right])
  obtain ⟨Q, hQ⟩ := matrix_linear_eq_lem_1386 g fun μ => (μ - 1) / φ μ
  have k : ∀ x, ad L K h *ᵥ x = 0 → g *ᵥ x = x := fun x e => by
    rw [matrix_linear_eq_lem_6996 t (A := g) (B := 1 + aeval g Q * ad L K h) fun μ v o c => by
      rw [add_mulVec, one_mulVec, ← mulVec_mulVec, hδ μ v c, mulVec_smul, hQ μ v c, smul_smul, c]
      by_cases m : μ = 1
      · rw [m, linear_recurrence_eq_lem_96, zero_mul, zero_smul, add_zero, one_smul]
      · rw [mul_div_cancel₀ _ (f2 μ ⟨⟨v, o, c⟩, m⟩ (n0 _ _ o c)), sub_smul, one_smul, add_sub_cancel],
      add_mulVec, one_mulVec, ← mulVec_mulVec, e, mulVec_zero, add_zero]
  exact artin_galois_prop_of_val_lem_6 hk i s sub a1 a2 (eq_top_iff.2 (t.ge.trans (iSup_le fun μ v m => Submodule.mem_iSup_of_mem (φ μ)
    (Module.End.mem_eigenspace_iff.2 (hδ μ v (Module.End.mem_eigenspace_iff.1 m)))))) p (fun x y a b => matrixLinearDef_184 x y (k x a) (k y b))
    (by rw [hδ 1 z (hz.trans (one_smul K z).symm), linear_recurrence_eq_lem_96, zero_smul])

end PureShimura.CoreArithmeticNs1734.B
