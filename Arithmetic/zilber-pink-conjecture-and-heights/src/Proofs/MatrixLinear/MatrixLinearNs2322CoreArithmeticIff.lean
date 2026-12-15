import Proofs.MatrixLinear.MatrixLinearNs2322SumExpCard
import Proofs.PolynomialRings.UMatrixLinearExists
import Proofs.MatrixLinear.JLt18
import Proofs.MatrixLinear.MatrixLinearNs2072MatrixLinearIff
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.MatrixLinearNs2322
open MvPolynomial Matrix W W.PolynomialRingsNs1122 PolynomialRingsNs1568.A CoreArithmeticNs3740.PolynomialRingsNs1004
open PureShimura.CombinatoricsGraphNs1064.P PureShimura.L MatrixLinearNs2372.CurveReduction Filter Topology
open CombinatoricsGraphNs1064 (IsAbsPropPred2 matrixMatrixDef_4 IsDiffAbsExistsPred idealIdealDef IsTensorLiouvilleIffPred8)
variable {D : PolynomialRingsNs280} {Γ Γ' : Subgroup (matrixLinearDef_768 D.n)} {γ : matrixLinearDef_768 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ} {k p n : ℕ} {f 𝒥 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {κ : Type}
  {z : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ}
theorem core_arithmetic_iff_lem_556 : CoreArithmeticStepNs2 D Γ 1 k f ↔ f ∈ D.IsNormAbsExistsPred8 ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * f y := by
  exact J.core_arithmetic_iff_lem_556
theorem polynomial_rings_eq_lem_90 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : IsMatrixLinearEqPred634 D.L D.y₀ γ := by
  exact (((card_abs_eq_lem_4 D 3).1 γ).1 h).1
theorem matrix_linear_eq_lem_7406 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : IsMultiplicativeSpectrumPoint D k y) : IsMultiplicativeSpectrumPoint D k (arithmeticAction γ y) := by
  have e : coreArithmeticDef_224 (matrixMatrixDef_106 γ) y = arithmeticAction γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
  have i : matrixMatrixDef_106 γ * matrixMatrixDef_106 γ⁻¹ = 1 := (matrix_linear_eq_lem_8980 γ).1
  simpa only [one_pow, mul_one, e] using MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_prop_lem_1582 (α := matrixMatrixDef_106 γ) ((card_abs_eq_lem_4 D 3).2 γ (polynomial_rings_eq_lem_90 h)) (MatrixLinearNs1676.MatrixLinearNs2072.mvpoly_poly_mem_lem_126 _)
    ((congrArg (IsMatrixMatrixExistsPred24 1) (inv_eq_right_inv i)).mpr (MatrixLinearNs1676.MatrixLinearNs2072.mvpoly_poly_mem_lem_126 γ⁻¹.1)) m

theorem mvpoly_poly_ne_zero_lem_320 {ι : Type} {g h : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hg : ∀ j, D.ComplexAnalyticNs154 (g j)) (hh : ∀ j, D.ComplexAnalyticNs154 (h j)) (n0 : ∀ y ∈ D.X, ∃ j, g j y ≠ 0)
    (e : ∀ i j, ∀ y ∈ D.X, h i y * g j y = h j y * g i y) : ∃ φ, D.ComplexAnalyticNs154 φ ∧ ∀ j, ∀ y ∈ D.X, h j y = φ y * g j y := by
  choose G g1 g2 using hg
  choose H h1 h2 using hh
  have : Nonempty ι := (n0 _ mvpoly_poly_coeff_le_lem_62).nonempty
  choose! j hj using show ∀ v ∈ D.co D.y₀ '' D.X, ∃ j, G j v ≠ 0 by
    rintro _ ⟨y, m, rfl⟩
    exact (n0 y m).imp fun j a => g2 j y m ▸ a
  have e2 : ∀ i, ∀ v ∈ D.co D.y₀ '' D.X, H i v = H (j v) v * (G (j v) v)⁻¹ * G i v := by
    rintro i _ ⟨y, m, rfl⟩
    rw [mul_right_comm, eq_mul_inv_iff_mul_eq₀ (hj _ ⟨y, m, rfl⟩), ← g2 _ y m, ← g2 _ y m, ← h2 _ y m, ← h2 _ y m, e _ _ y m]
  refine ⟨_, ⟨fun v => H (j v) v * (G (j v) v)⁻¹, fun v m => ?_, fun _ _ => rfl⟩, fun i y m => by
    rw [h2 i y m, g2 i y m]; exact e2 i _ ⟨y, m, rfl⟩⟩
  refine ((h1 (j v) v m).mul ((g1 (j v) v m).inv (hj v m))).congr_of_eventuallyEq ?_ rfl
  filter_upwards [(g1 (j v) v m).continuousWithinAt.tendsto.eventually_ne (hj v m), self_mem_nhdsWithin] with w a b
  exact (eq_mul_inv_iff_mul_eq₀ a).2 (e2 _ w b).symm

variable (D Γ p n 𝒥 z) in
structure PolynomialRingsNs2078 : Prop where
  n0 : 0 < n
  ideal_zmod_eventually_lem : ∀ y ∈ D.X, 𝒥 y ≠ 0
  z0 : ∀ y ∈ D.X, z y ≠ 0
  ir : D.IsMvpolyPolyEqZeroPred22 D.X
  finrankDef_12 : ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous n → (fun y => 𝒥 y * eval (z y) P) ∈ D.IsNormAbsExistsPred8
  law : ∀ γ ∈ Γ, ∀ y ∈ D.X, ∃ σ : ℂ, z (arithmeticAction γ y) = σ • z y ∧ 𝒥 (arithmeticAction γ y) * σ ^ n = D.detDef_26 (IsAbsPropPred2 D γ) y ^ p * 𝒥 y
section
variable (h : PolynomialRingsNs2078 D Γ p n 𝒥 z) {j : ℕ} {P : MvPolynomial κ ℂ}
include h
theorem PolynomialRingsNs2078.coeffSumDef_2 (hP : P.IsHomogeneous (n * j)) : CoreArithmeticStepNs2 D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P := by
  refine core_arithmetic_iff_lem_556.2 ⟨?_, fun γ a y m => ?_⟩
  · replace hP : P ∈ homogeneousSubmodule κ ℂ n ^ j := by
      rwa [← homogeneousSubmodule_one_pow, ← pow_mul, homogeneousSubmodule_one_pow]
    induction j generalizing P with
    | zero =>
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 (pow_zero (homogeneousSubmodule κ ℂ n) ▸ hP)
      exact core_arithmetic_mem_lem_1202 ((CoreArithmeticNs3660 D).algebraMap_mem c) fun y _ => by simp
    | succ j ih =>
      refine Submodule.mul_induction_on (C := fun P => (fun y => 𝒥 y ^ (j + 1) * eval (z y) P) ∈ D.IsNormAbsExistsPred8)
        (pow_succ (homogeneousSubmodule κ ℂ n) j ▸ hP) (fun a ha b hb => ?_) fun a b ha hb => ?_
      · exact core_arithmetic_mem_lem_1202 ((CoreArithmeticNs3660 D).mul_mem (ih ha) (h.finrankDef_12 b hb)) fun y _ => by simp only [map_mul, Pi.mul_apply]; ring
      · exact core_arithmetic_mem_lem_1202 ((CoreArithmeticNs3660 D).add_mem ha hb) fun y _ => by simp only [map_add, Pi.add_apply]; ring
  · obtain ⟨σ, e1, e2⟩ := h.law γ a y m
    rw [e1, polynomial_rings_eq_of_mvpoly_poly_lem_856 hP, pow_mul, pow_mul, ← mul_assoc, ← mul_pow, e2, mul_pow, mul_assoc]
theorem PolynomialRingsNs2078.tensorPower (hP : P.IsHomogeneous j) : CoreArithmeticStepNs2 D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P ^ n := by
  have := h.coeffSumDef_2 (P := P ^ n) (mul_comm j n ▸ hP.pow n)
  simpa only [_root_.map_pow] using this
theorem PolynomialRingsNs2078.nz (m : y ∈ D.X) {c : ℂ} (e : 𝒥 y ^ j * c ^ n = 0) : c = 0 := by
  exact pow_eq_zero_iff h.n0.ne' |>.1 ((mul_eq_zero.1 e).resolve_left (pow_ne_zero _ (h.ideal_zmod_eventually_lem y m)))
theorem PolynomialRingsNs2078.witt_subspace_prop_lem_2 (hf : D.ComplexAnalyticNs154 f) (hP : P.IsHomogeneous j) (e : ∀ y ∈ D.X, eval (z y) P ≠ 0 → f y = 0) :
    (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, eval (z y) P = 0 := by
  refine (h.ir _ _ hf (core_arithmetic_iff_lem_556.1 (h.tensorPower hP)).1.1 fun y m => ?_).imp_right fun a y m => h.nz m (a y m)
  by_cases c : eval (z y) P = 0
  · rw [c, zero_pow h.n0.ne', mul_zero, mul_zero]
  · rw [e y m c, zero_mul]
theorem PolynomialRingsNs2078.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : IsMvpolyPolyEqZeroPred22 D.X 1 z := by
  intro j j' P P' a b e
  refine (h.witt_subspace_prop_lem_2 (core_arithmetic_iff_lem_556.1 (h.tensorPower a)).1.1 b fun y m c => ?_).imp_left fun a y m => h.nz m (a y m)
  rw [(mul_eq_zero.1 ((map_mul _ _ _).symm.trans (e y m))).resolve_right c, zero_pow h.n0.ne', mul_zero]
theorem PolynomialRingsNs2078.matrix_linear_le_lem_2338 {e Δ Q : ℕ} {B : ℝ} (matrixDetMatrixDef_20 : ∀ j N (f : Fin N → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), (∀ i, CoreArithmeticStepNs2 D Γ 1 (p * j) (f i)) →
      LinearIndependent ℂ (fun i (y : D.X) => f i y) → N ≤ Δ * (j + 1) ^ e) {S : Set _} (s1 : ∀ y ∈ S, y ∈ D.X ∧ CoreArithmeticNs86 B (z y))
    (s2 : ∀ j ≤ Q, ∀ f, CoreArithmeticStepNs2 D Γ 1 (p * j) f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0) : CoreArithmeticNs3798 D.X 1 z e Δ Q B := by
  refine ⟨h.complex_analytic_eq_zero_of_mvpoly_poly_lem_12, fun j N P a b => ?_, S, fun y m => (s1 y m).1, fun y m => by simpa using (s1 y m).2.2, fun j l P a b y m =>
    h.nz m (s2 j l _ (h.tensorPower a) (fun y m => by rw [b y m, zero_pow h.n0.ne', mul_zero]) y m)⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.z0 _ mvpoly_poly_coeff_le_lem_62)
  have x := isHomogeneous_X_pow (R := ℂ) i (n * j - j)
  refine matrixDetMatrixDef_20 j N _ (fun t => h.coeffSumDef_2 (P := P t * X i ^ (n * j - j)) ?_) (Fintype.linearIndependent_iff.2 fun c hc => ?_)
  · simpa only [Nat.add_sub_cancel' (Nat.le_mul_of_pos_left j h.n0)] using IsHomogeneous.mul (a t) x
  refine Fintype.linearIndependent_iff.1 b c (funext fun y => ?_)
  rcases h.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 _ _ (∑ t, c t • P t) _ ((homogeneousSubmodule κ ℂ j).sum_mem fun t _ => Submodule.smul_mem _ _ (a t)) x
    fun y m => mul_left_cancel₀ (pow_ne_zero j (h.ideal_zmod_eventually_lem y m)) (by
      simpa [Finset.sum_mul, Finset.mul_sum, smul_eval, mul_assoc, mul_left_comm] using congrFun hc ⟨y, m⟩) with q | q
  · simpa [smul_eval] using q y y.2
  · exact absurd (by simpa using q _ mvpoly_poly_coeff_le_lem_62) (not_and_of_not_left _ hi)

theorem PolynomialRingsNs2078.gen [Fintype κ] {e Δ Q m ρ δ : ℕ} {B β β' : ℝ} (matrix_linear_le_lem_2338 : CoreArithmeticNs3798 D.X 1 z e Δ Q B) (constantZero : 0 ≤ B) (matrix_linear_eq_lem_4104 : 0 ≤ β)
    (hQ : n * (k + δ) + n * δ ≤ Q) {𝒟 : Fin m → MvPolynomial κ ℂ} (d1 : ∀ j, LinearRecurrenceNs128 β δ (𝒟 j)) (d0 : ∀ y ∈ D.X, ∃ j, eval (z y) (𝒟 j) ≠ 0)
    (hρ : (m + 1) * (Δ * (n * (k + δ) + 1) ^ e) ≤ ρ) (mvpoly_poly_eq_lem_1986 : n * β ≤ β') (polynomial_rings_eq_lem_4406 : ρ + ρ * (2 + (n * β + Q * B) + ρ) ≤ β')
    (matrix_linear_eq_zero_lem_412 : ∀ f g φ, CoreArithmeticStepNs2 D Γ 1 (p * k + p * δ) f → CoreArithmeticStepNs2 D Γ 1 (p * δ) g → (∃ y ∈ D.X, g y ≠ 0) → D.ComplexAnalyticNs154 φ →
      (∀ y ∈ D.X, f y = φ y * g y) → CoreArithmeticStepNs2 D Γ 1 (p * k) φ) :
    ∃ N ≤ ρ, ∃ ψ : IsPolynomialRingsEqPred490 D.n ℝ → Fin N → ℂ, (∀ t, CoreArithmeticStepNs2 D Γ 1 (p * k) (ψ · t)) ∧ (∀ f ∈ D.IsNormAbsExistsPred8, ∀ i (Q : MvPolynomial κ ℂ),
      Q.IsHomogeneous i → (∃ y ∈ D.X, eval (z y) Q ≠ 0) → (∀ j, ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + n * k) ∧ ∀ y ∈ D.X,
        eval (z y) Q ≠ 0 → f y / 𝒥 y ^ k * eval (z y) (𝒟 j) = eval (z y) R) → ∃ c, ∀ y ∈ D.X, f y = c ⬝ᵥ ψ y) ∧
      ∀ y ∈ D.X, ∀ b, CoreArithmeticNs86 b (z y) → CoreArithmeticNs86 (β' + n * (k + δ) * b) (Sum.elim (fun i => (𝒥 y * z y i ^ n) ^ k) (ψ y)) := by
  have e1 := fun j => (d1 j).pow n
  obtain ⟨N, n1, R, r1, r2, matrix_linear_le_lem_238⟩ := mvpoly_poly_log_height_le_lem_8 matrix_linear_le_lem_2338 constantZero (by positivity) hQ e1 hρ
  have matrixLinearDef_936 : ∀ y ∈ D.X, ∃ j, 𝒥 y ^ δ * eval (z y) (𝒟 j ^ n) ≠ 0 := fun y m => (d0 y m).imp fun j a c =>
    a (h.nz m (by rwa [_root_.map_pow] at c))
  choose ψ p1 p2 using fun t => mvpoly_poly_ne_zero_lem_320 (fun j => (core_arithmetic_iff_lem_556.1 (h.coeffSumDef_2 (e1 j).1)).1.1) (fun j => (core_arithmetic_iff_lem_556.1 (h.coeffSumDef_2 (r1 t j).1)).1.1) matrixLinearDef_936
    fun i j y m => by
      have := r2 t i j y m
      rw [map_sub, map_mul, map_mul] at this
      linear_combination 𝒥 y ^ (k + δ) * 𝒥 y ^ δ * this
  refine ⟨N, n1, fun y t => ψ t y, fun t => (matrixLinearDef_936 _ mvpoly_poly_coeff_le_lem_62).elim fun j a => matrix_linear_eq_zero_lem_412 _ _ _ (mul_add p k δ ▸ h.coeffSumDef_2 (r1 t j).1) (h.coeffSumDef_2 (e1 j).1)
    ⟨_, mvpoly_poly_coeff_le_lem_62, a⟩ (p1 t) (p2 t j), fun f polynomial_rings_iff_lem_218 i Q witt_subspace_eq_lem_336 ⟨y₀, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ core_arithmetic_exists_lem_1208 => ?_, fun y m b ⟨z0, l, convexMeasureDef_642, l1⟩ => ?_⟩
  · choose R' t1 t2 using core_arithmetic_exists_lem_1208
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.n0.ne'
    have matrix_linear_le_lem_2088 : ∀ j, (R' j * 𝒟 j ^ n).IsHomogeneous ((n + 1) * (k + δ)) := fun j => by
      convert (t1 j).mul ((d1 j).1.pow n) using 1
      rw [Nat.succ_eq_add_one]; ring
    have matrix_linear_lt_lem_352 : ∀ j, ∀ y ∈ D.X, f y * (𝒥 y ^ δ * eval (z y) (𝒟 j ^ (n + 1))) - 𝒥 y ^ (k + δ) * eval (z y) (R' j * 𝒟 j ^ n) = 0 := fun j =>
      (h.witt_subspace_prop_lem_2 ((CoreArithmeticNs3660 D).sub_mem ((CoreArithmeticNs3660 D).mul_mem polynomial_rings_iff_lem_218 (core_arithmetic_iff_lem_556.1 (h.coeffSumDef_2 (e1 j).1)).1) (core_arithmetic_iff_lem_556.1 (h.coeffSumDef_2 (matrix_linear_le_lem_2088 j))).1).1 witt_subspace_eq_lem_336 fun y m c => by
        have := pow_ne_zero k (h.ideal_zmod_eventually_lem y m)
        simp only [Pi.sub_apply, Pi.mul_apply, map_mul, _root_.map_pow, ← t2 j y m c, Nat.succ_eq_add_one]
        field_simp
        ring).resolve_right fun a => matrix_linear_ne_zero_lem_334 (a _ core_arithmetic_exists_lem_182)
    obtain ⟨c, hc⟩ := matrix_linear_le_lem_238 _ matrix_linear_le_lem_2088 fun i j y m => mul_left_cancel₀ (pow_ne_zero (k + δ) (h.ideal_zmod_eventually_lem y m)) (by
      rw [map_sub, map_mul _ _ (_ ^ n.succ), map_mul _ _ (_ ^ n.succ)]
      linear_combination eval (z y) (𝒟 i ^ (n + 1)) * matrix_linear_lt_lem_352 j y m - eval (z y) (𝒟 j ^ (n + 1)) * matrix_linear_lt_lem_352 i y m)
    refine ⟨c, fun y m => (matrixLinearDef_936 y m).elim fun j a => mul_right_cancel₀ a ((sub_eq_zero.1 (matrix_linear_lt_lem_352 j y m)).trans ?_)⟩
    rw [hc j y m, dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by rw [mul_left_comm, p2 t j y m, mul_assoc]
  · obtain ⟨j, a⟩ := matrixLinearDef_936 y m
    obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
    have ideal_zmod_eventually_lem := h.ideal_zmod_eventually_lem y m
    refine ⟨fun c => pow_ne_zero k (mul_ne_zero ideal_zmod_eventually_lem (pow_ne_zero n hi)) (congrFun c (.inl i)),
      l ^ (n * (k + δ)) * (𝒥 y ^ δ * eval (z y) (𝒟 j ^ n)) / 𝒥 y ^ (k + δ), div_ne_zero (mul_ne_zero (pow_ne_zero _ convexMeasureDef_642) a)
      (pow_ne_zero _ ideal_zmod_eventually_lem), ?_⟩
    rintro (i | t)
    · refine MatrixLinearNs852.mono (B := n * β + (n * δ : ℕ) * b + (n * k : ℕ) * b) ?_ (by push_cast; linarith)
      convert MatrixLinearNs852.mul ((e1 j).2 b (l • z y) l1) (MatrixLinearNs852.pow (l1 i) (n * k)) using 1
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_856 (e1 j).1, Sum.elim_inl]
      field_simp
      ring
    · refine MatrixLinearNs852.mono ?_ (show β' + (n * (k + δ) : ℕ) * b ≤ _ by push_cast; rfl)
      convert ((r1 t j).mono polynomial_rings_eq_lem_4406).2 b (l • z y) l1 using 1
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_856 (r1 t j).1, Sum.elim_inr, div_mul_eq_mul_div, mul_assoc, mul_comm _ (ψ t y), ← p2 t j y m]
      field_simp
end

theorem matrix_eq_lem_2122 (cn : IsDiffAbsExistsPred) (δ : matrixLinearDef_768 D.n) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : y ∈ D.X) :
    idealIdealDef D δ k f (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * idealIdealDef D (δ * γ) k f y := by
  rw [idealIdealDef, idealIdealDef, matrix_eq_lem_372, (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 h) m).2.1, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, mul_pow, mul_div_assoc', mul_comm (_ ^ k) (_ ^ k),
    mul_div_mul_left _ _ (pow_ne_zero k (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 h) m).1)]
theorem sum_le_lem_136 (cn : IsDiffAbsExistsPred) (L : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) (hf : CoreArithmeticStepNs2 D Γ 1 k f) (h : γ ∈ Γ) (m : y ∈ D.X) : idealIdealDef D γ k f y = f y := by
  rw [idealIdealDef, (core_arithmetic_iff_lem_556.1 hf).2 γ h y m, mul_div_cancel_left₀ _ (pow_ne_zero k (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 (L h)) m).1)]
theorem trace (cn : IsDiffAbsExistsPred) (h_step_hyp_5834 : IsTensorLiouvilleIffPred8) (L : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) (L' : Γ' ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) [Fintype (Γ ⧸ Γ'.subgroupOf Γ)] (hf : CoreArithmeticStepNs2 D Γ' 1 k f) :
    CoreArithmeticStepNs2 D Γ 1 k fun y => ∑ q : Γ ⧸ Γ'.subgroupOf Γ, idealIdealDef D (q.out⁻¹ : Γ) k f y := by
  refine core_arithmetic_iff_lem_556.2 ⟨artin_galois_lt_of_sum_lem _ fun q => ((h_step_hyp_5834 D).2.2 _ k f (polynomial_rings_eq_lem_90 (L (q.out⁻¹).2))).1 (core_arithmetic_iff_lem_556.1 hf).1, fun γ a y m => ?_⟩
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨γ, a⟩⁻¹ : Γ)) _ _ fun q => ?_
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (Γ'.subgroupOf Γ) ((⟨γ, a⟩⁻¹ : Γ) • q.out)
  rw [MulAction.Quotient.mk_smul_out] at e
  rw [matrix_eq_lem_2122 cn _ (L a) m, MulAction.toPerm_apply, e, smul_eq_mul, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
  congr 1
  have l := L (q.out⁻¹ * ⟨γ, a⟩).2
  have := (sum_le_lem_136 cn L' hf (h⁻¹).2 (polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 l) m)).symm.trans (matrix_eq_lem_2122 cn _ l m)
  exact (div_eq_iff (pow_ne_zero k (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 l) m).1)).2 (this.trans (mul_comm _ _))

theorem matrix_linear_eq_lem_3854 {P Q : ℕ → Prop} (a : MatrixLinearNs2372.ConvexMeasureNs412 P) (b : MatrixLinearNs2372.ConvexMeasureNs412 Q) : MatrixLinearNs2372.ConvexMeasureNs412 fun M => P M ∧ Q M := by
  obtain ⟨⟨m, m0, a⟩, m', m1, b⟩ := And.intro a b
  exact ⟨_, Nat.mul_pos m0 m1, fun M M0 d => ⟨a M M0 (dvd_of_mul_right_dvd d), b M M0 (dvd_of_mul_left_dvd d)⟩⟩
theorem matrix_linear_le_lem_2430 {g M N : ℕ} (n0 : 0 < N) : ∃ ι : MatrixLinearNs2372.MatrixLinearNs1568 g M → MatrixLinearNs2372.MatrixLinearNs1568 g (M * N), ∀ τ i, MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * N) τ (ι i) = MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i := by
  refine ⟨fun i a => ⟨i a * N, Nat.mul_lt_mul_of_pos_right (i a).2 n0⟩, fun τ i => congrArg (MatrixLinearNs2372.mvpolyPolyDef_720 τ) (funext fun a => ?_)⟩
  push_cast
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 n0.ne')
theorem polynomial_rings_ne_zero_lem_172 {x : κ → ℂ} {β β' : ℝ} (h : CoreArithmeticNs86 β x) (l : β ≤ β') : CoreArithmeticNs86 β' x := by
  exact ⟨h.1, h.2.imp fun _ a => ⟨a.1, fun i => MatrixLinearNs852.mono (a.2 i) l⟩⟩
theorem polynomial_rings_eq_lem_1414 (M p b n G c₁ matrix_linear_eq_lem_2250 cd cr cs matrix_linear_le_lem_368 : ℕ) : ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₀ a : ℕ, ∀ W, 2 ≤ W →
    W * (W + 6 * (M * (3 * W)) ^ 2) ^ matrix_linear_eq_lem_2250 ≤ W ^ a₁ ∧ W ^ cd * W ^ a₁ * p ^ n ≤ W ^ a₂ ∧ (W ^ a₂ + 2) ^ cr ≤ W ^ a₃ ∧
    W ^ a₃ + (b * (W + W ^ a₃) + b * W ^ a₃) ≤ W ^ a₄ ∧ (W + W ^ a₁ + p * W ^ a₄) ^ cs ≤ W ^ a₅ ∧
    ((W + W ^ a₅) ^ c₁ + 3 * W + 2) ^ matrix_linear_le_lem_368 ≤ W ^ a₆ ∧ (M * (3 * W)) ^ G ≤ W ^ a₇ ∧
    W ^ a₇ * W ^ a₃ + (W ^ a₂ + W ^ a₇ + W ^ a₆ + 2) ^ cr ≤ W ^ a₈ ∧ (W ^ a₃ + 1) * (W ^ a₂ * (b * (W + W ^ a₃) + 1) ^ n) ≤ W ^ a₉ ∧
    b * W ^ a₈ + (W ^ a₉ + W ^ a₉ * (2 + (b * W ^ a₈ + W ^ a₄ * W ^ a₆) + W ^ a₉)) ≤ W ^ a₀ ∧
    W ^ a₉ + (W ^ a₁ + W ^ a₁ * (W ^ a₀ + b * (W + W ^ a₃) * (W ^ c₁ + 3 * W + 2) ^ matrix_linear_le_lem_368 + W * W ^ c₁)) ≤ W ^ a := by
  obtain ⟨a₁, p1⟩ : PolynomialRingsNs1260 fun W => W * (W + 6 * (M * (3 * W)) ^ 2) ^ matrix_linear_eq_lem_2250 := by
    repeat' with_reducible first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  obtain ⟨a₂, p2⟩ : PolynomialRingsNs1260 fun W => W ^ cd * W ^ a₁ * p ^ n := by
    repeat' with_reducible first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  obtain ⟨a₃, core_arithmetic_ne_zero_lem_70⟩ : PolynomialRingsNs1260 fun W => (W ^ a₂ + 2) ^ cr := by
    repeat' with_reducible first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  obtain ⟨a₄, matrix_linear_le_lem_512⟩ : PolynomialRingsNs1260 fun W => W ^ a₃ + (b * (W + W ^ a₃) + b * W ^ a₃) := by
    repeat' with_reducible first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  obtain ⟨a₅, core_arithmetic_iff_lem_736⟩ : PolynomialRingsNs1260 fun W => (W + W ^ a₁ + p * W ^ a₄) ^ cs := by
    repeat' with_reducible first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  obtain ⟨a₆, matrix_linear_eq_lem_10522⟩ : PolynomialRingsNs1260 fun W => ((W + W ^ a₅) ^ c₁ + 3 * W + 2) ^ matrix_linear_le_lem_368 := by
    repeat' with_reducible first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  obtain ⟨a₇, val_fld_5902⟩ : PolynomialRingsNs1260 fun W => (M * (3 * W)) ^ G := by
    repeat' with_reducible first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  obtain ⟨a₈, core_arithmetic_le_lem_5828⟩ : PolynomialRingsNs1260 fun W => W ^ a₇ * W ^ a₃ + (W ^ a₂ + W ^ a₇ + W ^ a₆ + 2) ^ cr := by
    repeat' with_reducible first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  obtain ⟨a₉, h_eq_hyp_2622⟩ : PolynomialRingsNs1260 fun W => (W ^ a₃ + 1) * (W ^ a₂ * (b * (W + W ^ a₃) + 1) ^ n) := by
    repeat' with_reducible first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  obtain ⟨a₀, p0⟩ : PolynomialRingsNs1260 fun W => b * W ^ a₈ + (W ^ a₉ + W ^ a₉ * (2 + (b * W ^ a₈ + W ^ a₄ * W ^ a₆) + W ^ a₉)) := by
    repeat' with_reducible first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  obtain ⟨a, p⟩ : PolynomialRingsNs1260 fun W => W ^ a₉ + (W ^ a₁ + W ^ a₁ * (W ^ a₀ + b * (W + W ^ a₃) * (W ^ c₁ + 3 * W + 2) ^ matrix_linear_le_lem_368 + W * W ^ c₁)) := by
    repeat' with_reducible first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, fun W h => ⟨p1 W h, p2 W h, core_arithmetic_ne_zero_lem_70 W h, matrix_linear_le_lem_512 W h, core_arithmetic_iff_lem_736 W h, matrix_linear_eq_lem_10522 W h, val_fld_5902 W h, core_arithmetic_le_lem_5828 W h, h_eq_hyp_2622 W h, p0 W h, p W h⟩⟩

theorem ideal_prime_eq_zero_lem (cn : IsDiffAbsExistsPred) (h_step_hyp_5834 : IsTensorLiouvilleIffPred8) {Y N : ℕ} (L : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) (L' : ConvexMeasureCellNs8 D Γ' Y) {ψ : IsPolynomialRingsEqPred490 D.n ℝ → Fin N → ℂ}
    (h1 : ∀ t, CoreArithmeticStepNs2 D Γ' 1 (p * k) (ψ · t)) (h2 : ∀ f, CoreArithmeticStepNs2 D Γ 1 (p * k) f → ∃ c, ∀ y ∈ D.X, f y = c ⬝ᵥ ψ y) :
    ∃ φ : IsPolynomialRingsEqPred490 D.n ℝ → Fin N → ℂ, Span D D.X (CoreArithmeticStepNs2 D Γ 1 (p * k)) φ ∧ ∀ y ∈ D.X, ∀ β β' : ℝ, 0 ≤ β + k * β' → z y ≠ 0 →
      (∀ γ ∈ Γ, z (arithmeticAction γ y) ≠ 0 ∧ CoreArithmeticNs86 β (Sum.elim (fun i => z (arithmeticAction γ y) i ^ k) (ψ (arithmeticAction γ y))) ∧
        CoreArithmeticNs86 β' (Sum.elim (z (arithmeticAction γ y)) (D.detDef_26 (IsAbsPropPred2 D γ) y ^ p • z y))) → CoreArithmeticNs86 (Y + Y * (β + k * β')) (Sum.elim (fun i => z y i ^ k) (φ y)) := by
  have _ : Fintype (Γ ⧸ Γ'.subgroupOf Γ) := Subgroup.fintypeOfIndexNeZero (mt (Subgroup.relIndex_eq_zero_of_le_right L) L'.2.1.ne')
  have c1 : (Fintype.card (Γ ⧸ Γ'.subgroupOf Γ) : ℝ) ≤ Y := Nat.cast_le.2 (Nat.card_eq_fintype_card.ge.trans
    ((Subgroup.relIndex_le_of_le_right L L'.2.1.ne').trans L'.2.2))
  refine ⟨fun y t => ∑ q : Γ ⧸ Γ'.subgroupOf Γ, idealIdealDef D (q.out⁻¹ : Γ) (p * k) (ψ · t) y, ⟨fun t => trace cn h_step_hyp_5834 L L'.1 (h1 t),
    fun f hf => ?_⟩, fun y m β β' matrix_linear_eq_lem_4104 z0 h => ?_⟩
  · obtain ⟨c, hc⟩ := h2 f hf
    refine ⟨(Fintype.card (Γ ⧸ Γ'.subgroupOf Γ) : ℂ)⁻¹ • c, fun y m => ?_⟩
    rw [smul_dotProduct, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const]
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← sum_le_lem_136 cn L hf (q.out⁻¹).2 m, idealIdealDef, hc _ (polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 (L (q.out⁻¹).2)) m), dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => mul_div_assoc _ _ _
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
    have := card_sum_prop_lem (fun e => pow_ne_zero k hi (congrFun e i)) fun q : Γ ⧸ Γ'.subgroupOf Γ => matrix_linear_eq_lem_2064 z0 (h _ (q.out⁻¹).2).1
      (pow_ne_zero p (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 (L (q.out⁻¹).2)) m).1) k (h _ (q.out⁻¹).2).2.1 (h _ (q.out⁻¹).2).2.2
    refine polynomial_rings_ne_zero_lem_172 ?_ (add_le_add c1 (mul_le_mul_of_nonneg_right c1 matrix_linear_eq_lem_4104))
    simpa only [Finset.sum_fn, idealIdealDef, pow_mul] using this

theorem convexMeasureDef_26 (lv : MatrixLinearNs2372.IsMatrixLinearExistsPred50) (a2 : MatrixLinearNs2372.MatrixLinearNs2) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (cn : IsDiffAbsExistsPred) (h_step_hyp_5834 : IsTensorLiouvilleIffPred8) (mu : CoreArithmeticNs3740.IsArtinGaloisIffPred26) (mvpolyPolyDef_720 : CoreArithmeticNs3740.IsDetExistsPred2) (up : CoreArithmeticNs3740.IsMatrixLinearExistsPred414) (norm_iff_lem_82 : CoreArithmeticNs3740.MvpolyPolyTotDegStruct32)
    (matrix_linear_le_lem_1054 : U.IsPolynomialRingsLtPred152) (matrixDetMatrixDef_20 : CoreArithmeticNs3740.IsCardExistsPred108) (matrix_linear_eq_zero_lem_412 : CoreArithmeticNs3740.IsMatrixLinearExistsPred346) (core_arithmetic_eq_lem_9302 : CoreArithmeticNs3740.IsMatrixLinearEqZeroPred4) : U.IsMatrixLinearExistsPred270 := by
  intro g
  obtain ⟨M₀, m0, H⟩ := matrix_linear_eq_lem_3854 (matrix_linear_eq_lem_3854 (lv g) (mu g)) (matrix_linear_eq_lem_3854 (mvpolyPolyDef_720 g) (matrix_linear_eq_lem_3854 (norm_iff_lem_82 g) (matrix_linear_le_lem_1054 g)))
  refine ⟨M₀, m0, fun M M0 val_iff_lem_160 D₀ n q p b c₁ s₀ g₀ matrix_linear_eq_lem_4104 p0 coreArithmeticDef_2492 => ?_⟩
  obtain ⟨⟨-, -, mu⟩, ⟨matrix_linear_le_lem_368, mvpolyPolyDef_720⟩, norm_iff_lem_82, matrix_linear_le_lem_1054⟩ := H M M0 val_iff_lem_160
  choose mvpoly_poly_coeff_le_lem_92 h_cont_hyp_104 using artin_galois_eq_lem_8180
  obtain ⟨cr, hr⟩ := (Set.finite_range fun e : Fin (n + 1) => mvpoly_poly_coeff_le_lem_92 e).bddAbove
  obtain ⟨⟨matrix_linear_eq_lem_2250, up⟩, ⟨cd, matrixDetMatrixDef_20⟩, cs, core_arithmetic_eq_lem_9302⟩ := And.intro (up n g q) (And.intro (matrixDetMatrixDef_20 D₀ s₀ n) (core_arithmetic_eq_lem_9302 n))
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₀, a, pb⟩ := polynomial_rings_eq_lem_1414 M p (2 * b) n (Fintype.card (MatrixLinearNs2372.artinGaloisDef_1040 g)) c₁ matrix_linear_eq_lem_2250 cd cr cs matrix_linear_le_lem_368
  refine ⟨a, fun D ι r τ B 𝒥 Γ d k s hn complexAnalyticDef_134 IsNormLePred22 t L h_le_hyp_2858 sp fr => ?_⟩
  have d0 : 0 < 3 * d := by have := sp.1; omega
  obtain ⟨⟨⟨𝒯, lv⟩, -, mu'⟩, -⟩ := H (M * (3 * d)) (Nat.mul_pos M0 d0) (val_iff_lem_160.mul_right _)
  obtain ⟨matrix_linear_le_lem_1054, so'⟩ := matrix_linear_le_lem_1054 D r τ B q p b 𝒥 Γ B d matrix_linear_eq_lem_4104 p0 s IsNormLePred22 t coreArithmeticDef_2492 L sp
  obtain ⟨Γ₁, L₁, u⟩ := up D 1 r τ B hn s complexAnalyticDef_134.2.2.2.2.1 IsNormLePred22 rfl (6 * (M * (3 * d)) ^ 2) (by positivity)
  obtain ⟨j, hj⟩ := matrix_linear_le_lem_2430 (g := g) (M := M) d0
  obtain ⟨_, _, -, -, sg⟩ := IsNormLePred22.cen
  obtain ⟨C, C0, norm_sum_eq_lem_28⟩ := t.norm_integral_eq_of_measurable_lem
  have eq := t.eqv
  rw [J.val_lt_lem_18] at sg norm_sum_eq_lem_28 eq
  have h : PolynomialRingsNs2078 D (Γ ⊓ Γ₁) p (2 * b) 𝒥 fun y => MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * (3 * d)) (τ y) := ⟨by omega, fun y m e =>
      (mul_pos C0 (pow_pos (sg y m).1.2.det_pos b)).ne (by rw [← norm_sum_eq_lem_28 y m, e]; simp), fun y m => (matrix_linear_le_lem_1054 y m).elim fun _ a => a.2.2.1,
    (Set.sep_eq_self_iff_mem_true.2 fun _ _ => matrix_linear_mem_lem_2534 : D.submoduleAbsDef ⊤ D.y₀ = D.X) ▸
      (core_arithmetic_le_lem_6338 D ⊤ _ ⟨mvpoly_poly_coeff_le_lem_62, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩).2.2.2.2.2.2.2.1,
    (norm_iff_lem_82 D r τ B q p b 𝒥 s IsNormLePred22 t).1 _ d0, fun γ a y m => by
      obtain ⟨δ, d1, d2⟩ := u γ a.2
      have cg : ∀ N c : ℕ, 6 * (M * (3 * d)) ^ 2 = N * c → MatrixLinearNs2372.TensorLiouvilleNs68 N δ.1 1 := fun N c e i j =>
        (Int.natCast_dvd_natCast.2 ⟨c, e⟩).trans (d1 i j)
      obtain ⟨σ, -, e⟩ := ((a2 _ _ _ lv).1 δ).1 (mu' δ (cg _ 3 (by ring))) _ (sg y m).1
      refine ⟨σ, by rw [d2 y m, e], ?_⟩
      rw [coreArithmeticDef_2492 δ σ _ (sg y m).1 (mu δ (cg _ (27 * d ^ 2) (by ring))) (funext fun i => by
        rw [← hj, e, Pi.smul_apply, hj, Pi.smul_apply])]
      exact eq γ (L.1 a.1) δ (cg _ (2 * (M * (3 * d)) ^ 2) (by ring)) (by simp) d2 y m⟩
  have hz : ∀ T y, IsMultiplicativeSpectrumPoint D T y → absMeasurableDef D τ M b 𝒥 y ≠ 0 ∧ CoreArithmeticNs86 ((((B + T + 2) ^ c₁ + 3 * d + 2) ^ matrix_linear_le_lem_368 : ℕ)) (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * (3 * d)) (τ y)) :=
    fun T y x => by
    obtain ⟨n0, w, polynomial_rings_lt_lem_158, abelianHeightsDef_260⟩ := fr 1 (one_mem _) T y x
    rw [CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248] at n0 abelianHeightsDef_260
    have n1 : absMeasurableDef D τ M b 𝒥 y ≠ 0 := fun z => n0 (by rw [z, smul_zero]; exact Sum.elim_zero_zero)
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := IsAlgClosed.exists_pow_nat_eq (w * 𝒥 y) h.n0
    refine ⟨n1, ?_⟩
    have := (mvpolyPolyDef_720 _ (sg y x.1.1).1 _ (3 * d) (by positivity) d0 ⟨fun z => n1 (funext fun i => by simp [absMeasurableDef, z, matrix_linear_eq_lem_4104.ne']), v,
      fun z => mul_ne_zero polynomial_rings_lt_lem_158 (h.ideal_zmod_eventually_lem y x.1.1) (by rw [← core_arithmetic_eq_lem_15176, z, zero_pow h.n0.ne']), fun i => polynomial_rings_prop_of_mvpoly_poly_lem_1076 (β := (B + T + 2) ^ c₁)
        (by rw [mul_pow, core_arithmetic_eq_lem_15176, mul_assoc]; exact abelianHeightsDef_260 (.inl i)) h.n0 (by positivity)⟩).1
    exact_mod_cast this
  have MatrixLinearSizeNs : ∀ y i, absMeasurableDef D τ M b 𝒥 y i = 𝒥 y * MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * (3 * d)) (τ y) (j i) ^ (2 * b) := fun y i => by rw [hj, absMeasurableDef]
  have h_eq_hyp_3782 : Fintype.card (MatrixLinearNs2372.MatrixLinearNs1568 g (M * (3 * d))) = (M * (3 * d)) ^ Fintype.card (MatrixLinearNs2372.artinGaloisDef_1040 g) := by rw [Fintype.card_fun, Fintype.card_fin]
  unfold MatrixLinearNs70 at fr
  unfold PolynomialRingsNs852
  rw [J.val_lt_lem_18]
  generalize absMeasurableDef D τ M b 𝒥 = θ at hz MatrixLinearSizeNs fr ⊢
  obtain ⟨z, e⟩ : ∃ z : IsPolynomialRingsEqPred490 D.n ℝ → _, ∀ y, MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * (3 * d)) (τ y) = z y := ⟨_, fun _ => rfl⟩
  simp only [e] at h hz MatrixLinearSizeNs matrix_linear_le_lem_1054 so'
  obtain ⟨W, hW⟩ : ∃ W, W = B + k + 2 := ⟨_, rfl⟩
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, matrix_linear_eq_lem_10522, val_fld_5902, core_arithmetic_le_lem_5828, h_eq_hyp_2622, h_eq_hyp_1038, p11⟩ := pb W (by omega)
  have en : deriv_eq_zero_lem D ≤ n := ((Nat.div_le_self _ _).trans (rank_le_width _)).trans hn
  have hc : mvpoly_poly_coeff_le_lem_92 (deriv_eq_zero_lem D) ≤ cr := hr ⟨⟨_, Nat.lt_succ_of_le en⟩, rfl⟩
  have matrixLinearDef_622 : d ≤ W := by omega
  have L₂ : ConvexMeasureCellNs8 D (Γ ⊓ Γ₁) (W ^ a₁) := ⟨inf_le_left.trans L.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero L.2.1.ne' L₁.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (le_trans (Nat.mul_le_mul (L.2.2.trans (by omega)) (L₁.2.2.trans (Nat.pow_le_pow_left (by
      have : 6 * (M * (3 * d)) ^ 2 ≤ 6 * (M * (3 * W)) ^ 2 := by gcongr
      omega) _))) p1)⟩
  have matrix_linear_le_lem_2338 : ∀ Q ≤ W ^ a₄, CoreArithmeticNs3798 D.X 1 z (deriv_eq_zero_lem D) (W ^ a₂) Q (W ^ a₆ : ℕ) := fun Q hQ => h.matrix_linear_le_lem_2338 (S := {y | IsMultiplicativeSpectrumPoint D (W ^ a₅) y})
    (fun j N f f1 f2 => (matrixDetMatrixDef_20 D ι B _ _ _ N f s hn complexAnalyticDef_134 L₂ f1 f2).trans (le_trans (by
      rw [mul_assoc _ (p ^ n)]
      refine Nat.mul_le_mul (by gcongr; omega) ((Nat.pow_le_pow_left (show _ ≤ p * (j + 1) by rw [mul_add]; omega) _).trans ?_)
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p0 en)) (Nat.mul_le_mul_right _ p2)))
    (fun y x => ⟨x.1.1, polynomial_rings_ne_zero_lem_172 (hz _ y x).2 (Nat.cast_le.2 (le_trans (by
      have : B + W ^ a₅ + 2 ≤ W + W ^ a₅ := by omega
      gcongr) matrix_linear_eq_lem_10522))⟩)
    fun j l f f1 f2 => core_arithmetic_eq_lem_9302 D B hn s complexAnalyticDef_134.2.2.2.2.1 _ _ _ f L₂ f1 fun y x => f2 y (MatrixLinearNs1676.MatrixLinearNs2072.abelian_heights_le_lem_1046 x (le_trans
      (Nat.pow_le_pow_left (by have := Nat.mul_le_mul_left p (l.trans hQ); omega) _) core_arithmetic_iff_lem_736))
  have matrix_linear_ne_zero_lem_334 := (Nat.pow_le_pow_right (by omega) hc).trans core_arithmetic_ne_zero_lem_70
  obtain ⟨δ, m, 𝒟, e1, e2, matrix_linear_eq_lem_9940⟩ := h_cont_hyp_104 (deriv_eq_zero_lem D) _ _ D.X z _ _ (Nat.cast_nonneg _) (matrix_linear_le_lem_2338 _ (by omega)) matrix_linear_le_lem_1054
  have h_step_hyp_59176 : δ ≤ W ^ a₃ := by omega
  have core_arithmetic_exists_lem_766 : k ≤ W := by omega
  have h_mem_hyp_2270 : Fintype.card (MatrixLinearNs2372.MatrixLinearNs1568 g (M * (3 * d))) ≤ W ^ a₇ := h_eq_hyp_3782 ▸ le_trans (by gcongr) val_fld_5902
  obtain ⟨N, n1, ψ, r1, r2, matrix_linear_le_lem_238⟩ := h.gen (k := k) (ρ := W ^ a₉) (β := (W ^ a₈ : ℕ)) (β' := (W ^ a₀ : ℕ)) (matrix_linear_le_lem_2338 _ le_rfl) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (le_trans (by gcongr) ((Nat.le_add_left _ _).trans matrix_linear_le_lem_512)) (fun j => (card_eq_of_coeff_lem (matrix_linear_eq_lem_9940 j).1 (matrix_linear_eq_lem_9940 j).2.1).mono (by
      have := le_trans (Nat.add_le_add (Nat.mul_le_mul h_mem_hyp_2270 h_step_hyp_59176) ((Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_left h_mem_hyp_2270 _) _) _) _).trans (Nat.pow_le_pow_right (by omega) hc))) core_arithmetic_le_lem_5828
      exact_mod_cast this)) e2
    (le_trans (by gcongr <;> omega) h_eq_hyp_2622) (by exact_mod_cast (Nat.le_add_right _ _).trans h_eq_hyp_1038)
    (by exact_mod_cast (Nat.le_add_left _ _).trans h_eq_hyp_1038) fun f g φ => matrix_linear_eq_zero_lem_412 D _ _ _ _ f g φ s (J.matrix_linear_mem_of_mvpoly_poly_lem_134 g₀ complexAnalyticDef_134) L₂
  obtain ⟨φ, f1, f2⟩ := ideal_prime_eq_zero_lem (z := θ) cn h_step_hyp_5834 L.1 L₂ r1 fun f hf => by
    obtain ⟨core_arithmetic_le_lem_4728, i, P, Q, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_5312⟩ := so' k f hf
    exact r2 f (core_arithmetic_iff_lem_556.1 hf).1 i Q core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 fun j => (matrix_linear_eq_lem_9940 j).2.2 _ _ i P Q core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312
  refine ⟨N, hW ▸ n1.trans ((Nat.le_add_right _ _).trans p11), φ, f1, fun T y _ x => polynomial_rings_ne_zero_lem_172 (f2 y x.1.1 _ _ (by positivity)
    (hz T y x).1 fun γ a => ⟨(hz T _ (matrix_linear_eq_lem_7406 (L.1 a) x)).1, ?_, fr γ a T y x⟩) (show ((W ^ a₁ : ℕ) + (W ^ a₁ : ℕ) * ((W ^ a₀ : ℕ) +
      (2 * b : ℕ) * (k + δ) * (((B + T + 2) ^ c₁ + 3 * d + 2) ^ matrix_linear_le_lem_368 : ℕ) + k * (B + T + 2) ^ c₁) : ℝ) ≤ _ from ?_)⟩
  · have x' := matrix_linear_eq_lem_7406 (L.1 a) x
    obtain ⟨-, w, polynomial_rings_lt_lem_158, abelianHeightsDef_260⟩ := matrix_linear_le_lem_238 _ x'.1.1 _ (hz T _ x').2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hz T _ x').1
    refine ⟨fun e => pow_ne_zero k hi (congrFun e (.inl i)), w, polynomial_rings_lt_lem_158, ?_⟩
    rintro (i | i)
    exacts [by rw [Sum.elim_inl, MatrixLinearSizeNs]; exact abelianHeightsDef_260 (.inl (j i)), abelianHeightsDef_260 (.inr i)]
  · have PolynomialRingsNs1990 : W ≤ B + T + k + 2 := by omega
    have MatrixLinearNs1474 : B + T + 2 ≤ B + T + k + 2 := by omega
    have AbelianHeightsNs94 := matrixLinearDef_622.trans PolynomialRingsNs1990
    have CoreArithmeticNs3086 := core_arithmetic_exists_lem_766.trans PolynomialRingsNs1990
    have MatrixLinearNs848 := h_step_hyp_59176.trans (Nat.pow_le_pow_left PolynomialRingsNs1990 a₃)
    exact_mod_cast le_trans (by gcongr)     ((Nat.le_add_left _ _).trans (pb (B + T + k + 2) (by omega)).2.2.2.2.2.2.2.2.2.2)

end PureShimura.CoreArithmeticNs3740.MatrixLinearNs2322
