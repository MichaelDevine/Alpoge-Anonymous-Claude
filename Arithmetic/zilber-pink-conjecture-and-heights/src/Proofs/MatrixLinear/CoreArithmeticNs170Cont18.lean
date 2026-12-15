import Proofs.MatrixLinear.MatrixLinearNs1676CombinatoricsGraph26
import Proofs.MatrixLinear.AMatrixLinearEventually
import Proofs.MatrixLinear.MatrixLinearNs2072MatrixLinearIff
import Proofs.MatrixLinear.CoreArithmeticNs170AbelianHeightsNs314

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs170
open Matrix Finset NormedSpace Filter Topology
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 IsPolynomialRingsNeZeroPred CoreArithmeticNs4008 Pair IsMatrixMatrixExistsPred24 MatrixLinearReductionNs IsMatrixPrimeNormExistsPred4 WittSubspaceNs304)
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8 matrixMatrixDef_106 MatrixLinearNs974 ArtinGaloisNs2300 IsMatrixLinearExistsPred494)
open CoreArithmeticNs3740.A
variable {D : PolynomialRingsNs280} {m : ℕ} {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a : CoreArithmeticNs1920 m ℚ} {z A B : CoreArithmeticNs1920 m ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {e : Fin 2 → CoreArithmeticNs1920 m ℚ}
  {g h : CoreArithmeticNs1920 D.n ℝ} {x y : IsPolynomialRingsEqPred490 D.n ℝ}

variable (ρ) in
def contDef_18 : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] CoreArithmeticNs1920 m ℝ := Fintype.linearCombination ℝ fun k => artin_galois_iff_lem_86 (ρ k)
theorem complex_analytic_eq_lem_734 : combinatoricsGraphDef_26 ρ x = contDef_18 ρ x := rfl
theorem sum_eq_lem_954 (c : CoreArithmeticNs1920 m ℚ) : artin_galois_iff_lem_86 c = matrixDef_730 c := rfl
theorem sum_eq_lem_2360 (x : IsPolynomialRingsEqPred490 D.n ℚ) : artin_galois_iff_lem_86 (∑ k, x k • ρ k) = combinatoricsGraphDef_26 ρ (matrix_linear_prop_of_prime_lem_26 x) :=
  (map_sum matrixDef_730 _ _).trans (sum_congr rfl fun _ _ => (map_smul matrixDef_730 _ _).trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm)
theorem submodule_mem_lem_64 (k : Fin D.n) : combinatoricsGraphDef_26 ρ (Pi.single k 1) = artin_galois_iff_lem_86 (ρ k) := by simp [complex_analytic_eq_lem_734, contDef_18]
theorem matrix_linear_mem_of_submodule_lem_108 {W : Submodule ℝ (CoreArithmeticNs1920 m ℝ)} (h : ∀ k, artin_galois_iff_lem_86 (ρ k) ∈ W) (x) : combinatoricsGraphDef_26 ρ x ∈ W := sum_mem fun k _ => W.smul_mem _ (h k)
theorem core_arithmetic_eq_lem_198 : Lift ρ ψ a 1 1 := ⟨by simp, by simp, by simp⟩
theorem matrix_linear_eq_lem_102 (u : Lift ρ ψ a g A) (v : Lift ρ ψ a h B) : Lift ρ ψ a (g * h) (A * B) :=
  ⟨by rw [transpose_mul, mul_assoc Bᵀ, mul_assoc Bᵀ, ← mul_assoc _ A, u.1, ← mul_assoc, v.1], Commute.mul_left u.2.1 v.2.1,
    fun x => by rw [mul_assoc, v.2.2, ← mul_assoc, u.2.2, mulVec_mulVec, mul_assoc]⟩
theorem linear_recurrence_eq_of_matrix_lem_16 {R : Type} [CommRing R] {c α b : CoreArithmeticNs1920 m R} (h : c * α = α * c) (k : b ∈ Algebra.adjoin R {α}) : c * b = b * c :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute k h
theorem linear_recurrence_le_lem_38 {S : Set (CoreArithmeticNs1920 D.n ℝ)} (c : IsPreconnected S) (l : S ⊆ CoreArithmeticNs4008 D) (o : 1 ∈ S) {O : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (hO : O ∈ 𝓝 0)
    {P : CoreArithmeticNs1920 D.n ℝ → Prop} (k : ∀ g ∈ S, ∀ x ∈ O, exp (ad D.L ℝ x) * g ∈ S → (P g ↔ P (exp (ad D.L ℝ x) * g))) (p : P 1) :
    ∀ g ∈ S, P g := fun g u => (c.induction₂ (fun g h => P g ↔ P h) (fun g u => by
  have i := (closed_abs_eq_lem_4 (l u)).1.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((Continuous.tendsto' (f := (· * g⁻¹))
    (continuous_id.mul continuous_const) g 1 (mul_nonsing_inv g i)).eventually (sum_ne_zero_of_abs_lem hO))] with h v w
  obtain ⟨x, a, b⟩ := w (closed_abs_eq_lem_4 (matrix_linear_mem_lem_2124 (l v) (matrix_eventually_lem (l u)))).1
  obtain rfl : h = exp (ad D.L ℝ x) * g := by rw [b, nonsing_inv_mul_cancel_right _ _ i]
  exact k g u x a v) (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) o u).1 p

variable (p : Pair D m ρ ψ a z t e)
include p
theorem sum_eq_lem_454 (x y : IsPolynomialRingsEqPred490 D.n ℝ) : combinatoricsGraphDef_26 ρ (ad D.L ℝ x *ᵥ y) = combinatoricsGraphDef_26 ρ x * combinatoricsGraphDef_26 ρ y - combinatoricsGraphDef_26 ρ y * combinatoricsGraphDef_26 ρ x := by
  have h : ∀ i j, artin_galois_iff_lem_86 (ρ i) * artin_galois_iff_lem_86 (ρ j) - artin_galois_iff_lem_86 (ρ j) * artin_galois_iff_lem_86 (ρ i) = ∑ k, (D.L.c i k j : ℝ) • artin_galois_iff_lem_86 (ρ k) := fun i j => by
    simpa only [sum_eq_lem_954, map_sub, map_mul, map_sum, Int.cast_smul_eq_zsmul, map_zsmul] using congrArg matrixDef_730 (p.lie i j).1
  simp only [combinatoricsGraphDef_26, sum_mul_sum, smul_mul_smul_comm]
  rw [sum_comm (f := fun i j => (y i * x j) • _)]
  simp only [← sum_sub_distrib, mul_comm (y _), ← smul_sub, h, smul_sum, smul_smul, ad, mulVec, dotProduct, Matrix.sum_apply,
    sum_mul, sum_smul]
  refine (sum_congr rfl fun k _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun i _ => sum_comm.trans
    (sum_congr rfl fun j _ => sum_congr rfl fun k _ => congrArg (· • _) (mul_right_comm _ _ _))))
theorem abs_eq_zero_lem_74 : ∀ s ∈ insert a (Set.range ρ), sᵀ * ψ + ψ * s = 0 := by
  rintro _ (rfl | ⟨k, rfl⟩)
  exacts [p.cm.2.2.1, (p.lie k k).2.1]
theorem matrix_linear_eq_lem_2466 : (artin_galois_iff_lem_86 a)ᵀ * artin_galois_iff_lem_86 ψ = -(artin_galois_iff_lem_86 ψ * artin_galois_iff_lem_86 a) := eq_neg_of_add_eq_zero_left (by
  simpa only [map_add, map_mul, map_zero, submodule_mem_lem_234, sum_eq_lem_954] using congrArg matrixDef_730 p.cm.2.2.1)
theorem artin_galois_eq_zero_lem_764 (x : IsPolynomialRingsEqPred490 D.n ℝ) : (combinatoricsGraphDef_26 ρ x)ᵀ * artin_galois_iff_lem_86 ψ = -(artin_galois_iff_lem_86 ψ * combinatoricsGraphDef_26 ρ x) := by
  simp only [combinatoricsGraphDef_26, transpose_sum, transpose_smul, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← sum_neg_distrib, ← smul_neg]
  exact sum_congr rfl fun k _ => congrArg _ (eq_neg_of_add_eq_zero_left (by
    simpa only [map_add, map_mul, map_zero, submodule_mem_lem_234, sum_eq_lem_954] using congrArg matrixDef_730 (p.lie k k).2.1))
theorem matrix_linear_eq_lem_3282 (x : IsPolynomialRingsEqPred490 D.n ℝ) : Commute (combinatoricsGraphDef_26 ρ x) (artin_galois_iff_lem_86 a) := Commute.sum_left _ _ _ fun k _ => Commute.smul_left
  (Commute.map (p.lie k k).2.2.symm matrixDef_730) _
theorem det_abs_eq_lem_10 : IsUnit (artin_galois_iff_lem_86 ψ) := ((isUnit_iff_isUnit_det ψ).2 p.cm.2.1.isUnit).map matrixDef_730
theorem det_abs_eq_lem_8 (u : Lift ρ ψ a g A) : A⁻¹ * A = 1 ∧ A * A⁻¹ = 1 ∧ |A⁻¹.det| = 1 := by
  have d := congrArg det u.1
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ ((isUnit_iff_isUnit_det _).1 (det_abs_eq_lem_10 p)).ne_zero] at d
  have i := (left_ne_zero_of_mul_eq_one d).isUnit
  exact ⟨nonsing_inv_mul A i, mul_nonsing_inv A i, by rcases mul_self_eq_one_iff.1 d with h | h <;> simp [h]⟩
theorem matrix_linear_eq_lem_7920 {c : CoreArithmeticNs1920 m ℝ} (u : Commute c (artin_galois_iff_lem_86 a)) (v : Commute c (combinatoricsGraphDef_26 ρ y)) : Commute c (matrixDef_326 ρ z y) :=
  (v.smul_right _).add_right (linear_recurrence_eq_of_matrix_lem_16 u p.cm.2.2.2.2.2.1)
theorem matrix_linear_eq_lem_866 (u : Lift ρ ψ a g A) (y : IsPolynomialRingsEqPred490 D.n ℝ) : A * matrixDef_326 ρ z y = matrixDef_326 ρ z (g *ᵥ y) * A := by
  simp only [matrixDef_326, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, u.2.2, linear_recurrence_eq_of_matrix_lem_16 u.2.1 p.cm.2.2.2.2.2.1]
theorem matrix_linear_eq_lem_616 (x : IsPolynomialRingsEqPred490 D.n ℝ) : Lift ρ ψ a (exp (ad D.L ℝ x)) (exp (combinatoricsGraphDef_26 ρ x)) := by
  have i := L.core_arithmetic_eq_lem_19690 (combinatoricsGraphDef_26 ρ x)
  refine ⟨?_, (matrix_linear_eq_lem_3282 p x).exp_left, fun v => ?_⟩
  · rw [← exp_transpose, show (combinatoricsGraphDef_26 ρ x)ᵀ = artin_galois_iff_lem_86 ψ * -combinatoricsGraphDef_26 ρ x * (artin_galois_iff_lem_86 ψ)⁻¹ by
      rw [mul_neg, ← artin_galois_eq_zero_lem_764 p, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (det_abs_eq_lem_10 p))], Matrix.exp_conj _ _ (det_abs_eq_lem_10 p),
      nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (det_abs_eq_lem_10 p)), mul_assoc, mul_eq_one_comm.1 i, mul_one]
  have : exp (-combinatoricsGraphDef_26 ρ x) * combinatoricsGraphDef_26 ρ (exp ((1 : ℝ) • ad D.L ℝ x) *ᵥ v) * exp (combinatoricsGraphDef_26 ρ x) = combinatoricsGraphDef_26 ρ (exp ((0 : ℝ) • ad D.L ℝ x) *ᵥ v) := by
    open scoped Matrix.Norms.Operator in
    exact L.has_deriv_eq_lem_8 (combinatoricsGraphDef_26 ρ x) (φ := fun s : ℝ => combinatoricsGraphDef_26 ρ (exp (s • ad D.L ℝ x) *ᵥ v)) fun s => ((LinearMap.toContinuousLinearMap
      (contDef_18 ρ ∘ₗ (mulVecBilin ℝ ℝ).flip v)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' (ad D.L ℝ x) s)).congr_deriv
        ((congrArg (combinatoricsGraphDef_26 ρ) (mulVec_mulVec v (ad D.L ℝ x) (exp (s • ad D.L ℝ x))).symm).trans (sum_eq_lem_454 p x _))
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  rw [← this, ← mul_assoc, ← mul_assoc, i, one_mul]
theorem artin_galois_exists_lem_154 : ∀ h ∈ CoreArithmeticNs4008 D, ∃ A, Lift ρ ψ a h A := linear_recurrence_le_lem_38 isPreconnected_connectedComponentIn subset_rfl matrix_linear_mem_lem_1212 univ_mem
  (fun g _ x _ _ => ⟨fun ⟨_, u⟩ => ⟨_, matrix_linear_eq_lem_102 (matrix_linear_eq_lem_616 p x) u⟩, fun ⟨_, u⟩ => ⟨_, by
    simpa only [← mul_assoc, L.matrix_linear_eq_lem_11984, mul_eq_one_comm.1 (L.core_arithmetic_eq_lem_19690 (ad D.L ℝ x)), one_mul] using matrix_linear_eq_lem_102 (matrix_linear_eq_lem_616 p (-x)) u⟩⟩) ⟨1, core_arithmetic_eq_lem_198⟩
variable (ρ z) in
omit p in
abbrev wittSubspaceDef_1018 (y : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs1920 m ℝ := exp ((Real.pi / 2) • matrixDef_326 ρ z y)
theorem matrix_linear_eq_lem_5316 (hy : y ∈ D.X) (k : MatrixLinearProductsNs ρ ψ z y) (hx : x ∈ D.X) : MatrixLinearProductsNs ρ ψ z x := by
  obtain ⟨v, -, rfl, -⟩ := combinatorics_graph_exists_lem_98 hx hy
  have u := matrix_linear_eq_lem_616 p v
  obtain ⟨i, j, -⟩ := det_abs_eq_lem_8 p u
  generalize exp (combinatoricsGraphDef_26 ρ v) = A at u i j
  have := PosDef.conjTranspose_mul_mul_same (B := A) (show (artin_galois_iff_lem_86 ψ * wittSubspaceDef_1018 ρ z _).PosDef from k)
    (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ j))
  rwa [wittSubspaceDef_1018, ← mul_one (matrixDef_326 ρ z _), ← j, ← mul_assoc (matrixDef_326 ρ z _), ← matrix_linear_eq_lem_866 p u, ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_conj _ _
    (.of_mul_eq_one _ j), conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc, ← mul_assoc, u.1, mul_assoc, i,
    mul_one] at this
theorem matrix_linear_mem_lem_486 {c : CoreArithmeticNs1920 m ℝ} (u : Commute c (artin_galois_iff_lem_86 a)) (v : Commute c (combinatoricsGraphDef_26 ρ y)) : Commute c (wittSubspaceDef_1018 ρ z y) :=
  ((matrix_linear_eq_lem_7920 p u v).smul_right _).exp_right
theorem matrix_linear_eq_lem_4548 (hy : y ∈ D.X) (v : IsPolynomialRingsEqPred490 D.n ℝ) : combinatoricsGraphDef_26 ρ v * wittSubspaceDef_1018 ρ z y = wittSubspaceDef_1018 ρ z y * combinatoricsGraphDef_26 ρ (L.matrixDef_210 D.L y *ᵥ v) := by
  have c : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v = -(ad D.L ℝ y *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', (L.matrix_linear_mem_lem_2604 hy).1, neg_mulVec]
  have b : ∀ u, (Real.pi / 2) • matrixDef_326 ρ z y * contDef_18 ρ u - contDef_18 ρ u * (Real.pi / 2) • matrixDef_326 ρ z y = Real.pi • contDef_18 ρ (ad D.L ℝ y *ᵥ u) := fun u => by
    simp only [← complex_analytic_eq_lem_734, matrixDef_326, sum_eq_lem_454 p, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, linear_recurrence_eq_of_matrix_lem_16 (matrix_linear_eq_lem_3282 p u) p.cm.2.2.2.2.2.1]
    module
  let φ := fun s : ℝ => contDef_18 ρ v + (1 + Real.cos (Real.pi * s)) • contDef_18 ρ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v) -
    Real.sin (Real.pi * s) • contDef_18 ρ (ad D.L ℝ y *ᵥ v)
  have d : ∀ s, (-Real.sin (Real.pi * s) * (Real.pi * 1)) • contDef_18 ρ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v) - (Real.cos (Real.pi * s) *
      (Real.pi * 1)) • contDef_18 ρ (ad D.L ℝ y *ᵥ v) = (Real.pi / 2) • matrixDef_326 ρ z y * φ s - φ s * (Real.pi / 2) • matrixDef_326 ρ z y := fun s => by
    simp only [φ]
    rw [← map_smul _ (1 + _), ← map_smul _ (Real.sin _), ← map_add, ← map_sub (contDef_18 ρ) (v + _), b]
    simp only [mulVec_add, mulVec_sub, mulVec_smul, c, map_add, map_sub, map_smul, map_neg]
    module
  have : exp (-((Real.pi / 2) • matrixDef_326 ρ z y)) * φ 1 * exp ((Real.pi / 2) • matrixDef_326 ρ z y) = φ 0 := by
    open scoped Matrix.Norms.Operator in
    exact L.has_deriv_eq_lem_8 _ fun s => ((((((hasDerivAt_id s).const_mul Real.pi).cos.const_add 1).smul_const _).const_add _).fun_sub
      (((hasDerivAt_id s).const_mul Real.pi).sin.smul_const _)).congr_deriv (d s)
  simp only [φ, mul_one, mul_zero, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero, add_neg_cancel, zero_smul, add_zero,
    sub_zero, one_add_one_eq_two] at this
  rw [L.matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, complex_analytic_eq_lem_734, complex_analytic_eq_lem_734, map_add, map_smul, ← this,
    ← mul_assoc, ← mul_assoc, L.core_arithmetic_eq_lem_19690, one_mul]
theorem abs_mem_lem_296 : wittSubspaceDef_1018 ρ z y ∈ Algebra.adjoin ℝ (matrixDef_730 '' insert a (Set.range ρ)) := by
  have k : matrixDef_730 '' insert a (Set.range ρ) ⊆ Algebra.adjoin ℝ (matrixDef_730 '' insert a (Set.range ρ)) := Algebra.subset_adjoin
  generalize Algebra.adjoin ℝ (matrixDef_730 '' insert a (Set.range ρ)) = S at k
  exact exp_mem (R := ℝ) (s := S) S.toSubmodule.closed_of_finiteDimensional (S.smul_mem (add_mem (S.smul_mem
    (matrix_linear_mem_of_submodule_lem_108 (W := S.toSubmodule) (fun i => k ⟨_, .inr ⟨i, rfl⟩, rfl⟩) y) _)
    (Algebra.adjoin_le (S := S) (Set.singleton_subset_iff.2 (k ⟨_, .inl rfl, rfl⟩)) p.cm.2.2.2.2.2.1)) _)
variable (k : MatrixLinearProductsNs ρ ψ z y) (s : ∀ c : CoreArithmeticNs1920 m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a})
include k s
theorem matrix_linear_mem_of_submodule_lem_140 (W : Submodule ℚ (IsPolynomialRingsEqPred490 m ℚ)) (u : ∀ v ∈ W, a *ᵥ v ∈ W) (v : ∀ i, ∀ v ∈ W, ρ i *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ :=
  poly_deriv_ne_zero_lem (abs_eq_zero_lem_74 p) p.cm.1 (abs_mem_lem_296 p) k p.cm.2.2.2.1 (fun c h => s c (h _ (.inl rfl)) fun i => h _ (.inr ⟨i, rfl⟩)) W
    (Set.forall_mem_insert.2 ⟨u, Set.forall_mem_range.2 v⟩)
theorem matrix_linear_mem_lem_388 (h : A * artin_galois_iff_lem_86 a = artin_galois_iff_lem_86 a * A) : A ∈ Algebra.adjoin ℝ (matrixDef_730 '' insert a (Set.range ρ)) :=
  matrix_linear_mem_lem_1512 (abs_eq_zero_lem_74 p) p.cm.1 (abs_mem_lem_296 p) k p.cm.2.2.2.1 (fun c h => s c (h _ (.inl rfl)) fun i => h _ (.inr ⟨i, rfl⟩)) h
omit p k in
theorem matrix_linear_mem_lem_1220 (u : A * artin_galois_iff_lem_86 a = artin_galois_iff_lem_86 a * A) (v : ∀ x, A * combinatoricsGraphDef_26 ρ x = combinatoricsGraphDef_26 ρ x * A) : A ∈ Algebra.adjoin ℝ {artin_galois_iff_lem_86 a} :=
  matrix_linear_mem_of_submodule_lem_230 (W := (Algebra.adjoin ℝ {artin_galois_iff_lem_86 a}).toSubmodule) (S := (fun b => (b, b)) '' insert a (Set.range ρ)) (fun c h =>
    Algebra.adjoin_le (S := ((Algebra.adjoin ℝ {artin_galois_iff_lem_86 a}).restrictScalars ℚ).comap matrixDef_730) (Set.singleton_subset_iff.2
      (Algebra.self_mem_adjoin_singleton ℝ _)) (s c (h _ ⟨_, .inl rfl, rfl⟩) fun i => h _ ⟨_, .inr ⟨i, rfl⟩, rfl⟩))
    (Set.forall_mem_image.2 (Set.forall_mem_insert.2 ⟨u, Set.forall_mem_range.2 fun i => by simpa only [submodule_mem_lem_64, sum_eq_lem_954] using v (Pi.single i 1)⟩))

end PureShimura.MatrixLinearNs1676.CoreArithmeticNs170
