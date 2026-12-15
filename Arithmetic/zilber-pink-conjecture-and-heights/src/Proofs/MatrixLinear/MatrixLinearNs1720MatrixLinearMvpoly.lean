import Proofs.MatrixLinear.MatrixLinearNs1720MatrixSumEq
import Proofs.MatrixLinear.MatrixLinearNs2868TensorLiouvilleExists
import Proofs.MatrixLinear.LTPrime224
import Proofs.MatrixLinear.LTacStep18

set_option autoImplicit false
noncomputable section
namespace PureShimura.E.MatrixLinearNs1720
open Matrix Filter Topology IsUltrametricDist PureShimura.L
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878 Eqv)
open scoped Nat
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ}

open LieAlgebra LieSubalgebra in
theorem matrix_linear_prop_of_mvpoly_poly_lem_446 {K 𝔤 : Type} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [IsKilling K 𝔤] (h : 𝔤) :
    ∃ a : 𝔤, (∀ b : 𝔤, ⁅a, ⁅a, b⁆⁆ = 0 → ⁅a, b⁆ = 0) ∧ ∀ b : 𝔤, ⁅a, b⁆ = 0 → (∃ k : ℕ, (LieAlgebra.ad K 𝔤 h ^ k) b = 0) ∧
      ∀ b' : 𝔤, ⁅a, b'⁆ = 0 → ⁅b, b'⁆ = 0 := by
  obtain ⟨_, ⟨x, le, rfl⟩, mvpolyPolySumDef_62⟩ := (wellFounded_lt (α := Submodule K 𝔤)).has_min
    {V | ∃ x, engel K x ≤ engel K h ∧ V = (engel K x).toSubmodule} ⟨_, h, le_rfl, rfl⟩
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  haveI : IsCartanSubalgebra (engel K x) := ⟨isNilpotent_of_forall_le_engel _ fun y hy =>
    engel_isBot_of_isMin (Cardinal.natCast_lt_aleph0.le.trans (Cardinal.aleph0_le_mk K)) (engel K x)
      ⟨engel K x, x, self_mem_engel _ _, rfl⟩ le_rfl (by
        rintro ⟨_, z, h_step_hyp_21172, rfl⟩ hz
        have hz' : engel K z ≤ engel K x := hz
        have : (engel K z).toSubmodule = (engel K x).toSubmodule :=
          eq_of_le_of_not_lt hz' (mvpolyPolySumDef_62 _ ⟨z, hz'.trans le, rfl⟩)
        exact (LieSubalgebra.toSubmodule_injective this).ge) ⟨engel K y, y, hy, rfl⟩, normalizer_engel _ _⟩
  have k : ∀ b : 𝔤, ⁅x, b⁆ = 0 → b ∈ engel K x := fun b e => (mem_engel_iff _ _ _).2 ⟨1, by simpa using e⟩
  exact ⟨x, fun b e => congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨x, self_mem_engel _ _⟩
    ⟨b, (mem_engel_iff _ _ _).2 ⟨2, by simpa [pow_two] using e⟩⟩), fun b e =>
    ⟨(mem_engel_iff _ _ _).1 (le (k b e)), fun b' e' =>
      congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨b, k b e⟩ ⟨b', k b' e'⟩)⟩⟩

section
variable {K : Type} [Field K] [CharZero K]
theorem matrixDef_8 {J : IsPolynomialRingsEqPred490 n ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) (h : IsPolynomialRingsEqPred490 n K) : ∃ a : IsPolynomialRingsEqPred490 n K, (∀ b, ad L K a *ᵥ ad L K a *ᵥ b = 0 → ad L K a *ᵥ b = 0) ∧
    ∀ b, ad L K a *ᵥ b = 0 → (∃ k : ℕ, ad L K h ^ k *ᵥ b = 0) ∧ ∀ b', ad L K a *ᵥ b' = 0 → ad L K b *ᵥ b' = 0 := by
  letI := LT.primeDef_224 L K; letI := LT.la L K; haveI := LT.matrix_linear_eq_lem_12496 L K matrix_eq_zero_lem_168
  obtain ⟨a, s, k⟩ := matrix_linear_prop_of_mvpoly_poly_lem_446 (K := K) h
  have e : ∀ x, LieAlgebra.ad K (IsPolynomialRingsEqPred490 n K) x = toLin' (ad L K x) := fun x => LinearMap.ext fun y => rfl
  refine ⟨a, s, fun b hb => ⟨(k b hb).1.imp fun j hj => ?_, (k b hb).2⟩⟩
  rwa [e, ← toLin'_pow, toLin'_apply] at hj

variable {A : CoreArithmeticNs1920 n K}
abbrev ConvexMeasureNs1494 (A : CoreArithmeticNs1920 n K) (k : ℤ) : Submodule K (IsPolynomialRingsEqPred490 n K) := Module.End.eigenspace (mulVecLin A) k
theorem cont_mem_lem_20 (A : CoreArithmeticNs1920 n K) (ψ : ℤ → K) : ∃ s : CoreArithmeticNs1920 n K, ∀ k, ∀ w ∈ ConvexMeasureNs1494 A k, s *ᵥ w = ψ k • w := by
  classical
  have f := (Module.End.finite_hasEigenvalue (mulVecLin A)).preimage (Int.cast_injective (α := K)).injOn
  refine ⟨LinearMap.toMatrix' (Polynomial.aeval (R := K) (mulVecLin A : Module.End K (IsPolynomialRingsEqPred490 n K))
    (Lagrange.interpolate f.toFinset (Int.cast : ℤ → K) ψ)), fun k w m => ?_⟩
  by_cases z : w = 0
  · rw [z, mulVec_zero, smul_zero]
  · have v : Module.End.HasEigenvector (mulVecLin A) (k : K) w := ⟨m, z⟩
    rw [LinearMap.toMatrix'_mulVec, Module.End.aeval_apply_of_hasEigenvector v, Lagrange.eval_interpolate_at_node ψ
      Int.cast_injective.injOn (f.mem_toFinset.2 (Module.End.hasEigenvalue_of_hasEigenvector v))]
omit [CharZero K] in
theorem matrix_linear_eq_lem_8432 (h : ⨆ k, ConvexMeasureNs1494 A k = ⊤) {B C : CoreArithmeticNs1920 n K} (e : ∀ k, ∀ w ∈ ConvexMeasureNs1494 A k, B *ᵥ w = C *ᵥ w) : B = C :=
  mulVec_injective (funext fun w => (h.ge.trans (iSup_le (a := LinearMap.eqLocus B.mulVecLin C.mulVecLin) e)) (x := w) trivial)
omit [CharZero K] in
theorem coeff_iff_lem_68 {k : ℤ} {w : IsPolynomialRingsEqPred490 n K} : w ∈ ConvexMeasureNs1494 A k ↔ A *ᵥ w = (k : K) • w := Module.End.mem_eigenspace_iff

theorem matrix_linear_mem_lem_92 {h : IsPolynomialRingsEqPred490 n K} (t : ⨆ k, ConvexMeasureNs1494 (ad L K h) k = ⊤) {u : K} (u0 : u ≠ 0) : ∃ s : CoreArithmeticNs1920 n K, MatrixLinearNs2814 L s ∧
    ∀ k, ∀ w ∈ ConvexMeasureNs1494 (ad L K h) k, s *ᵥ w = u ^ k • w := by
  obtain ⟨s, hs⟩ := cont_mem_lem_20 (ad L K h) (u ^ ·)
  refine ⟨s, fun x => matrix_linear_eq_lem_8432 t fun j z witt_subspace_eq_lem_2366 => ?_, hs⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910 x, matrix_eq_lem_1910 (s *ᵥ x), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
  congr 2
  refine matrix_linear_eq_lem_8432 t fun i x IsMatrixLinearLePred76 => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, hs _ _ witt_subspace_eq_lem_2366, hs _ _ IsMatrixLinearLePred76, hs (j + i), matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, smul_smul,
    zpow_add₀ u0]
  rw [coeff_iff_lem_68, matrix_linear_eq_lem_128, coeff_iff_lem_68.1 witt_subspace_eq_lem_2366, coeff_iff_lem_68.1 IsMatrixLinearLePred76, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, Int.cast_add, add_smul]

theorem matrix_linear_mem_lem_1260 (t : ⨆ k, ConvexMeasureNs1494 A k = ⊤) (k : ℕ) {b : IsPolynomialRingsEqPred490 n K} (e : A ^ k *ᵥ b = 0) : b ∈ ConvexMeasureNs1494 A 0 := by
  obtain ⟨r, hr⟩ := cont_mem_lem_20 A fun k => (k : K)⁻¹
  have e1 : r * A * A = A := matrix_linear_eq_lem_8432 t fun k w m => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, coeff_iff_lem_68.1 m, mulVec_smul, coeff_iff_lem_68.1 m, mulVec_smul, mulVec_smul, hr k w m, smul_smul,
      smul_smul, mul_self_mul_inv]
  have e2 : ∀ k : ℕ, r ^ k * A ^ k * A = A := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ' r, pow_succ A, mul_assoc r, ← mul_assoc (r ^ k), ih, e1]
  rw [coeff_iff_lem_68, Int.cast_zero, zero_smul, ← e2 k, mul_assoc, ← pow_succ, pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, e,
    mulVec_zero, mulVec_zero]
end

theorem matrix_linear_ne_zero_lem_798 (convexMeasureDef_642 : 0 < l) {j : ℕ} {α : CoreArithmeticNs1920 n ℚ} {A : CoreArithmeticNs1920 n ℤ} (e : matrixMatrixDef_106 A = (l : ℚ) ^ j • α) : ArtinGaloisNs846 (PolynomialRingsNs1146 l) α := fun a b =>
  ⟨j, A a b, (congrFun (congrFun e a) b).symm⟩

theorem core_arithmetic_iff_lem_988 (convexMeasureDef_642 : 0 < l) {D : PolynomialRingsNs280} {M : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} : α ∈ CoreArithmeticNs1252 D l M ↔ D.Hom D α ∧
    ∃ α' B, α * α' = 1 ∧ ArtinGaloisNs846 (PolynomialRingsNs1146 l) α ∧ ArtinGaloisNs846 (PolynomialRingsNs1146 l) α' ∧ ArtinGaloisNs846 (PolynomialRingsNs1146 l) B ∧ α = 1 + (M : ℚ) • B := by
  refine and_congr_right fun _ => ⟨fun ⟨⟨j, _, d, A, B, a, b⟩, i, C, c⟩ => ?_, fun ⟨α', B, i, a, a', b, e⟩ => ⟨matrix_prop_of_submodule_lem_4 convexMeasureDef_642 i a a', ?_⟩⟩
  · have q : (l : ℚ) ^ i ≠ 0 := by positivity
    rw [Nat.cast_pow] at a b
    exact ⟨_, ((l : ℚ) ^ i)⁻¹ • matrixMatrixDef_106 C, mul_nonsing_inv α d.isUnit, matrix_linear_ne_zero_lem_798 convexMeasureDef_642 a, matrix_linear_ne_zero_lem_798 convexMeasureDef_642 b, matrix_linear_ne_zero_lem_798 convexMeasureDef_642 (smul_inv_smul₀ q _).symm,
      by rw [smul_comm, ← c, inv_smul_smul₀ q, add_sub_cancel]⟩
  · obtain ⟨j, C, c⟩ := (matrix_linear_eventually_lem_66 b).exists
    exact ⟨j, C, by rw [e, add_sub_cancel_left, smul_comm, ← Nat.cast_pow, ← c]; rfl⟩

theorem matrix_linear_mem_lem_1630 (convexMeasureDef_642 : 0 < l) {D : PolynomialRingsNs280} {M : ℕ} {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : matrixMatrixDef_106 γ.1 ∈ CoreArithmeticNs1252 D l M := by
  obtain ⟨a, c⟩ := ((card_abs_eq_lem_4 D M).1 γ).1 h
  choose B hB using c
  refine (core_arithmetic_iff_lem_988 convexMeasureDef_642).2 ⟨((card_abs_eq_lem_4 D M).2 γ a).2.2, _, IsAbsPropPred2 ℚ (of B), (matrix_linear_eq_lem_8980 γ).1, ArtinGaloisNs846.int _, ArtinGaloisNs846.int _, ArtinGaloisNs846.int _, ?_⟩
  have := congrArg (IsAbsPropPred2 ℚ) (show γ.1 - 1 = (M : ℤ) • (of B : CoreArithmeticNs1920 D.n ℤ) from Matrix.ext hB)
  rw [map_sub, map_one, matrix_eq_lem_2082, Int.cast_natCast] at this
  exact eq_add_of_sub_eq' this

theorem core_arithmetic_le_lem_6248 {D : PolynomialRingsNs280} {M M' : ℕ} (h : M ∣ M') : D.core_arithmetic_eq_of_matrix_lem_476 M' ≤ D.core_arithmetic_eq_of_matrix_lem_476 M :=
  Subgroup.closure_mono fun _ a => ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩

theorem submodule_abs_exists_lem_76 (IsMvpolyPolyCardExistsPred10 : MatrixLinearNs826.MatrixLinearNs2868.IsTensorLiouvilleExistsPred64) {D : PolynomialRingsNs280} (h : ArtinGaloisNs452 D) {M : ℕ} (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (x : IsPolynomialRingsEqPred490 D.n ℚ) :
    ad D.L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, A = matrixMatrixDef_106 γ.1 - 1} := by
  obtain ⟨U, -, s, sp⟩ := IsMvpolyPolyCardExistsPred10 D M M0 LinearRecurrenceNs110
  obtain ⟨o, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := submodule_iff_lem_82 (K := ℚ) D.mem
  refine Submodule.span_mono (by rintro _ ⟨γ, m, rfl⟩; exact ⟨γ, m, rfl⟩) (sp x ?_)
  rw [← polynomial_rings_le_lem_1078 U, matrix_linear_le_lem_2040]
  intro a matrix_eq_lem_2602
  rw [h a (MatrixLinearNs826.MatrixLinearNs2868.matrix_linear_eq_zero_lem_1100 fun y hy => ?_), zero_dotProduct]
  have m : y - D.y₀ ∈ matrixLinearDef_666 U := (s.ge hy).2
  rw [matrix_linear_eq_lem_2948]
  generalize y - D.y₀ = z at m
  induction m using Submodule.span_induction with
  | mem z m =>
    obtain ⟨z, m, rfl⟩ := m
    simpa [matrix_linear_prop_of_prime_lem_26, matrix_linear_mem_lem_2370, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) ((matrix_linear_le_lem_2040 U a).1 matrix_eq_lem_2602 z m)
  | zero => exact zero_dotProduct _
  | add _ _ _ _ a b => rw [add_dotProduct, a, b, add_zero]
  | smul _ _ _ a => rw [smul_dotProduct, a, smul_zero]

variable [Fact l.Prime]
variable (l) in
def subsetEqualIndicator (D : PolynomialRingsNs280) (M : ℕ) : Submonoid (CoreArithmeticNs1920 D.n ℚ_[l]) where
  carrier := {g | ∃ α ∈ CoreArithmeticNs1252 D l M, g = coeff_deg_sum_mem_lem ℚ_[l] α}
  one_mem' := ⟨_, matrix_linear_mem_lem_1630 (Fact.out : l.Prime).pos (one_mem _), ((MatrixLinearNs1604.matrix_eventually_lem_2 1).trans matrix_eq_lem_1670).symm⟩
  mul_mem' := by
    rintro _ _ ⟨α, m, rfl⟩ ⟨β, m', rfl⟩
    have convexMeasureDef_642 := (Fact.out : l.Prime).pos
    obtain ⟨a0, α', A, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := (core_arithmetic_iff_lem_988 convexMeasureDef_642).1 m
    obtain ⟨matrix_linear_eq_lem_4104, β', B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := (core_arithmetic_iff_lem_988 convexMeasureDef_642).1 m'
    refine ⟨α * β, (core_arithmetic_iff_lem_988 convexMeasureDef_642).2 ⟨⟨MatrixLinearNs2814.mul a0.1 matrix_linear_eq_lem_4104.1, fun y hy => ?_⟩, β' * α', A + α * B, ?_, a2.mul polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516.mul a3,
      fun i j => add_mem (polynomial_rings_le_lem_1128 i j) (a2.mul polynomial_rings_exists_lem_690 i j), ?_⟩, (map_mul _ _ _).symm⟩
    · show coeff_deg_sum_mem_lem ℝ (α * β) *ᵥ y ∈ _
      rw [map_mul, ← mulVec_mulVec]
      exact a0.2 _ (matrix_linear_eq_lem_4104.2 y hy)
    · rw [mul_assoc, ← mul_assoc β, mvpoly_poly_eq_lem_1986, one_mul, a1]
    · rw [smul_add, ← add_assoc, ← polynomial_rings_le_lem_1056, core_arithmetic_le_lem_4402, mul_add, mul_one, mul_smul_comm]

theorem core_arithmetic_eq_lem_21700 {R : Type} [Monoid R] {v v' : R} (i : v * v' = 1) (i' : v' * v = 1) (s : R) (j : ℕ) :
    (v * s * v') ^ j = v * s ^ j * v' := by
  induction j with
  | zero => rw [pow_zero, pow_zero, mul_one, i]
  | succ j ih => rw [pow_succ, pow_succ, ih, mul_assoc _ v', ← mul_assoc v', ← mul_assoc v', i', one_mul]; simp only [mul_assoc]

theorem matrix_linear_eq_lem_10852 {A v v' : CoreArithmeticNs1920 n ℚ_[l]} (h : IsNilpotent A) (i : v * v' = 1) :
    NormedSpace.exp (v * A * v') = v * IsNilpotent.exp A * v' := by
  obtain ⟨N, e⟩ := h
  have i' := mul_eq_one_comm.1 i
  have e1 : NormedSpace.exp (v * A * v') = ∑' m : ℕ, ((m ! : ℚ_[l]))⁻¹ • (v * A * v') ^ m :=
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℚ_[l])) _
  rw [e1, tsum_eq_sum (s := Finset.range N) fun m hm => by
    rw [core_arithmetic_eq_lem_21700 i i', pow_eq_zero_of_le (by simpa using hm) e, mul_zero, zero_mul, smul_zero], IsNilpotent.exp_eq_sum e,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [core_arithmetic_eq_lem_21700 i i', ← Rat.cast_smul_eq_qsmul ℚ_[l], mul_smul_comm, smul_mul_assoc, Rat.cast_inv, Rat.cast_natCast]

omit [Fact l.Prime] in
theorem matrix_linear_eq_lem_1756 (IsMvpolyPolyCardExistsPred10 : MatrixLinearNs826.MatrixLinearNs2868.IsTensorLiouvilleExistsPred64) (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) : IsMatrixLinearExistsPred252 := by
  have tau := mvpolyPolyDef_390 matrix_linear_exists_lem_470 sqrtNormIntegralDef
  intro D l _ M Z core_arithmetic_le_lem_4224 M0 c nil
  have p0 := (Fact.out : l.Prime).pos
  obtain ⟨C, hC, C0⟩ : ∃ C : Submonoid (CoreArithmeticNs1920 D.n ℚ_[l]), (∀ g, g ∈ C ↔ ∀ ε > 0, ∃ α ∈ CoreArithmeticNs1252 D l M, ArtinGaloisNs2082 ε (core_arithmetic_eq_lem_218 α) g) ∧
      ∀ α ∈ CoreArithmeticNs1252 D l M, core_arithmetic_eq_lem_218 α ∈ C :=
    ⟨(subsetEqualIndicator l D M).topologicalClosure, fun g => Metric.mem_closure_iff.trans (forall₂_congr fun ε e =>
      ⟨fun ⟨_, ⟨α, m, e1⟩, d⟩ => ⟨α, m, (matrix_norm_iff_lem e).1 (by rwa [dist_comm, dist_eq_norm, e1] at d)⟩,
        fun ⟨α, m, d⟩ => ⟨_, ⟨α, m, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact (matrix_norm_iff_lem e).2 d⟩⟩),
      fun α m => subset_closure ⟨α, m, rfl⟩⟩
  rw [← hC]
  by_cases z : Z = 0
  · rw [z, sum_eq_zero_lem_176, IsNilpotent.exp_zero]; exact C.one_mem
  obtain ⟨ε, e, e1, matrix_linear_lt_lem_188⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, MatrixLinearNs2814 D.L g → ‖g - 1‖ < ε → g ∈ C := by
    obtain ⟨ε, e, H⟩ := MatrixLinearNs1604.val_lt_lem_294 D l (D.core_arithmetic_eq_of_matrix_lem_476 (3 * M)) (core_arithmetic_le_lem_6248 (dvd_mul_right 3 M))
      (submodule_abs_exists_lem_76 IsMvpolyPolyCardExistsPred10 core_arithmetic_le_lem_4224 (by positivity) (dvd_mul_right 3 M))
    refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 fun ε' e' => ?_⟩
    obtain ⟨g', i, -⟩ := core_arithmetic_prop_lem_1014 (d.trans_le (min_le_right _ _))
    obtain ⟨γ, m, d'⟩ := H g ⟨IsUnit.of_mul_eq_one _ i, a⟩ ((matrix_norm_iff_lem e).1 (d.trans_le (min_le_left _ _))) ε' e'
    exact ⟨_, matrix_linear_mem_lem_1630 p0 (core_arithmetic_le_lem_6248 (dvd_mul_left M 3) m), d'⟩
  have h_step_hyp_36074 : ∀ g, Lie.MatrixLinearNs34 D.L g → ArtinGaloisNs2082 ε g 1 → g ∈ C ∧ ∃ g' ∈ C, g * g' = 1 := fun g a d => by
    replace d := (matrix_norm_iff_lem e).2 d
    obtain ⟨g', i, -, n'⟩ := core_arithmetic_prop_lem_1014 (d.trans_le e1)
    refine ⟨matrix_linear_lt_lem_188 g a.2 d, g', matrix_linear_lt_lem_188 g' (MatrixLinearNs2814.core_arithmetic_eq_lem_90 a.2 i) ?_, i⟩
    rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
    exact (norm_sum_eq_lem_28 n' _).trans_lt d
  obtain ⟨h, t, IsConvexMeasureExistsPred82, -⟩ := matrix_linear_eq_lem_8138 D.n D.L ℚ_[l] ⟨_, D.mem⟩ (Submodule.span ℚ_[l] {Z}) (fun x a y b => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 a
      obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 b
      rw [Lie.matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, matrix_linear_eq_zero_lem_986, smul_zero, smul_zero]
      exact zero_mem _) (by simpa using z) fun x a => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 a
    rw [matrix_linear_eq_zero_lem_1314]
    exact nil.smul c
  obtain ⟨a, sp, ha⟩ := matrixDef_8 (K := ℚ_[l]) D.mem h
  obtain ⟨s, as, hs⟩ := matrix_linear_mem_lem_92 t (convexMeasureDef_642 (l := l))
  obtain ⟨s', artin_galois_eq_lem_592, hs'⟩ := matrix_linear_mem_lem_92 t (inv_ne_zero (convexMeasureDef_642 (l := l)))
  have i : s * s' = 1 := matrix_linear_eq_lem_8432 t fun k w m => by
    rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ convexMeasureDef_642, _root_.one_zpow, one_smul,
      one_mulVec]
  have i' := mul_eq_one_comm.1 i
  have tensorPower : ∀ (s s' : CoreArithmeticNs1920 D.n ℚ_[l]) (u : ℚ_[l]), s * s' = 1 → MatrixLinearNs2814 D.L s → (∀ k, ∀ w ∈ ConvexMeasureNs1494 (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
      ∃ j, 0 < j ∧ s ^ j ∈ C := fun s s' u i as hs => by
    obtain ⟨τ, m, j, v, w, ideal_zmod_eventually_lem, -, IsIntegralExistsPred, matrix_linear_iff_lem_906, val_iff_lem_160, abs_lt_lem_58, e1, -⟩ := tau D l M s a M0 c ⟨IsUnit.of_mul_eq_one _ i, as⟩ sp (fun b hb =>
      ⟨by obtain ⟨k, hk⟩ := (ha b hb).1; rw [hs 0 b (matrix_linear_mem_lem_1260 t k hk), zpow_zero, one_smul], (ha b hb).2⟩) ε e
    obtain ⟨mv, v', h_step_hyp_63414, core_arithmetic_iff_lem_206⟩ := h_step_hyp_36074 v IsIntegralExistsPred val_iff_lem_160
    obtain ⟨-, w', h_step_hyp_27342, IsSumEqZeroPred24⟩ := h_step_hyp_36074 w matrix_linear_iff_lem_906 abs_lt_lem_58
    refine ⟨j, ideal_zmod_eventually_lem, ?_⟩
    have := C.mul_mem h_step_hyp_63414 (C.mul_mem (C.mul_mem (C0 τ m) mv) h_step_hyp_27342)
    rwa [e1, mul_assoc _ w, IsSumEqZeroPred24, mul_one, ← mul_assoc, mul_eq_one_comm.1 core_arithmetic_iff_lem_206, one_mul] at this
  obtain ⟨j, ideal_zmod_eventually_lem, matrix_linear_mem_of_norm_lem_8⟩ := tensorPower s s' _ i as hs
  obtain ⟨j', h_step_hyp_140, h_step_hyp_19828⟩ := tensorPower s' s _ i' artin_galois_eq_lem_592 hs'
  let V : Submodule ℚ_[l] (IsPolynomialRingsEqPred490 D.n ℚ_[l]) :=
    { carrier := {z | Tendsto (fun k : ℕ => s ^ k *ᵥ z) atTop (𝓝 0)}
      add_mem' := fun a b => by simpa only [mulVec_add, add_zero, Set.mem_setOf_eq] using Tendsto.add a b
      zero_mem' := by simpa only [mulVec_zero, Set.mem_setOf_eq] using tendsto_const_nhds
      smul_mem' := fun c _ a => by simpa only [mulVec_smul, smul_zero, Set.mem_setOf_eq] using Tendsto.const_smul a c }
  have MatrixLinearSizeNs : Z ∈ V := (IsConvexMeasureExistsPred82.trans (iSup₂_le fun k linear_recurrence_eq_lem_476 w m => by
    have e2 : ∀ i : ℕ, ((l : ℚ_[l]) ^ k) ^ i • w = s ^ i *ᵥ w := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ s, ← mulVec_mulVec, hs k w m, mulVec_smul, ← ih, smul_smul, pow_succ']
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (l : ℚ_[l]) ^ k) (by
      rw [norm_zpow]; exact zpow_lt_one₀ abelianHeightsDef_526 matrixDef_4 linear_recurrence_eq_lem_476)).smul_const w
    rw [zero_smul] at this
    exact this.congr e2)) (Submodule.mem_span_singleton_self Z)
  have linear_recurrence_eq_lem_486 := Metric.tendsto_nhds.1 (deriv_eq_lem_76 (matrixDef_478 D.L ℚ_[l]) 0 0).1 ε e
  have linear_recurrence_eq_lem_500 := Metric.tendsto_nhds.1 ((matrixDef_478 D.L ℚ_[l]).toContinuousLinearMap.continuous.tendsto 0) _ (pow_pos (abelianHeightsDef_526 (l := l)) 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Tendsto.eventually MatrixLinearSizeNs (linear_recurrence_eq_lem_486.and linear_recurrence_eq_lem_500))
  obtain ⟨d1, d2⟩ := hN (j * j' * N) (Nat.le_mul_of_pos_left N (mul_pos ideal_zmod_eventually_lem h_step_hyp_140))
  simp only [map_zero, NormedSpace.exp_zero, dist_eq_norm, sub_zero] at d1 d2
  have m1 := matrix_linear_lt_lem_188 _ (matrix_eq_lem_780 (y := s ^ (j * j' * N) *ᵥ Z) d2.le) d1
  have integrable_deriv_eq_of_cont_lem := pow_mul_pow_eq_one (j * j' * N) i
  rw [(abs_eq_lem_54 as _).matrix_linear_eq_lem_11628 integrable_deriv_eq_of_cont_lem, matrix_linear_eq_lem_10852 nil integrable_deriv_eq_of_cont_lem] at m1
  have log_sum_prod_exists_lem := C.pow_mem matrix_linear_mem_of_norm_lem_8 (j' * N)
  have abelian_heights_eq_lem_2914 := C.pow_mem h_step_hyp_19828 (j * N)
  rw [← pow_mul, ← mul_assoc] at log_sum_prod_exists_lem abelian_heights_eq_lem_2914
  rw [mul_comm j'] at abelian_heights_eq_lem_2914
  have := C.mul_mem abelian_heights_eq_lem_2914 (C.mul_mem m1 log_sum_prod_exists_lem)
  rwa [mul_assoc _ (s' ^ _), mul_eq_one_comm.1 integrable_deriv_eq_of_cont_lem, mul_one, ← mul_assoc, mul_eq_one_comm.1 integrable_deriv_eq_of_cont_lem, one_mul] at this

end PureShimura.E.MatrixLinearNs1720
