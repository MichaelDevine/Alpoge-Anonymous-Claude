import Proofs.LinearRecurrence.E7MatrixLinearNs332

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.PolynomialRingsNs606 PureShimura.E.MatrixLinearNs1048 PureShimura.Top.U Module PureShimura.MatrixLinearNs806
open PureShimura.E.MatrixLinearNs1720 hiding matrix_sum_eq_lem_132 sum_eq_lem_322
open scoped PureShimura.E.MatrixLinearNs1720
open E (AlgClosureLoc10 CoreArithmeticNs92 ArtinGaloisNs2082 core_arithmetic_eq_lem_218 CoreArithmeticNs1252)
open W (IsMatrixPrimeNormExistsPred4 coreArithmeticDef_224)
variable {n m r : ℕ} {L : MatrixMatrixSumStruct n} {D₀ D : PolynomialRingsNs280} {ι : MatrixLinearNs898 D₀ D} {K : Type} [Field K]
variable (L K) in
def mvpolyPolyDef_42 : Subalgebra K (CoreArithmeticNs1920 n K) := Subalgebra.centralizer K (coeff_eq_lem_6 L K)
theorem polynomial_rings_iff_lem_98 {g : CoreArithmeticNs1920 n K} : g ∈ mvpolyPolyDef_42 L K ↔ ∀ X ∈ coeff_eq_lem_6 L K, g * X = X * g :=
  (Subalgebra.mem_centralizer_iff K).trans (forall₂_congr fun _ _ => eq_comm)
theorem matrix_linear_mem_lem_688 (x : IsPolynomialRingsEqPred490 n K) : ad L K x ∈ mvpolyPolyDef_42 L K := polynomial_rings_iff_lem_98.2 fun _ c => (mvpoly_poly_eq_lem_914.1 c x).symm
theorem matrix_linear_mem_lem_1048 {g g' : CoreArithmeticNs1920 n K} (h : g ∈ mvpolyPolyDef_42 L K) (i : g * g' = 1) : g' ∈ mvpolyPolyDef_42 L K := polynomial_rings_iff_lem_98.2 fun X c => by
  rw [← mul_one (g' * X), ← i, ← mul_assoc, mul_assoc g', ← polynomial_rings_iff_lem_98.1 h X c, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
variable [CharZero K]
theorem matrix_mem_lem_156 {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') {g : CoreArithmeticNs1920 n K} (h : g ∈ mvpolyPolyDef_42 L K) : g.map f ∈ mvpolyPolyDef_42 L K' :=
  polynomial_rings_iff_lem_98.2 fun _ => matrix_linear_prop_lem_2464 fun ω w => by rw [← matrix_eq_lem_874 f, ← Matrix.map_mul, ← Matrix.map_mul, polynomial_rings_iff_lem_98.1 h _ (matrix_linear_mem_lem_1180 w)]
theorem prime_iff_lem_28 {g : CoreArithmeticNs1920 n ℚ} (h : g ∈ mvpolyPolyDef_42 L ℚ) : mvpolyPolyMvpolyDef_106 K g ∈ mvpolyPolyDef_42 L K := matrix_mem_lem_156 (Rat.castHom K) h
theorem polynomial_rings_iff_lem_148 {l : ℕ} [Fact l.Prime] {g : CoreArithmeticNs1920 D.n ℚ_[l]} : PolynomialRingsChainNs4 D g ↔ g ∈ mvpolyPolyDef_42 D.L ℚ_[l] :=
  ⟨fun h => polynomial_rings_iff_lem_98.2 fun _ => matrix_linear_prop_lem_2464 fun ω w => h ω (mvpoly_poly_eq_lem_914.1 w), fun h _ w => polynomial_rings_iff_lem_98.1 h _ (matrix_linear_mem_lem_1180 (mvpoly_poly_eq_lem_914.2 w))⟩
theorem matrix_linear_iff_lem_962 {g : CoreArithmeticNs1920 D.n ℚ} : g ∈ mvpolyPolyDef_42 D.L ℚ ↔ ∀ ω ∈ W.IsMvpolyPolyExistsPred54 D, g * ω = ω * g := polynomial_rings_iff_lem_98.trans (forall_congr' fun _ => mvpoly_poly_eq_lem_914.imp .rfl)
theorem linear_recurrence_eq_zero_lem_42 {J} (p : J ∈ matrix_linear_nonempty_lem_12 L) {v : IsPolynomialRingsEqPred490 n K} (h : ∀ i, Pi.single i 1 ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ v = 0) : v = 0 :=
  eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 p) (funext fun i => by simpa using h i)
variable (ι K) in
def derivMvpolyPolyDef_2 : CombinatoricsGraphNs978 D₀.n D.n K := (matrix_linear_mem_lem_2370 D₀.L K)⁻¹ * (mvpolyPolyMvpolyDef_106 K ι)ᵀ * matrix_linear_mem_lem_2370 D.L K
theorem matrix_mem_lem_72 (a v) : a ⬝ᵥ matrix_linear_mem_lem_2370 D₀.L K *ᵥ derivMvpolyPolyDef_2 ι K *ᵥ v = (mvpolyPolyMvpolyDef_106 K ι *ᵥ a) ⬝ᵥ matrix_linear_mem_lem_2370 D.L K *ᵥ v := by
  rw [derivMvpolyPolyDef_2, mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (det_ne_zero_lem_14 D₀.mem).isUnit, Matrix.one_mul,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem matrix_linear_mem_lem_2046 (h : Top.U.MatrixLinearNs2806 D₀.L D.L ι) {ω} (c : ω ∈ coeff_eq_lem_6 D.L K) : derivMvpolyPolyDef_2 ι K * ω * mvpolyPolyMvpolyDef_106 K ι ∈ coeff_eq_lem_6 D₀.L K :=
  mvpoly_poly_eq_lem_914.2 fun x => ext_iff_mulVec.2 fun b => sub_eq_zero.1 (linear_recurrence_eq_zero_lem_42 D₀.mem fun i => by
    simp only [← mulVec_mulVec]
    rw [mulVec_sub, dotProduct_sub, matrix_mem_lem_72, (h.matrix_det_eq_lem_2 K).matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_2606 c, ← neg_neg (_ ⬝ᵥ _ *ᵥ ad D₀.L K x *ᵥ _), ← matrix_eq_lem_1636, matrix_mem_lem_72,
      (h.matrix_det_eq_lem_2 K).matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1636, neg_neg, sub_self])
structure MatrixLinearNs312 (ι : MatrixLinearNs898 D₀ D) where
  m : Fin D.n → ℕ
  O : ∀ j, Fin (m j) → CoreArithmeticNs1920 D.n ℤ
  x : ∀ j, Fin (m j) → IsPolynomialRingsEqPred490 D₀.n ℤ
  J : CombinatoricsGraphNs978 D.n D₀.n ℤ
  j : MatrixLinearNs806.matrixMatrixDef_106 J = ι
  o : ∀ j k, MatrixLinearNs806.matrixMatrixDef_106 (O j k) ∈ coeff_eq_lem_6 D.L ℚ
  one : ∀ j, ∑ k, (O j k * J) *ᵥ x j k = Pi.single j 1
  logHeightFinrankDef_2 : Top.U.MatrixLinearNs2806 D₀.L D.L ι
theorem matrix_linear_mem_lem_2584 {z : CoreArithmeticNs1920 D.n ℤ} (h : E.IsMvpolyPolyExistsPred54 D ⊤ z) : MatrixLinearNs806.matrixMatrixDef_106 z ∈ coeff_eq_lem_6 D.L ℚ := mvpoly_poly_eq_lem_914.2 fun y => by
  have e : ∀ i, MatrixLinearNs806.matrixMatrixDef_106 z * matrixDef_478 D.L ℚ (Pi.single i 1) = matrixDef_478 D.L ℚ (Pi.single i 1) * MatrixLinearNs806.matrixMatrixDef_106 z := fun i => by
    have := congrArg (·.map (Int.castRingHom ℚ)) (ext_iff_mulVec.2 fun b => (mulVec_mulVec _ _ _).symm.trans
      (((h (Pi.single i 1) trivial).2 b trivial).trans (mulVec_mulVec _ _ _)))
    simp only [Matrix.map_mul, matrix_sum_eq_lem_132] at this
    rwa [show Int.castRingHom ℚ ∘ _ = _ from complex_analytic_eq_zero_lem_32 i] at this
  rw [matrix_linear_eq_lem_13338, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem matrix_linear_nonempty_of_submodule_abs_lem {X : ℕ} (b : IsMatrixPrimeNormExistsPred4 D₀ D ι 1 X)
    (h : ∀ a, submoduleDef_248 a ∈ Submodule.span ℤ {v | ∃ z x, E.IsMvpolyPolyExistsPred54 D ⊤ z ∧ v = PolynomialRingsNs1684.matrixMatrixDef_106 z *ᵥ ι *ᵥ submoduleDef_248 x}) : Nonempty (MatrixLinearNs312 ι) := by
  choose m f g e using fun j => Submodule.mem_span_set'.1 (h (Pi.single j 1))
  choose z x c q using fun j k => (g j k).2
  obtain ⟨d, d0, d1, d2⟩ := b.1
  have hj : MatrixLinearNs806.matrixMatrixDef_106 (ι.map Rat.num) = ι := Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 (d1.antisymm d0 ▸ d2 i j))
  refine ⟨⟨m, z, fun j k => f j k • x j k, _, hj, fun j k => matrix_linear_mem_lem_2584 (c j k), fun j => matrix_inj_eq_lem_4 (Eq.trans ?_ (e j)), b.2.2.1⟩⟩
  refine (map_sum ((Int.castAddHom ℚ).compLeft _) _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [mulVec_smul, map_zsmul, q, ← mulVec_mulVec]
  exact congrArg _ ((matrix_linear_eq_of_matrix_lem_974 _ _).trans (congrArg _ ((matrix_linear_eq_of_matrix_lem_974 _ _).trans (congrArg (· *ᵥ _) hj))))
namespace MatrixLinearNs312
variable (t : MatrixLinearNs312 ι)
def ex (R : Type) [CommRing R] : CoreArithmeticNs1920 D₀.n R →ₗ[R] CoreArithmeticNs1920 D.n R where
  toFun g := Matrix.of fun i j => (∑ k, (t.O j k * t.J).map (Int.castRingHom R) *ᵥ g *ᵥ (Int.castRingHom R ∘ t.x j k)) i
  map_add' g g' := Matrix.ext fun i j => by simp only [of_apply, add_mulVec, mulVec_add, Finset.sum_add_distrib, Pi.add_apply,
    Matrix.add_apply]
  map_smul' c g := Matrix.ext fun i j => by
    simp only [of_apply, smul_mulVec, mulVec_smul, ← Finset.smul_sum, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
theorem linear_recurrence_eq_lem_504 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (g : CoreArithmeticNs1920 D₀.n R) : (t.ex R g).map f = t.ex R' (g.map f) :=
  Matrix.ext fun i j => by simp [ex, mulVec, dotProduct, mul_apply]
theorem sum_exists_lem_152 {l : ℕ} [Fact l.Prime] (g : CoreArithmeticNs1920 D₀.n ℚ_[l]) : ‖t.ex _ g‖ ≤ ‖g‖ := (norm_le_lem_1184 (norm_nonneg g)).2 fun i j => by
  simp only [ex, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Finset.sum_apply, mulVec, dotProduct, Finset.mul_sum]
  iterate 3 refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg g) fun _ _ => ?_
  exact (matrixLinearDef_216 (IsUltrametricDist.norm_intCast_le_one _ _) _).trans ((norm_sum_eq_lem_28 (IsUltrametricDist.norm_intCast_le_one _ _) _).trans
    ((norm_le_lem_1184 (norm_nonneg g)).1 le_rfl _ _))
theorem suppSumDef (g : CoreArithmeticNs1920 D₀.n K) (j) : t.ex K g *ᵥ Pi.single j 1 =
    ∑ k, mvpolyPolyMvpolyDef_106 K (MatrixLinearNs806.matrixMatrixDef_106 (t.O j k)) *ᵥ mvpolyPolyMvpolyDef_106 K ι *ᵥ g *ᵥ (Int.castRingHom K ∘ t.x j k) := by
  rw [mulVec_single_one]
  show ∑ k, (t.O j k * t.J).map (Int.castRingHom K) *ᵥ g *ᵥ (Int.castRingHom K ∘ t.x j k) = _
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.map_mul, ← mulVec_mulVec, ← congrArg (mvpolyPolyMvpolyDef_106 K) t.j]
  have q : ∀ {a b : ℕ} (A : CombinatoricsGraphNs978 a b ℤ), mvpolyPolyMvpolyDef_106 K (MatrixLinearNs806.matrixMatrixDef_106 A) = A.map (Int.castRingHom K) := fun A => Matrix.ext fun _ _ => Rat.cast_intCast _
  rw [q, q]
theorem core_arithmetic_eq_lem_23546 : t.ex K 1 = 1 := Matrix.ext fun i j => by
  have := congrArg (Int.castRingHom K) (congrFun (t.one j) i)
  simp only [ex, LinearMap.coe_mk, AddHom.coe_mk, of_apply, one_mulVec, ← sum_eq_lem_322, Finset.sum_apply, Function.comp_apply, map_sum] at this ⊢
  rw [this, one_apply, Pi.single_apply, apply_ite (Int.castRingHom K), map_one, map_zero]
include t in
theorem top {V : CoreArithmeticNs2466 D.n K} (h : ∀ ω ∈ coeff_eq_lem_6 D.L ℚ, ∀ a, mvpolyPolyMvpolyDef_106 K ω *ᵥ mvpolyPolyMvpolyDef_106 K ι *ᵥ a ∈ V) (v : IsPolynomialRingsEqPred490 D.n K) : v ∈ V := by
  rw [pi_eq_sum_univ' v]
  refine sum_mem fun j _ => V.smul_mem _ ?_
  rw [← one_mulVec (Pi.single j 1), ← t.core_arithmetic_eq_lem_23546, suppSumDef]
  exact sum_mem fun k _ => h _ (t.o j k) _
include t in
theorem inj {A B : CombinatoricsGraphNs978 D.n r K} (h : ∀ ω ∈ coeff_eq_lem_6 D.L K, derivMvpolyPolyDef_2 ι K * ω * A = derivMvpolyPolyDef_2 ι K * ω * B) : A = B :=
  ext_iff_mulVec.2 fun v => sub_eq_zero.1 (linear_recurrence_eq_zero_lem_42 D.mem fun i => t.top (V := LinearMap.ker
    ((dotProductBilin K K).flip (matrix_linear_mem_lem_2370 D.L K *ᵥ (A *ᵥ v - B *ᵥ v)))) (fun ω w a => show (mvpolyPolyMvpolyDef_106 K ω *ᵥ mvpolyPolyMvpolyDef_106 K ι *ᵥ a) ⬝ᵥ matrix_linear_mem_lem_2370 D.L K *ᵥ (A *ᵥ v - B *ᵥ v) = 0 by
      rw [matrix_linear_mem_lem_1862 (matrix_linear_mem_lem_1180 w), ← matrix_mem_lem_72, mulVec_mulVec _ (derivMvpolyPolyDef_2 ι K), mulVec_sub, mulVec_mulVec, h _ (matrix_linear_mem_lem_1180 w), mulVec_mulVec, sub_self,
        mulVec_zero, dotProduct_zero]) _)
include t in
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 {A B : CoreArithmeticNs1920 D.n K} (a : A ∈ mvpolyPolyDef_42 D.L K) (b : B ∈ mvpolyPolyDef_42 D.L K) (e : A * mvpolyPolyMvpolyDef_106 K ι = B * mvpolyPolyMvpolyDef_106 K ι) : A = B :=
  ext_iff_mulVec.2 (t.top (V := LinearMap.eqLocus A.mulVecLin B.mulVecLin) fun ω w v => show A *ᵥ _ = B *ᵥ _ by
    rw [mulVec_mulVec, mulVec_mulVec _ B, polynomial_rings_iff_lem_98.1 a _ (matrix_linear_mem_lem_1180 w), polynomial_rings_iff_lem_98.1 b _ (matrix_linear_mem_lem_1180 w), ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec _ A, e, mulVec_mulVec _ B])
variable {g g' : CoreArithmeticNs1920 D₀.n K} (h : g ∈ mvpolyPolyDef_42 D₀.L K)
include h
theorem complex_analytic_eq_lem_4 {ω} (c : ω ∈ coeff_eq_lem_6 D.L K) : derivMvpolyPolyDef_2 ι K * ω * t.ex K g = g * (derivMvpolyPolyDef_2 ι K * ω) := ext_of_mulVec_single fun j => by
  conv_rhs => rw [← one_mulVec (Pi.single j 1), ← t.core_arithmetic_eq_lem_23546]
  rw [← mulVec_mulVec, suppSumDef, suppSumDef, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := polynomial_rings_iff_lem_98.1 h _ (matrix_linear_mem_lem_2046 t.logHeightFinrankDef_2 (mul_mem c (matrix_linear_mem_lem_1180 (t.o j k))))
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_one] at this ⊢
  rw [this]
theorem matrix_mem_lem_270 : t.ex K g * mvpolyPolyMvpolyDef_106 K ι = mvpolyPolyMvpolyDef_106 K ι * g := t.inj fun ω c => by
  rw [← Matrix.mul_assoc, t.complex_analytic_eq_lem_4 h c, Matrix.mul_assoc g, polynomial_rings_iff_lem_98.1 h _ (matrix_linear_mem_lem_2046 t.logHeightFinrankDef_2 c), Matrix.mul_assoc]
theorem matrix_mem_lem_200 : t.ex K g ∈ mvpolyPolyDef_42 D.L K := polynomial_rings_iff_lem_98.2 fun X c' => t.inj fun ω c => by
  rw [← Matrix.mul_assoc, t.complex_analytic_eq_lem_4 h c, ← Matrix.mul_assoc _ X, Matrix.mul_assoc _ ω, t.complex_analytic_eq_lem_4 h (mul_mem c c')]
  simp only [Matrix.mul_assoc]
theorem complex_analytic_eq_lem_660 {A} (a : A ∈ mvpolyPolyDef_42 D.L K) (e : A * mvpolyPolyMvpolyDef_106 K ι = mvpolyPolyMvpolyDef_106 K ι * g) : t.ex K g = A := t.matrix_linear_eq_of_mvpoly_poly_lem_8 (t.matrix_mem_lem_200 h) a ((t.matrix_mem_lem_270 h).trans e.symm)
theorem exp_eq_zero_lem_6 (h' : g' ∈ mvpolyPolyDef_42 D₀.L K) : t.ex K (g * g') = t.ex K g * t.ex K g' :=
  t.complex_analytic_eq_lem_660 (mul_mem h h') (mul_mem (t.matrix_mem_lem_200 h) (t.matrix_mem_lem_200 h')) (by
    rw [Matrix.mul_assoc, t.matrix_mem_lem_270 h', ← Matrix.mul_assoc, t.matrix_mem_lem_270 h, Matrix.mul_assoc])
omit h in
theorem matrix_linear_eq_lem_928 (x : IsPolynomialRingsEqPred490 D₀.n K) : t.ex K (ad D₀.L K x) = ad D.L K (mvpolyPolyMvpolyDef_106 K ι *ᵥ x) := t.complex_analytic_eq_lem_660 (matrix_linear_mem_lem_688 x) (matrix_linear_mem_lem_688 _) (t.logHeightFinrankDef_2.matrix_det_eq_lem_2 K x).symm
theorem complex_analytic_eq_zero_lem_18 (a : MatrixLinearNs2814 D₀.L g) : MatrixLinearNs2814 D.L (t.ex K g) := t.top (V := LinearMap.eqLocus (LinearMap.mulLeft K (t.ex K g) ∘ₗ matrixDef_478 D.L K)
  (LinearMap.mulRight K (t.ex K g) ∘ₗ matrixDef_478 D.L K ∘ₗ (t.ex K g).mulVecLin)) fun ω w v =>
    show t.ex K g * ad D.L K _ = ad D.L K (t.ex K g *ᵥ _) * t.ex K g by
      have c := matrix_linear_mem_lem_1180 (R := K) w
      rw [mulVec_mulVec _ (t.ex K g), polynomial_rings_iff_lem_98.1 (t.matrix_mem_lem_200 h) _ c, ← mulVec_mulVec, submodule_matrix_mem_lem_6 c, submodule_matrix_mem_lem_6 c, ← mul_assoc, polynomial_rings_iff_lem_98.1 (t.matrix_mem_lem_200 h) _ c,
        mulVec_mulVec, t.matrix_mem_lem_270 h, ← mulVec_mulVec, mul_assoc, mul_assoc, ← t.matrix_linear_eq_lem_928, ← t.matrix_linear_eq_lem_928, ← t.exp_eq_zero_lem_6 h (matrix_linear_mem_lem_688 _),
        ← t.exp_eq_zero_lem_6 (matrix_linear_mem_lem_688 _) h, a]
theorem matrix_exp_eq_lem (i : g * g' = 1) : t.ex K g * t.ex K g' = 1 := by rw [← t.exp_eq_zero_lem_6 h (matrix_linear_mem_lem_1048 h i), i, core_arithmetic_eq_lem_23546]
omit h
theorem matrix_linear_le_lem_68 {a} (m : g ∈ Algebra.adjoin K {ad D₀.L K a}) : t.ex K g ∈ Algebra.adjoin K {ad D.L K (mvpolyPolyMvpolyDef_106 K ι *ᵥ a)} := by
  have l : Algebra.adjoin K {ad D₀.L K a} ≤ mvpolyPolyDef_42 D₀.L K := Algebra.adjoin_le (Set.singleton_subset_iff.2 (matrix_linear_mem_lem_688 a))
  induction m using Algebra.adjoin_induction with
  | mem g m => exact Algebra.subset_adjoin (m ▸ t.matrix_linear_eq_lem_928 a)
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, core_arithmetic_eq_lem_23546]; exact Subalgebra.smul_mem _ (one_mem _) c
  | add a b _ _ p q => rw [map_add]; exact add_mem p q
  | mul a b u v p q => rw [t.exp_eq_zero_lem_6 (l u) (l v)]; exact mul_mem p q
theorem matrix_linear_exists_of_prime_lem_14 {l : ℕ} [Fact l.Prime] {g : CoreArithmeticNs1920 D₀.n ℚ_[l]} (h : g ∈ mvpolyPolyDef_42 D₀.L ℚ_[l]) (a : matrixDef_514 D₀.L g) : matrixDef_514 D.L (t.ex _ g) :=
  norm_le_lem_928 (t.complex_analytic_eq_zero_lem_18 h a.1.2) (mul_eq_one_comm.1 (t.matrix_exp_eq_lem h (matrix_linear_eq_lem_110 a.1).1)) ((norm_le_lem_1184 one_pos.le).1 ((t.sum_exists_lem_152 _).trans
    ((norm_le_lem_1184 one_pos.le).2 a.2.1))) ((norm_le_lem_1184 one_pos.le).1 ((t.sum_exists_lem_152 _).trans ((norm_le_lem_1184 one_pos.le).2 a.2.2)))
include t in
theorem cen {ω} (w : ω ∈ W.IsMvpolyPolyExistsPred54 D₀) : ∃ ω' ∈ W.IsMvpolyPolyExistsPred54 D, ι * ω = ω' * ι := by
  have h : ω ∈ mvpolyPolyDef_42 D₀.L ℚ := polynomial_rings_iff_lem_98.2 fun X c => matrix_linear_eq_lem_2360 D₀.mem (mvpoly_poly_eq_lem_914.2 w) c
  refine ⟨t.ex ℚ ω, t.top (V := LinearMap.eqLocus (LinearMap.mulLeft ℚ (t.ex ℚ ω) ∘ₗ matrixDef_478 D.L ℚ)
    (LinearMap.mulRight ℚ (t.ex ℚ ω) ∘ₗ matrixDef_478 D.L ℚ)) fun X c v => show _ * ad D.L ℚ _ = ad D.L ℚ _ * _ from ?_, (t.matrix_mem_lem_270 h).symm⟩
  rw [submodule_matrix_mem_lem_6 (matrix_linear_mem_lem_1180 c), ← mul_assoc, polynomial_rings_iff_lem_98.1 (t.matrix_mem_lem_200 h) _ (matrix_linear_mem_lem_1180 c), mul_assoc, mul_assoc, ← t.matrix_linear_eq_lem_928, ← t.exp_eq_zero_lem_6 h (matrix_linear_mem_lem_688 _),
    ← t.exp_eq_zero_lem_6 (matrix_linear_mem_lem_688 _) h, w]
end MatrixLinearNs312
omit [CharZero K]
theorem polynomial_rings_eq_of_mvpoly_poly_lem_664 {α α' : CoreArithmeticNs1920 D.n ℚ} (a : MatrixLinearNs2814 D.L α) (i : α * α' = 1) {x} (h : x ∈ D.X) (h' : coreArithmeticDef_224 α x ∈ D.X) : D.Hom D α :=
  ⟨a, fun y u => (connectedComponentIn_eq h').ge (artin_galois_mem_of_cont_lem (α := submoduleMatrixMatrixDef_2 α) (fun _ => (matrix_eq_lem_1494 (Rat.castHom ℝ) a).matrix_linear_nonempty_lem_12
    ((matrix_eq_lem_2850 α α').symm.trans ((congrArg submoduleMatrixMatrixDef_2 i).trans matrix_eq_lem_870))) ((connectedComponentIn_eq h).le u))⟩
end PureShimura.E7
