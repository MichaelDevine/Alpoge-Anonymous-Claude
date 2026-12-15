import Proofs.MatrixLinear.CoreArithmeticNs300MatrixInjEq
import Proofs.MatrixLinear.CoreArithmeticNs170Cont18
import Proofs.CombinatoricsGraph.USumNeZero
import Proofs.LinearRecurrence.CombinatoricsGraphNs184SchemesCurvesLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs300
open Matrix Finset NormedSpace PureShimura.L
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 IsPolynomialRingsNeZeroPred CoreArithmeticNs4008 Pair IsMatrixMatrixExistsPred24 IsMatrixPrimeNormExistsPred4 WittSubspaceNs304)
open CoreArithmeticNs3740 (matrixMatrixDef_106 MatrixLinearNs974 ArtinGaloisNs2300 MatrixStruct80 polynomial_rings_eq_of_matrix_lem_166 matrix_linear_eq_lem_5424 ConvexMeasureCellNs6 CoreArithmeticNs466)
open CoreArithmeticNs3740.A MatrixLinearNs1676 MatrixLinearNs1676.MatrixLinearNs2072
open MatrixLinearNs1676.CoreArithmeticNs170 hiding M
variable {D H H' H₁ : PolynomialRingsNs280} {m : ℕ} {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a f : CoreArithmeticNs1920 m ℚ} {z G : CoreArithmeticNs1920 m ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {e : Fin 2 → CoreArithmeticNs1920 m ℚ}
  {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {c : IsPolynomialRingsEqPred490 D.n ℝ} {c' : IsPolynomialRingsEqPred490 H.n ℝ} {l : CoreArithmeticNs1920 D.n ℚ}
theorem matrix_linear_eq_lem_120 {R : Type} [CommRing R] {i j k k' : ℕ} {A : Matrix (Fin i) (Fin k) R} {B : Matrix (Fin k) (Fin j) R}
    {A' : Matrix (Fin i) (Fin k') R} {B' : Matrix (Fin k') (Fin j) R} (h : A * B = A' * B') (v : IsPolynomialRingsEqPred490 j R) :
    A *ᵥ B *ᵥ v = A' *ᵥ B' *ᵥ v := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem matrix_linear_eq_zero_of_submodule_lem_20 {n : ℕ} {W : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ)} (h : ∀ x, matrix_linear_prop_of_prime_lem_26 x ∈ W) (v : IsPolynomialRingsEqPred490 n ℝ) : v ∈ W := submodule_iff_lem_198.2 (fun x _ => h x) matrix_linear_mem_lem_2534
theorem matrix_linear_eq_zero_lem_1504 {n : ℕ} {v : IsPolynomialRingsEqPred490 n ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, f ∘ v = 0) : v = 0 :=
  funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => congrFun (h f) i
variable (ρ) in
def core_arithmetic_le_lem_4244 : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] CoreArithmeticNs1920 m ℚ := Fintype.linearCombination ℚ ρ
theorem core_arithmetic_eq_lem_24018 (x : IsPolynomialRingsEqPred490 D.n ℚ) : up ℝ (core_arithmetic_le_lem_4244 ρ x) = contDef_18 ρ (matrix_linear_prop_of_prime_lem_26 x) := sum_eq_lem_2360 x
theorem matrix_eq_lem_1770 (f : ℝ →ₗ[ℚ] ℚ) (v : IsPolynomialRingsEqPred490 D.n ℝ) : (contDef_18 ρ v).map f = core_arithmetic_le_lem_4244 ρ (f ∘ v) := Matrix.ext fun i j => by
  simp [contDef_18, core_arithmetic_le_lem_4244, Fintype.linearCombination_apply, Matrix.sum_apply, artin_galois_iff_lem_86, mul_comm (v _), ← Rat.smul_def, mul_comm (ρ _ _ _)]
variable (ρ a φ) in
def PolynomialRingsNs1066 : Set (CoreArithmeticNs1920 m ℚ) := insert a (Set.range fun i => core_arithmetic_le_lem_4244 ρ (φ *ᵥ Pi.single i 1))
theorem separable_eq_lem_16 {Z : Type} [CommRing Z] [Algebra ℚ Z] (x : IsPolynomialRingsEqPred490 H.n Z) :
    ∑ j, (φ.map (algebraMap ℚ Z) *ᵥ x) j • up Z (ρ j) = ∑ i, x i • up Z (core_arithmetic_le_lem_4244 ρ (φ *ᵥ Pi.single i 1)) := by
  simp only [core_arithmetic_le_lem_4244, Fintype.linearCombination_apply, mulVec_single_one, map_sum, map_smul, smul_sum, mulVec, dotProduct, sum_smul,
    mul_comm _ (x _), mul_smul, map_apply, algebraMap_smul]
  exact sum_comm
theorem sum_mem_of_submodule_lem_6 {Z : Type} [CommRing Z] [Algebra ℚ Z] {W : Submodule Z (CoreArithmeticNs1920 m Z)} (h : ∀ x, up Z (core_arithmetic_le_lem_4244 ρ (φ *ᵥ Pi.single x 1)) ∈ W)
    (x : IsPolynomialRingsEqPred490 H.n Z) : ∑ j, (φ.map (algebraMap ℚ Z) *ᵥ x) j • up Z (ρ j) ∈ W := separable_eq_lem_16 x ▸ sum_mem fun i _ => W.smul_mem _ (h i)
structure MatrixLinearNs2122 (H D : PolynomialRingsNs280) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : IsPolynomialRingsEqPred490 D.n ℝ) : Prop where
  s : IsPolynomialRingsNeZeroPred H
  inj : Function.Injective (submoduleMatrixMatrixDef_2 φ).mulVec
  hom : ∀ x v, ad D.L ℝ (submoduleMatrixMatrixDef_2 φ *ᵥ x) *ᵥ submoduleMatrixMatrixDef_2 φ *ᵥ v = submoduleMatrixMatrixDef_2 φ *ᵥ ad H.L ℝ x *ᵥ v
  submoduleDef_248 : ∀ v, ad D.L ℝ c *ᵥ submoduleMatrixMatrixDef_2 φ *ᵥ v = 0
  cen : (∀ ω ∈ IsMvpolyPolyExistsPred54 D, ∃ ω' ∈ IsMvpolyPolyExistsPred54 H, ω * φ = φ * ω') ∧ ∀ ω' ∈ IsMvpolyPolyExistsPred54 H, ∃ ω ∈ IsMvpolyPolyExistsPred54 D, ω * φ = φ * ω'
theorem artin_galois_le_lem_2990 (s : MatrixStruct80 D l H φ c) : MatrixLinearNs2122 H D φ c := ⟨s.hom.1, (injective_iff_map_eq_zero (submoduleMatrixMatrixDef_2 φ).mulVecLin).2 fun v k => matrix_linear_eq_zero_lem_1504 fun f =>
    (LinearMap.ker_eq_bot'.1 (show LinearMap.ker φ.mulVecLin = ⊥ from Submodule.finrank_eq_zero.1 (by
      have := φ.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = H.n from s.hom.2.1] at this
      omega))) _ ((matrix_iff_lem_134 f φ v).symm.trans ((congrArg (f ∘ ·) k).trans (funext fun _ => map_zero f))),
  fun x v => matrix_linear_eq_zero_of_submodule_lem_20 (W := LinearMap.eqLocus ((mulVecBilin ℝ ℝ).flip (submoduleMatrixMatrixDef_2 φ *ᵥ v) ∘ₗ matrixDef_478 D.L ℝ ∘ₗ (submoduleMatrixMatrixDef_2 φ).mulVecLin)
    ((submoduleMatrixMatrixDef_2 φ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip v ∘ₗ matrixDef_478 H.L ℝ)) (fun x => matrix_linear_eq_lem_120 (show ad D.L ℝ (submoduleMatrixMatrixDef_2 φ *ᵥ matrix_linear_prop_of_prime_lem_26 x) * submoduleMatrixMatrixDef_2 φ = submoduleMatrixMatrixDef_2 φ * ad H.L ℝ (matrix_linear_prop_of_prime_lem_26 x) by
      rw [matrix_eq_lem_1592, matrix_eq_lem_2154, matrix_eq_lem_2154, ← matrix_eq_lem_2850, ← (s.hom.2.2 x).1, matrix_eq_lem_2850]) v) x,
  matrix_linear_eq_zero_of_submodule_lem_20 (W := LinearMap.ker ((ad D.L ℝ c).mulVecLin ∘ₗ (submoduleMatrixMatrixDef_2 φ).mulVecLin)) fun x => (congrArg _ (matrix_eq_lem_1592 φ x)).trans (s.hom.2.2 x).2, s.cen⟩
theorem matrix_linear_eq_lem_2068 (s : IsPolynomialRingsNeZeroPred D) : MatrixLinearNs2122 D D 1 0 := ⟨s, fun _ _ => by simp [matrix_eq_lem_870], by simp [matrix_eq_lem_870], by simp [sum_eq_zero_lem_176],
  fun ω k => ⟨ω, k, by simp⟩, fun ω k => ⟨ω, k, by simp⟩⟩
theorem MatrixLinearNs2122.comp (u : MatrixLinearNs2122 H D φ c) (v : MatrixLinearNs2122 H' H φ' c') : MatrixLinearNs2122 H' D (φ * φ') (submoduleMatrixMatrixDef_2 φ *ᵥ c' + c) :=
  ⟨v.s, fun _ _ k => v.inj (u.inj (by simpa only [matrix_eq_lem_2850, mulVec_mulVec] using k)),
    fun _ _ => by simp only [matrix_eq_lem_2850, ← mulVec_mulVec, u.hom, v.hom],
    fun _ => by simp only [matrix_eq_lem_2850, ← mulVec_mulVec, matrix_linear_eq_lem_7480, add_mulVec, u.hom, u.submoduleDef_248, v.submoduleDef_248, mulVec_zero, add_zero],
    fun ω k => (u.cen.1 ω k).elim fun ω' k => (v.cen.1 ω' k.1).imp fun _ r => ⟨r.1, by
      rw [← Matrix.mul_assoc, k.2, Matrix.mul_assoc, r.2, Matrix.mul_assoc]⟩,
    fun ω k => (v.cen.2 ω k).elim fun ω' k => (u.cen.2 ω' k.1).imp fun _ r => ⟨r.1, by
      rw [← Matrix.mul_assoc, r.2, Matrix.mul_assoc, k.2, Matrix.mul_assoc]⟩⟩
open scoped Matrix.Norms.Operator in
theorem MatrixLinearNs2122.exp (u : MatrixLinearNs2122 H D φ c) (x : IsPolynomialRingsEqPred490 H.n ℝ) : exp (ad D.L ℝ (submoduleMatrixMatrixDef_2 φ *ᵥ x)) * submoduleMatrixMatrixDef_2 φ = submoduleMatrixMatrixDef_2 φ * exp (ad H.L ℝ x) := by
  have k : ∀ i, ad D.L ℝ (submoduleMatrixMatrixDef_2 φ *ᵥ x) ^ i * submoduleMatrixMatrixDef_2 φ = submoduleMatrixMatrixDef_2 φ * ad H.L ℝ x ^ i := fun i => mulVec_injective (funext fun v => by
    induction i with
    | zero => simp
    | succ i k => simp only [pow_succ', ← mulVec_mulVec] at k ⊢; rw [k, u.hom])
  refine mulVec_injective (funext fun v => ?_)
  have s := (exp_series_hasSum_exp' (𝕂 := ℝ) (ad D.L ℝ (submoduleMatrixMatrixDef_2 φ *ᵥ x))).mapL (LinearMap.toContinuousLinearMap ((mulVecBilin ℝ ℝ).flip (submoduleMatrixMatrixDef_2 φ *ᵥ v)))
  have s' := (exp_series_hasSum_exp' (𝕂 := ℝ) (ad H.L ℝ x)).mapL (LinearMap.toContinuousLinearMap ((submoduleMatrixMatrixDef_2 φ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip v))
  simp only [map_smul] at s s'
  simpa only [← mulVec_mulVec] using! s.unique (s'.congr_fun fun i => congrArg _ (matrix_linear_eq_lem_120 (k i) v))
theorem matrix_linear_eq_zero_lem_860 (s : IsPolynomialRingsNeZeroPred H) {W : Set (IsPolynomialRingsEqPred490 H.n ℝ)} (i : ∀ x, ∀ v ∈ W, ad H.L ℝ x *ᵥ v ∈ W) {N : Type} [AddCommGroup N] [Module ℚ N]
    (δ : IsPolynomialRingsEqPred490 H.n ℚ →ₗ[ℚ] N) (h : ∀ v ∈ W, ∀ f : ℝ →ₗ[ℚ] ℚ, δ (f ∘ v) = 0) : (∀ v ∈ W, v = 0) ∨ ∀ x, δ x = 0 := by
  refine (s.2 (Submodule.span ℚ {x | ∃ v ∈ W, ∃ f : ℝ →ₗ[ℚ] ℚ, f ∘ v = x}) fun x y r => Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap
    (ad H.L ℚ x).mulVecLin _)).2 ?_ r)).imp (fun k v p => matrix_linear_eq_zero_lem_1504 fun f => k.le (Submodule.subset_span ⟨v, p, f, rfl⟩))
    fun k x => (Submodule.span_le (p := LinearMap.ker δ)).2 ?_ (k.ge (Submodule.mem_top (x := x)))
  · rintro _ ⟨v, p, f, rfl⟩
    exact Submodule.subset_span ⟨_, i (matrix_linear_prop_of_prime_lem_26 x) v p, f, by rw [matrix_eq_lem_2154, matrix_iff_lem_134]; rfl⟩
  rintro _ ⟨v, p, f, rfl⟩
  exact h v p f
theorem matrix_linear_eq_zero_lem_1166 (s : MatrixStruct80 D l H φ c) : l * φ = φ := by
  have k : ∀ x, ∀ v ∈ MatrixLinearNs826.MatrixLinearNs1796.mvpolyPolySumDef H, submoduleMatrixMatrixDef_2 (l * φ - φ) *ᵥ ad H.L ℝ x *ᵥ v = 0 := fun x => (Submodule.span_le (p := LinearMap.ker
    ((submoduleMatrixMatrixDef_2 (l * φ - φ)).mulVecLin ∘ₗ (ad H.L ℝ x).mulVecLin))).2 fun y p => (MatrixLinearNs826.MatrixLinearNs1796.derivDef_58 _ y (submoduleMatrixMatrixDef_2 (l * φ - φ)).mulVecLin).unique
      ((hasDerivAt_const _ (c - submoduleMatrixMatrixDef_2 l *ᵥ c)).congr_of_eventuallyEq (.of_forall fun r => by
        have : submoduleMatrixMatrixDef_2 l *ᵥ (submoduleMatrixMatrixDef_2 φ *ᵥ _ + c) = submoduleMatrixMatrixDef_2 φ *ᵥ _ + c := (s.IsAbsExistsPred156.subset ⟨_, (closed_abs_eq_lem_4 (matrix_linear_mem_lem_1518 (r • x))).2 y p, rfl⟩).2
        rw [matrix_linear_eq_zero_lem_1314, mulVec_add] at this
        simp only [mulVecLin_apply, show submoduleMatrixMatrixDef_2 (l * φ - φ) = submoduleMatrixMatrixDef_2 l * submoduleMatrixMatrixDef_2 φ - submoduleMatrixMatrixDef_2 φ from matrix_eq_lem_2850 l φ ▸ Matrix.ext fun _ _ => Rat.cast_sub _ _,
          sub_mulVec, ← mulVec_mulVec]
        linear_combination this))
  refine (matrix_linear_eq_zero_lem_860 s.hom.1 (W := {v ∈ MatrixLinearNs826.MatrixLinearNs1796.mvpolyPolySumDef H | submoduleMatrixMatrixDef_2 (l * φ - φ) *ᵥ v = 0}) (fun x v p => ⟨MatrixLinearNs826.MatrixLinearNs1796.mvpolyPolyIdealDef_2 x p.1, k x v p.1⟩)
    (l * φ - φ).mulVecLin fun v p f => (matrix_iff_lem_134 f _ v).symm.trans ((congrArg (f ∘ ·) p.2).trans (funext fun _ => map_zero f))).elim
    (fun h => (s.hom.1.1 (matrix_linear_eq_zero_lem_210 H.mem (mulVec_injective (funext fun x => ?_)))).elim) fun h =>
      sub_eq_zero.1 (mulVec_injective (funext fun x => (h x).trans (zero_mulVec x).symm))
  have := Submodule.subset_span (R := ℝ) (MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_mem_lem_1022 (D := H))
  rw [matrix_eq_lem_1910, h _ ⟨MatrixLinearNs826.MatrixLinearNs1796.mvpolyPolyIdealDef_2 x this, k x _ this⟩, neg_zero, zero_mulVec]
theorem matrix_linear_mem_of_submodule_lem_246 {v : IsPolynomialRingsEqPred490 D.n ℝ} {S : Set (CoreArithmeticNs1920 m ℚ)} (h : ∀ s ∈ S, Commute (up ℝ s) (contDef_18 ρ v)) {W : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)}
    (k : ∀ x, (∀ s ∈ S, Commute s (core_arithmetic_le_lem_4244 ρ x)) → matrix_linear_prop_of_prime_lem_26 x ∈ W) : v ∈ W :=
  (submodule_iff_lem_198 (U := (Subalgebra.centralizer ℚ S).toSubmodule.comap (core_arithmetic_le_lem_4244 ρ))).2 k (matrix_linear_iff_lem_1258.2 fun f s p => matrix_eq_lem_1770 f v ▸
    (matrix_eq_lem_1370 f s _).1.symm.trans ((congrArg (Matrix.map · f) (h s p)).trans (matrix_eq_lem_1370 f s _).2))

variable (p : Pair D m ρ ψ a z t e)
include p
theorem matrix_linear_eq_lem_6374 : CoreArithmeticNs2466 ψ := ⟨p.cm.1, p.cm.2.1⟩
theorem matrix_linear_eq_lem_11238 : matrix_linear_le_lem_12 ψ a = -a := (matrix_linear_eq_lem_6374 p).iff.2 ((eq_neg_of_add_eq_zero_left p.cm.2.2.1).trans (mul_neg _ _).symm)
theorem matrix_linear_eq_lem_2710 (v : IsPolynomialRingsEqPred490 D.n ℝ) : matrix_linear_le_lem_12 ψ (contDef_18 ρ v) = -contDef_18 ρ v := (matrix_linear_eq_lem_6374 p).iff.2 ((artin_galois_eq_zero_lem_764 p v).trans (mul_neg _ _).symm)
theorem matrix_linear_eq_lem_5936 (v : IsPolynomialRingsEqPred490 D.n ℚ) : matrix_linear_le_lem_12 ψ (core_arithmetic_le_lem_4244 ρ v) = -core_arithmetic_le_lem_4244 ρ v := matrix_inj_eq_lem_44 (K := ℝ) (by rw [← matrix_linear_eq_lem_2800, map_neg, core_arithmetic_eq_lem_24018, matrix_linear_eq_lem_2710 p])
theorem matrix_linear_le_of_matrix_lem_2 (x y : IsPolynomialRingsEqPred490 D.n ℝ) : contDef_18 ρ (ad D.L ℝ x *ᵥ y) = contDef_18 ρ x * contDef_18 ρ y - contDef_18 ρ y * contDef_18 ρ x := sum_eq_lem_454 p x y
theorem mvpolyPolyIdealDef_138 {y : IsPolynomialRingsEqPred490 D.n ℝ} (k : MatrixLinearProductsNs ρ ψ z y) : PolynomialRingsNs8 ψ (matrixDef_326 ρ z y) := fun x u => coreArithmeticDef_2916 k (by
  have : matrix_linear_le_lem_12 ψ (matrixDef_326 ρ z y) = -matrixDef_326 ρ z y := by
    rw [matrixDef_326, map_add, map_smul, complex_analytic_eq_lem_734, matrix_linear_eq_lem_2710 p, (matrix_linear_eq_lem_6374 p).iff.2 ((eq_neg_of_add_eq_zero_left p.cm.2.2.2.2.1).trans (mul_neg _ _).symm),
      neg_add, smul_neg]
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) ((matrix_linear_eq_lem_6374 p).iff.1 rfl)).trans ((mul_assoc _ _ _).trans ((congrArg _
    (((matrix_linear_eq_lem_6374 p).polynomialRingsDef_124 this u).smul_left (Real.pi / 2)).exp_left.symm).trans (mul_assoc _ _ _).symm))))
theorem polynomial_rings_le_lem_2 : ∃ ω ∈ IsMvpolyPolyExistsPred54 D, (∀ v, contDef_18 ρ (submoduleMatrixMatrixDef_2 ω *ᵥ v) = up ℝ a * up ℝ a * contDef_18 ρ v) ∧ IsMvpolyPolyExistsPred54 D ⊆ Algebra.adjoin ℚ {ω} :=
  p.cm.2.2.2.2.2.2.imp fun ω k => ⟨k.1, LinearMap.congr_fun (f := contDef_18 ρ ∘ₗ (submoduleMatrixMatrixDef_2 ω).mulVecLin) (g := LinearMap.mulLeft ℝ _ ∘ₗ contDef_18 ρ)
    ((Pi.basisFun ℝ _).ext fun i => by
      have := (sum_eq_lem_2360 fun j => ω j i).symm.trans (congrArg artin_galois_iff_lem_86 (k.2.1 i))
      simp only [sum_eq_lem_954, map_mul] at this
      simpa [← complex_analytic_eq_lem_734, submodule_mem_lem_64, ← mul_assoc] using! this), k.2.2⟩
variable (u : MatrixLinearNs2122 H D φ c)
include u
theorem matrix_linear_mem_of_submodule_matrix_lem_8 {ι : Matrix (Fin H.n) (Fin H₁.n) ℚ} {N X : ℕ} (b : IsMatrixPrimeNormExistsPred4 H₁ H ι N X) {W : Submodule ℝ (CoreArithmeticNs1920 m ℝ)}
    (k : ∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) (h : ∀ x, contDef_18 ρ (submoduleMatrixMatrixDef_2 φ *ᵥ submoduleMatrixMatrixDef_2 ι *ᵥ matrix_linear_prop_of_prime_lem_26 x) ∈ W) (v : IsPolynomialRingsEqPred490 H.n ℝ) : contDef_18 ρ (submoduleMatrixMatrixDef_2 φ *ᵥ v) ∈ W := by
  obtain ⟨ω₁, -, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := polynomial_rings_le_lem_2 p
  have s : ∀ ω ∈ Algebra.adjoin ℚ {ω₁}, ∀ v, contDef_18 ρ v ∈ W → contDef_18 ρ (up ℝ ω *ᵥ v) ∈ W := fun ω r => by
    induction r using Algebra.adjoin_induction with
    | mem _ r => exact fun v w => r ▸ (matrix_linear_le_lem_2040 v).symm ▸ k _ w
    | algebraMap r =>
      intro v w
      simpa [Algebra.algebraMap_eq_smul_one, smul_mulVec, Rat.cast_smul_eq_qsmul] using W.smul_mem (r : ℝ) w
    | add _ _ _ _ r s => exact fun v w => by simpa only [map_add, add_mulVec] using add_mem (r v w) (s v w)
    | mul _ _ _ _ r s => exact fun v w => by simpa only [map_mul, mulVec_mulVec] using r _ (s v w)
  refine matrix_linear_eq_zero_of_submodule_lem_20 (W := W.comap (contDef_18 ρ ∘ₗ (submoduleMatrixMatrixDef_2 φ).mulVecLin)) (fun x => show contDef_18 ρ (submoduleMatrixMatrixDef_2 φ *ᵥ matrix_linear_prop_of_prime_lem_26 x) ∈ W from matrix_eq_lem_1592 φ x ▸ core_arithmetic_eq_lem_24018 (ρ := ρ) _ ▸
    gen b (P := (W.restrictScalars ℚ).comap ((up ℝ).toLinearMap ∘ₗ core_arithmetic_le_lem_4244 ρ ∘ₗ φ.mulVecLin)) (fun ω r y => ?_) x) v
  obtain ⟨ω', r', w⟩ := u.cen.2 ω r
  show up ℝ (core_arithmetic_le_lem_4244 ρ (φ *ᵥ _)) ∈ W
  rw [← matrix_linear_eq_lem_120 w, core_arithmetic_eq_lem_24018, ← matrix_eq_lem_1592, ← matrix_eq_lem_1592, ← matrix_eq_lem_1592]
  exact s _ (polynomial_rings_le_lem_1078 r') _ (h y)
theorem IsMatrixLinearLePred72 : ∀ y ∈ LinearMap.range (contDef_18 ρ ∘ₗ (submoduleMatrixMatrixDef_2 φ).mulVecLin), up ℝ a * up ℝ a * y ∈ LinearMap.range (contDef_18 ρ ∘ₗ (submoduleMatrixMatrixDef_2 φ).mulVecLin) := by
  rintro _ ⟨v, rfl⟩
  obtain ⟨ω, o, matrix_linear_le_lem_2040, -⟩ := polynomial_rings_le_lem_2 p
  obtain ⟨ω', -, w⟩ := u.cen.1 ω o
  exact ⟨submoduleMatrixMatrixDef_2 ω' *ᵥ v, (congrArg _ (matrix_linear_eq_lem_120 (by rw [← matrix_eq_lem_2850, ← w, matrix_eq_lem_2850]) v)).trans (matrix_linear_le_lem_2040 _)⟩
theorem matrix_linear_ne_zero_lem_638 (v : IsPolynomialRingsEqPred490 H.n ℝ) : Commute (contDef_18 ρ c) (contDef_18 ρ (submoduleMatrixMatrixDef_2 φ *ᵥ v)) := sub_eq_zero.1 ((matrix_linear_le_of_matrix_lem_2 p _ _).symm.trans (by rw [u.submoduleDef_248, map_zero]))
theorem artin_galois_mem_lem_1026 (k : ∀ v, Commute (up ℝ f) (contDef_18 ρ (submoduleMatrixMatrixDef_2 φ *ᵥ v))) {x : IsPolynomialRingsEqPred490 H.n ℚ} (h : contDef_18 ρ (submoduleMatrixMatrixDef_2 φ *ᵥ matrix_linear_prop_of_prime_lem_26 x) * up ℝ f ≠ 0) :
    ∀ v, contDef_18 ρ (submoduleMatrixMatrixDef_2 φ *ᵥ v) * up ℝ f = 0 → v = 0 :=
  (matrix_linear_eq_zero_lem_860 u.s (W := {v | contDef_18 ρ (submoduleMatrixMatrixDef_2 φ *ᵥ v) * up ℝ f = 0}) (fun x v (r : _ = _) => show _ = _ by
    rw [← u.hom, matrix_linear_le_of_matrix_lem_2 p, sub_mul, mul_assoc, r, mul_assoc, ← (k x).eq, ← mul_assoc _ (up ℝ f), r, mul_zero, zero_mul, sub_zero])
    (LinearMap.mulRight ℚ f ∘ₗ core_arithmetic_le_lem_4244 ρ ∘ₗ φ.mulVecLin) fun v (r : _ = _) g => show core_arithmetic_le_lem_4244 ρ (φ *ᵥ _) * f = 0 by
      rw [← matrix_iff_lem_134, ← matrix_eq_lem_1770, ← (matrix_eq_lem_1370 g f _).2, r, Matrix.map_zero _ (map_zero g)]).resolve_right fun r => h (by
    rw [matrix_eq_lem_1592, ← core_arithmetic_eq_lem_24018, ← map_mul]; exact (congrArg _ (r x)).trans (map_zero _))
theorem matrix_linear_eq_lem_78 : ∀ β ∈ CoreArithmeticNs4008 H, ∃ h ∈ CoreArithmeticNs4008 D, ∃ A, Lift ρ ψ a h A ∧ h * submoduleMatrixMatrixDef_2 φ = submoduleMatrixMatrixDef_2 φ * β ∧
    ∀ y, (∀ v, Commute y (contDef_18 ρ (submoduleMatrixMatrixDef_2 φ *ᵥ v))) → Commute y A := by
  suffices k : ∀ P : CoreArithmeticNs1920 H.n ℝ → Prop, P 1 → (∀ g x, P g → P (exp (ad H.L ℝ x) * g)) → ∀ β ∈ CoreArithmeticNs4008 H, P β from
    k _ ⟨1, matrix_linear_mem_lem_1212, 1, core_arithmetic_eq_lem_198, by simp, fun _ _ => .one_right _⟩ fun g x ⟨h, r, A, r1, r2, matrix_linear_le_lem_238⟩ => ⟨_, matrix_linear_mem_lem_2124 (matrix_linear_mem_lem_1518 _) r, _, matrix_linear_eq_lem_102 (matrix_linear_eq_lem_616 p (submoduleMatrixMatrixDef_2 φ *ᵥ x)) r1, by
    rw [Matrix.mul_assoc, r2, ← Matrix.mul_assoc, u.exp, Matrix.mul_assoc], fun y s => (s x).exp_right.mul_right (matrix_linear_le_lem_238 y s)⟩
  exact fun P o k => linear_recurrence_le_lem_38 isPreconnected_connectedComponentIn subset_rfl matrix_linear_mem_lem_1212 Filter.univ_mem (fun g _ x _ _ => ⟨k g x, fun r => by
    simpa only [← mul_assoc, matrix_linear_eq_lem_11984, mul_eq_one_comm.1 (L.core_arithmetic_eq_lem_19690 (ad H.L ℝ x)), one_mul] using k _ (-x) r⟩) o
theorem submodule_prop_lem {y : IsPolynomialRingsEqPred490 H.n ℝ} (hy : submoduleMatrixMatrixDef_2 φ *ᵥ y + c ∈ D.X) (k : MatrixLinearProductsNs ρ ψ z (submoduleMatrixMatrixDef_2 φ *ᵥ y + c)) :
    CombinatoricsGraphNs1088 (Algebra.adjoin ℚ (PolynomialRingsNs1066 ρ a φ)).toSubmodule := submodule_prop_lem_10 k (by
  rintro _ (rfl | ⟨i, rfl⟩)
  · refine ⟨_, neg_mem (Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩), (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (matrix_linear_eq_lem_2466 p)).trans ?_)⟩
    simpa only [neg_mul, mul_neg, mul_assoc] using! congrArg (fun w => -(artin_galois_iff_lem_86 ψ * w)) (matrix_linear_mem_lem_486 p (Commute.refl _) (matrix_linear_eq_lem_3282 p _).symm).eq
  refine ⟨-contDef_18 ρ (submoduleMatrixMatrixDef_2 φ *ᵥ matrixDef_210 H.L y *ᵥ matrix_linear_prop_of_prime_lem_26 (Pi.single i 1)), neg_mem (sum_mem_of_submodule_lem_6 (ρ := ρ) (φ := φ) (W := (Algebra.adjoin ℝ (up ℝ '' PolynomialRingsNs1066 ρ a φ)).toSubmodule)
    (fun j => Algebra.subset_adjoin ⟨_, .inr ⟨j, rfl⟩, rfl⟩) _), ?_⟩
  have := matrix_linear_eq_lem_4548 p hy (submoduleMatrixMatrixDef_2 φ *ᵥ matrix_linear_prop_of_prime_lem_26 (Pi.single i 1))
  simp only [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, matrix_linear_eq_lem_7480, u.hom, u.submoduleDef_248, add_zero] at this
  simp only [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, core_arithmetic_eq_lem_24018, ← matrix_eq_lem_1592]
  refine (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (artin_galois_eq_zero_lem_764 p _)).trans ?_)
  simpa only [neg_mul, mul_neg, mul_assoc] using! congrArg (fun w => -(artin_galois_iff_lem_86 ψ * w)) this)
omit u
variable (inj : Function.Injective (contDef_18 ρ)) {q : ℕ} (q0 : 0 < q) (dq : ∀ k, q • up ℝ (ρ k) ∈ Λ m) (IsHasSumEqPred : (matrix_linear_mem_lem_2370 D.L ℤ).det ∣ q)
include inj q0 dq IsHasSumEqPred
theorem matrix_linear_exists_lem_184 {x : IsPolynomialRingsEqPred490 D.n ℝ} (h : contDef_18 ρ x ∈ Λ m) : ∃ y : IsPolynomialRingsEqPred490 D.n ℤ, ∀ i, (y i : ℝ) = q ^ 2 * x i := by
  obtain ⟨x, rfl⟩ : ∃ y, matrix_linear_prop_of_prime_lem_26 y = x := by
    obtain ⟨g, k⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    obtain ⟨y, r⟩ := (lam h).2.2.2
    exact ⟨g ∘ x, inj (by rw [← core_arithmetic_eq_lem_24018, ← matrix_eq_lem_1770, ← r]; exact congrArg _ (Matrix.ext fun _ _ => LinearMap.congr_fun k _))⟩
  let O : Subring (CoreArithmeticNs1920 D.n ℝ) := {
    carrier := {T | ∀ v, contDef_18 ρ v ∈ Λ m → contDef_18 ρ (T *ᵥ v) ∈ Λ m}
    mul_mem' := fun r s v w => by simpa only [mulVec_mulVec] using r _ (s v w)
    one_mem' := fun v w => (one_mulVec v).symm ▸ w
    add_mem' := fun r s v w => by simpa only [add_mulVec, map_add] using add_mem (r v w) (s v w)
    zero_mem' := fun v w => by simpa only [zero_mulVec, map_zero] using zero_mem _
    neg_mem' := fun r v w => by simpa only [neg_mulVec, map_neg] using neg_mem (r v w) }
  have b : ∀ k, contDef_18 ρ (q • Pi.single k 1) ∈ Λ m := fun k => by rw [map_nsmul, ← complex_analytic_eq_lem_734, submodule_mem_lem_64]; exact dq k
  have h_eq_hyp_1158 : ∀ v, contDef_18 ρ v ∈ Λ m → ad D.L ℝ v ∈ O := fun v w y r => matrix_linear_le_of_matrix_lem_2 p v y ▸ sub_mem (mul_mem w r) (mul_mem r w)
  have fg : (subalgebraOfSubring O).toSubmodule.FG := Submodule.fg_of_fg_map_injective (LinearMap.pi fun k =>
    (contDef_18 ρ ∘ₗ (mulVecBilin ℝ ℝ).flip (q • Pi.single k 1)).restrictScalars ℤ) (fun T T' r => Matrix.ext fun i k => by
      simpa using congrFun (matrix_linear_eq_lem_11028 q0 ((mulVec_smul T q _).symm.trans ((inj (congrFun r k)).trans (mulVec_smul T' q (Pi.single k 1))))) i) ((Submodule.fg_pi fun _ => Submodule.fg_range
        (Algebra.ofId ℤ ℝ).mapMatrix.toLinearMap).of_le (Submodule.map_le_iff_le_comap.2 fun T r k _ => r _ (b k)))
  choose w hw using fun k => CoreArithmeticNs2568.CombinatoricsGraphNs184.matrix_linear_eq_lem_3218 (A := ad D.L ℚ (q • Pi.single k 1) * ad D.L ℚ x) ((isIntegral_algHom_iff
    ((up ℝ).restrictScalars ℤ) matrix_inj_eq_lem_44).1 (IsIntegral.of_mem_of_fg _ fg _ (by
      have := mul_mem (h_eq_hyp_1158 _ (b k)) (h_eq_hyp_1158 _ h)
      rwa [show q • Pi.single k 1 = matrix_linear_prop_of_prime_lem_26 (q • Pi.single k 1) from funext fun l => by by_cases r : l = k <;> simp [matrix_linear_prop_of_prime_lem_26, r], matrix_eq_lem_2154, matrix_eq_lem_2154,
        ← matrix_eq_lem_2850] at this)))
  obtain ⟨s, hs⟩ := IsHasSumEqPred
  refine ⟨s • (matrix_linear_mem_lem_2370 D.L ℤ).adjugate *ᵥ w, fun i => ?_⟩
  have e1 : (Int.castRingHom ℚ) ∘ w = matrix_linear_mem_lem_2370 D.L ℚ *ᵥ (q • x) := funext fun k => (hw k).trans (by
    rw [← matrix_linear_eq_lem_12614, smul_dotProduct, single_one_dotProduct, mulVec_smul]; rfl)
  have e2 := (Int.castRingHom ℚ).map_mulVec (matrix_linear_mem_lem_2370 D.L ℤ).adjugate w i
  rw [e1, mulVec_mulVec, show matrix_linear_mem_lem_2370 D.L ℚ = (matrix_linear_mem_lem_2370 D.L ℤ).map (Int.castRingHom ℚ) from rfl, ← Matrix.map_mul, adjugate_mul] at e2
  have matrix_linear_eq_lem_9940 : (((matrix_linear_mem_lem_2370 D.L ℤ).adjugate *ᵥ w) i : ℚ) = (matrix_linear_mem_lem_2370 D.L ℤ).det * (q * x i) := e2.trans (by
    rw [smul_one_eq_diagonal, diagonal_map (map_zero _), mulVec_diagonal]; simp)
  have matrix_linear_eq_lem_662 : (q : ℚ) = (matrix_linear_mem_lem_2370 D.L ℤ).det * s := by exact_mod_cast hs
  exact_mod_cast (show ((s * ((matrix_linear_mem_lem_2370 D.L ℤ).adjugate *ᵥ w) i : ℤ) : ℝ) = ((q ^ 2 * x i : ℚ) : ℝ) by
    rw [← Rat.cast_intCast]; congr 1; push_cast; rw [matrix_linear_eq_lem_9940, sq]; linear_combination -(q * x i) * matrix_linear_eq_lem_662).trans (by simp [matrix_linear_prop_of_prime_lem_26])
theorem matrix_linear_eq_lem_13094 (core_arithmetic_eq_lem_10620 : ∀ x ∈ Λ m, q • matrix_linear_le_lem_12 ψ x ∈ Λ m) {N : ℕ} (MatrixLinearNs996 : 0 < N) {v : CoreArithmeticNs1920 m ℝ} (core_arithmetic_eq_lem_15176 : v ∈ Λ m) (h_le_hyp_10430 : G = 1 + (q ^ 4 * N) • v)
    (g1 : matrix_linear_le_lem_12 ψ G * G = 1) (h : ∀ x, G * contDef_18 ρ x * matrix_linear_le_lem_12 ψ G ∈ LinearMap.range (contDef_18 ρ)) :
    ∃ γ : matrixLinearDef_768 D.n, MatrixLinearNs774 N γ.1 1 ∧ MatrixLinearNs2814 D.L (artinGaloisDef_1108 ℝ γ) ∧ ∀ x, G * contDef_18 ρ x * matrix_linear_le_lem_12 ψ G = contDef_18 ρ (artinGaloisDef_1108 ℝ γ *ᵥ x) := by
  choose x hx using fun k => h (Pi.single k 1)
  have e1 : matrix_linear_le_lem_12 ψ G = 1 + (q ^ 3 * N) • q • matrix_linear_le_lem_12 ψ v := by rw [h_le_hyp_10430, map_add, (matrix_linear_eq_lem_6374 p).mvpoly_poly_eq_lem, map_nsmul]; module
  have n0 : (q ^ 2 * N : ℝ) ≠ 0 := by positivity
  choose y hy using fun k => matrix_linear_exists_lem_184 p inj q0 dq IsHasSumEqPred (x := (q ^ 2 * N : ℝ)⁻¹ • (x k - Pi.single k 1)) (by
    convert add_mem (nsmul_mem (mul_mem (mul_mem core_arithmetic_eq_lem_15176 (dq k)) (e1 ▸ add_mem (one_mem _) (nsmul_mem (core_arithmetic_eq_lem_10620 v core_arithmetic_eq_lem_15176) _) : matrix_linear_le_lem_12 ψ G ∈ Λ m)) q)
      (mul_mem (dq k) (core_arithmetic_eq_lem_10620 v core_arithmetic_eq_lem_15176)) using 1
    rw [map_smul, inv_smul_eq_iff₀ n0, map_sub, hx, ← complex_analytic_eq_lem_734, submodule_mem_lem_64, congrArg (· * artin_galois_iff_lem_86 (ρ k) * matrix_linear_le_lem_12 ψ G) h_le_hyp_10430, add_mul, add_mul, one_mul,
      congrArg (artin_galois_iff_lem_86 (ρ k) * ·) e1]
    simp only [mul_add, mul_one, smul_mul_assoc, mul_smul_comm, show artin_galois_iff_lem_86 (ρ k) = up ℝ (ρ k) from rfl]
    module)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : CoreArithmeticNs1920 D.n ℤ, Γ = 1 + of fun i k => N * y k i := ⟨_, rfl⟩
  have e2 : ∀ x, G * contDef_18 ρ x * matrix_linear_le_lem_12 ψ G = contDef_18 ρ (Γ.map Int.cast *ᵥ x) := LinearMap.congr_fun
    (f := LinearMap.mulLeftRight ℝ (G, matrix_linear_le_lem_12 ψ G) ∘ₗ contDef_18 ρ) (g := contDef_18 ρ ∘ₗ mulVecLin _) ((Pi.basisFun ℝ _).ext fun k => by
      simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.mulLeftRight_apply, ← hx, mulVecLin_apply, mulVec_single_one]
      refine congrArg _ (funext fun i => ?_)
      simp [hΓ, hy, one_apply, Pi.single_apply]
      field_simp
      ring)
  have hm : MatrixLinearNs2814 D.L (Γ.map (Int.cast : ℤ → ℝ)) := fun x => mulVec_injective (funext fun y => inj (by
    simp only [← mulVec_mulVec, matrix_linear_le_of_matrix_lem_2 p, ← e2, mul_sub, sub_mul, mul_assoc, ← mul_assoc _ G, g1, one_mul]))
  obtain ⟨w, hw⟩ := (mulVec_injective_iff_isUnit.1 fun x y r => inj (by
    simpa only [mul_assoc, ← mul_assoc _ G, g1, one_mul, mul_one] using
      congrArg (matrix_linear_le_lem_12 ψ G * · * G) ((e2 x).trans ((congrArg _ r).trans (e2 y).symm)))).exists_right_inv
  have d := congrArg det (hm.matrix_linear_mem_lem_2370 hw)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (det_ne_zero_lem_14 D.mem), ← Int.cast_det] at d
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det Γ).2 (.of_mul_eq_one Γ.det (by exact_mod_cast d))
  exact ⟨γ, fun i j => ⟨y j i, by rw [hΓ, add_sub_cancel_left]; rfl⟩, hm, e2⟩

end PureShimura.CoreArithmeticNs300
