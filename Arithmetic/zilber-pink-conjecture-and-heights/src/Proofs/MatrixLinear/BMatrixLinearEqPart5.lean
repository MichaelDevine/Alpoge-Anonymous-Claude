import Proofs.MatrixLinear.BLow
import Proofs.MatrixLinear.CoreArithmeticNs1734ArtinGalois34
import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.B
open Matrix Polynomial
open L (MatrixLinearNs2814)
variable {n m : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {U V W : MatrixLinearNs1520 n} {A B π : CoreArithmeticNs1920 n ℚ} {x y : IsPolynomialRingsEqPred490 n K}

theorem matrix_linear_eq_of_matrix_lem_1388 {A : CoreArithmeticNs1920 n K} {B : CoreArithmeticNs1920 m K} {W : Matrix (Fin m) (Fin n) K} (h : W * A = B * W) (P : K[X]) :
    W * aeval A P = aeval B P * W := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul, matrix_abs_eq_lem_58 h]
theorem proj (hk : (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0) (nd : ∀ w ∈ U, (∀ a ∈ U, w ⬝ᵥ matrix_linear_mem_lem_2370 L ℚ *ᵥ a = 0) → w = 0) :
    ∃ π : CoreArithmeticNs1920 n ℚ, (∀ x, π *ᵥ x ∈ U) ∧ (∀ a ∈ U, π *ᵥ a = a) ∧ πᵀ * matrix_linear_mem_lem_2370 L ℚ = matrix_linear_mem_lem_2370 L ℚ * π := by
  choose u hu using fun i => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (toBilin' (matrix_linear_mem_lem_2370 L ℚ)).domRestrict₁₂ U U)
    Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero _).2 fun w e => Subtype.ext (nd _ w.2 fun a m =>
      (toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨a, m⟩))) (toBilin' (matrix_linear_mem_lem_2370 L ℚ) (Pi.single i 1) ∘ₗ U.subtype)
  obtain ⟨π, p1, p2⟩ : ∃ π : CoreArithmeticNs1920 n ℚ, (∀ x, π *ᵥ x ∈ U) ∧ ∀ a ∈ U, πᵀ *ᵥ matrix_linear_mem_lem_2370 L ℚ *ᵥ a = matrix_linear_mem_lem_2370 L ℚ *ᵥ a :=
    ⟨(of fun i => (u i).1)ᵀ, fun x => by
      rw [mulVec_transpose, vecMul_eq_sum]; exact sum_mem fun i _ => U.smul_mem _ (u i).2, fun a m => funext fun i =>
      (toBilin'_apply' (matrix_linear_mem_lem_2370 L ℚ) (u i).1 a).symm.trans ((LinearMap.congr_fun (hu i) ⟨a, m⟩).trans
        ((toBilin'_apply' (matrix_linear_mem_lem_2370 L ℚ) (Pi.single i 1) a).trans (single_one_dotProduct _ _)))⟩
  have IsMatrixSumEqPred2 : (matrix_linear_mem_lem_2370 L ℚ)ᵀ = matrix_linear_mem_lem_2370 L ℚ := PureShimura.L.mvpoly_poly_coeff_eq_lem_76 fun a b => by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, PureShimura.L.matrix_linear_eq_lem_12614, PureShimura.L.matrix_linear_eq_lem_12614, trace_mul_comm]
  have e : πᵀ * matrix_linear_mem_lem_2370 L ℚ * π = matrix_linear_mem_lem_2370 L ℚ * π := ext_iff_mulVec.2 fun x => by simp only [← mulVec_mulVec, p2 _ (p1 x)]
  have e' := congrArg transpose e
  rw [transpose_mul, transpose_mul, transpose_mul, IsMatrixSumEqPred2, transpose_transpose, ← mul_assoc, e] at e'
  exact ⟨π, p1, fun a m => mulVec_injective_of_det_ne_zero hk (by rw [mulVec_mulVec, e', ← mulVec_mulVec, p2 a m]), e'.symm⟩
variable [CharZero K]
theorem poly_deriv_ne_zero_of_inf_place_finrank_lem {P : ℚ[X]} (h : aeval A P = 0) : aeval (A.map (Rat.cast : ℚ → K)) (P.map (algebraMap ℚ K)) = 0 := by
  rw [aeval_map_algebraMap, show A.map Rat.cast = (Algebra.ofId ℚ K).mapMatrix A from
    Matrix.ext fun _ _ => (eq_ratCast (algebraMap ℚ K) _).symm, aeval_algHom_apply, h, map_zero]
theorem polynomial_rings_eq_of_mvpoly_poly_lem_972 (A : CoreArithmeticNs1920 n ℚ) (x : IsPolynomialRingsEqPred490 n ℚ) : A.map Rat.cast *ᵥ artinGaloisDef_34 K x = artinGaloisDef_34 K (A *ᵥ x) :=
  funext fun i => ((Rat.castHom K).map_mulVec A x i).symm
theorem artin_galois_eq_lem_4490 (φ : K →ₗ[ℚ] ℚ) (A : CoreArithmeticNs1920 n ℚ) (x : IsPolynomialRingsEqPred490 n K) : φ ∘ (A.map Rat.cast *ᵥ x) = A *ᵥ (φ ∘ x) := by
  funext i
  show φ (∑ j, (A i j : K) * x j) = ∑ j, A i j * φ (x j)
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← Rat.smul_def, φ.map_smul, smul_eq_mul]
theorem submodule_mem_lem_36 {S : Submodule K (IsPolynomialRingsEqPred490 n K)} {g : CoreArithmeticNs1920 n K} (h : ∀ a ∈ U, g *ᵥ artinGaloisDef_34 K a ∈ S) (m : x ∈ convexMeasureDef_686 K U) : g *ᵥ x ∈ S :=
  (Submodule.span_le (p := S.comap g.mulVecLin)).2 (by rintro _ ⟨a, m, rfl⟩; exact h a m) m
theorem matrix_linear_eq_lem_9492 (h : ∀ a ∈ U, A *ᵥ a = a) (m : x ∈ convexMeasureDef_686 K U) : A.map Rat.cast *ᵥ x = x := by
  have := submodule_mem_lem_36 (S := ⊥) (g := A.map Rat.cast - 1) (fun a m => by
    rw [sub_mulVec, polynomial_rings_eq_of_mvpoly_poly_lem_972, h a m, one_mulVec, sub_self]; exact zero_mem _) m
  rwa [Submodule.mem_bot, sub_mulVec, one_mulVec, sub_eq_zero] at this
theorem submodule_mem_lem_68 (h : ∀ a, A *ᵥ a = a → a ∈ U) (e : A.map Rat.cast *ᵥ x = x) : x ∈ convexMeasureDef_686 K U :=
  PureShimura.L.matrix_linear_mem_of_submodule_lem_112.2 fun φ => h _ (by rw [← artin_galois_eq_lem_4490, e])
theorem matrix_linear_mem_of_submodule_lem_72 {S : Submodule K (IsPolynomialRingsEqPred490 n K)} (h : ∀ a ∈ U, ∀ b ∈ U, artinGaloisDef_34 K (ad L ℚ a *ᵥ b) ∈ S) (m : x ∈ convexMeasureDef_686 K U) (m' : y ∈ convexMeasureDef_686 K U) :
    ad L K x *ᵥ y ∈ S := submodule_mem_lem_36 (fun a u => by
  rw [PureShimura.L.matrix_eq_lem_1910]
  exact neg_mem (submodule_mem_lem_36 (fun b v => by
    rw [show ad L K (artinGaloisDef_34 K a) = _ from (matrix_sum_eq_lem_132 (Rat.castHom K) a).symm]; exact (polynomial_rings_eq_of_mvpoly_poly_lem_972 (K := K) _ b).symm ▸ h a u b v) m)) m'

theorem matrix_linear_exists_lem_686 (artinGaloisDef_260 : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) : IsMatrixLinearExistsPred564 := fun D U y 𝔱 x ρ hU ⟨a₀, u1, core_arithmetic_eq_lem_20322⟩ mt it mvpoly_poly_eq_lem_1152 F _ _ a g ha e hg z hz => by
  have hk := PureShimura.L.det_ne_zero_lem_14 (R := ℚ) D.mem
  obtain ⟨π, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := proj hk fun w => WittSubspaceNs26.matrix_linear_eq_zero_lem_812 (WittSubspaceNs26.abelian_heights_eq_lem_404 hU)
  have matrix_linear_le_lem_512 : ∀ a, π *ᵥ a = a → a ∈ U := fun a e => e ▸ p1 a
  have sep := (artinGaloisDef_260 D x mt.1.1 ρ it.1.1 it.2.1 (LinearMap.mem_eqLocus.1 ((PureShimura.L.submodule_iff_lem_198 (W := LinearMap.eqLocus (submoduleMatrixMatrixDef_2 ρ).mulVecLin .id)).2
    (fun a m => (PureShimura.L.matrix_eq_lem_1592 ρ a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (it.2.2 a m))) mt.1.2.2))).2.1
  have i := mul_nonsing_inv a ((isUnit_iff_isUnit_det a).1 ha.1)
  obtain ⟨K, _, _, _, ⟨ι⟩⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K), Nonempty (F →+* K) :=
    ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance, ⟨algebraMap _ _⟩⟩
  have c1 : ∀ A : CoreArithmeticNs1920 D.n ℚ, ι.mapMatrix (A.map Rat.cast) = A.map Rat.cast := fun A => Matrix.ext fun _ _ => map_ratCast ι _
  have c2 : ∀ (A : CoreArithmeticNs1920 D.n F) v, ι ∘ (A *ᵥ v) = ι.mapMatrix A *ᵥ (ι ∘ v) := fun A v => funext (ι.map_mulVec A v)
  have matrix_linear_eq_lem_12938 : ∀ v : IsPolynomialRingsEqPred490 D.n ℚ, ι ∘ artinGaloisDef_34 F v = artinGaloisDef_34 K v := fun v => funext fun _ => map_ratCast ι _
  refine submodule_mem_lem_68 matrix_linear_le_lem_512 (ι.injective.comp_left (show ι ∘ _ = ι ∘ _ from ?_))
  replace hg : ∀ z ∈ U, ι.mapMatrix g *ᵥ artinGaloisDef_34 K z ∈ convexMeasureDef_686 K U := fun z m => submodule_mem_lem_68 matrix_linear_le_lem_512 (by
    rw [← matrix_linear_eq_lem_12938, ← c2, ← c1, ← c2, matrix_linear_eq_lem_9492 p2 (hg z m)])
  replace e := congrArg ι.mapMatrix e
  replace i := congrArg ι.mapMatrix i
  replace ha : Lie.MatrixLinearNs34 D.L (ι.mapMatrix a) := matrix_exists_lem_160 ι ha
  rw [map_mul, map_mul, c1] at e
  rw [map_mul, map_one] at i
  rw [c2, c2, c1, matrix_linear_eq_lem_12938]
  generalize ι.mapMatrix a = a, ι.mapMatrix a⁻¹ = b, ι.mapMatrix g = g at hg e i ha
  have mvpolyPolyAbsDef_78 := mulVec_injective_of_isUnit ha.1
  have witt_subspace_eq_lem_336 : ∀ v : IsPolynomialRingsEqPred490 D.n K, π.map Rat.cast *ᵥ v ∈ convexMeasureDef_686 K U := fun v => PureShimura.L.matrix_linear_mem_of_submodule_lem_112.2 fun φ => by rw [artin_galois_eq_lem_4490]; exact p1 _
  have core_arithmetic_exists_lem_182 : ∀ A : CoreArithmeticNs1920 D.n K, (∀ v ∈ convexMeasureDef_686 K U, A *ᵥ v ∈ convexMeasureDef_686 K U) → π.map Rat.cast * (A * π.map Rat.cast) = A * π.map Rat.cast :=
    fun A h => ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_9492 p2 (h _ (witt_subspace_eq_lem_336 v))]
  have f1 : ∀ m : ℕ, 0 < m → ∀ v, g ^ m *ᵥ v = v → a *ᵥ v ∈ convexMeasureDef_686 K 𝔱 := fun m o v c => submodule_mem_lem_68 (mvpoly_poly_eq_lem_1152 m o) (by
    rw [show (ρ ^ m).map Rat.cast = ρ.map Rat.cast ^ m from map_pow (Rat.castHom K).mapMatrix ρ m, mulVec_mulVec, ← matrix_abs_eq_lem_58 e.symm,
      ← mulVec_mulVec, c])
  have f2 : ∀ v, a *ᵥ v ∈ convexMeasureDef_686 K 𝔱 → g *ᵥ v = v := fun v c => mvpolyPolyAbsDef_78 (by rw [mulVec_mulVec, ← e, ← mulVec_mulVec, matrix_linear_eq_lem_9492 it.2.2 c])
  have k : (Rat.castHom K).mapMatrix (matrix_linear_mem_lem_2370 D.L ℚ) = matrix_linear_mem_lem_2370 D.L K := Matrix.ext fun _ _ => Rat.cast_intCast _
  have r := matrix_exists_lem_160 (Rat.castHom K) (⟨(isUnit_iff_isUnit_det ρ).2 it.2.1.isUnit, it.1.1⟩ : Lie.MatrixLinearNs34 D.L ρ)
  refine matrix_linear_prop_of_matrix_lem (g := g) hk (by simpa only [one_mul] using core_arithmetic_exists_lem_182 1 fun v m => by rwa [one_mulVec]) ?_ (fun u => core_arithmetic_exists_lem_182 _ fun v => matrix_linear_mem_of_submodule_lem_72
    (fun a m b m' => Submodule.subset_span ⟨_, hU.2.1 a m b m', rfl⟩) (witt_subspace_eq_lem_336 u)) ((polynomial_rings_eq_of_mvpoly_poly_lem_972 π a₀).trans (congrArg _ (p2 _ u1)))
    (fun b c => matrix_linear_eq_lem_9492 p2 (PureShimura.L.matrix_linear_mem_of_submodule_lem_112.2 fun φ => core_arithmetic_eq_lem_20322 _ ?_)) ?_ ?_ (core_arithmetic_exists_lem_182 g fun _ => submodule_mem_lem_36 hg) (fun m o v c => f2 v (f1 m o v c))
    (fun v w c c' => mvpolyPolyAbsDef_78 ?_) (f2 _ ?_)
  · have := congrArg (Rat.castHom K).mapMatrix core_arithmetic_ne_zero_lem_70
    rwa [map_mul, map_mul, k] at this
  · rw [← artin_galois_eq_lem_4490, show (ad D.L ℚ a₀).map Rat.cast = ad D.L K (artinGaloisDef_34 K a₀) from matrix_sum_eq_lem_132 (Rat.castHom K) a₀, c]
    exact funext fun _ => φ.map_zero
  · rw [← one_mul g, ← mul_eq_one_comm.1 i, mul_assoc, ← e]
    exact ⟨(IsUnit.of_mul_eq_one_right _ i).mul (r.1.mul ha.1), MatrixLinearNs2814.mul (MatrixLinearNs2814.core_arithmetic_eq_lem_90 ha.2 i) (MatrixLinearNs2814.mul r.2 ha.2)⟩
  · refine (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (f := toLinAlgEquiv' g) (sep.map (f := algebraMap ℚ K)).squarefree
      ?_).iSup_eigenspace_eq_top
    rw [aeval_algHom_apply, ha.1.mul_left_cancel ((matrix_linear_eq_of_matrix_lem_1388 e.symm _).trans (by
      rw [poly_deriv_ne_zero_of_inf_place_finrank_lem (minpoly.aeval ℚ ρ), zero_mul, mul_zero]) : _ = a * 0), map_zero]
  · rw [MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 ha.2, mulVec_zero]
    exact matrix_linear_mem_of_submodule_lem_72 (S := ⊥) (fun a m b m' => by rw [(mt.2 b).1 m' a m]; exact funext fun _ => Rat.cast_zero)
      (f1 1 one_pos v (by rwa [pow_one])) (f1 1 one_pos w (by rwa [pow_one]))
  · rw [mulVec_mulVec, i, one_mulVec]
    exact Submodule.subset_span ⟨z, hz, rfl⟩

end PureShimura.CoreArithmeticNs1734.B
