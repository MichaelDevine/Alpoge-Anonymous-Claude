import Proofs.PolynomialRings.MatrixLinearNs826Iff160
import Proofs.CoreArithmetic.GAbsEqZero
import Proofs.CombinatoricsGraph.YMvpolyPolySupp
import Proofs.MatrixLinear.LMatrixLinearMemPart3
import Proofs.CoreArithmetic.LArtinGalois720
import Proofs.MatrixLinear.LMatrixLinear406
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.MatrixLinearNs2868
open Matrix Complex PureShimura.L NormedSpace
open CombinatoricsGraphNs1064 (IsAbsPropPred2)
open CombinatoricsGraphNs1064.G (matrix_sum_eq_lem_132 has_deriv_eq_of_matrix_lem_6)
def IsTensorLiouvilleExistsPred64 : Prop := ∀ (D : PolynomialRingsNs280) M, 0 < M → 3 ∣ M → ∃ U, D.CoreArithmeticNs236 U D.y₀ ∧ D.submoduleAbsDef U D.y₀ = D.X ∧
  ∀ x ∈ U, ad D.L ℚ x ∈ Submodule.span ℚ ((fun γ => submoduleDef_162 γ - 1) '' (D.core_arithmetic_eq_of_matrix_lem_476 M : Set (matrixLinearDef_768 D.n)))
theorem IsMvpolyPolyCardExistsPred10 (bs : IsConvexMeasureEqPred2) (sum_le_lem_864 : WittSubspaceNs26) (al : ArtinGaloisStruct436) (matrix_linear_le_lem_842 : F.IsCompactExistsPred) (val_fld_3346 : F.PolynomialRingsNs1912) : IsTensorLiouvilleExistsPred64 := fun D M M0 LinearRecurrenceNs110 => by
  obtain ⟨r, θ, 𝒯, hB⟩ := bs D M M0 LinearRecurrenceNs110
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have n0 : D.ArtinGaloisNs1668 ⊤ D.y₀ := ⟨ho, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩
  have hW := (al D M _ θ 𝒯 M0 LinearRecurrenceNs110 hB _ _ n0).1
  obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, h4⟩ := sum_le_lem_864 D M _ θ 𝒯 M0 LinearRecurrenceNs110 hB _ hW
  obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
  obtain ⟨t, sub⟩ := h3 y hy
  have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D M _ θ 𝒯 M0 LinearRecurrenceNs110 hB _ _ t.1).1.1
    ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
      (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
      fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
  obtain ⟨γ, hγ, core_arithmetic_eq_lem_23628⟩ := (matrix_linear_le_lem_842 D U y t.1).2 M _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m,
    ((congrArg (· *ᵥ x) matrix_eq_lem_1670).trans (one_mulVec x)).symm⟩
  have h7 : D.X ⊆ D.submoduleAbsDef U y := by
    have := Set.image_mono (f := arithmeticAction γ⁻¹) (show D.X ⊆ _ from fun x m => core_arithmetic_eq_lem_23628 ⟨m, matrix_linear_mem_lem_2534⟩)
    rwa [(((card_abs_eq_lem_4 D M).1 _).1 (inv_mem hγ)).1.2, ← core_arithmetic_eq_lem_24950, inv_mul_cancel, core_arithmetic_eq_lem_248] at this
  refine ⟨U, ((val_fld_3346 D U y).2 t).1 _ (h7 ho), Set.ext fun x => ⟨And.left, fun m => ⟨m, ?_⟩⟩, fun x m => ?_⟩
  · exact sub_sub_sub_cancel_right x D.y₀ y ▸ sub_mem (h7 m).2 (h7 ho).2
  · obtain ⟨_, c, γ, a, e⟩ := h4 x m
    exact e ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ i, (a i).1, rfl⟩)

variable {D : PolynomialRingsNs280} {e : CoreArithmeticNs1920 D.n ℝ} {w : IsPolynomialRingsEqPred490 D.n ℝ}
theorem matrix_linear_eq_zero_lem_1100 (h : ∀ y ∈ D.X, w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ (y - D.y₀) = 0) : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w = 0 := fun y hy =>
  CombinatoricsGraphNs1064.G.matrix_linear_eq_zero_lem_662 (matrix_linear_mem_lem_2604 hy) (by
    generalize matrixDef_210 D.L y *ᵥ _ = v
    have := has_deriv_eq_of_matrix_lem_6 (ad D.L ℝ v) (w ᵥ* matrix_linear_mem_lem_2370 D.L ℝ) y 0
    rw [show (fun s : ℝ => _) = fun _ => w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ D.y₀ from funext fun s => by
      have := h _ (cont_mem_lem_18 (s • v) hy)
      rwa [mulVec_sub, dotProduct_sub, sub_eq_zero, matrix_linear_eq_zero_lem_1314, dotProduct_mulVec] at this] at this
    have := this.unique (hasDerivAt_const _ _)
    rw [zero_smul, NormedSpace.exp_zero, one_mulVec, ← dotProduct_mulVec] at this
    rw [matrix_eq_lem_1636, matrix_eq_lem_1910 y v, mulVec_neg, dotProduct_neg, this, neg_zero, neg_zero])
theorem matrix_eq_lem_2838 (tensor_liouville_eq_lem : IsPolynomialRingsEventuallyPred8) (h : IsSubmoduleEqZeroPred6 D e) (v : IsPolynomialRingsEqPred490 D.n ℝ) : ad D.L ℝ v * e = ad D.L ℝ (e *ᵥ v) :=
  Matrix.map_injective ofReal_injective (by
    have := ((tensor_liouville_eq_lem D e h).2.1 (mvpoly_poly_eq_lem_10 v)).2
    rw [← matrix_linear_eq_of_matrix_lem_1158, matrix_eq_lem_400, matrix_eq_lem_400] at this
    exact (Matrix.map_mul (f := ofRealHom)).trans this)
theorem supp_coeff_eq_zero_of_mvpoly_poly_lem (tensor_liouville_eq_lem : IsPolynomialRingsEventuallyPred8) (h : IsSubmoduleEqZeroPred6 D e) (k : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w = 0) : e *ᵥ w = 0 :=
  matrix_linear_eq_zero_lem_210 D.mem (mulVec_injective (funext fun v => by
    rw [← matrix_eq_lem_2838 tensor_liouville_eq_lem h, ← mulVec_mulVec, zero_mulVec]
    exact Submodule.span_le (p := LinearMap.ker (ad D.L ℝ w).mulVecLin) |>.2 (fun y hy =>
      (matrix_eq_lem_1910 w y).trans (neg_eq_zero.2 (k y hy))) (h.2 v).1))
theorem matrix_linear_eq_lem_13270 (tensor_liouville_eq_lem : IsPolynomialRingsEventuallyPred8) (h : IsSubmoduleEqZeroPred6 D e) {e'} (h' : IsSubmoduleEqZeroPred6 D e') : e = e' := mulVec_injective (funext fun v => by
  have := supp_coeff_eq_zero_of_mvpoly_poly_lem tensor_liouville_eq_lem h (h'.2 v).2
  rw [mulVec_sub, sub_eq_zero] at this
  exact this.trans (Submodule.span_le (p := LinearMap.eqLocus e.mulVecLin LinearMap.id) |>.2 h.1 (h'.2 v).1))
abbrev ι {n : ℕ} : CoreArithmeticNs1920 n ℚ →+* CoreArithmeticNs1920 n ℂ := (Rat.castHom ℂ).mapMatrix
theorem artin_galois_eq_lem_8864 {n : ℕ} (B : CoreArithmeticNs1920 n ℚ) : (submoduleMatrixMatrixDef_2 B).map ofReal = ι B := Matrix.ext fun _ _ => ofReal_ratCast _
theorem matrix_linear_eq_lem_4698 {n : ℕ} (B : CoreArithmeticNs1920 n ℚ) (v : IsPolynomialRingsEqPred490 n ℚ) : ι B *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 v) = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (B *ᵥ v)) := by rw [← artin_galois_eq_lem_8864, ← matrix_linear_eq_of_matrix_lem_1158, matrix_eq_lem_1592]
theorem matrix_linear_eq_lem_8016 (v : IsPolynomialRingsEqPred490 D.n ℚ) : ι (ad D.L ℚ v) = ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 v)) := by rw [matrix_eq_lem_400, matrix_eq_lem_2154, artin_galois_eq_lem_8864]
theorem matrix_exists_lem_90 {n : ℕ} {A B : CoreArithmeticNs1920 n ℂ} (h : ∀ j, A *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (Pi.single j 1)) = B *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (Pi.single j 1))) : A = B :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [← show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (Pi.single j 1)) = Pi.single j 1 from funext fun k => by
      by_cases e : k = j <;> simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, e]]
    exact h j
theorem matrix_linear_iff_of_submodule_lem_24 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (tensor_liouville_eq_lem : MatrixLinearNs1772) (matrix_linear_eq_lem_10350 : IsPolynomialRingsEventuallyPred8) (h : IsSubmoduleEqZeroPred6 D e) {U : MatrixLinearNs1520 D.n} (t : D.CoreArithmeticNs236 U D.y₀) (s : D.submoduleAbsDef U D.y₀ = D.X) :
    ∃ π : CoreArithmeticNs1920 D.n ℚ, (∀ v, π *ᵥ v ∈ U) ∧ e.map ofReal * ι π = e.map ofReal ∧ (∀ v, e *ᵥ matrix_linear_prop_of_prime_lem_26 v = 0 → π *ᵥ v = 0) ∧
      (∀ B B', e.map ofReal * ι B = e.map ofReal * ι B' → π * B = π * B') ∧
      ∀ v, π * ad D.L ℚ v = ad D.L ℚ v * π ∧ ad D.L ℚ (π *ᵥ v) = π * ad D.L ℚ v := by
  obtain ⟨N, MatrixLinearNs996, hN⟩ := (core_arithmetic_le_lem_6338 D U _ t.1).1
  have h0 : ∀ j, ∃ u ∈ U, ∀ x ∈ U, (Pi.single j 1 - u) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0 := fun j => by
    obtain ⟨b, m, k⟩ := hN (Pi.single j 1)
    refine ⟨_, U.smul_mem (N : ℚ)⁻¹ m, fun x i => ?_⟩
    rw [← smul_zero (N : ℚ)⁻¹, ← k x i, ← smul_dotProduct, smul_sub, inv_smul_smul₀ (Nat.cast_ne_zero.2 MatrixLinearNs996.ne'),
      show submoduleDef_248 (Pi.single j 1) = Pi.single j 1 from funext fun k => by by_cases e : k = j <;> simp [submoduleDef_248, e]]
  choose u u1 core_arithmetic_eq_lem_20322 using h0
  obtain ⟨π, hπ⟩ : ∃ π : CoreArithmeticNs1920 D.n ℚ, ∀ j, π *ᵥ Pi.single j 1 = u j := ⟨(of u)ᵀ, fun j => mulVec_single_one _ j⟩
  have p1 : ∀ v, π *ᵥ v ∈ U := fun v => by
    rw [pi_eq_sum_univ' v, mulVec_sum]
    exact sum_mem fun j _ => by rw [mulVec_smul, hπ]; exact U.smul_mem _ (u1 j)
  have p2 : e.map ofReal * ι π = e.map ofReal := matrix_exists_lem_90 fun j => by
    have := supp_coeff_eq_zero_of_mvpoly_poly_lem matrix_linear_eq_lem_10350 h (w := matrix_linear_prop_of_prime_lem_26 (Pi.single j 1 - u j)) (matrix_linear_eq_zero_lem_1100 fun y hy => submodule_iff_lem_198 (W := LinearMap.ker
      (dotProductBilin ℝ ℝ (matrix_linear_prop_of_prime_lem_26 (Pi.single j 1 - u j)) ∘ₗ (matrix_linear_mem_lem_2370 D.L ℝ).mulVecLin)) |>.2 (fun x m => by
        simpa [matrix_linear_prop_of_prime_lem_26, dotProduct, mulVec, matrix_linear_mem_lem_2370] using congrArg (Rat.cast : ℚ → ℝ) (core_arithmetic_eq_lem_20322 j x m)) (s.ge hy).2)
    rw [show matrix_linear_prop_of_prime_lem_26 (Pi.single j 1 - u j) = matrix_linear_prop_of_prime_lem_26 _ - matrix_linear_prop_of_prime_lem_26 _ from funext fun _ => Rat.cast_sub _ _, mulVec_sub, sub_eq_zero] at this
    rw [← mulVec_mulVec, matrix_linear_eq_lem_4698, hπ, ← matrix_linear_eq_of_matrix_lem_1158, ← matrix_linear_eq_of_matrix_lem_1158, this]
  have core_arithmetic_ne_zero_lem_70 : ∀ v v', e.map ofReal *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 v) = e.map ofReal *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 v') → π *ᵥ v = π *ᵥ v' := fun v v' k => by
    obtain ⟨e', a, -, -, b⟩ := tensor_liouville_eq_lem D
    refine sub_eq_zero.1 ((b U t s).1 _ (sub_mem (p1 v) (p1 v')) ?_)
    rw [← p2, ← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_4698, matrix_linear_eq_lem_4698, ← matrix_linear_eq_of_matrix_lem_1158, ← matrix_linear_eq_of_matrix_lem_1158] at k
    rw [← matrix_linear_eq_lem_13270 matrix_linear_eq_lem_10350 h a, show matrix_linear_prop_of_prime_lem_26 (π *ᵥ v - π *ᵥ v') = matrix_linear_prop_of_prime_lem_26 _ - matrix_linear_prop_of_prime_lem_26 _ from funext fun _ => Rat.cast_sub _ _, mulVec_sub,
      sub_eq_zero]
    exact funext fun i => ofReal_injective (congrFun k i)
  have matrix_linear_le_lem_512 : ∀ B B', e.map ofReal * ι B = e.map ofReal * ι B' → π * B = π * B' := fun B B' k =>
    mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      exact core_arithmetic_ne_zero_lem_70 _ _ (by rw [← matrix_linear_eq_lem_4698, ← matrix_linear_eq_lem_4698, mulVec_mulVec, mulVec_mulVec, k]))
  have core_arithmetic_iff_lem_736 : matrix_linear_mem_lem_2370 D.L ℚ * π = πᵀ * matrix_linear_mem_lem_2370 D.L ℚ * π := Matrix.ext fun i j => by
    have := core_arithmetic_eq_lem_20322 i _ (u1 j)
    rw [sub_dotProduct, sub_eq_zero, ← hπ, ← hπ, ← vecMul_transpose π (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec,
      mulVec_mulVec, ← mul_assoc] at this
    simp only [single_one_dotProduct, mulVec_single_one] at this
    exact this
  have matrix_linear_eq_lem_10522 : πᵀ * matrix_linear_mem_lem_2370 D.L ℚ = matrix_linear_mem_lem_2370 D.L ℚ * π := by
    have := congrArg transpose core_arithmetic_iff_lem_736
    rwa [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, matrix_eq_zero_lem_248, ← mul_assoc, ← core_arithmetic_iff_lem_736] at this
  have val_fld_5902 : ∀ v, π * ad D.L ℚ v = ad D.L ℚ v * π := fun v => by
    have a := matrix_linear_le_lem_512 (ad D.L ℚ v * π) (ad D.L ℚ v) (by
      rw [map_mul, matrix_linear_eq_lem_8016, ← mul_assoc, ((matrix_linear_eq_lem_10350 D e h).2.1 _).1, ← ((matrix_linear_eq_lem_10350 D e h).2.1 _).2, mul_assoc, p2])
    have b := congrArg (·ᵀ * matrix_linear_mem_lem_2370 D.L ℚ) a
    simp only [transpose_mul, mul_assoc, matrix_linear_eq_lem_10522] at b
    simp only [← mul_assoc _ (matrix_linear_mem_lem_2370 D.L ℚ), matrix_linear_eq_lem_290, neg_mul, mul_neg, neg_inj, mul_assoc (matrix_linear_mem_lem_2370 D.L ℚ), matrix_linear_eq_lem_10522, a] at b
    exact ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_14 D.mem).isUnit).mul_left_cancel b
  exact ⟨π, p1, p2, fun v k => (core_arithmetic_ne_zero_lem_70 v 0 (by
    rw [← matrix_linear_eq_of_matrix_lem_1158, ← matrix_linear_eq_of_matrix_lem_1158, k, show matrix_linear_prop_of_prime_lem_26 (0 : IsPolynomialRingsEqPred490 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero])).trans
    (mulVec_zero _), matrix_linear_le_lem_512, fun v => ⟨val_fld_5902 v, mulVec_injective (funext fun z => by
      rw [matrix_eq_lem_1910, mulVec_mulVec, ← val_fld_5902, ← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910 z, mulVec_neg, neg_neg])⟩⟩

theorem matrix_linear_mem_lem_14 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (IsMvpolyPolyCardExistsPred10 : IsTensorLiouvilleExistsPred64) (tensorPower : ArtinGaloisStruct596) (tensor_liouville_eq_lem : MatrixLinearNs1772) (matrix_linear_eq_lem_10350 : IsPolynomialRingsEventuallyPred8) (ch : IsPolynomialRingsEqPred1016) (det_deriv_eq_lem_6 : IsBijIffPred) : IsMatrixExistsPred68 := by
  intro D e c Γ h σ1 hc artin_galois_mem_lem_526 hΓ
  obtain ⟨U, t, s, sp⟩ := IsMvpolyPolyCardExistsPred10 D 3 three_pos dvd_rfl
  obtain ⟨π, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := matrix_linear_iff_of_submodule_lem_24 core_arithmetic_le_lem_6338 tensor_liouville_eq_lem matrix_linear_eq_lem_10350 h t s
  obtain ⟨K⟩ := ch D
  have tr := ((det_deriv_eq_lem_6 D K c).2.2.2.2.2.2.2.2.1 σ1).1
  obtain ⟨e1, e2, -⟩ := matrix_linear_eq_lem_10350 D e h
  have matrix_linear_eq_lem_9940 : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ι (submoduleDef_162 γ) = IsAbsPropPred2 D γ ∧ e.map ofReal * IsAbsPropPred2 D γ = IsAbsPropPred2 D γ * e.map ofReal := fun γ m => by
    obtain ⟨e', a, -, b, -⟩ := tensor_liouville_eq_lem D
    have := congrArg (·.map ofRealHom) (b _ ((cn D).2.2.1 γ (((card_abs_eq_lem_4 D 3).1 γ).1 m).1))
    simp only [Matrix.map_mul, ← matrix_linear_eq_lem_13270 matrix_linear_eq_lem_10350 h a] at this
    refine ⟨Matrix.ext fun _ _ => Rat.cast_intCast _, ?_⟩
    rw [show IsAbsPropPred2 D γ = (γ.1.map (Int.cast : ℤ → ℝ)).map ofRealHom from Matrix.ext fun _ _ => (ofReal_intCast _).symm]
    exact this.symm
  replace e1 : e.map ofReal * e.map ofReal = e.map ofReal :=
    (Matrix.map_mul (f := ofRealHom)).symm.trans (congrArg (·.map ofReal) e1)
  have mvpolyPolyMvpolyDef_202 : e.map ofReal *ᵥ mvpoly_poly_eq_lem_10 c.y = mvpoly_poly_eq_lem_10 c.y := by rw [← matrix_linear_eq_of_matrix_lem_1158, h.1 _ c.ok.1]
  have e0 : ∀ v, e.map ofReal *ᵥ mvpoly_poly_eq_lem_10 v = 0 → e *ᵥ v = 0 := fun v k =>
    funext fun i => ofReal_injective (congrFun ((matrix_linear_eq_of_matrix_lem_1158 e v).trans k) i)
  have em : ∀ a, (e * submoduleMatrixMatrixDef_2 a).map ofReal = e.map ofReal * ι a := fun a =>
    (Matrix.map_mul (f := ofRealHom)).trans (congrArg _ (artin_galois_eq_lem_8864 a))
  simp only [em]
  generalize e.map ofReal = E at *
  have matrix_linear_eq_lem_662 := fun x => (e2 x).1.trans (e2 x).2.symm
  obtain ⟨g, u⟩ := ((isUnit_iff_isUnit_det _).2 c.ok.2.2.1.1).exists_right_inv
  have u' := mul_eq_one_comm.1 u
  have hg := MatrixLinearNs2814.core_arithmetic_eq_lem_90 c.ok.2.2.1.2 u
  have mvpolyPolyDef_420 : g * E = E * g := by rw [← mul_one (g * E), ← u, ← mul_assoc, mul_assoc g, ← hc, ← mul_assoc, u', one_mul]
  have am : ∀ q : ℚ, ι (algebraMap ℚ (CoreArithmeticNs1920 D.n ℚ) q) = q • 1 := fun q => by
    rw [Algebra.algebraMap_eq_smul_one, map_rat_smul, map_one]
  let 𝒜 : Subalgebra ℚ (CoreArithmeticNs1920 D.n ℚ) :=
    { carrier := {A | E * ι A = ι A * E ∧ ∃ B : CoreArithmeticNs1920 D.n ℚ, E * ι A * c.h = E * c.h * ι B}
      mul_mem' := fun ⟨a, B, b⟩ ⟨a', B', b'⟩ => ⟨by rw [map_mul, ← mul_assoc, a, mul_assoc, a', mul_assoc], B * B', by
        rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← b, a, mul_assoc _ E, mul_assoc, b', ← mul_assoc, ← mul_assoc]⟩
      add_mem' := fun ⟨a, B, b⟩ ⟨a', B', b'⟩ => ⟨by rw [map_add, mul_add, add_mul, a, a'], B + B', by
        rw [map_add, map_add, mul_add, add_mul, mul_add, b, b']⟩
      algebraMap_mem' := fun q => ⟨by simp only [am, mul_smul_comm, smul_mul_assoc, mul_one, one_mul], algebraMap _ _ q, by
        simp only [am, mul_smul_comm, smul_mul_assoc, mul_one]⟩ }
  have a1 : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, submoduleDef_162 γ ∈ 𝒜 := fun γ m => by
    obtain ⟨d, d0, -, k⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero artin_galois_mem_lem_526 m
    obtain ⟨β, b, q⟩ := hΓ _ k
    refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_) (tensorPower _ γ d d0 (((card_abs_eq_lem_4 D 3).1 γ).1 m).2)
    rw [show submoduleDef_162 γ ^ d = submoduleDef_162 (γ ^ d) from (map_pow (Int.castRingHom ℚ).mapMatrix γ.1 d).symm.trans
      (congrArg _ (Units.val_pow_eq_pow_val γ d).symm)]
    exact ⟨(matrix_linear_eq_lem_9940 _ k.2).1.symm ▸ (matrix_linear_eq_lem_9940 _ k.2).2, submoduleDef_162 β, by rw [(matrix_linear_eq_lem_9940 _ k.2).1, (matrix_linear_eq_lem_9940 _ b).1, q]⟩
  have a2 : ∀ x, ∃ x', E *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x') = (E * g) *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) := fun x => by
    obtain ⟨-, B, b⟩ := Submodule.span_le (p := 𝒜.toSubmodule) |>.2 (by
      rintro _ ⟨γ, m, rfl⟩
      exact 𝒜.sub_mem (a1 γ m) 𝒜.one_mem) (sp _ (p1 x))
    have mvpoly_poly_eq_lem_1986 : E * ι B = E * ad D.L ℂ (g *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) := by
      rw [(core_arithmetic_iff_lem_736 x).2, map_mul, ← mul_assoc, p2, matrix_linear_eq_lem_8016, ← hc] at b
      rw [hg.matrix_linear_eq_lem_11628 u', ← mul_assoc, ← mul_assoc, ← mvpolyPolyDef_420, mul_assoc g, mul_assoc g, b, ← mul_assoc, ← mul_assoc, u', one_mul]
    rw [← mulVec_mulVec]
    generalize g *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) = z at mvpoly_poly_eq_lem_1986
    obtain ⟨x', k⟩ := matrix_linear_exists_of_matrix_lem_38 D.mem (δ := π * B) fun v => by
      rw [← mulVec_mulVec, (core_arithmetic_iff_lem_736 _).2, ← mul_assoc, ← (core_arithmetic_iff_lem_736 v).1, mul_assoc, mul_assoc, ← mul_sub]
      refine matrix_linear_le_lem_512 _ _ ?_
      rw [map_sub, map_mul, map_mul, matrix_linear_eq_lem_8016, matrix_linear_eq_lem_8016, (e2 _).1, ← matrix_linear_eq_lem_4698, mulVec_mulVec, mvpoly_poly_eq_lem_1986, ← mulVec_mulVec, ← (e2 _).1, matrix_linear_eq_lem_4996,
        mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, mvpoly_poly_eq_lem_1986, matrix_linear_eq_lem_662 (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 v)), mul_assoc _ E, mul_assoc _ E, mvpoly_poly_eq_lem_1986]
    exact ⟨x', matrix_inj_exists_lem D.mem (by rw [← (e2 _).1, ← (e2 _).1, ← matrix_linear_eq_lem_8016, ← k, map_mul, ← mul_assoc, p2, mvpoly_poly_eq_lem_1986])⟩
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ : ∃ b : CoreArithmeticNs1920 D.n ℚ, E * ι b = E * g ∧ (1 - π) * b = 1 - π ∧ b * (1 - π) = 1 - π := by
    choose f hf using a2
    have k : E * ι (of fun j => f (Pi.single j 1))ᵀ = E * g := matrix_exists_lem_90 fun j => by
      rw [← hf, ← mulVec_mulVec, matrix_linear_eq_lem_4698, mulVec_single_one]
      rfl
    generalize (of fun j => f (Pi.single j 1))ᵀ = b at k
    have i := matrix_linear_le_lem_512 π 1 (by rw [p2, map_one, mul_one])
    have j := matrix_linear_le_lem_512 (b * π) b (by rw [map_mul, ← mul_assoc, k, ← mvpolyPolyDef_420, mul_assoc, p2])
    refine ⟨π * b + (1 - π), by rw [map_add, map_mul, map_sub, mul_add, mul_sub, ← mul_assoc, p2, k, map_one, mul_one,
      sub_self, add_zero], ?_, ?_⟩
    · linear_combination (norm := noncomm_ring) i - i * b
    · linear_combination (norm := noncomm_ring) i - j
  have polynomial_rings_exists_lem_690 : MatrixLinearNs2814 D.L b := fun v => by
    have i := matrix_linear_le_lem_512 (b * ad D.L ℚ v) (ad D.L ℚ (b *ᵥ v) * b) (by
      rw [map_mul, map_mul, matrix_linear_eq_lem_8016, matrix_linear_eq_lem_8016, ← mul_assoc, ← mul_assoc, mvpoly_poly_eq_lem_1986, mul_assoc, hg, (e2 _).1, ← matrix_linear_eq_lem_4698, mulVec_mulVec, mvpoly_poly_eq_lem_1986,
        ← mulVec_mulVec, ← (e2 _).2, mul_assoc, mvpoly_poly_eq_lem_1986, ← mul_assoc, matrix_linear_eq_lem_662, mul_assoc])
    have j := congrArg (fun M => ad D.L ℚ (M *ᵥ v)) polynomial_rings_eq_lem_4406
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, matrix_linear_eq_lem_7996, (core_arithmetic_iff_lem_736 _).2] at j
    linear_combination (norm := noncomm_ring) i + polynomial_rings_eq_lem_4406 * ad D.L ℚ v - j - ad D.L ℚ (b *ᵥ v) * polynomial_rings_eq_lem_4406 + (core_arithmetic_iff_lem_736 (b *ᵥ v)).1 * b -
      (core_arithmetic_iff_lem_736 (b *ᵥ v)).1
  obtain ⟨a, v⟩ := (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero b.mulVecLin).2 fun v (k : b *ᵥ v = 0) => by
    have i := congrArg (· *ᵥ v) polynomial_rings_eq_lem_4406
    simp only [← mulVec_mulVec, k, mulVec_zero, sub_mulVec, one_mulVec] at i
    rwa [core_arithmetic_ne_zero_lem_70 v (e0 _ (by
      rw [← one_mul E, ← u, mul_assoc, mvpolyPolyDef_420, ← mvpoly_poly_eq_lem_1986, ← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_4698, k,
        show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (0 : IsPolynomialRingsEqPred490 D.n ℚ)) = 0 from funext fun _ => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26], mulVec_zero, mulVec_zero])), sub_zero,
      eq_comm] at i)).exists_right_inv
  have v' := mul_eq_one_comm.1 v
  have c1 : E * ι a = E * c.h := by
    rw [← hc, ← mul_one (c.h * E), ← map_one ι, ← v, map_mul, mul_assoc, ← mul_assoc E, mvpoly_poly_eq_lem_1986, ← mvpolyPolyDef_420, ← mul_assoc, ← mul_assoc, u,
      one_mul]
  have c2 : MatrixLinearNs2814 D.L (submoduleMatrixMatrixDef_2 a) := fun x => by
    rw [pi_eq_sum_univ' x, mulVec_sum, sum_mem_lem_2116, sum_mem_lem_2116, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Pi.single j (1 : ℝ) = matrix_linear_prop_of_prime_lem_26 (Pi.single j 1) from funext fun k => by by_cases e : k = j <;> simp [matrix_linear_prop_of_prime_lem_26, e],
      mulVec_smul, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, matrix_eq_lem_1592, matrix_eq_lem_2154, matrix_eq_lem_2154, mul_smul_comm, smul_mul_assoc, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, polynomial_rings_exists_lem_690.core_arithmetic_eq_lem_90 v]
  have matrix_linear_eq_lem_12938 : c.y' = submoduleMatrixMatrixDef_2 a *ᵥ c.y := CombinatoricsGraphNs1064.Y.combinatorics_graph_eq_lem_2154 (by
    have i : ι a *ᵥ mvpoly_poly_eq_lem_10 c.y = c.h *ᵥ mvpoly_poly_eq_lem_10 c.y := matrix_inj_exists_lem D.mem (by
      have j : MatrixLinearNs2814 D.L (ι a) := artin_galois_eq_lem_8864 a ▸ CombinatoricsGraphNs1064.G.core_arithmetic_eq_of_matrix_lem_304 c2
      conv_rhs => rw [← mvpolyPolyMvpolyDef_202, mulVec_mulVec, hc, ← c1, ← mulVec_mulVec, ← (e2 _).2]
      rw [j.matrix_linear_eq_lem_11628 (g' := ι b) (by rw [← map_mul, v', map_one]), ← mvpolyPolyMvpolyDef_202, ← (e2 _).2]
      simp only [mul_assoc, mvpoly_poly_eq_lem_1986]
      rw [mvpolyPolyDef_420, ← mul_assoc E, e1])
    rw [N.IsTensorLiouvilleMemPred2, artin_galois_eq_lem_8864, i]
    exact tr)
  refine ⟨a, ⟨⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ v')).trans (Fintype.card_fin _), rfl, polynomial_rings_exists_lem_690.core_arithmetic_eq_lem_90 v, fun x m => ?_⟩,
    fun x k => ?_⟩, c1, matrix_linear_eq_lem_12938.symm⟩
  · exact (connectedComponentIn_eq c.ok.2.1).ge ((isPreconnected_connectedComponentIn.image (submoduleMatrixMatrixDef_2 a *ᵥ ·)
      (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := matrix_linear_nonempty_lem_12 D.L)
      ⟨_, c.ok.1, matrix_linear_eq_lem_12938.symm⟩ (Set.image_subset_iff.2 fun z m => c2.matrix_linear_nonempty_lem_12 (g' := submoduleMatrixMatrixDef_2 b) (by rw [← matrix_eq_lem_2850, v', matrix_eq_lem_870])
        (matrix_linear_mem_lem_2604 m)) ⟨x, m, rfl⟩)
  · have i := congrArg (fun M => a *ᵥ M *ᵥ x) polynomial_rings_eq_lem_3516
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, core_arithmetic_ne_zero_lem_70 x (supp_coeff_eq_zero_of_mvpoly_poly_lem matrix_linear_eq_lem_10350 h k), sub_zero] at i
    rw [← i, mulVec_mulVec, v', one_mulVec]
end PureShimura.MatrixLinearNs826.MatrixLinearNs2868
