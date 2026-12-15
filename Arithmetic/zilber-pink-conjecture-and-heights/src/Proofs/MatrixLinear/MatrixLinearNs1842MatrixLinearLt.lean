import Proofs.MatrixLinear.MatrixLinearNs2372ProdExists4
import Proofs.MatrixLinear.CoreArithmeticNs3844MatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs790CoreArithmeticNs3878
import Proofs.MatrixLinear.GSpanCoreArithmetic926
import Proofs.MatrixLinear.MatrixLinearNs1840SumMem1990
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix MatrixLinearNs2372
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314)
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840 (MatrixLinearNs98 IsSubmoduleExistsPred94 ArtinGaloisStruct484)
open OptimalSubvarieties.MatrixLinearNs1842.G (coreArithmeticDef_926 submodule_matrix_mem_lem_40 matrix_linear_mem_of_submodule_matrix_lem_44 matrix_linear_mem_of_submodule_matrix_lem_12 matrix_eq_lem_2582 matrix_linear_eq_of_matrix_lem_498 abs_lt_lem_436)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem matrix_linear_lt_lem_368 (l1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) {z : AbelianHeightsNs14 g ℝ} (h : z * artinGaloisDef_132 τ = artinGaloisDef_132 τ * z) (h0 : z ≠ 0) :
    0 < -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace := by
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ hτ
  have := MatrixLinearNs2372.ComplexAnalyticNs108.G.matrix_linear_lt_of_matrix_lem_10 a3 a3.inv (y := zᵀ) (by rwa [Ne, transpose_eq_zero])
  have matrix_eq_zero_lem_168 := J_squared (Fin g) ℝ
  rwa [Matrix.inv_eq_right_inv (B := -(artinGaloisDef_132 τ * J (Fin g) ℝ)) (by
    unfold matrixMatrixDef_250; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * a1 * J (Fin g) ℝ - matrix_eq_zero_lem_168), transpose_transpose,
    show zᵀ * matrixMatrixDef_250 τ * z * -(artinGaloisDef_132 τ * J (Fin g) ℝ) = -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ) by
      unfold matrixMatrixDef_250
      linear_combination (norm := noncomm_ring) zᵀ * J (Fin g) ℝ * artinGaloisDef_132 τ * h * J (Fin g) ℝ
        + zᵀ * J (Fin g) ℝ * a1 * z * J (Fin g) ℝ, trace_neg] at this

theorem matrix_linear_eq_lem_5620 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (linear_recurrence_eq_lem_96 : MatrixLinearNs790.artinGaloisDef_144) : ArtinGaloisStruct484 := by
  intro g 𝒯 γ x ⟨τ₀, h₀⟩ hs h4 hst hx
  let φ : AbelianHeightsNs14 g ℤ →+* AbelianHeightsNs14 g ℝ := (Int.castRingHom ℝ).mapMatrix
  have h_mvpoly_poly_hyp_90 : ∀ z, toR (combinatoricsGraphDef_32 z) = φ z := fun z => by ext i j; simp [toR, combinatoricsGraphDef_32, φ]
  have e1 : φ γ.1 * φ γ⁻¹.1 = 1 := by rw [← map_mul, PolynomialRingsNs244.matrix_linear_eq_lem_11938, map_one]
  let A : AddSubgroup (AbelianHeightsNs14 g ℤ) :=
    { carrier := {z | ∀ τ ∈ 𝒯, φ z * artinGaloisDef_132 τ = artinGaloisDef_132 τ * φ z}
      add_mem' := fun a b τ h => by rw [map_add, add_mul, mul_add, a τ h, b τ h]
      zero_mem' := fun τ _ => by rw [map_zero, zero_mul, mul_zero]
      neg_mem' := fun a τ h => by rw [map_neg, neg_mul, mul_neg, a τ h] }
  have st : ∀ z ∈ A, γ.1 * z * γ⁻¹.1 ∈ A := fun z hz τ h => by
    have a := hz _ (hst τ h)
    rw [(sqrtNormIntegralDef g).1, (((sqrtNormIntegralDef g).2.2.2 _ ((sqrtNormIntegralDef g).2.1 γ⁻¹).1).2 τ (hs h)).2.1, h_mvpoly_poly_hyp_90, inv_eq_left_inv e1] at a
    rw [map_mul, map_mul]
    linear_combination (norm := noncomm_ring) φ γ.1 * a * φ γ⁻¹.1 - φ γ.1 * φ z * φ γ⁻¹.1 * artinGaloisDef_132 τ * e1
      + e1 * (artinGaloisDef_132 τ * φ γ.1 * φ z * φ γ⁻¹.1)
  let B : A →+ A →+ ℤ := AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => -(x.1ᵀ * J (Fin g) ℤ * y.1 * J (Fin g) ℤ).trace) fun a b => by
      rw [AddSubgroup.coe_add, mul_add, add_mul, trace_add, neg_add])
    fun a b => AddMonoidHom.ext fun y => by
      show -((a.1 + b.1)ᵀ * _ * _ * _).trace = -(a.1ᵀ * _ * _ * _).trace + -(b.1ᵀ * _ * _ * _).trace
      rw [transpose_add, add_mul, add_mul, add_mul, trace_add, neg_add]
  have hB : ∀ x y, B x y = -(x.1ᵀ * J (Fin g) ℤ * y.1 * J (Fin g) ℤ).trace := fun _ _ => rfl
  obtain ⟨D, hD, z, hz⟩ := PolynomialRingsNs244.core_arithmetic_le_lem_102 x
  have key := linear_recurrence_eq_lem_96 A B (fun z => ⟨_, st z.1 z.2⟩) (fun a b => ?_) (fun a ha => ?_) (fun a b => ?_) (fun a => ?_)
    ⟨z, fun τ h => ?_⟩
  · have a1 : γ.1 * z = z * γ.1 := by
      have := congrArg (· * γ.1) (congrArg Subtype.val key)
      simpa only [mul_assoc, PolynomialRingsNs244.matrix_linear_exists_lem_144, mul_one] using this
    have a2 := congrArg combinatoricsGraphDef_32 a1
    rw [PolynomialRingsNs244.matrix_eq_lem_772, PolynomialRingsNs244.matrix_eq_lem_772, hz, Matrix.mul_smul, Matrix.smul_mul] at a2
    exact smul_right_injective _ (Nat.cast_ne_zero.2 hD.ne') a2
  · rw [hB, hB, ← trace_transpose]
    simp only [transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_neg]
    rw [trace_mul_comm]
    simp only [mul_assoc]
  · have := matrix_linear_lt_lem_368 l1 (hs h₀) (a.2 τ₀ h₀) fun e => ha (Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℝ))
      (e.trans (map_zero φ).symm)))
    rw [← PolynomialRingsNs244.matrix_linear_eq_lem_174 (Int.castRingHom ℝ), show (φ a.1)ᵀ = φ a.1ᵀ from rfl, ← map_mul, ← map_mul, ← map_mul] at this
    have e : (φ (a.1ᵀ * J (Fin g) ℤ * a.1 * J (Fin g) ℤ)).trace = ((a.1ᵀ * J (Fin g) ℤ * a.1 * J (Fin g) ℤ).trace : ℤ) :=
      (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).symm
    rw [e] at this
    rw [hB]
    exact_mod_cast this
  · have s1 := SymplecticGroup.mem_iff'.1 γ.2
    have s2 := SymplecticGroup.mem_iff.1 γ⁻¹.2
    rw [hB, hB, show (γ.1 * a.1 * γ⁻¹.1)ᵀ * J (Fin g) ℤ * (γ.1 * b.1 * γ⁻¹.1) * J (Fin g) ℤ =
      γ⁻¹.1ᵀ * (a.1ᵀ * (γ.1ᵀ * J (Fin g) ℤ * γ.1) * b.1 * (γ⁻¹.1 * J (Fin g) ℤ)) by
        simp only [transpose_mul, mul_assoc], s1, trace_mul_comm, mul_assoc _ (γ⁻¹.1 * _), s2]
  · choose N hN using h4
    have e : γ.1 = 1 + 4 • of N := by
      rw [← sub_eq_iff_eq_add']; ext i j; rw [hN]; simp
    have e2 : γ.1 * a.1 * γ⁻¹.1 - a.1 = 4 • ((of N * a.1 - a.1 * of N) * γ⁻¹.1) := by
      have := PolynomialRingsNs244.matrix_linear_eq_lem_11938 γ
      generalize γ⁻¹.1 = c at this ⊢
      rw [e] at this ⊢
      linear_combination (norm := noncomm_ring) a.1 * this
    refine ⟨⟨_, fun τ h => ?_⟩, Subtype.ext e2⟩
    have := (A.sub_mem (st _ a.2) a.2) τ h
    rw [e2, map_nsmul, smul_mul_assoc, mul_smul_comm] at this
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at this
    exact smul_right_injective _ (by norm_num) this
  · rw [← h_mvpoly_poly_hyp_90, hz, show toR ((D : ℚ) • x) = (D : ℝ) • toR x by ext i j; simp [toR], Matrix.mul_smul, Matrix.smul_mul, hx τ h]

section
variable {R : Type} [CommRing R]
def prodDef_68 (g r : ℕ) (R : Type) [CommRing R] : (artinGaloisDef_1040 g × Fin r → R) ≃ₗ[R] OptimalSubvarieties.MatrixLinearNs2262 g r R where
  toFun x := of fun p j => x (p, j)
  invFun y p := y p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem matrix_eq_lem_2546 (x : artinGaloisDef_1040 g × Fin r → R) (p j) : prodDef_68 g r R x p j = x (p, j) := rfl
theorem matrix_eq_lem_326 (A : AbelianHeightsNs14 g R) (x : artinGaloisDef_1040 g × Fin r → R) :
    prodDef_68 g r R ((A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)) *ᵥ x) = A * prodDef_68 g r R x := by
  ext p j
  simp [matrix_eq_lem_2546, mulVec, dotProduct, Fintype.sum_prod_type (α₁ := artinGaloisDef_1040 g), Matrix.one_apply, Matrix.mul_apply, -Fintype.sum_sum_type]
theorem matrix_linear_eq_of_matrix_lem_356 (P : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) R) (x : artinGaloisDef_1040 g × Fin r → R) :
    MatrixLinearNs98 (fun j k => of fun p q => P (p, j) (q, k)) (prodDef_68 g r R x) = prodDef_68 g r R (P *ᵥ x) := by
  ext p j
  simp [MatrixLinearNs98, matrix_eq_lem_2546, Matrix.sum_apply, mulVec, dotProduct, Fintype.sum_prod_type_right (α₁ := artinGaloisDef_1040 g), Matrix.mul_apply,
    single_apply, ite_and, -Fintype.sum_sum_type]
theorem matrix_eq_lem_2278 (A : AbelianHeightsNs14 g R) : (-A) ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) = -(A ⊗ₖ 1) := by ext; simp
theorem matrix_eq_lem_2986 (A B : AbelianHeightsNs14 g R) : A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * B ⊗ₖ 1 = (A * B) ⊗ₖ 1 := by
  rw [← mul_kronecker_mul, mul_one]
theorem matrix_eq_lem_2860 (A : AbelianHeightsNs14 g R) : (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R))ᵀ = Aᵀ ⊗ₖ 1 := by
  rw [← kroneckerMap_transpose, transpose_one]
theorem matrix_eq_lem_2608 {R' : Type} [CommRing R'] (f : R →+* R') (A : AbelianHeightsNs14 g R) :
    (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)).map f = A.map f ⊗ₖ 1 := by
  ext a b; simp [Matrix.one_apply, apply_ite f]
end

theorem matrix_linear_eq_lem_5960 (l1 : coefficientNorm) (e1 : MatrixLinearNs790.CoreArithmeticNs3744) : IsSubmoduleExistsPred94 := by
  intro g r
  obtain ⟨c, e1⟩ := e1 (artinGaloisDef_1040 g × Fin r)
  refine ⟨2 * c, fun 𝔥 B τ X hX h_iff_hyp_74 hb hB => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := (l1 g).1 τ h_iff_hyp_74.1
  have matrixDef_724 : ∀ (R : Type) [CommRing R], J (Fin g) R ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * J (Fin g) R ⊗ₖ 1 = -1 :=
    fun R _ => by rw [matrix_eq_lem_2986, J_squared, matrix_eq_lem_2278, one_kronecker_one]
  have MatrixLinearNs2500 : (J (Fin g) ℤ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℤ)).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ ⊗ₖ 1 :=
    (matrix_eq_lem_2608 (Int.castRingHom ℝ) _).trans (congrArg (· ⊗ₖ 1) (map_J _ (Int.castRingHom ℝ)))
  have prop_fld_1170 : ∀ (A : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℝ) x y,
      MatrixLinearNs790.artinGaloisDef_26 (J (Fin g) ℤ ⊗ₖ 1) (A *ᵥ x) y = x ⬝ᵥ (Aᵀ * J (Fin g) ℝ ⊗ₖ 1) *ᵥ y := fun A x y => by
    rw [MatrixLinearNs790.artinGaloisDef_26, MatrixLinearNs2500, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have witt_subspace_eq_lem_336 : (artinGaloisDef_132 τ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = matrixMatrixDef_250 τ ⊗ₖ 1 := by
    rw [matrix_eq_lem_2860, matrix_eq_lem_2986, eq_neg_of_add_eq_zero_left a2]; rfl
  have core_arithmetic_exists_lem_182 := a3.kronecker (PosDef.one (n := Fin r) (R := ℝ))
  have keep : ∀ Y ∈ matrixLinearDef_666 𝔥, ∀ y ∈ submoduleMatrixSubmoduleDef ℝ B, Y * y ∈ submoduleMatrixSubmoduleDef ℝ B := fun Y hY y hy =>
    MatrixLinearNs2372.CoreArithmeticNs3844.submodule_mem_lem_272 (⟨⟨(· * y), fun _ _ => Matrix.add_mul _ _ _⟩, fun _ _ => Matrix.smul_mul _ _ _⟩ : AbelianHeightsNs14 g ℝ →ₗ[ℝ] _) hY (by
      rintro _ ⟨A, hA, rfl⟩
      exact matrix_linear_mem_of_submodule_matrix_lem_44 ⟨⟨(coreArithmeticDef_926 ℝ A * ·), fun _ _ => Matrix.mul_add _ _ _⟩, fun _ _ => Matrix.mul_smul _ _ _⟩ _
        (fun b hb => (matrix_eq_lem_2582 (K := ℝ) A b).subst (motive := (· ∈ submoduleMatrixSubmoduleDef ℝ B)) (submodule_matrix_mem_lem_40 (hB A hA b hb))) y hy)
  have h_step_hyp_62730 : ∀ Y ∈ matrixLinearDef_666 𝔥, ∀ x ∈ (submoduleMatrixSubmoduleDef ℝ B).comap (prodDef_68 g r ℝ).toLinearMap,
      (Y ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ x ∈ (submoduleMatrixSubmoduleDef ℝ B).comap (prodDef_68 g r ℝ).toLinearMap := fun Y hY x hx => by
    show prodDef_68 g r ℝ _ ∈ submoduleMatrixSubmoduleDef ℝ B
    rw [matrix_eq_lem_326]; exact keep Y hY _ hx
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70, -, core_arithmetic_iff_lem_736⟩ := e1 (J (Fin g) ℤ ⊗ₖ 1) (artinGaloisDef_132 τ ⊗ₖ 1) ((submoduleMatrixSubmoduleDef ℝ B).comap (prodDef_68 g r ℝ).toLinearMap) X
    ⟨by rw [matrix_eq_lem_2860, J_transpose, matrix_eq_lem_2278], isUnit_det_of_left_inverse (B := -(J (Fin g) ℤ ⊗ₖ 1)) (by rw [neg_mul, matrixDef_724, neg_neg]),
      by rw [matrix_eq_lem_2986, a1, matrix_eq_lem_2278, one_kronecker_one], fun x y => by
        rw [prop_fld_1170, prop_fld_1170, witt_subspace_eq_lem_336, dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.1 core_arithmetic_exists_lem_182.1).eq, dotProduct_comm],
      fun x hx => by rw [MatrixLinearNs790.matrixNormSumDef, prop_fld_1170, witt_subspace_eq_lem_336]; simpa using core_arithmetic_exists_lem_182.dotProduct_mulVec_pos hx⟩
    ⟨matrixDef_724 ℤ, by rintro ⟨p | p, j⟩ ⟨q | q, k⟩ <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp⟩
    (fun a b => by
      simp only [kroneckerMap_apply, Matrix.one_apply]
      split_ifs
      · rw [mul_one]; exact hb _ _
      · rw [mul_zero, abs_zero]; linarith)
    (fun x hx => matrix_linear_mem_of_submodule_matrix_lem_44 (prodDef_68 g r ℝ).symm.toLinearMap _ (fun b hb => by
      obtain ⟨F, hF, z, hz⟩ := PolynomialRingsNs244.prod_exists_lem_4 fun p : artinGaloisDef_1040 g × Fin r => b p.1 p.2
      have e : MatrixLinearNs790.artinGaloisDef_98 z = (F : ℝ) • (prodDef_68 g r ℝ).symm (coreArithmeticDef_926 ℝ b) := funext fun p => by
        show (z p : ℝ) = F * (b p.1 p.2 : ℝ)
        exact_mod_cast (hz p).symm
      refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hF.ne' : (F : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨?_, z, e.symm⟩)
      exact Submodule.smul_mem _ _ (submodule_matrix_mem_lem_40 (K := ℝ) hb)) _ hx) (h_step_hyp_62730 _ h_iff_hyp_74.2.2)
  have cast : ∀ x : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ, coreArithmeticDef_926 ℝ (MatrixLinearNs98 (fun j k => of fun p q => P (p, j) (q, k)) x) =
      prodDef_68 g r ℝ (MatrixLinearNs790.submoduleMatrixMatrixDef_2 P *ᵥ (prodDef_68 g r ℝ).symm (coreArithmeticDef_926 ℝ x)) := fun x => by
    rw [show x = prodDef_68 g r ℚ ((prodDef_68 g r ℚ).symm x) from rfl, matrix_linear_eq_of_matrix_lem_356]
    ext p j
    exact RingHom.map_mulVec (Rat.castHom ℝ) P _ (p, j)
  refine ⟨fun j k => of fun p q => P (p, j) (q, k), fun x => matrix_linear_mem_of_submodule_matrix_lem_12 (K := ℝ) (by rw [cast]; exact p1 _),
    fun x hx => matrix_linear_eq_of_matrix_lem_498 (K := ℝ) ?_, fun j k => ⟨fun p q => ?_, fun A hA => ?_⟩⟩
  · rw [cast, p2 _ (submodule_matrix_mem_lem_40 (K := ℝ) hx)]; rfl
  · rw [← Rat.norm_cast_real, pow_mul]
    exact (core_arithmetic_iff_lem_736 _ _).trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c)
  have s1 : (MatrixLinearNs790.submoduleMatrixMatrixDef_2 P)ᵀ * J (Fin g) ℝ ⊗ₖ 1 = J (Fin g) ℝ ⊗ₖ 1 * MatrixLinearNs790.submoduleMatrixMatrixDef_2 P := ext_iff_mulVec.2 fun y =>
    dotProduct_eq _ _ fun x => by
      rw [dotProduct_comm, ← prop_fld_1170, core_arithmetic_ne_zero_lem_70, MatrixLinearNs790.artinGaloisDef_26, MatrixLinearNs2500, mulVec_mulVec, dotProduct_comm]
  have s2 : (coreArithmeticDef_926 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = -(J (Fin g) ℝ ⊗ₖ 1 * coreArithmeticDef_926 ℝ A ⊗ₖ 1) := by
    have := congrArg (coreArithmeticDef_926 ℝ) (eq_neg_of_add_eq_zero_left (h_iff_hyp_74.2.1 A hA))
    rw [← neg_mul, matrix_eq_lem_2582, matrix_eq_lem_2582, ← J_transpose, coreArithmeticDef_926, coreArithmeticDef_926, coreArithmeticDef_926, transpose_map, transpose_map] at this
    rw [matrix_eq_lem_2860, matrix_eq_lem_2986, matrix_eq_lem_2986, ← matrix_eq_lem_2278, ← neg_mul, ← J_transpose, ← abs_lt_lem_436 (K := ℝ)]
    exact congrArg (· ⊗ₖ 1) this
  have witt_subspace_eq_lem_2272 : MatrixLinearNs790.submoduleMatrixMatrixDef_2 P * (coreArithmeticDef_926 ℝ A ⊗ₖ 1 * MatrixLinearNs790.submoduleMatrixMatrixDef_2 P) = coreArithmeticDef_926 ℝ A ⊗ₖ 1 * MatrixLinearNs790.submoduleMatrixMatrixDef_2 P := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact p2 _ (h_step_hyp_62730 _ (Submodule.subset_span ⟨A, hA, rfl⟩) _ (p1 x))
  have witt_subspace_eq_lem_3180 := congrArg transpose witt_subspace_eq_lem_2272
  have witt_subspace_le_lem_560 := matrixDef_724 ℝ
  simp only [transpose_mul] at witt_subspace_eq_lem_3180
  have core_arithmetic_eq_lem_5898 : coreArithmeticDef_926 ℝ A ⊗ₖ 1 * MatrixLinearNs790.submoduleMatrixMatrixDef_2 P = MatrixLinearNs790.submoduleMatrixMatrixDef_2 P * coreArithmeticDef_926 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) := by
    generalize coreArithmeticDef_926 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = a at *
    generalize J (Fin g) ℝ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = E at *
    generalize MatrixLinearNs790.submoduleMatrixMatrixDef_2 P = p at *
    have t1 : E * (p * (a * p)) = E * (p * a) := by
      linear_combination (norm := noncomm_ring) -(witt_subspace_eq_lem_3180 * E) + pᵀ * aᵀ * s1 + pᵀ * s2 * p - s1 * (a * p) - pᵀ * s2 + s1 * a
    rw [witt_subspace_eq_lem_2272] at t1
    linear_combination (norm := noncomm_ring) -(E * t1) + witt_subspace_le_lem_560 * (a * p) - witt_subspace_le_lem_560 * (p * a)
  refine matrix_linear_eq_of_matrix_lem_498 (K := ℝ) ?_
  rw [matrix_eq_lem_2582, matrix_eq_lem_2582]
  ext p q
  simpa [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := artinGaloisDef_1040 g), Matrix.one_apply, MatrixLinearNs790.submoduleMatrixMatrixDef_2, -Fintype.sum_sum_type] using
    congrFun (congrFun core_arithmetic_eq_lem_5898 (p, j)) (q, k)

end OptimalSubvarieties.MatrixLinearNs1842
