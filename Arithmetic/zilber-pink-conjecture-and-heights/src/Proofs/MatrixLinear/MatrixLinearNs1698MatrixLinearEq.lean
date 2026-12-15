import Proofs.CoreArithmetic.MatrixLinearNs1698MatrixEq200
import Proofs.MatrixLinear.ArtinGaloisNs1838DiffDerivEq
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372
open OptimalSubvarieties.MatrixLinearNs748 (IsMvpolyPolyCardExistsPred10 Ext)
open OptimalSubvarieties.ArtinGaloisNs1838 (MatrixLinearNs1146 abs_mem_lem_412 matrixDef_446 coreArithmeticDef_352 torusFourierDef ComplexAnalyticNs60 SmoothHypersurfaces)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type} [CommRing R] (A B : AbelianHeightsNs14 g R) (M : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) R)
theorem matrix_linear_eq_lem_10842 : IsMvpolyPolyCardExistsPred10 (Fin r) (A * B) = IsMvpolyPolyCardExistsPred10 (Fin r) A * IsMvpolyPolyCardExistsPred10 (Fin r) B := blockDiagonal_mul (fun _ => A) fun _ => B
theorem matrix_linear_eq_lem_7542 : (IsMvpolyPolyCardExistsPred10 (Fin r) A)ᵀ = IsMvpolyPolyCardExistsPred10 (Fin r) Aᵀ := blockDiagonal_transpose _
theorem matrix_linear_eq_lem_2414 : IsMvpolyPolyCardExistsPred10 (Fin r) (1 : AbelianHeightsNs14 g R) = 1 := blockDiagonal_one
theorem matrix_linear_eq_lem_1012 : IsMvpolyPolyCardExistsPred10 (Fin r) (-A) = -IsMvpolyPolyCardExistsPred10 (Fin r) A := blockDiagonal_neg fun _ => A
theorem matrix_linear_eq_lem_1518 {S : Type} [CommRing S] (φ : R →+* S) : (IsMvpolyPolyCardExistsPred10 (Fin r) A).map φ = IsMvpolyPolyCardExistsPred10 (Fin r) (A.map φ) :=
  blockDiagonal_map _ _ (map_zero φ)
theorem matrix_iff_lem_92 (w : OptimalSubvarieties.MatrixLinearNs2262 g r R) : IsMvpolyPolyCardExistsPred10 (Fin r) A *ᵥ polynomialRingsDef_562 w = polynomialRingsDef_562 (A * w) := by
  funext ⟨i, j⟩
  simp [mulVec, dotProduct, Fintype.sum_prod_type, IsMvpolyPolyCardExistsPred10, blockDiagonal_apply, polynomialRingsDef_562, Matrix.mul_apply]
theorem matrix_linear_eq_lem_5938 : IsMvpolyPolyCardExistsPred10 (Fin r) A * M = M * IsMvpolyPolyCardExistsPred10 (Fin r) A ↔ ∀ p : Fin r × Fin r,
    A * M.submatrix (·, p.1) (·, p.2) = M.submatrix (·, p.1) (·, p.2) * A := by
  have e1 : ∀ i j i' j', (IsMvpolyPolyCardExistsPred10 (Fin r) A * M) (i, j) (i', j') = (A * M.submatrix (·, j) (·, j')) i i' := fun i j i' j' => by
    simp [Fintype.sum_prod_type, IsMvpolyPolyCardExistsPred10, blockDiagonal_apply, Matrix.mul_apply]
  have e2 : ∀ i j i' j', (M * IsMvpolyPolyCardExistsPred10 (Fin r) A) (i, j) (i', j') = (M.submatrix (·, j) (·, j') * A) i i' := fun i j i' j' => by
    simp [Fintype.sum_prod_type, IsMvpolyPolyCardExistsPred10, blockDiagonal_apply, Matrix.mul_apply]
  exact ⟨fun h p => Matrix.ext fun i i' => by rw [← e1, h, e2], fun h => Matrix.ext fun ⟨i, j⟩ ⟨i', j'⟩ => by
    rw [e1, e2, h (j, j')]⟩
end
theorem matrix_linear_eq_of_matrix_lem_750 {κ : Type} [Fintype κ] [DecidableEq κ] {e : Matrix κ κ ℝ} (h : e * e = e) : e.trace ≤ Fintype.card κ := by
  have h1 : IsIdempotentElem (toLin' e) := by rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul, h]
  rw [← trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ h1).trace, ← Module.finrank_fintype_fun_eq_card ℝ]
  exact_mod_cast Submodule.finrank_le _

theorem matrix_linear_prop_lem_910 (sqrtNormIntegralDef : ArtinGaloisNs94) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) {D P} (h : MatrixLinearNs26 (r := r) τ D P) (γ : IsMultiplicativeSpectrumPoint g) :
    MatrixLinearNs26 (arithmeticAction γ.1 τ) D (IsMvpolyPolyCardExistsPred10 (Fin r) γ.1 * P * IsMvpolyPolyCardExistsPred10 (Fin r) γ⁻¹.1) := by
  have core_arithmetic_le_lem_4728 : ∀ γ : IsMultiplicativeSpectrumPoint g, γ.1 * γ⁻¹.1 = 1 := fun γ => congrArg Subtype.val (mul_inv_cancel γ)
  have core_arithmetic_le_lem_2850 : IsMvpolyPolyCardExistsPred10 (Fin r) γ⁻¹.1 * IsMvpolyPolyCardExistsPred10 (Fin r) γ.1 = 1 := by
    rw [← matrix_linear_eq_lem_10842, show γ⁻¹.1 * γ.1 = 1 from congrArg Subtype.val (inv_mul_cancel γ), matrix_linear_eq_lem_2414]
  have core_arithmetic_le_lem_3670 : ∀ γ : IsMultiplicativeSpectrumPoint g, (IsMvpolyPolyCardExistsPred10 (Fin r) γ.1)ᵀ * IsMvpolyPolyCardExistsPred10 (Fin r) (J _ ℤ) = IsMvpolyPolyCardExistsPred10 (Fin r) (J _ ℤ) * IsMvpolyPolyCardExistsPred10 (Fin r) γ⁻¹.1 := fun γ => by
    rw [matrix_linear_eq_lem_7542, ← matrix_linear_eq_lem_10842, ← matrix_linear_eq_lem_10842, ← mul_one (_ * J _ ℤ), ← core_arithmetic_le_lem_4728 γ, ← mul_assoc, SymplecticGroup.mem_iff'.1 γ.2]
  refine ⟨h.1, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc _ (_ * P), ← mul_assoc _ _ P, core_arithmetic_le_lem_2850, one_mul, mul_assoc, ← mul_assoc P, h.2.1, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
  · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, core_arithmetic_le_lem_3670, ← mul_assoc Pᵀ, h.2.2.1, mul_assoc, ← mul_assoc, core_arithmetic_le_lem_3670, inv_inv]
    simp only [mul_assoc]
  · let φ := (Rat.castHom ℝ).comp (Int.castRingHom ℚ)
    have h4 : IsMvpolyPolyCardExistsPred10 (Fin r) (artinGaloisDef_132 τ) * P.map φ = P.map φ * IsMvpolyPolyCardExistsPred10 (Fin r) (artinGaloisDef_132 τ) := h.2.2.2
    have core_arithmetic_le_lem_3792 := congrArg (·.map φ) core_arithmetic_le_lem_2850
    simp only [Matrix.map_mul, matrix_linear_eq_lem_1518, Matrix.map_one _ (map_zero φ) (map_one φ)] at core_arithmetic_le_lem_3792
    show IsMvpolyPolyCardExistsPred10 (Fin r) _ * (_ : Matrix _ _ ℤ).map φ = (_ : Matrix _ _ ℤ).map φ * IsMvpolyPolyCardExistsPred10 (Fin r) _
    rw [(sqrtNormIntegralDef g).1, (((sqrtNormIntegralDef g).2.2.2 _ ((sqrtNormIntegralDef g).2.1 γ).1).2 τ hτ).2.1, show toR (combinatoricsGraphDef_32 γ.1) = γ.1.map φ from rfl,
      inv_eq_right_inv (B := γ⁻¹.1.map φ) (by rw [← Matrix.map_mul, core_arithmetic_le_lem_4728, Matrix.map_one _ (map_zero φ) (map_one φ)]),
      Matrix.map_mul, Matrix.map_mul, matrix_linear_eq_lem_1518, matrix_linear_eq_lem_1518, matrix_linear_eq_lem_10842, matrix_linear_eq_lem_10842]
    simp only [mul_assoc]
    rw [← mul_assoc (IsMvpolyPolyCardExistsPred10 _ (γ⁻¹.1.map φ)), ← mul_assoc (IsMvpolyPolyCardExistsPred10 _ (γ⁻¹.1.map φ)), core_arithmetic_le_lem_3792, one_mul, one_mul, ← mul_assoc (IsMvpolyPolyCardExistsPred10 _ (artinGaloisDef_132 τ)), h4,
      mul_assoc]

theorem matrix_linear_prop_lem_2268 (fr : MatrixLinearNs1854.Frame) (g r : ℕ) {c₀ : ℝ} (c0 : 0 < c₀) : ∃ f, ArtinGaloisNs1838.Poly f ∧ ∀ τ : ArtinGaloisNs1088 g, CombinatoricsGraphNs10 c₀ τ →
    ∀ D P, MatrixLinearNs26 (r := r) τ D P → ∀ i j, |P i j| ≤ (f D : ℕ) := by
  obtain ⟨c', hc', witt_subspace_eq_lem_3180⟩ := fr.val_fld_1558 g c₀ c0
  have hc := lt_min hc' one_pos
  obtain ⟨C, witt_subspace_le_lem_560⟩ := fr.val_fld_2704 (artinGaloisDef_1040 g × Fin r) _ (pow_pos hc 2)
  refine ⟨_, (ArtinGaloisNs1838.Poly.const ⌈C⌉₊).mul ((ArtinGaloisNs1838.Poly.polynomial_rings_eq_lem_6.mul (ArtinGaloisNs1838.Poly.polynomial_rings_eq_lem_6.mul (.const (Fintype.card (artinGaloisDef_1040 g × Fin r))))).add (.const 1)),
    fun τ hτ D P h i j => ?_⟩
  have w := ((fr.val_fld_3972 _ (Fin r) _ _ _ hc ((fr.val_fld_3972 _ (Fin r) _ _ _ hc' (witt_subspace_eq_lem_3180 τ hτ).1).1 _ hc (min_le_left _ _))).2 1 (fun _ => 1)
    ⟨isSymm_one, fun _ => one_pos, fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp, fun m => by
      simp only [one_mul, one_mulVec, sq]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (min_le_right _ _)⟩).1
  rw [show kroneckerMap (· * ·) (matrixMatrixDef_250 τ) (1 : Matrix (Fin r) (Fin r) ℝ) = IsMvpolyPolyCardExistsPred10 (Fin r) (matrixMatrixDef_250 τ) from kronecker_one _] at w
  have u : IsUnit (IsMvpolyPolyCardExistsPred10 (Fin r) (matrixMatrixDef_250 τ)).det := isUnit_det_of_right_inverse (B := IsMvpolyPolyCardExistsPred10 (Fin r) (matrixMatrixDef_250 τ)⁻¹) (by
    rw [← matrix_linear_eq_lem_10842, mul_nonsing_inv _ (by rw [((fr.val_fld_5668 g).1 τ hτ.1).2.2.2.1]; exact isUnit_one), matrix_linear_eq_lem_2414])
  have tm : ∀ A B : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℤ, matrixMatrixDef_80 (A * B) = matrixMatrixDef_80 A * matrixMatrixDef_80 B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have h2 := congrArg matrixMatrixDef_80 h.2.1
  have h3 := congrArg matrixMatrixDef_80 h.2.2.1
  have h4 : IsMvpolyPolyCardExistsPred10 (Fin r) (artinGaloisDef_132 τ) * MatrixLinearNs790.submoduleMatrixMatrixDef_2 (MatrixLinearNs790.matrixMatrixDef_106 P) = MatrixLinearNs790.submoduleMatrixMatrixDef_2 (MatrixLinearNs790.matrixMatrixDef_106 P) * IsMvpolyPolyCardExistsPred10 (Fin r) (artinGaloisDef_132 τ) := h.2.2.2
  rw [show MatrixLinearNs790.submoduleMatrixMatrixDef_2 (MatrixLinearNs790.matrixMatrixDef_106 P) = matrixMatrixDef_80 P by ext; simp [MatrixLinearNs790.submoduleMatrixMatrixDef_2, MatrixLinearNs790.matrixMatrixDef_106, matrixMatrixDef_80]] at h4
  rw [tm, show matrixMatrixDef_80 ((D : ℤ) • P) = (D : ℝ) • matrixMatrixDef_80 P from Matrix.ext fun i j =>
    (Int.cast_mul (D : ℤ) (P i j)).trans (by rw [Int.cast_natCast]; rfl)] at h2
  rw [tm, tm, show matrixMatrixDef_80 (IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℤ)) = IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℝ) from (matrix_linear_eq_lem_1518 _ (Int.castRingHom ℝ)).trans
    (congrArg _ (by ext (i | i) (j | j) <;> simp [J, Matrix.one_apply])), show matrixMatrixDef_80 Pᵀ = (matrixMatrixDef_80 P)ᵀ from rfl] at h3
  have h5 : (matrixMatrixDef_80 P)ᵀ * IsMvpolyPolyCardExistsPred10 (Fin r) (matrixMatrixDef_250 τ) = IsMvpolyPolyCardExistsPred10 (Fin r) (matrixMatrixDef_250 τ) * matrixMatrixDef_80 P := by
    rw [matrixMatrixDef_250, matrix_linear_eq_lem_1012, matrix_linear_eq_lem_10842, mul_neg, neg_mul, ← mul_assoc, h3, mul_assoc, mul_assoc, h4]
  have CoreArithmeticNs646 : (0 : ℝ) < D := by exact_mod_cast h.1
  have core_arithmetic_eq_lem_23628 := matrix_linear_eq_of_matrix_lem_750 (e := (D : ℝ)⁻¹ • matrixMatrixDef_80 P) (by rw [smul_mul_assoc, mul_smul_comm, h2, inv_smul_smul₀ CoreArithmeticNs646.ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ CoreArithmeticNs646] at core_arithmetic_eq_lem_23628
  have := witt_subspace_le_lem_560 _ _ (D * (D * Fintype.card (artinGaloisDef_1040 g × Fin r)) + 1) {P} w (by positivity) (by
    rintro _ rfl
    rw [h5, trace_mul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ u, h2, trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 CoreArithmeticNs646.le).trans (le_add_of_nonneg_right zero_le_one)) P rfl (by
    rw [mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ u]; exact Submodule.subset_span ⟨P, rfl, rfl⟩) i j
  exact_mod_cast this.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))

theorem matrix_linear_eq_lem_7810 : IsMatrixLinearEqPred704 := by
  rintro ⟨fr, -⟩ g r
  obtain ⟨c₀, c0, red⟩ := fr.val_fld_3052 g
  obtain ⟨f, hf, H⟩ := matrix_linear_prop_lem_2268 fr g r c0
  obtain ⟨l1, ⟨𝔰, s1, s2⟩, -, core_arithmetic_le_lem_2090, -⟩ := fr.val_fld_1586 g
  obtain ⟨f', hf', H'⟩ := ArtinGaloisNs1838.matrix_linear_exists_of_submodule_matrix_lem 𝔰.toSubmodule
  have k := ArtinGaloisNs1838.Poly.const (Fintype.card (artinGaloisDef_1040 g))
  obtain ⟨e, he⟩ := (hf'.comp ((k.mul ((ArtinGaloisNs1838.Poly.const 1).mul hf)).add (k.mul (hf.mul (.const 1))))).add
    ((ArtinGaloisNs1838.card_abs_le_lem_128 (artinGaloisDef_1040 g × Fin r)).comp (hf.add (ArtinGaloisNs1838.Poly.polynomial_rings_eq_lem_6.mul (.const 1))))
  refine ⟨e, fun τ hτ D P h => ?_⟩
  obtain ⟨γ, hγ⟩ := red τ hτ
  have h' := matrix_linear_prop_lem_910 fr.hL2 hτ h γ
  have matrixMatrixDef_208 : ∀ A B : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℤ, MatrixLinearNs790.matrixMatrixDef_106 (A * B) = MatrixLinearNs790.matrixMatrixDef_106 A * MatrixLinearNs790.matrixMatrixDef_106 B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℚ)
  have surjDef_24 : ∀ A : AbelianHeightsNs14 g ℤ, MatrixLinearNs790.matrixMatrixDef_106 (IsMvpolyPolyCardExistsPred10 (Fin r) A) = IsMvpolyPolyCardExistsPred10 (Fin r) (combinatoricsGraphDef_32 A) := fun A => matrix_linear_eq_lem_1518 A (Int.castRingHom ℚ)
  have core_arithmetic_le_lem_4728 : IsMvpolyPolyCardExistsPred10 (Fin r) (combinatoricsGraphDef_32 γ⁻¹.1) * IsMvpolyPolyCardExistsPred10 (Fin r) (combinatoricsGraphDef_32 γ.1) = 1 := by
    rw [← matrix_linear_eq_lem_10842, ← ArtinGaloisNs1838.matrix_mem_lem_264, nonsing_inv_mul _ (SymplecticGroup.symplectic_det ((fr.hL2 g).2.1 γ).1), matrix_linear_eq_lem_2414]
  have core_arithmetic_le_lem_2850 : ∀ w, SchemesCurvesNs450 D (IsMvpolyPolyCardExistsPred10 (Fin r) γ.1 * P * IsMvpolyPolyCardExistsPred10 (Fin r) γ⁻¹.1) (combinatoricsGraphDef_32 γ.1 * w) ↔ SchemesCurvesNs450 D P w := fun w => by
    rw [SchemesCurvesNs450, SchemesCurvesNs450, ← matrix_iff_lem_92, mulVec_mulVec, matrixMatrixDef_208, matrixMatrixDef_208, surjDef_24, surjDef_24, mul_assoc, core_arithmetic_le_lem_4728, mul_one, ← mulVec_mulVec, ← mulVec_smul]
    refine ⟨fun a => ?_, congrArg _⟩
    have := congrArg (IsMvpolyPolyCardExistsPred10 (Fin r) (combinatoricsGraphDef_32 γ⁻¹.1) *ᵥ ·) a
    simpa only [mulVec_mulVec _ (IsMvpolyPolyCardExistsPred10 (Fin r) (combinatoricsGraphDef_32 γ⁻¹.1)), core_arithmetic_le_lem_4728, one_mulVec] using this
  generalize IsMvpolyPolyCardExistsPred10 (Fin r) γ.1 * P * IsMvpolyPolyCardExistsPred10 (Fin r) γ⁻¹.1 = P' at h' core_arithmetic_le_lem_2850
  have ib : MatrixLinearNs1146 (f D) (MatrixLinearNs790.matrixMatrixDef_106 P') := ⟨P', H _ hγ D P' h', rfl⟩
  obtain ⟨𝔷, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := core_arithmetic_le_lem_2090 (Set.range fun p : Fin r × Fin r => (MatrixLinearNs790.matrixMatrixDef_106 P').submatrix (·, p.1) (·, p.2))
  simp only [Set.forall_mem_range] at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  let ψ : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ →ₗ[ℚ] (artinGaloisDef_1040 g × Fin r → ℚ) := toLin' (MatrixLinearNs790.matrixMatrixDef_106 P' - (D : ℚ) • 1) ∘ₗ (matrixDef_446 ℚ).toLinearMap
  have hB : ∀ w, w ∈ LinearMap.ker ψ ↔ SchemesCurvesNs450 D P' w := fun w => by
    show (MatrixLinearNs790.matrixMatrixDef_106 P' - (D : ℚ) • 1) *ᵥ polynomialRingsDef_562 w = 0 ↔ _
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, SchemesCurvesNs450]
  refine ⟨γ, 𝔷 ⊓ 𝔰, LinearMap.ker ψ, ⟨hγ.1, fun A hA => (s1 A).1 hA.2, ?_⟩, fun a ha w hw => (hB _).2 ?_,
    ArtinGaloisNs1838.matrix_linear_eq_of_matrix_lem_1150 (H' 𝔷.toSubmodule _ ⟨{l | ∃ (p : Fin r × Fin r) (x y : artinGaloisDef_1040 g), l = entryLinearMap ℚ ℚ x y ∘ₗ
      (LinearMap.mulRight ℚ ((MatrixLinearNs790.matrixMatrixDef_106 P').submatrix (·, p.1) (·, p.2)) -
        LinearMap.mulLeft ℚ ((MatrixLinearNs790.matrixMatrixDef_106 P').submatrix (·, p.1) (·, p.2)))}, ?_, fun A => (matrix_linear_mem_lem_1776 A).trans ⟨?_, fun k p => ?_⟩⟩)
      ((Nat.le_add_right _ _).trans (he D)),
    ArtinGaloisNs1838.matrix_linear_eq_of_matrix_lem_1150 (ArtinGaloisNs1838.matrix_linear_eq_lem_2854 ⟨Set.range fun p => LinearMap.proj p ∘ₗ ψ, ?_, fun w => ?_⟩) ((Nat.le_add_left _ _).trans (he D)),
    fun w => (hB _).trans (core_arithmetic_le_lem_2850 w)⟩
  · rw [← sInf_pair, l1, iInf_pair]
    exact ⟨(matrix_linear_ne_zero_lem_38 _).2 ((matrix_linear_eq_lem_5938 _ (MatrixLinearNs790.submoduleMatrixMatrixDef_2 (MatrixLinearNs790.matrixMatrixDef_106 P'))).1 h'.2.2.2), (s2 _).2 ((fr.val_fld_5668 g).1 _ hγ.1).2.1⟩
  · rw [SchemesCurvesNs450, ← matrix_iff_lem_92, mulVec_mulVec, ← (matrix_linear_eq_lem_5938 _ _).2 ((matrix_linear_mem_lem_1776 a).1 ha.1), ← mulVec_mulVec, (hB w).1 hw, mulVec_smul]
  · rintro _ ⟨p, x, y, rfl⟩
    exact ArtinGaloisNs1838.matrix_abs_le_lem_22.2 fun i j => ArtinGaloisNs1838.matrix_abs_le_lem_22.1 (((ArtinGaloisNs1838.submodule_matrix_le_lem_12 i j).mul (ib.sub' (·, p.1) (·, p.2))).core_arithmetic_prop_lem_12
      ((ib.sub' (·, p.1) (·, p.2)).mul (ArtinGaloisNs1838.submodule_matrix_le_lem_12 i j))) x y
  · rintro k _ ⟨p, x, y, rfl⟩
    exact congrFun₂ (sub_eq_zero.2 (k p)) x y
  · exact sub_eq_zero.1 (Matrix.ext fun x y => k _ ⟨p, x, y, rfl⟩)
  · rintro _ ⟨p, rfl⟩
    refine ArtinGaloisNs1838.matrix_abs_le_lem_22.2 fun i j => (ArtinGaloisNs1838.matrix_abs_le_lem_22.1 (ib.core_arithmetic_prop_lem_12 (ArtinGaloisNs1838.matrix_lt_lem_138.smul D)) p (i, j)).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
    show _ = ((MatrixLinearNs790.matrixMatrixDef_106 P' - (D : ℚ) • 1) *ᵥ polynomialRingsDef_562 (single i j 1)) p
    rw [show polynomialRingsDef_562 (single i j (1 : ℚ)) = Pi.single (i, j) 1 from funext fun q => by
      simp [polynomialRingsDef_562, single, Pi.single_apply, Prod.ext_iff, eq_comm], mulVec_single_one]
    rfl
  · rw [Set.forall_mem_range]; exact funext_iff

end OptimalSubvarieties.MatrixLinearNs1698
