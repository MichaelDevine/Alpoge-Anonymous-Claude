import Proofs.MatrixLinear.MatrixLinearNs1090MatrixSumEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1090
open Matrix PureShimura.AbelianHeightsNs16 PureShimura.MatrixLinearNs806

theorem matrix_det_mem_lem_10 (lv : F.CanonicalHeights) (fn : IsZetaLseriesExistsPred2) (MatrixLinearSizeNs : IsMatrixLinearLtPred) : IsLinearRecurrenceLtPred4 := fun D D₁ C C₁ f ι Ω σ y u v b m m' N q => by
  refine ⟨?_, MatrixLinearSizeNs _ _ _ _ _ _ m' Ω b.cen N q⟩
  obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := fn _ _ C C₁ σ _ _ _ _ _ _ b.hom m m'
  obtain ⟨w, -, wittMvpolyPolyDef_84, c, -⟩ := C.wf _ _ _ _ m
  obtain ⟨w', -, v3, c', -⟩ := C₁.wf _ _ _ _ m'
  obtain ⟨u', i, j⟩ := C.inv _ _ _ _ m
  rw [matrix_iff_lem_62 c c'] at polynomial_rings_eq_lem_4406
  obtain ⟨B, rfl⟩ := matrix_linear_exists_of_coprime_lem_2 ((CoreArithmeticNs3900.mul c' (.const ι)).mul (C.wf _ _ _ _ i).2.2.2.1) (β := β) (by
    rw [matrix_eq_lem_62, matrix_eq_lem_62, core_arithmetic_eq_of_matrix_lem_304, polynomial_rings_eq_lem_4406, Matrix.mul_assoc, ← matrix_eq_lem_62, matrix_inj_eq_lem_12 fun N p => matrix_eq_lem_2002 (j N p), core_arithmetic_eq_lem_19852, Matrix.mul_one])
  rw [← core_arithmetic_eq_of_matrix_lem_304, ← core_arithmetic_eq_of_matrix_lem_304, ← matrix_eq_lem_62, ← matrix_eq_lem_62, ← matrix_zmod_iff_lem_18 (CoreArithmeticNs3900.mul c' (.const ι)) ((CoreArithmeticNs3900.const B).mul c)] at polynomial_rings_eq_lem_4406
  suffices B = ι from this ▸ polynomial_rings_eq_lem_4406 N q
  let Ψ := fun X : CombinatoricsGraphNs978 D₁.n D.n ℤ => ∑ k : Fin f.natDegree, (Ω ^ (k : ℕ) * X).mulVecLin ∘ₗ
    LinearMap.proj (R := ℤ) (φ := fun _ : Fin f.natDegree => IsPolynomialRingsEqPred490 D.n ℤ) k
  have ψ : ∀ X a, Ψ X a = ∑ k : Fin f.natDegree, Ω ^ (k : ℕ) *ᵥ X *ᵥ a k := fun X a => by simp [Ψ]
  let E := LinearEquiv.ofBijective (Ψ ι) ((funext (ψ ι) : ⇑(Ψ ι) = _) ▸ b.bas)
  obtain ⟨g, hg⟩ : ∃ g : CoreArithmeticNs1920 D₁.n ℤ, ∀ a, g *ᵥ Ψ ι a = Ψ B a :=
    ⟨LinearMap.toMatrix' (Ψ B ∘ₗ E.symm), fun a => (LinearMap.toMatrix'_mulVec _ _).trans (congrArg (Ψ B) (E.symm_apply_apply a))⟩
  have g1 : ∀ (r : ℕ) a, g *ᵥ Ω ^ r *ᵥ ι *ᵥ a = Ω ^ r *ᵥ B *ᵥ a := fun r a => by
    have e := (Polynomial.aeval_modByMonic_eq_self_of_root (p := .X ^ r) b.rel.2).symm
    rw [← Polynomial.sum_modByMonic_coeff b.rel.1 Polynomial.degree_le_natDegree, map_pow, Polynomial.aeval_X, map_sum] at e
    simp only [Polynomial.aeval_monomial, ← Algebra.smul_def] at e
    simpa only [ψ, e, sum_mulVec, smul_mulVec, mulVec_smul] using hg fun k => (Polynomial.X ^ r %ₘ f).coeff k • a
  have o : ∀ (r : ℕ) x z, ad D₁.L ℤ x *ᵥ Ω ^ r *ᵥ z = Ω ^ r *ᵥ ad D₁.L ℤ x *ᵥ z := fun r x z => by
    rw [mulVec_mulVec, mulVec_mulVec, (Commute.pow_left (b.cen x) r).eq]
  have h0 : ∀ {X : CombinatoricsGraphNs978 D₁.n D.n ℤ}, D.Hom D₁ (matrixMatrixDef_106 X) → ∀ (r t : ℕ) a c, ad D₁.L ℤ (Ω ^ r *ᵥ X *ᵥ a) *ᵥ Ω ^ t *ᵥ X *ᵥ c =
      Ω ^ (t + r) *ᵥ X *ᵥ ad D.L ℤ a *ᵥ c := fun {X} h r t a c => by
    have : X * ad D.L ℤ a = ad D₁.L ℤ (X *ᵥ a) * X := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (by
      simp only [Matrix.map_mul, matrix_sum_eq_lem_132, sum_eq_lem_322]; exact h.1 (Int.castRingHom ℚ ∘ a))
    rw [o, L.matrix_eq_lem_1910, o, L.matrix_eq_lem_1910 (X *ᵥ c), mulVec_neg, mulVec_neg, mulVec_neg, neg_neg, mulVec_mulVec c,
      ← this, ← mulVec_mulVec, pow_add, ← mulVec_mulVec]
  have g2 : L.MatrixLinearNs2814 D₁.L g := fun x => ext_iff_mulVec.2 fun z => by
    obtain ⟨a, rfl⟩ := b.bas.2 x
    obtain ⟨c, rfl⟩ := b.bas.2 z
    simp only [← mulVec_mulVec, L.matrix_linear_eq_lem_13338, map_sum, mulVec_sum, sum_mulVec, g1]
    simp only [← L.matrix_linear_eq_lem_13338, h0 b.hom, h0 mvpoly_poly_eq_lem_1986, g1]
  have coreArithmeticDef_2204 : MatrixLinearNs774 3 g 1 := fun i j => by
    obtain ⟨a, e⟩ := b.bas.2 (Pi.single j 1)
    have t : MatrixLinearNs774 3 B ι := by
      have := core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (matrix_dvd_lem_12 artin_galois_eq_lem_6518 wittMvpolyPolyDef_84)) (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (polynomial_rings_eq_lem_4406 3 three_pos)) (matrix_dvd_lem_12 v3 artin_galois_eq_lem_6518))
      rwa [Matrix.mul_one, Matrix.one_mul] at this
    rw [show (g - 1) i j = ((g - 1) *ᵥ Pi.single j 1) i by simp, ← e, mulVec_sum, Finset.sum_apply]
    refine Finset.dvd_sum fun k _ => ?_
    rw [sub_mulVec, one_mulVec, g1, mulVec_mulVec, mulVec_mulVec]
    exact core_arithmetic_dvd_lem_190 (matrix_dvd_lem_12 artin_galois_eq_lem_6518 t) _ i
  have artin_galois_eq_lem_10278 : g * ι = B := ext_iff_mulVec.2 fun a => by simpa using g1 0 a
  have artin_galois_eq_lem_1364 : submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 g) *ᵥ submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 ι) *ᵥ y = submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 ι) *ᵥ y := by
    rw [mulVec_mulVec, ← matrix_eq_lem_2850, ← matrix_eq_lem_1324, artin_galois_eq_lem_10278]
    exact polynomial_rings_eq_lem_3516.symm
  obtain ⟨γ, t, rfl⟩ := (matrix_linear_eq_lem_7010 lv D₁).1 g ⟨(isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => by
    have := congrArg det (matrix_norm_iff_of_prime_lem.1 coreArithmeticDef_2204)
    rw [← Int.cast_det, Int.cast_eq_zero] at z
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero, map_one, det_one] at this
    exact absurd this (by decide)), artin_galois_eq_lem_9362 (Int.castRingHom ℚ) g2⟩ _ w' (artin_galois_eq_lem_1364.symm ▸ w')
  rw [← artin_galois_eq_lem_10278, (matrix_linear_eq_lem_7010 lv D₁).2 γ (((lv D₁ 3).1 γ).2 ⟨polynomial_rings_eq_lem_90 lv t, coreArithmeticDef_2204⟩) _ w' (WittSubspaceNs26.matrix_linear_eq_lem_8040 γ ▸ artin_galois_eq_lem_1364), Units.val_one, Matrix.one_mul]

end PureShimura.MatrixLinearNs1090
