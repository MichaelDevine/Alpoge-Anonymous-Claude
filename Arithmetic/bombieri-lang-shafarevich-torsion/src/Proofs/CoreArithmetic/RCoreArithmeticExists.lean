import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsStruct336
import Proofs.PolynomialRings.CoreArithmeticNs4000PolynomialRingsExists
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.R
open Matrix Complex Filter Topology MatrixLinearNs2372.CoreArithmeticNs4000
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
variable {g : ℕ}

theorem core_arithmetic_exists_lem_744 (l : ℕ) (τ : ArtinGaloisNs1088 g) (a : ArtinGaloisFramesNs g) : coreArithmeticDef_854 (2 * l) τ a = artinGaloisDef_1422 τ (((4 * l : ℕ) : ℂ)⁻¹ • submoduleDef_248 a) := by
  rw [← core_arithmetic_eq_lem_11898, coreArithmeticDef_854]; congr 1; ext i; push_cast; ring
theorem core_arithmetic_eventually_lem_48 : ∀ᶠ u in comap im atTop, u ∈ MatrixLinearNs4 := (eventually_gt_atTop (0 : ℝ)).comap im
theorem core_arithmetic_exists_lem_6 : (comap im atTop).NeBot := Filter.NeBot.comap_of_surj inferInstance im_surjective
theorem core_arithmetic_eq_lem_25028 {f : ℂ → ℂ} {q : ℚ} (h : IsTendstoExistsPred4 f q) (n : ℕ) {a : ℂ} (H : ∀ u ∈ MatrixLinearNs4, f u = ex a * f (u + n)) :
    ∃ w : ℤ, a + q * n = w := by
  obtain ⟨c, hc, h⟩ := h
  have := core_arithmetic_exists_lem_6
  have h1 : Tendsto (fun u : ℂ => u + n) (comap im atTop) (comap im atTop) :=
    tendsto_comap_iff.2 (tendsto_comap.congr fun u => by simp)
  have h2 := (h.comp h1).const_mul (ex (a + q * n))
  refine complex_analytic_eq_lem_138 (mul_right_cancel₀ hc ((tendsto_nhds_unique_of_eventuallyEq h2 h ?_).trans (one_mul c).symm))
  filter_upwards [core_arithmetic_eventually_lem_48] with u hu
  have := torus_fourier_ne_zero_lem_4 (q * n)
  rw [Function.comp, H u hu, mul_add, artin_galois_eq_lem_10166, artin_galois_eq_lem_10166]; field_simp

theorem core_arithmetic_exists_lem_1364 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) : IsPrimeExistsPred188 := by
  rintro g M ⟨h_norm_lt_hyp_22, ⟨𝒯, ⟨hM, -⟩, -⟩, -⟩ c₀ τ z R e l s₀ N s hl h_step_hyp_8770 - - hR val_fld_4070 mvpoly_poly_submodule_exists_lem_6 hτ hz hN ha
  obtain ⟨N₀, h_step_hyp_14068⟩ : ∃ N₀, R.1 = 1 + N₀ := ⟨R.1 - 1, by abel⟩
  have hχ := core_arithmetic_eq_lem_2592 l1 (N := 2) (Or.inl hR)
  rw [h_step_hyp_14068, add_sub_cancel_left] at val_fld_4070 mvpoly_poly_submodule_exists_lem_6 ⊢
  have hH : ∀ u ∈ MatrixLinearNs4, ∀ n : ℕ, u + n ∈ MatrixLinearNs4 := fun u hu n => by simpa [MatrixLinearNs4] using hu
  have it : ∀ u ∈ MatrixLinearNs4, ∀ n : ℕ, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, artinGaloisDef_1422 (τ u) y =
      κ * artinGaloisDef_1422 (τ (u + (n * e : ℕ))) (y + (n : ℂ) • polynomial_rings_eq_of_matrix_lem_166 N₀ *ᵥ y) := fun u hu n => by
    induction n with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ n ih =>
      obtain ⟨κ, hκ, h⟩ := ih
      obtain ⟨a, -, b, -⟩ := hτ _ (hH u hu (n * e))
      obtain ⟨κ', hκ', h'⟩ := core_arithmetic_ne_zero_lem_298 l1 sqrtNormIntegralDef R a hχ
      refine ⟨κ * κ', mul_ne_zero hκ hκ', fun y => ?_⟩
      rw [h, h', ← b, mul_assoc, h_step_hyp_14068, map_add, map_one, add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec,
        ← map_mul, val_fld_4070, map_zero, zero_mulVec, smul_zero, add_zero, Nat.cast_succ n, add_smul, one_smul, add_assoc y,
        add_assoc u]
      congr 4; push_cast; ring
  obtain ⟨j, hj⟩ := core_arithmetic_eq_lem_25028 hz e (a := 0) fun u hu => by rw [torus_fourier_ne_zero_lem, one_mul, (hτ u hu).2.2.2]
  obtain ⟨M', rfl⟩ : ∃ M', M = 4 * M' := (Dvd.dvd.trans ⟨4, rfl⟩ h_norm_lt_hyp_22 : 4 ∣ M)
  have h_ne_zero_hyp_608 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have prop_fld_1538 : (M' : ℂ) ≠ 0 := by exact_mod_cast (by omega : M' ≠ 0)
  have := Fact.mk hl
  have nz : ∀ n : ℕ, 0 < n → n < l → (n : ZMod l) ≠ 0 := fun n a b h =>
    absurd (Nat.le_of_dvd a ((ZMod.natCast_eq_zero_iff _ _).1 h)) (by omega)
  have h2 : (2 : ZMod l) ≠ 0 := by exact_mod_cast nz 2 two_pos (by omega)
  set W := s • N₀ - (-(2 * j)) • N with hW
  have key : ∀ a : ArtinGaloisFramesNs g, ((coreArithmeticDef_62 (W *ᵥ a) a : ℤ) : ZMod l) = 0 := fun a => by
    obtain ⟨η, D, k, q, hD, hq, h_step_hyp_14018, b, t, ht, hQ⟩ := ha a
    set X := (4 : ℤ) • a + (2 * l : ℤ) • η with hX
    obtain ⟨w, hw⟩ := core_arithmetic_eq_lem_25028 hq (2 * (4 * M') ^ 2 * l * e) (a := M' ^ 2 * coreArithmeticDef_62 (N₀ *ᵥ X) X / l) fun u hu => by
      obtain ⟨κ, hκ, h⟩ := it u hu (2 * (4 * M') ^ 2 * l)
      have PolynomialRingsNs280 := schemesCurvesDef_320 l1 (hτ _ (hH u hu (2 * (4 * M') ^ 2 * l * e))).1
      have hy := polynomial_rings_mem_lem_224 hM fun j => ((c₀ j : ℕ) : ℤ)
      have e1 : ((2 * (4 * M') ^ 2 * l : ℕ) : ℂ) • polynomial_rings_eq_of_matrix_lem_166 N₀ *ᵥ (((4 * l : ℕ) : ℂ)⁻¹ • submoduleDef_248 X) =
          (2 : ℂ) • ((4 * M' ^ 2 : ℕ) : ℂ) • submoduleDef_248 (N₀ *ᵥ X) := by
        rw [mulVec_smul, matrix_eq_lem_1022, smul_smul, smul_smul]; congr 1; push_cast; field_simp
      have e2 : ∀ y : artinGaloisDef_1040 g → ℂ, ((2 * (4 * M') ^ 2 * l : ℕ) : ℂ) • y =
          (2 * (4 * M' : ℕ) : ℂ) • (l : ℂ) • ((4 * M' : ℕ) : ℂ) • y := fun y => by
        rw [smul_smul, smul_smul]; congr 1; push_cast; ring
      simp only [subsetEqualIndicator, core_arithmetic_exists_lem_744, core_arithmetic_eq_lem_6676]
      rw [h, h, mul_div_mul_left _ _ hκ, e1, PolynomialRingsNs280.complex_analytic_eq_lem_698 (complex_analytic_mem_lem_140 _ (matrix_mem_lem_242 _)), e2,
        PolynomialRingsNs280.convex_measure_exists_lem_240 hy (complex_analytic_mem_lem_140 l (complex_analytic_mem_of_matrix_lem_2 _ hy)), mul_div_assoc, complex_analytic_eq_lem_218, complex_analytic_eq_zero_lem_10, artinGaloisDef_26, matrix_eq_lem_1022, matrix_linear_eq_lem_13424]
      congr 2
      rw [coreArithmeticDef_62]; generalize (N₀ *ᵥ X) ⬝ᵥ _ = p
      push_cast; field_simp
    have h_eq_hyp_6512 : (D : ℂ) * q = k * s₀ := by exact_mod_cast h_step_hyp_14018
    have e1 : D * M' ^ 2 * coreArithmeticDef_62 (N₀ *ᵥ X) X + 32 * M' ^ 2 * l ^ 2 * k * j = D * l * w := by
      have : (D * M' ^ 2 * coreArithmeticDef_62 (N₀ *ᵥ X) X + 32 * M' ^ 2 * l ^ 2 * k * j : ℂ) = D * l * w := by
        push_cast at hw; field_simp at hw
        linear_combination D * hw - 32 * M' ^ 2 * l ^ 2 * k * hj - 32 * M' ^ 2 * l ^ 2 * e * h_eq_hyp_6512
      exact_mod_cast this
    have e2 : t * M' ^ 2 * (s * coreArithmeticDef_62 (N₀ *ᵥ X) X + 32 * j * coreArithmeticDef_62 (N *ᵥ a) a) = l * (w * t * s - 32 * M' ^ 2 * j * b) :=
      mul_left_cancel₀ (by exact_mod_cast hD.ne' : (D : ℤ) ≠ 0) (by
        linear_combination t * s * e1 - 32 * M' ^ 2 * j * hQ)
    have matrix_linear_eq_lem_9940 := congrArg (Int.cast : ℤ → ZMod l) e2
    have matrix_linear_eq_lem_662 : ((coreArithmeticDef_62 (N₀ *ᵥ X) X : ℤ) : ZMod l) = 16 * coreArithmeticDef_62 (N₀ *ᵥ a) a := by
      simp only [hX, coreArithmeticDef_62, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, Int.cast_ofNat]
      ring
    have matrix_linear_eq_lem_8308 : coreArithmeticDef_62 (W *ᵥ a) a = s * coreArithmeticDef_62 (N₀ *ᵥ a) a + 2 * j * coreArithmeticDef_62 (N *ᵥ a) a := by
      simp only [hW, coreArithmeticDef_62, sub_mulVec, smul_mulVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, Int.cast_ofNat, Int.cast_pow, matrix_linear_eq_lem_662,
      zero_mul] at matrix_linear_eq_lem_9940
    have ht' : (t : ZMod l) ≠ 0 := fun h => ht ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ht' (pow_ne_zero 2 (nz M' (by omega) (by omega))))
      (pow_ne_zero 4 h2)) ?_
    rw [matrix_linear_eq_lem_8308]; push_cast; linear_combination matrix_linear_eq_lem_9940
  set S := Wᵀ * J (Fin g) ℤ with hS
  have s1 : ∀ a : ArtinGaloisFramesNs g, ((a ⬝ᵥ S *ᵥ a : ℤ) : ZMod l) = 0 := fun a => by
    rw [← key a, coreArithmeticDef_62, hS, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  have s2 : S - Sᵀ = (2 * j) • (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) := by
    have : N₀ᵀ * J (Fin g) ℤ = -(J (Fin g) ℤ * N₀) := eq_neg_of_add_eq_zero_left mvpoly_poly_submodule_exists_lem_6
    simp only [hS, hW, transpose_mul, transpose_transpose, J_transpose, transpose_sub, transpose_smul, sub_mul,
      smul_mul_assoc, neg_mul, mul_neg, neg_neg, transpose_neg, this]
    module
  have witt_subspace_eq_lem_2272 : rho l S = 0 := by
    ext i i'
    have a1 := s1 (Pi.single i 1)
    have a2 := s1 (Pi.single i' 1)
    have a3 := s1 (Pi.single i 1 + Pi.single i' 1)
    have polynomial_rings_le_lem_1128 := congrArg (Int.cast : ℤ → ZMod l) (congrFun (congrFun s2 i) i')
    rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hN i i')] at polynomial_rings_le_lem_1128
    simp only [mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one, one_mul, col_apply,
      Int.cast_add, Matrix.sub_apply, transpose_apply, Int.cast_sub] at a1 a2 a3 polynomial_rings_le_lem_1128
    refine mul_left_cancel₀ h2 ?_
    rw [matrix_linear_iff_lem_812, Matrix.zero_apply]
    linear_combination a3 - a1 - a2 + polynomial_rings_le_lem_1128
  refine ⟨-(2 * j), fun i i' => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩
  have witt_subspace_eq_lem_3180 : rho l (S * J (Fin g) ℤ) = 0 := by rw [map_mul, witt_subspace_eq_lem_2272, zero_mul]
  rw [hS, mul_assoc, J_squared, mul_neg, mul_one, map_neg, neg_eq_zero] at witt_subspace_eq_lem_3180
  exact congrFun (congrFun witt_subspace_eq_lem_3180 i') i

end MatrixLinearNs2372.ComplexAnalyticNs108.R
