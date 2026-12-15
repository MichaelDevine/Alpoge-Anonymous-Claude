import Proofs.LinearRecurrence.CoreArithmeticNs4000LinearRecurrenceEq
import Proofs.MatrixLinear.CoreArithmeticNs4000Term
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs4000
open Matrix Complex
variable {g : ℕ}

theorem core_arithmetic_eq_lem_11898 (τ : ArtinGaloisNs1088 g) (m : artinGaloisDef_1040 g → ℤ) (N : ℕ) : (mvpolyPolyDef_720 τ fun i => (m i : ℚ) / N) = artinGaloisDef_1422 τ ((N : ℂ)⁻¹ • submoduleDef_248 m) := by
  rw [sum_eq_lem_1106]; congr 1; ext i; simp [complex_analytic_eq_lem_268, div_eq_inv_mul]
theorem core_arithmetic_iff_lem_432 {σ : ℂ ≃+* ℂ} {τ τ' : ArtinGaloisNs1088 g} {u : ℕ → AbelianHeightsNs14 g ℤ} :
    SchemesCurvesNs244 σ τ τ' u ↔ τ ∈ absDef_314 g ∧ τ' ∈ absDef_314 g ∧ MatrixLinearNs1674 (J (Fin g) ℤ) σ (artinGaloisDef_1422 τ) (artinGaloisDef_1422 τ') u := by
  have h0 : ∀ {N N' : ℕ}, 0 < N' → 2 * N ^ 2 ∣ N' → (N : ℂ) ≠ 0 := fun a b => by
    have := Nat.pos_of_dvd_of_pos b a
    rw [Nat.cast_ne_zero]; rintro rfl; simp at this
  refine ⟨fun h => ⟨h.src, h.tgt, h.core_arithmetic_ne_zero_lem_468, h.mul, ?_⟩, fun ⟨a, b, h⟩ => ⟨a, b, h.core_arithmetic_ne_zero_lem_468, h.mul, ?_⟩⟩
  · obtain ⟨κ, hκ, core_arithmetic_eq_lem_15176⟩ := h.val
    refine ⟨κ, hκ, fun N N' a b y ⟨m, hm⟩ => ?_⟩
    have := core_arithmetic_eq_lem_15176 N N' a b m
    rwa [core_arithmetic_eq_lem_11898, core_arithmetic_eq_lem_11898, ← matrix_eq_lem_1022, ← mulVec_smul, hm, inv_smul_smul₀ (h0 a b)] at this
  · obtain ⟨κ, hκ, core_arithmetic_eq_lem_15176⟩ := h.val
    refine ⟨κ, hκ, fun N N' a b m => ?_⟩
    rw [core_arithmetic_eq_lem_11898, core_arithmetic_eq_lem_11898, ← matrix_eq_lem_1022, ← mulVec_smul]
    exact core_arithmetic_eq_lem_15176 N N' a b _ (by rw [smul_inv_smul₀ (h0 a b)]; exact matrix_mem_lem_242 m)
theorem matrix_linear_eq_lem_7458 (A : AbelianHeightsNs14 g ℤ) : toR (combinatoricsGraphDef_32 A) = artin_galois_iff_lem_86 A := by ext i j; simp [toR, combinatoricsGraphDef_32, matrix_eq_lem_1920]
theorem matrix_linear_eq_zero_lem_526 (c : ℚ) (A : AbelianHeightsNs14 g ℚ) : toR (c • A) = (c : ℝ) • toR A := by ext i j; simp [toR]
theorem matrix_eq_lem_772 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A * B) = combinatoricsGraphDef_32 A * combinatoricsGraphDef_32 B := by ext i j; simp [combinatoricsGraphDef_32, mul_apply]
theorem matrix_eq_lem_1510 (c : ℤ) (A : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (c • A) = (c : ℚ) • combinatoricsGraphDef_32 A := by
  ext i j; rw [combinatoricsGraphDef_32, combinatoricsGraphDef_32, map_apply, Matrix.smul_apply, Matrix.smul_apply]; simp
theorem core_arithmetic_eq_lem_12340 (A : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 Aᵀ = (combinatoricsGraphDef_32 A)ᵀ := rfl
theorem abs_lt_lem_476 : combinatoricsGraphDef_32 (J (Fin g) ℤ) = J (Fin g) ℚ := by
  ext (i | i) (j | j) <;> simp [J, combinatoricsGraphDef_32, one_apply]
theorem core_arithmetic_exists_lem_626 {A B : AbelianHeightsNs14 g ℤ} (h : combinatoricsGraphDef_32 A = combinatoricsGraphDef_32 B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℚ) = B i j)
theorem core_arithmetic_exists_lem_770 (α : AbelianHeightsNs14 g ℚ) : ∃ (D : ℕ) (A : AbelianHeightsNs14 g ℤ), 0 < D ∧ combinatoricsGraphDef_32 A = (D : ℚ) • α := by
  refine ⟨α.den, α.num, Nat.pos_of_ne_zero α.den_ne_zero, ?_⟩
  have h : (α.den : ℚ) ≠ 0 := by exact_mod_cast α.den_ne_zero
  exact (inv_smul_eq_iff₀ h).1 α.inv_denom_smul_num
theorem det_eq_lem_380 {α : AbelianHeightsNs14 g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) : IsUnit (toR α).det := by
  have := (SymplecticGroup.symplectic_det h).map (Rat.castHom ℝ)
  rwa [RingHom.map_det] at this
theorem matrix_linear_eq_lem_13876 (sqrtNormIntegralDef : ArtinGaloisNs94) {α : AbelianHeightsNs14 g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    artinGaloisDef_1512 α τ ∈ absDef_314 g ∧ toR α * artinGaloisDef_132 τ = artinGaloisDef_132 (artinGaloisDef_1512 α τ) * toR α := by
  obtain ⟨a, b, -⟩ := ((sqrtNormIntegralDef g).2.2.2 α h).2 τ hτ
  exact ⟨a, by rw [b, nonsing_inv_mul_cancel_right _ _ (det_eq_lem_380 h)]⟩
theorem core_arithmetic_mem_lem_172 (sqrtNormIntegralDef : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction γ.1 τ ∈ absDef_314 g ∧ artin_galois_iff_lem_86 γ.1 * artinGaloisDef_132 τ = artinGaloisDef_132 (arithmeticAction γ.1 τ) * artin_galois_iff_lem_86 γ.1 := by
  rw [(sqrtNormIntegralDef g).1, ← matrix_linear_eq_lem_7458]; exact matrix_linear_eq_lem_13876 sqrtNormIntegralDef ((sqrtNormIntegralDef g).2.1 γ).1 hτ
theorem core_arithmetic_ne_zero_lem_298 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (hχ : ∀ m, polynomial_rings_prop_of_mvpoly_poly_lem_412 (γ.1 *ᵥ m) = polynomial_rings_prop_of_mvpoly_poly_lem_412 m) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, artinGaloisDef_1422 τ y = κ * artinGaloisDef_1422 (arithmeticAction γ.1 τ) (polynomial_rings_eq_of_matrix_lem_166 γ.1 *ᵥ y) :=
  linear_recurrence_ne_zero_of_matrix_lem_2 (schemesCurvesDef_320 l1 hτ) (schemesCurvesDef_320 l1 (core_arithmetic_mem_lem_172 sqrtNormIntegralDef γ hτ).1) (SymplecticGroup.mem_iff'.1 γ.2) hχ (core_arithmetic_mem_lem_172 sqrtNormIntegralDef γ hτ).2
theorem core_arithmetic_eq_lem_2592 (l1 : coefficientNorm) {γ : AbelianHeightsNs14 g ℤ} {N : ℕ} (h : TensorLiouvilleNs68 (2 * N) γ 1 ∨ TensorLiouvilleNs68 (2 * N) γ (-1)) (m : artinGaloisDef_1040 g → ℤ) :
    polynomial_rings_prop_of_mvpoly_poly_lem_412 (γ *ᵥ m) = polynomial_rings_prop_of_mvpoly_poly_lem_412 m := by
  obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
  have h2 : MatrixLinearNs774 2 γ 1 := by
    rcases h with h | h
    · exact MatrixLinearNs774.polynomial_rings_eq_lem_88 h (Dvd.intro _ rfl)
    · intro i j
      have := dvd_sub (MatrixLinearNs774.polynomial_rings_eq_lem_88 h (Dvd.intro N rfl) i j) (Dvd.intro ((1 : AbelianHeightsNs14 g ℤ) i j) rfl)
      have e : (γ - 1) i j = (γ - -1) i j - ((2 : ℕ) : ℤ) * (1 : AbelianHeightsNs14 g ℤ) i j := by simp; ring
      rwa [e]
  choose K hK using h2
  have : γ = 1 + (Matrix.of K + Matrix.of K) := by
    ext i j; have := hK i j; simp only [Matrix.sub_apply, Matrix.add_apply, of_apply] at this ⊢; push_cast at this; linarith
  rw [this, add_mulVec, add_mulVec, one_mulVec, (schemesCurvesDef_320 l1 hτ).complex_analytic_eq_lem_116]
theorem core_arithmetic_eq_lem_4440 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (hχ : ∀ m, polynomial_rings_prop_of_mvpoly_poly_lem_412 (γ.1 *ᵥ m) = polynomial_rings_prop_of_mvpoly_poly_lem_412 m) :
    SchemesCurvesNs244 (RingEquiv.refl ℂ) τ (arithmeticAction γ.1 τ) fun _ => γ.1 :=
  core_arithmetic_iff_lem_432.2 ⟨hτ, (core_arithmetic_mem_lem_172 sqrtNormIntegralDef γ hτ).1, linear_recurrence_eq_of_matrix_lem_8 (SymplecticGroup.mem_iff'.1 γ.2) (core_arithmetic_ne_zero_lem_298 l1 sqrtNormIntegralDef γ hτ hχ)⟩

theorem core_arithmetic_eq_lem_4188 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) : IsArtinGaloisMemPred24 := fun _ =>
  ⟨fun _ _ _ _ _ _ _ h h' => core_arithmetic_iff_lem_432.2 ⟨h.src, h'.tgt, (core_arithmetic_iff_lem_432.1 h).2.2.trans (core_arithmetic_iff_lem_432.1 h').2.2⟩,
    fun γ _ hτ h => core_arithmetic_eq_lem_4440 l1 sqrtNormIntegralDef γ hτ (core_arithmetic_eq_lem_2592 l1 (N := 2) h)⟩
theorem core_arithmetic_eq_lem_14802 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) : IsArtinGaloisExistsPred196 := by
  intro g σ τ τ' τ'' u u'' α hα h h'
  obtain ⟨D, A, hD, hA⟩ := core_arithmetic_exists_lem_770 α
  have h0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := sum_eq_lem_20 (schemesCurvesDef_320 l1 h.src) (schemesCurvesDef_320 l1 h'.src) (schemesCurvesDef_320 l1 h.tgt) (schemesCurvesDef_320 l1 h'.tgt)
    (core_arithmetic_iff_lem_432.1 h).2.2 (core_arithmetic_iff_lem_432.1 h').2.2 (A := A) hD (core_arithmetic_exists_lem_626 (by
      rw [matrix_eq_lem_772, matrix_eq_lem_772, core_arithmetic_eq_lem_12340, matrix_eq_lem_1510, abs_lt_lem_476, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)) (by
      rw [← matrix_linear_eq_lem_7458, hA, matrix_linear_eq_zero_lem_526, smul_mul_assoc, mul_smul_comm, (matrix_linear_eq_lem_13876 sqrtNormIntegralDef hα h.src).2])
  have hβ : (D : ℚ)⁻¹ • combinatoricsGraphDef_32 B ∈ symplecticGroup (Fin g) ℚ := by
    rw [SymplecticGroup.mem_iff', transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← abs_lt_lem_476, ← core_arithmetic_eq_lem_12340,
      ← matrix_eq_lem_772, ← matrix_eq_lem_772, mvpoly_poly_eq_lem_1986, matrix_eq_lem_1510, smul_smul, smul_smul]
    convert one_smul ℚ _; push_cast; field_simp
  obtain ⟨c1, c2⟩ := matrix_linear_eq_lem_13876 sqrtNormIntegralDef hβ h.tgt
  refine ⟨_, hβ, ⟨D, A, B, hD, hA, (smul_inv_smul₀ h0 _).symm, polynomial_rings_eq_lem_4406⟩, (l1 g).2.1 h'.tgt c1 ?_⟩
  refine ((isUnit_iff_isUnit_det _).2 (det_eq_lem_380 hβ)).mul_right_cancel ?_
  rw [← c2, matrix_linear_eq_zero_lem_526, matrix_linear_eq_lem_7458, smul_mul_assoc, mul_smul_comm, polynomial_rings_eq_lem_3516]
theorem core_arithmetic_eq_lem_11216 (l1 : coefficientNorm) : IsArtinGaloisExistsPred34 := by
  intro g σ τ τ' u h
  refine ⟨?_, fun φ hφ => ?_⟩
  · obtain ⟨w, a, b⟩ := (core_arithmetic_iff_lem_432.1 h).2.2.core_arithmetic_eq_lem_90 (schemesCurvesDef_320 l1 h.tgt)
    exact ⟨w, core_arithmetic_iff_lem_432.2 ⟨h.tgt, h.src, a⟩, fun N hN => matrix_zmod_iff_lem_18.2 (by simpa using (b N hN).1)⟩
  · obtain ⟨D, A, hD, hA⟩ := core_arithmetic_exists_lem_770 φ
    obtain ⟨Δ, T, a, b, c⟩ := matrix_exists_lem_180 (schemesCurvesDef_320 l1 h.src) (schemesCurvesDef_320 l1 h.tgt) (core_arithmetic_iff_lem_432.1 h).2.2 (φ := A) (by
      rw [← matrix_linear_eq_lem_7458, hA, matrix_linear_eq_zero_lem_526, smul_mul_assoc, mul_smul_comm, hφ])
    have hp : 0 < Δ.natAbs ^ 2 * D := by positivity
    refine ⟨((Δ.natAbs ^ 2 * D : ℕ) : ℚ)⁻¹ • combinatoricsGraphDef_32 (Δ • T), ⟨_, Δ • Δ • A, Δ • T, hp, ?_,
      (smul_inv_smul₀ (by exact_mod_cast hp.ne') _).symm, fun N hN => matrix_zmod_iff_lem_18.2 ?_⟩, ?_⟩
    · rw [matrix_eq_lem_1510, matrix_eq_lem_1510, hA, smul_smul, smul_smul]
      congr 1; push_cast; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, sq]
    · rw [mul_smul_comm, smul_mul_assoc, matrix_zmod_iff_lem, matrix_zmod_iff_lem N Δ (T * _), matrix_zmod_iff_lem_18.1 (b N hN)]
    · rw [matrix_linear_eq_zero_lem_526, matrix_linear_eq_lem_7458, matrix_det_ne_zero_lem_32]
      simp only [smul_mul_assoc, mul_smul_comm, c]

end MatrixLinearNs2372.CoreArithmeticNs4000
