import Proofs.CoreArithmetic.BProdMatrixLinearEq

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.B
open Matrix Complex MatrixLinearNs2372

variable {g r M : ℕ}

def card_iff_lem_18 {κ : Type} (l : κ → ℤ) : κ → ℝ := fun i => (l i : ℝ)
def artinGaloisDef_26 (x y : artinGaloisDef_1040 g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
def coreArithmeticDef_1360 (x y : artinGaloisDef_1040 g → ℤ) : ℤ := x ⬝ᵥ J (Fin g) ℤ *ᵥ y
def TensorLiouvilleStruct26 (l : artinGaloisDef_1040 g → ℤ) : ℤ := (l ∘ .inl) ⬝ᵥ (l ∘ .inr)
def primeDef_258 (c : MatrixLinearNs1568 g M) : artinGaloisDef_1040 g → ℤ := fun i => (c i : ℕ)
def coeffDef_70 (o : complexAnalyticDef_96 r) : Fin r → ℤ := fun j => o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0

theorem matrix_abs_lt_lem_72 (o : complexAnalyticDef_96 r) : matrix_linear_eq_lem_11738 (suppCoeffDef o) = card_iff_lem_18 (coeffDef_70 o) := by
  funext j
  rcases o with _ | p
  · simp [matrix_linear_eq_lem_11738, suppCoeffDef, card_iff_lem_18, coeffDef_70]
  · simp only [matrix_linear_eq_lem_11738, suppCoeffDef, card_iff_lem_18, coeffDef_70, Option.elim]; split_ifs <;> simp

theorem core_arithmetic_eq_of_matrix_lem_452 {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℤ) (v : κ → ℤ) :
    card_iff_lem_18 (A *ᵥ v) = submoduleMatrixMatrixDef_2 (A.map Int.cast) *ᵥ card_iff_lem_18 v := by
  ext i; simp [mulVec, dotProduct, card_iff_lem_18, submoduleMatrixMatrixDef_2]

theorem core_arithmetic_eq_lem_2588 {κ : Type} (a b : κ → ℤ) : card_iff_lem_18 (a + b) = card_iff_lem_18 a + card_iff_lem_18 b := funext fun i => by simp [card_iff_lem_18]
theorem core_arithmetic_eq_lem_18130 {κ : Type} (k : ℤ) (a : κ → ℤ) : card_iff_lem_18 (k • a) = (k : ℝ) • card_iff_lem_18 a := funext fun i => by simp [card_iff_lem_18]

theorem matrix_eq_zero_lem_200 (a b : artinGaloisDef_1040 g → ℤ) : artinGaloisDef_26 (card_iff_lem_18 a) (card_iff_lem_18 b) = coreArithmeticDef_1360 a b := by
  simp [artinGaloisDef_26, coreArithmeticDef_1360, J, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, neg_mulVec, card_iff_lem_18]

theorem core_arithmetic_eq_lem_23658 (x y z : artinGaloisDef_1040 g → ℝ) : artinGaloisDef_26 (x + y) z = artinGaloisDef_26 x z + artinGaloisDef_26 y z := add_dotProduct _ _ _
theorem core_arithmetic_eq_lem_9352 (x y z : artinGaloisDef_1040 g → ℝ) : artinGaloisDef_26 x (y + z) = artinGaloisDef_26 x y + artinGaloisDef_26 x z := by rw [artinGaloisDef_26, mulVec_add, dotProduct_add]; rfl
theorem core_arithmetic_eq_lem_13190 (t : ℝ) (x y : artinGaloisDef_1040 g → ℝ) : artinGaloisDef_26 (t • x) y = t * artinGaloisDef_26 x y := smul_dotProduct _ _ _
theorem core_arithmetic_eq_lem_15608 (t : ℝ) (x y : artinGaloisDef_1040 g → ℝ) : artinGaloisDef_26 x (t • y) = t * artinGaloisDef_26 x y := by rw [artinGaloisDef_26, mulVec_smul, dotProduct_smul]; rfl
theorem core_arithmetic_eq_lem_16202 (x y : artinGaloisDef_1040 g → ℝ) : artinGaloisDef_26 x y = -artinGaloisDef_26 y x := matrix_linear_eq_of_matrix_lem_992 x y

theorem core_arithmetic_eq_lem_24942 (γ : IsMultiplicativeSpectrumPoint g) (x y : artinGaloisDef_1040 g → ℝ) : artinGaloisDef_26 (toR (combinatoricsGraphDef_32 γ.1) *ᵥ x) (toR (combinatoricsGraphDef_32 γ.1) *ᵥ y) = artinGaloisDef_26 x y := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
  have e1 : (Int.castRingHom ℝ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℝ := CoreArithmeticNs4000.abs_lt_lem_494
  have e2 : toR (combinatoricsGraphDef_32 γ.1) = (Int.castRingHom ℝ).mapMatrix γ.1 := by ext i j; simp [toR, combinatoricsGraphDef_32]
  rw [map_mul, map_mul, e1, show (Int.castRingHom ℝ).mapMatrix γ.1ᵀ = ((Int.castRingHom ℝ).mapMatrix γ.1)ᵀ from rfl,
    ← e2] at h
  rw [artinGaloisDef_26, artinGaloisDef_26, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h]

theorem core_arithmetic_eq_lem_15394 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℝ) (l : artinGaloisDef_1040 g → ℤ) :
    IsArtinGaloisLePred46 τ (y + card_iff_lem_18 l) = ex ((TensorLiouvilleStruct26 l + (artinGaloisDef_26 (card_iff_lem_18 l) y : ℂ)) / 2) * IsArtinGaloisLePred46 τ y := by
  have e : (fun i => (((y + card_iff_lem_18 l) i : ℝ) : ℂ)) = (fun i => (y i : ℂ)) + CoreArithmeticNs4000.submoduleDef_248 l := by
    funext i; simp [card_iff_lem_18, CoreArithmeticNs4000.submoduleDef_248]
  have e1 : coreArithmeticDef_42 (card_iff_lem_18 l) = CoreArithmeticNs4000.submoduleDef_248 l ∘ .inl := by funext i; simp [coreArithmeticDef_42, card_iff_lem_18, CoreArithmeticNs4000.submoduleDef_248]
  have e2 : IsCoreArithmeticLePred4 (card_iff_lem_18 l) = CoreArithmeticNs4000.submoduleDef_248 l ∘ .inr := by funext i; simp [IsCoreArithmeticLePred4, card_iff_lem_18, CoreArithmeticNs4000.submoduleDef_248]
  rw [core_arithmetic_eq_lem_21248, core_arithmetic_eq_lem_21248, e, CoreArithmeticNs4000.matrix_linear_eq_lem_2644, CoreArithmeticNs4000.polynomial_rings_prop_of_mvpoly_poly_lem_412, CoreArithmeticNs4000.matrix_linear_eq_lem_13424, CoreArithmeticNs4000.matrix_linear_eq_lem_11714, ← artin_galois_eq_lem_10166, artinGaloisDef_26, matrix_sum_eq_lem_172, e1, e2, ← add_div]
  rfl

theorem core_arithmetic_eq_lem_186 (τ : ArtinGaloisNs1088 g) (x y : artinGaloisDef_1040 g → ℝ) : core_arithmetic_le_lem_36 τ x y = ex (-(artinGaloisDef_26 x y : ℂ) / 2) * IsArtinGaloisLePred46 τ (x + y) := rfl

theorem core_arithmetic_eq_lem_14600 (τ : ArtinGaloisNs1088 g) (x y : artinGaloisDef_1040 g → ℝ) (l : artinGaloisDef_1040 g → ℤ) :
    core_arithmetic_le_lem_36 τ (x + card_iff_lem_18 l) y = ex ((TensorLiouvilleStruct26 l + (artinGaloisDef_26 (card_iff_lem_18 l) x : ℂ)) / 2) * core_arithmetic_le_lem_36 τ x y := by
  rw [core_arithmetic_eq_lem_186, core_arithmetic_eq_lem_186, add_right_comm, core_arithmetic_eq_lem_15394, ← mul_assoc, ← mul_assoc, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166, core_arithmetic_eq_lem_23658, core_arithmetic_eq_lem_9352]
  congr 2; push_cast; ring

theorem core_arithmetic_eq_lem_22650 (τ : ArtinGaloisNs1088 g) (x y : artinGaloisDef_1040 g → ℝ) (l : artinGaloisDef_1040 g → ℤ) :
    core_arithmetic_le_lem_36 τ x (y + card_iff_lem_18 l) = ex ((TensorLiouvilleStruct26 l + (artinGaloisDef_26 (card_iff_lem_18 l) y : ℂ)) / 2 + artinGaloisDef_26 (card_iff_lem_18 l) x) * core_arithmetic_le_lem_36 τ x y := by
  rw [core_arithmetic_eq_lem_186, core_arithmetic_eq_lem_186, ← add_assoc, core_arithmetic_eq_lem_15394, ← mul_assoc, ← mul_assoc, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166, core_arithmetic_eq_lem_9352, core_arithmetic_eq_lem_9352,
    core_arithmetic_eq_lem_16202 x (card_iff_lem_18 l)]
  congr 2; push_cast; ring

theorem core_arithmetic_eq_lem_19330 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℝ) (c : MatrixLinearNs1568 g M) : convex_measure_eq_lem_120 M τ y c = core_arithmetic_le_lem_36 τ ((M : ℝ)⁻¹ • card_iff_lem_18 (primeDef_258 c)) y := by
  rw [convex_measure_eq_lem_120]; congr 1; funext i; simp [card_iff_lem_18, primeDef_258, div_eq_inv_mul]

theorem core_arithmetic_eq_lem_164 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℝ) (l : artinGaloisDef_1040 g → ℤ) (c : MatrixLinearNs1568 g M) : convex_measure_eq_lem_120 M τ (y + card_iff_lem_18 l) c =
    ex ((TensorLiouvilleStruct26 l + (artinGaloisDef_26 (card_iff_lem_18 l) y : ℂ)) / 2 + (coreArithmeticDef_1360 l (primeDef_258 c) : ℂ) / M) * convex_measure_eq_lem_120 M τ y c := by
  rw [core_arithmetic_eq_lem_19330, core_arithmetic_eq_lem_19330, core_arithmetic_eq_lem_22650, core_arithmetic_eq_lem_15608, matrix_eq_zero_lem_200]
  congr 2; push_cast; ring

theorem core_arithmetic_eq_lem_22406 {γ : IsMultiplicativeSpectrumPoint g} {τ τ' : ArtinGaloisNs1088 g} {s : ℂ} {h : artinGaloisDef_1040 g → ℝ}
    (H : ∀ y, IsArtinGaloisLePred46 τ' (toR (combinatoricsGraphDef_32 γ.1) *ᵥ y) = s * core_arithmetic_le_lem_36 τ h y) (x y : artinGaloisDef_1040 g → ℝ) :
    core_arithmetic_le_lem_36 τ' (toR (combinatoricsGraphDef_32 γ.1) *ᵥ x) (toR (combinatoricsGraphDef_32 γ.1) *ᵥ y) = s * ex (-(artinGaloisDef_26 h x : ℂ) / 2) * core_arithmetic_le_lem_36 τ (h + x) y := by
  rw [core_arithmetic_eq_lem_186, core_arithmetic_eq_lem_24942, ← mulVec_add, H, core_arithmetic_eq_lem_186, core_arithmetic_eq_lem_186, add_assoc, core_arithmetic_eq_lem_9352, core_arithmetic_eq_lem_23658, mul_left_comm, mul_assoc s,
    ← mul_assoc (ex _), ← mul_assoc (ex _), ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166]
  congr 3; push_cast; ring

theorem polynomial_rings_exists_lem_402 (hM : 0 < M) (a : artinGaloisDef_1040 g → ℤ) : ∃ (c : MatrixLinearNs1568 g M) (l : artinGaloisDef_1040 g → ℤ), a = primeDef_258 c + (M : ℤ) • l := by
  have hz : (0 : ℤ) < M := by exact_mod_cast hM
  refine ⟨fun i => ⟨(a i % M).toNat, by
    have := Int.emod_lt_of_pos (a i) hz
    have := Int.emod_nonneg (a i) hz.ne'
    omega⟩, fun i => a i / M, funext fun i => ?_⟩
  show a i = ((a i % M).toNat : ℤ) + M * (a i / M)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hz.ne'), Int.emod_add_mul_ediv]

theorem core_arithmetic_exists_lem_476 (hM : 0 < M) (a l : artinGaloisDef_1040 g → ℤ) : (M : ℝ)⁻¹ • card_iff_lem_18 (a + (M : ℤ) • l) = (M : ℝ)⁻¹ • card_iff_lem_18 a + card_iff_lem_18 l := by
  rw [core_arithmetic_eq_lem_2588, core_arithmetic_eq_lem_18130, smul_add, smul_smul, Int.cast_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hM.ne'), one_smul]

theorem convex_measure_eq_lem_6362 (hL : TendstoIntegralStruct) (hM : 0 < M) (h2 : 2 ∣ M) (γ : IsMultiplicativeSpectrumPoint g) : ∃ (π : MatrixLinearNs1568 g M ≃ MatrixLinearNs1568 g M) (n : MatrixLinearNs1568 g M → ℤ),
    ∀ τ ∈ absDef_314 g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y c,
      convex_measure_eq_lem_120 M (arithmeticAction γ.1 τ) (toR (combinatoricsGraphDef_32 γ.1) *ᵥ y) (π c) = s * ex (n c / (4 * M)) * convex_measure_eq_lem_120 M τ y c := by
  obtain ⟨e, -, he⟩ := hL g γ
  obtain ⟨k, hk⟩ := h2
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have h_step_hyp_24486 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  choose π l hπ using fun c : MatrixLinearNs1568 g M => polynomial_rings_exists_lem_402 hM (γ.1 *ᵥ (primeDef_258 c + (-k : ℤ) • e))
  have hinj : Function.Injective π := fun c c' h => by
    have e1 : γ.1 *ᵥ (primeDef_258 c - primeDef_258 c') = (M : ℤ) • (l c - l c') := by
      rw [show primeDef_258 c - primeDef_258 c' = primeDef_258 c + (-k : ℤ) • e - (primeDef_258 c' + (-k : ℤ) • e) by abel, mulVec_sub, hπ, hπ, h, smul_sub]; abel
    have e2 := congrArg (γ⁻¹.1 *ᵥ ·) e1
    simp only [mulVec_mulVec, mulVec_smul] at e2
    rw [show γ⁻¹.1 * γ.1 = 1 from congrArg Subtype.val (inv_mul_cancel γ), one_mulVec] at e2
    funext i
    have h1 := (c i).2
    have h2 := (c' i).2
    have h3 : ((c i : ℕ) : ℤ) - (c' i : ℕ) = 0 := Int.eq_zero_of_abs_lt_dvd ⟨_, congrFun e2 i⟩ (abs_lt.2 ⟨by omega, by omega⟩)
    exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), fun c =>
    -coreArithmeticDef_1360 e (primeDef_258 c + (-k : ℤ) • e) - 2 * M * TensorLiouvilleStruct26 (l c) - 2 * coreArithmeticDef_1360 (l c) (primeDef_258 (π c)), fun τ hτ => ?_⟩
  obtain ⟨s, hs, H⟩ := he τ hτ
  refine ⟨s, hs, fun y c => ?_⟩
  have artin_galois_eq_lem_8148 : (fun i => (e i : ℝ) / 2) = (2 : ℝ)⁻¹ • card_iff_lem_18 e := funext fun i => by simp [card_iff_lem_18, div_eq_inv_mul]
  have h1 := core_arithmetic_eq_lem_22406 H ((M : ℝ)⁻¹ • card_iff_lem_18 (primeDef_258 c + (-k : ℤ) • e)) y
  have matrix_linear_eq_lem_9940 : (2 : ℝ)⁻¹ • card_iff_lem_18 e + (M : ℝ)⁻¹ • card_iff_lem_18 (primeDef_258 c + (-k : ℤ) • e) = (M : ℝ)⁻¹ • card_iff_lem_18 (primeDef_258 c) := by
    have : (M : ℝ) = 2 * k := by exact_mod_cast hk
    funext i
    simp only [card_iff_lem_18, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; field_simp; linear_combination (e i : ℝ) * this
  rw [mulVec_smul, show toR (combinatoricsGraphDef_32 γ.1) *ᵥ card_iff_lem_18 _ = _ from (core_arithmetic_eq_of_matrix_lem_452 γ.1 _).symm, artin_galois_eq_lem_8148, matrix_linear_eq_lem_9940, core_arithmetic_eq_lem_13190, core_arithmetic_eq_lem_15608, matrix_eq_zero_lem_200, hπ,
    core_arithmetic_exists_lem_476 hM, core_arithmetic_eq_lem_14600, core_arithmetic_eq_lem_15608, matrix_eq_zero_lem_200, ← core_arithmetic_eq_lem_19330, ← core_arithmetic_eq_lem_19330] at h1
  have linear_recurrence_eq_lem_486 : ∀ a b c f : ℂ, a + b = c → s * ex c * f = ex a * (s * ex b * f) := fun a b c f e => by
    rw [← e, artin_galois_eq_lem_10166]; ring
  refine mul_left_cancel₀ (torus_fourier_ne_zero_lem_4 _) (h1.trans (linear_recurrence_eq_lem_486 _ _ _ _ ?_))
  push_cast; field_simp; ring

theorem core_arithmetic_eq_lem_2166 (hL : TendstoIntegralStruct) (hF : MvpolyPolyIdealStruct148) (hM : 0 < M) (h4 : 4 ∣ M) {γ : IsMultiplicativeSpectrumPoint g} (hc : TensorLiouvilleNs68 (2 * M) γ.1 1) {τ : ArtinGaloisNs1088 g}
    (hτ : τ ∈ absDef_314 g) {κ : ℂ} (hκ : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ) = κ • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (y : artinGaloisDef_1040 g → ℝ) :
    convex_measure_eq_lem_120 M (arithmeticAction γ.1 τ) (toR (combinatoricsGraphDef_32 γ.1) *ᵥ y) = κ • convex_measure_eq_lem_120 M τ y := by
  obtain ⟨e, he0, he⟩ := hL g γ
  obtain ⟨s, hs, H⟩ := he τ hτ
  obtain rfl : e = 0 := he0 fun i j => (dvd_mul_right 2 (M : ℤ)).trans (by exact_mod_cast hc i j)
  obtain ⟨k, hk⟩ := h4
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hz : (M : ℤ) = 4 * k := by exact_mod_cast hk
  choose A hA using hc
  have hγ : ∀ a, γ.1 *ᵥ a = a + (M : ℤ) • (2 : ℤ) • Matrix.of A *ᵥ a := fun a => by
    have : γ.1 = 1 + (M : ℤ) • (2 : ℤ) • Matrix.of A := by
      ext i j
      have := hA i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at this ⊢
      push_cast at this; linarith
    rw [this, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec]
  generalize Matrix.of A = B at hγ
  have key : ∀ a w, ex ((coreArithmeticDef_1360 (B *ᵥ a) a : ℂ) / M) * core_arithmetic_le_lem_36 (arithmeticAction γ.1 τ) ((M : ℝ)⁻¹ • card_iff_lem_18 a) (toR (combinatoricsGraphDef_32 γ.1) *ᵥ w) =
      s * core_arithmetic_le_lem_36 τ ((M : ℝ)⁻¹ • card_iff_lem_18 a) w := fun a w => by
    have h1 := core_arithmetic_eq_lem_22406 H ((M : ℝ)⁻¹ • card_iff_lem_18 a) w
    have e0 : (fun i => (((0 : artinGaloisDef_1040 g → ℤ) i : ℤ) : ℝ) / 2) = 0 := funext fun i => by simp
    have e1 : TensorLiouvilleStruct26 ((2 : ℤ) • B *ᵥ a) = 4 * TensorLiouvilleStruct26 (B *ᵥ a) := by
      simp only [TensorLiouvilleStruct26, dotProduct, Finset.mul_sum, Function.comp, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [mulVec_smul, show toR (combinatoricsGraphDef_32 γ.1) *ᵥ card_iff_lem_18 _ = _ from (core_arithmetic_eq_of_matrix_lem_452 γ.1 _).symm, hγ, core_arithmetic_exists_lem_476 hM, core_arithmetic_eq_lem_14600, e0,
      zero_add, show artinGaloisDef_26 0 ((M : ℝ)⁻¹ • card_iff_lem_18 a) = 0 from zero_dotProduct _, ofReal_zero, neg_zero, zero_div, torus_fourier_ne_zero_lem,
      mul_one, e1, core_arithmetic_eq_lem_18130, core_arithmetic_eq_lem_13190, core_arithmetic_eq_lem_15608, matrix_eq_zero_lem_200] at h1
    rw [← h1, ← one_mul (ex (_ / (M : ℂ))), ← artin_galois_ne_zero_lem_124 (2 * TensorLiouvilleStruct26 (B *ᵥ a)), ← artin_galois_eq_lem_10166]
    congr 2
    push_cast; field_simp; ring
  have core_arithmetic_eq_lem_7230 : ∀ a, core_arithmetic_le_lem_36 (arithmeticAction γ.1 τ) ((M : ℝ)⁻¹ • card_iff_lem_18 a) 0 = κ * core_arithmetic_le_lem_36 τ ((M : ℝ)⁻¹ • card_iff_lem_18 a) 0 := fun a => by
    obtain ⟨c, l, rfl⟩ := polynomial_rings_exists_lem_402 hM a
    rw [core_arithmetic_exists_lem_476 hM, core_arithmetic_eq_lem_14600, core_arithmetic_eq_lem_14600, ← core_arithmetic_eq_lem_19330, ← core_arithmetic_eq_lem_19330, convex_measure_eq_zero_lem_810, convex_measure_eq_zero_lem_810, hκ, mul_left_comm]; rfl
  have hq : ∀ a, ex ((coreArithmeticDef_1360 (B *ᵥ a) a : ℂ) / M) * κ = s := fun a => by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 ((hF g 2 two_pos dvd_rfl τ hτ).1 ((M : ℝ)⁻¹ • card_iff_lem_18 a))
    have coeff_ne_zero_of_val_lem : core_arithmetic_le_lem_36 τ ((M : ℝ)⁻¹ • card_iff_lem_18 (a + (2 * k : ℤ) • primeDef_258 c)) 0 ≠ 0 := by
      have e2 : (M : ℝ)⁻¹ • card_iff_lem_18 (a + (2 * k : ℤ) • primeDef_258 c) + 0 = ((2 : ℕ) : ℝ)⁻¹ • card_iff_lem_18 (primeDef_258 c) + (M : ℝ)⁻¹ • card_iff_lem_18 a := by
        have h0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
        have : (M : ℝ) = 4 * k := by exact_mod_cast hk
        funext i
        simp only [card_iff_lem_18, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        push_cast; field_simp; linear_combination -(primeDef_258 c i : ℝ) * this
      rw [core_arithmetic_eq_lem_19330, core_arithmetic_eq_lem_186] at hc
      rw [core_arithmetic_eq_lem_186, e2]
      exact mul_ne_zero (torus_fourier_ne_zero_lem_4 _) (right_ne_zero_of_mul hc)
    have h1 := key (a + (2 * k : ℤ) • primeDef_258 c) 0
    rw [mulVec_zero, core_arithmetic_eq_lem_7230, ← mul_assoc] at h1
    rw [← mul_right_cancel₀ coeff_ne_zero_of_val_lem h1]
    have h2 := core_arithmetic_eq_lem_24942 γ (card_iff_lem_18 a) (card_iff_lem_18 (primeDef_258 c))
    rw [show toR (combinatoricsGraphDef_32 γ.1) *ᵥ card_iff_lem_18 a = _ from (core_arithmetic_eq_of_matrix_lem_452 γ.1 _).symm,
      show toR (combinatoricsGraphDef_32 γ.1) *ᵥ card_iff_lem_18 (primeDef_258 c) = _ from (core_arithmetic_eq_of_matrix_lem_452 γ.1 _).symm, hγ, hγ] at h2
    have h3 := (matrix_eq_zero_lem_200 (B *ᵥ (a + (2 * k : ℤ) • primeDef_258 c)) (a + (2 * k : ℤ) • primeDef_258 c)).symm
    rw [mulVec_add B, mulVec_smul B] at h3
    simp only [core_arithmetic_eq_lem_2588, core_arithmetic_eq_lem_18130, core_arithmetic_eq_lem_23658, core_arithmetic_eq_lem_9352, core_arithmetic_eq_lem_13190, core_arithmetic_eq_lem_15608, core_arithmetic_eq_lem_16202 (card_iff_lem_18 a) (card_iff_lem_18 (B *ᵥ primeDef_258 c))] at h2 h3
    simp only [matrix_eq_zero_lem_200] at h2 h3
    have h4 := congrArg ofReal h2
    have h5 := congrArg ofReal h3
    have core_arithmetic_eq_lem_23628 : (M : ℂ) = 4 * k := by exact_mod_cast hk
    push_cast at h4 h5
    rw [mulVec_add B, mulVec_smul B, h5, ← mul_one (ex (_ / (M : ℂ))),
      ← artin_galois_ne_zero_lem_124 (coreArithmeticDef_1360 (B *ᵥ primeDef_258 c) a - M * coreArithmeticDef_1360 (B *ᵥ a) (B *ᵥ primeDef_258 c) + k * coreArithmeticDef_1360 (B *ᵥ primeDef_258 c) (primeDef_258 c)), ← artin_galois_eq_lem_10166]
    congr 2
    push_cast; field_simp
    rw [core_arithmetic_eq_lem_23628] at h4 ⊢
    linear_combination (-1 / 4 : ℂ) * h4
  funext c
  have h1 := key (primeDef_258 c) y
  rw [← hq (primeDef_258 c), mul_assoc, ← core_arithmetic_eq_lem_19330, ← core_arithmetic_eq_lem_19330] at h1
  exact mul_left_cancel₀ (torus_fourier_ne_zero_lem_4 _) h1

end OptimalSubvarieties.B
