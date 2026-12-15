import Proofs.ArtinGalois.CoreArithmeticNs2522PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmeticEqPart4
import Proofs.MatrixLinear.CoreArithmeticNs1526MatrixLinearIffPart2

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522.CoreArithmeticNs1526

variable {g N M s k : ℕ}

theorem core_arithmetic_iff_lem_74 {q : ℕ} {x y : (Fin g → ℤ) × (Fin g → ℤ)} : IsAbsEqPred2 q x y ↔ ∃ t, x = y + q • t := by
  refine ⟨fun h => ?_, ?_⟩
  · choose t ht using fun i => (h i).1
    choose u hu using fun i => (h i).2
    exact ⟨(t, u), Prod.ext (funext fun i => by simp [← ht]) (funext fun i => by simp [← hu])⟩
  · rintro ⟨t, rfl⟩ i
    simp

theorem core_arithmetic_le_lem_2724 (g : ℕ) (hk : 2 ≤ k) : coreArithmeticDef_1530 g ≤ artinGaloisDef_112 g k := by
  have h₁ : g.factorial ≤ (g + 1) ^ g :=
    (Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left g.le_succ g)
  have h₂ : g + 2 ≤ 2 * 2 ^ g := by have := @Nat.lt_two_pow_self g; omega
  have h₃ : 2 ^ g * 2 ^ g ≤ ((16 * k) ^ 2) ^ g := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) g
  calc coreArithmeticDef_1530 g = 16 * (g + 1) * (g.factorial * (2 ^ g * (g + 2))) := by
        rw [coreArithmeticDef_1530, Nat.factorial_succ, Nat.factorial_succ]
        ring
    _ ≤ 16 * (g + 1) * ((g + 1) ^ g * (k * ((16 * k) ^ 2) ^ g)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁
        ((Nat.mul_le_mul_left _ h₂).trans ((mul_left_comm _ _ _).trans_le (Nat.mul_le_mul hk h₃))))
    _ = _ := by
        rw [artinGaloisDef_112, wittSubspaceDef_174, mul_pow (g + 1)]
        ring

theorem core_arithmetic_eq_lem_68 [NeZero M] {ζ : ArtinGaloisStruct462} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : ArtinGaloisStruct462 →+* ℂ, e ζ = wittSubspaceDef_304 (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (wittSubspaceDef_304 (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [wittSubspaceDef_304]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ :=
    (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

theorem core_arithmetic_eq_of_matrix_lem_544 (hM : M ≠ 0) (hN : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (h : ComplexAnalyticNs12 Ω)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) (b : CoreArithmeticStruct10 (Fin g) N) :
    core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M l) b = wittSubspaceDef_20 (wittSubspaceDef_304 (1 / M ^ 2)) (matrixMatrixDef_44 M Ω) l
      ((M / N) • coreArithmeticDef_2590 b) := by
  obtain ⟨j, rfl⟩ := hN
  have N₀ := left_ne_zero_of_mul hM
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  rw [core_arithmetic_eq_of_matrix_lem_140 _ _ hM h, witt_subspace_eq_lem_3402 h, core_arithmetic_eq_lem_22874,
    Nat.mul_div_cancel_left _ N₀.bot_lt, ← natCast_zsmul,
    core_arithmetic_eq_lem_118.eq_1 _ (_ • _), core_arithmetic_eq_zero_lem_986, smul_smul, Nat.cast_mul, Int.cast_natCast, mul_inv,
      inv_mul_cancel_right₀ j₀]

theorem MatrixLinearNs994.core_arithmetic_prop_of_inj_lem_36 (hL : coreArithmeticDef_1530 g ≤ M) (h₄ : 4 ∣ M) (hN : N ∣ M) {R : Type} [CommRing R]
    [DecidableEq R]
    {φ : R →+* ArtinGaloisStruct462} (hφ : Function.Injective φ) {ζ : R} {y : CoreArithmeticStruct10 (Fin g) M →
      R} (h : MatrixLinearNs994 ζ y) :
    IsArtinGaloisExistsPred12 (N := N) (M := M) (s := s) fun l b =>
      φ (wittSubspaceDef_20 ζ y (coreArithmeticDef_2590 l) ((M / N) • coreArithmeticDef_2590 b)) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hL).ne'
  have := NeZero.mk hM
  obtain ⟨e, he⟩ := core_arithmetic_eq_lem_68.1 ((h.matrix_linear_iff_lem_770 hM).map_of_injective hφ)
  obtain ⟨Ω, h_step_hyp_61992, κ, inf_place_fld_8, hκ⟩ := (matrix_linear_ne_zero_of_inj_lem_2 hL h₄ (e := e.comp φ) (e.injective.comp hφ) he).1 h
  refine ⟨e, Ω, κ, h_step_hyp_61992, inf_place_fld_8, fun l b => ?_⟩
  rw [core_arithmetic_eq_of_matrix_lem_544 hM hN h_step_hyp_61992, hκ, matrix_ne_zero_lem_66, ← he]
  exact congrArg _ (core_arithmetic_eq_lem_8834 _ _ (e.comp φ) ζ y).symm

theorem core_arithmetic_prop_lem_406 [DecidableEq ArtinGaloisStruct462] (hL : coreArithmeticDef_1530 g ≤ M) (h₄ : 4 ∣ M) (hN : N ∣ M)
    (hs : M ≤ s)
    {w : CoreArithmeticStruct10 (Fin g) s → CoreArithmeticStruct10 (Fin g) N → ArtinGaloisStruct462} (h : IsArtinGaloisExistsPred12 (M := M) w) :
      ∃ (ζ : ArtinGaloisStruct462) (y : CoreArithmeticStruct10 (Fin g) M → ArtinGaloisStruct462),
      ζ ^ (2 * M ^ 2) = 1 ∧ (∀ r, ∃ l b, y r = w l b) ∧ MatrixLinearNs994 ζ y ∧
        ∀ l b, w l b = wittSubspaceDef_20 ζ y (coreArithmeticDef_2590 l) ((M / N) • coreArithmeticDef_2590 b) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hL).ne'
  have := NeZero.mk hM
  have := NeZero.mk (ne_zero_of_dvd_ne_zero hM hN)
  obtain ⟨e, Ω, κ, h_step_hyp_61992, inf_place_fld_8, h⟩ := h
  obtain ⟨ζ, hζ⟩ : ∃ ζ, e ζ = wittSubspaceDef_304 (1 / M ^ 2) := by
    obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ArtinGaloisStruct462 (2 * M ^ 2)
    obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := core_arithmetic_eq_lem_68.1 hη
    obtain ⟨n, -, hn⟩ := (hη.map_of_injective e.injective).eq_pow_of_pow_eq_one
      (matrix_linear_eq_zero_lem_1192 ▸ (hη.map_of_injective e'.injective).pow_eq_one)
    exact ⟨η ^ n, (map_pow _ _ _).trans hn⟩
  let y (r : CoreArithmeticStruct10 (Fin g) M) : ArtinGaloisStruct462 :=
    w (fun i => (r.1 i).castLE hs, fun i => (r.2 i).castLE hs) 0
  have hy : matrixMatrixDef_44 M Ω = κ • (e ∘ y) := funext fun r => by
    refine Eq.trans ?_ (h _ 0)
    rw [witt_subspace_eq_lem_3402 h_step_hyp_61992, show matrixDef_680 (0 : CoreArithmeticStruct10 (Fin g) N) = 0 by
      ext <;> simp [matrixDef_680], core_arithmetic_eq_lem_23008, matrixMatrixDef_44,
        core_arithmetic_eq_lem_22874]
    rfl
  refine ⟨ζ, y, (core_arithmetic_eq_lem_68.2 ⟨e, hζ⟩).pow_eq_one, fun r => ⟨_, _, rfl⟩,
    (matrix_linear_ne_zero_of_inj_lem_2 hL h₄ e.injective hζ).2 ⟨Ω, h_step_hyp_61992, κ, inf_place_fld_8, hy⟩, fun l b =>
      e.injective (mul_left_cancel₀ inf_place_fld_8 ?_)⟩
  rw [← h, core_arithmetic_eq_of_matrix_lem_544 hM hN h_step_hyp_61992, hy, matrix_ne_zero_lem_66, core_arithmetic_eq_lem_8834, hζ]

end CoreArithmeticNs2522.CoreArithmeticNs1526
