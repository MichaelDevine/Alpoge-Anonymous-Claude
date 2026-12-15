module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceNs622
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart21
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart21

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace WittSubspaceNs320
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem matrix_det_ne_zero_lem_58 (ω : Module.Basis D ℤ (𝓞 L)) (a : 𝓞 L) (ha : a ≠ 0) :
    (matrixMatrixDef_262 ℚ (matrixDef_8 ω (a • (1 : Matrix κ κ (𝓞 L))))).det ≠ 0 := by
  have hinj : Function.Injective (matrixDef_8 ω (a • (1 : Matrix κ κ (𝓞 L)))).mulVec := by
    refine inj_prop_of_matrix_lem_14 ω ?_
    intro x y h
    have e : ∀ z : κ → 𝓞 L, (a • (1 : Matrix κ κ (𝓞 L))).mulVec z = a • z := fun z => by
      rw [Matrix.smul_one_eq_diagonal]
      funext i
      simp [Matrix.mulVec_diagonal]
    have h' : a • x = a • y := by rw [← e, ← e]; exact h
    exact smul_right_injective _ ha h'
  have diff_det_eq_of_matrix_lem_6 : (matrixDef_8 ω (a • (1 : Matrix κ κ (𝓞 L)))).det ≠ 0 := by
    intro h0
    obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact core_arithmetic_eq_lem_15176 (hinj (by rw [abs_sum_le_lem_246, Matrix.mulVec_zero]))
  have hc : (matrixMatrixDef_262 ℚ (matrixDef_8 ω (a • (1 : Matrix κ κ (𝓞 L))))).det =
      ((matrixDef_8 ω (a • (1 : Matrix κ κ (𝓞 L)))).det : ℚ) :=
    (RingHom.map_det (Int.castRingHom ℚ) _).symm
  rw [hc]
  exact_mod_cast diff_det_eq_of_matrix_lem_6

omit [NumberField L] [Fintype κ] in
theorem matrix_eq_lem_678 (a : 𝓞 L) :
    (toF (a • (1 : Matrix κ κ (𝓞 L))) : Matrix κ κ L) = (algebraMap (𝓞 L) L a) • (1 : Matrix κ κ L) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [toF]
  · simp [toF, h]

end WittSubspaceNs320

namespace WittSubspaceNs622
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : MatrixLinearNs110} (core_arithmetic_eq_lem_16174 : WittSubspaceNs622 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

def matrixPrimeDef_12 (ℓ : Nat.Primes) (a : 𝓞 L) (S : core_arithmetic_eq_lem_16174.W.M.Sub κ) : ℝ≥0∞ :=
  A.matrixMatrixPrimeDef ℓ (matrixDef_8 ω (a • (1 : Matrix κ κ (𝓞 L)))) (core_arithmetic_eq_lem_16174.e κ S)

theorem matrix_ne_zero_lem_56 (c : L) (hc : c ≠ 0) (S : core_arithmetic_eq_lem_16174.W.M.Sub κ) : S.map (c • (1 : Matrix κ κ L)) = S := by
  apply CoreArithmeticNs170.Sub.ext
  intro x
  simp only [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, matrix_eq_zero_lem_30, polynomial_rings_mem_lem_82, LinearMap.smul_apply, LinearMap.id_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact S.1.smul_mem c hy
  · intro hx
    exact ⟨c⁻¹ • x, S.1.smul_mem _ hx, by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]⟩

theorem matrix_eq_lem_570 (hb : ∀ j, b j = (ω j : L)) (a : 𝓞 L) (ha : a ≠ 0) (S : core_arithmetic_eq_lem_16174.W.M.Sub κ) :
    MatrixLinearNs110.IsAbsExistsPred156 (matrixDef_8 ω (a • (1 : Matrix κ κ (𝓞 L)))) (core_arithmetic_eq_lem_16174.e κ S) = core_arithmetic_eq_lem_16174.e κ S := by
  have hc : matrixMatrixDef_262 ℚ (matrixDef_8 ω (a • (1 : Matrix κ κ (𝓞 L)))) = matrixDef_8 b (toF (a • (1 : Matrix κ κ (𝓞 L)))) :=
    (sum_eq_of_matrix_lem_196 ω b hb _).symm
  have ha' : algebraMap (𝓞 L) L a ≠ 0 := by simpa using ha
  show CoreArithmeticNs170.Sub.map _ (core_arithmetic_eq_lem_16174.e κ S) = _
  rw [hc, ← core_arithmetic_eq_lem_16174.e_map, WittSubspaceNs320.matrix_eq_lem_678, core_arithmetic_eq_lem_16174.matrix_ne_zero_lem_56 _ ha']

theorem matrix_eq_lem_1754 (a : 𝓞 L) (ha : a ≠ 0) (S : core_arithmetic_eq_lem_16174.W.M.Sub κ) :
    MatrixLinearNs110.card_eq_lem_12 (matrixDef_8 ω (a • (1 : Matrix κ κ (𝓞 L)))) (core_arithmetic_eq_lem_16174.e κ S) = ⊥ := by
  have hu : IsUnit (matrixMatrixDef_262 ℚ (matrixDef_8 ω (a • (1 : Matrix κ κ (𝓞 L))))).det :=
    isUnit_iff_ne_zero.mpr (WittSubspaceNs320.matrix_det_ne_zero_lem_58 ω a ha)
  show core_arithmetic_eq_lem_16174.e κ S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 _ ⊥ = ⊥
  rw [← CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu), CoreArithmeticNs170.Sub.matrix_eq_lem_58,
    inf_bot_eq]

theorem witt_subspace_eq_of_prime_lem_136 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a a' : 𝓞 L) (ha : a ≠ 0)
    (ha' : a' ≠ 0) (S : core_arithmetic_eq_lem_16174.W.M.Sub κ) :
    core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ (a * a') S = core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S + core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a' S := by
  have hm : (a * a') • (1 : Matrix κ κ (𝓞 L)) = (a • (1 : Matrix κ κ (𝓞 L))) * (a' • 1) := by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]
  have key := MatrixLinearNs110.witt_subspace_eq_of_matrix_lem_18 ℓ (matrixDef_8 ω (a • (1 : Matrix κ κ (𝓞 L)))) (matrixDef_8 ω (a' • (1 : Matrix κ κ (𝓞 L))))
    (core_arithmetic_eq_lem_16174.e κ S)
  rw [← matrix_linear_prop_lem_2382, ← hm, core_arithmetic_eq_lem_16174.matrix_eq_lem_570 ω hb a' ha' S, core_arithmetic_eq_lem_16174.matrix_eq_lem_1754 ω a ha S,
    core_arithmetic_eq_lem_16174.matrix_eq_lem_1754 ω (a * a') (mul_ne_zero ha ha') S] at key
  unfold matrixPrimeDef_12
  simpa [MatrixLinearNs110.matrix_eq_lem_1346, CoreArithmeticNs3730.matrix_linear_eq_zero_lem_1078] using key

theorem padic_val_card_eq_of_prime_lem (ℓ : Nat.Primes) (q : ℤ) (hq : q ≠ 0) (S : core_arithmetic_eq_lem_16174.W.M.Sub κ) :
    core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ (q : 𝓞 L) S =
      ENNReal.ofReal (padicValInt ℓ q * (Fintype.card D * ConvexMeasureNs826.matrixLinearDef_900 S)) := by
  have hr : matrixDef_8 ω ((q : 𝓞 L) • (1 : Matrix κ κ (𝓞 L))) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
    ext ⟨k, d⟩ ⟨i, c⟩
    by_cases hki : k = i
    · subst hki
      by_cases hdc : d = c
      · subst hdc
        simp [matrixDef_8, ← zsmul_eq_mul]
      · simp [matrixDef_8, ← zsmul_eq_mul, Finsupp.single_apply, Ne.symm hdc, hdc]
    · simp [matrixDef_8, Matrix.one_apply, hki]
  have h1 : MatrixLinearNs110.IsAbsExistsPred156 (1 : Matrix (κ × D) (κ × D) ℤ) (core_arithmetic_eq_lem_16174.e κ S) = core_arithmetic_eq_lem_16174.e κ S := by
    show CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ 1) _ = _
    rw [matrixMatrixDef_262, Matrix.map_one _ Int.cast_zero Int.cast_one, CoreArithmeticNs170.Sub.matrix_eq_lem]
  unfold matrixPrimeDef_12
  rw [hr, MatrixLinearNs110.padic_val_eq_of_matrix_lem ℓ hq, MatrixLinearNs110.witt_subspace_eq_zero_of_matrix_lem_4 ℓ (s := 1) (Matrix.one_mul 1), h1, core_arithmetic_eq_lem_16174.card_eq_fld, zero_add]

theorem core_arithmetic_eq_lem_21810 (a : 𝓞 L) (ha : a ≠ 0) : ∃ a' : 𝓞 L, a * a' = (Algebra.norm ℤ a : 𝓞 L) :=
  CoreArithmeticNs3022.core_arithmetic_eq_lem_21810 a

theorem witt_subspace_ne_zero_lem_20 {a a' : 𝓞 L} (ha : a ≠ 0) (h : a * a' = (Algebra.norm ℤ a : 𝓞 L)) : a' ≠ 0 := by
  rintro rfl
  rw [mul_zero] at h
  exact ((Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha) (by exact_mod_cast h.symm)

theorem witt_subspace_ne_of_prime_lem_2 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    (S : core_arithmetic_eq_lem_16174.W.M.Sub κ) : core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S ≠ ⊤ := by
  obtain ⟨a', ha'⟩ := core_arithmetic_eq_lem_21810 a ha
  have e := core_arithmetic_eq_lem_16174.witt_subspace_eq_of_prime_lem_136 ω hb ℓ a a' ha (witt_subspace_ne_zero_lem_20 ha ha') S
  rw [ha', core_arithmetic_eq_lem_16174.padic_val_card_eq_of_prime_lem ω ℓ _ ((Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha) S] at e
  intro htop
  rw [htop, top_add] at e
  exact ENNReal.ofReal_ne_top e

theorem witt_subspace_le_of_prime_lem_14 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : core_arithmetic_eq_lem_16174.W.M.Sub κ} (h : S ≤ S') : core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S ≤ core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S' :=
  CoreArithmeticNs3460.core_arithmetic_le_of_matrix_det_lem_2 ℓ (WittSubspaceNs320.matrix_det_ne_zero_lem_58 ω a ha)
    (OrderHomClass.mono (core_arithmetic_eq_lem_16174.e κ) h) (core_arithmetic_eq_lem_16174.matrix_eq_lem_570 ω hb a ha S) (core_arithmetic_eq_lem_16174.matrix_eq_lem_570 ω hb a ha S')

theorem padic_val_prime_card_ne_zero_lem (S : core_arithmetic_eq_lem_16174.W.M.Sub κ) : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 S := by
  simpa [ConvexMeasureNs826.convex_measure_eq_zero_lem_754] using ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (bot_le : (⊥ : core_arithmetic_eq_lem_16174.W.M.Sub κ) ≤ S)

theorem padic_val_card_le_of_prime_lem_4 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : core_arithmetic_eq_lem_16174.W.M.Sub κ} (h : S ≤ S') :
    core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S' ≤ core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S +
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * (ConvexMeasureNs826.matrixLinearDef_900 S' - ConvexMeasureNs826.matrixLinearDef_900 S)) := by
  obtain ⟨a', ha'⟩ := core_arithmetic_eq_lem_21810 a ha
  have h_lt_hyp_2124 := witt_subspace_ne_zero_lem_20 ha ha'
  have hN := (Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha
  have e1 := core_arithmetic_eq_lem_16174.witt_subspace_eq_of_prime_lem_136 ω hb ℓ a a' ha h_lt_hyp_2124 S
  have e2 := core_arithmetic_eq_lem_16174.witt_subspace_eq_of_prime_lem_136 ω hb ℓ a a' ha h_lt_hyp_2124 S'
  rw [ha', core_arithmetic_eq_lem_16174.padic_val_card_eq_of_prime_lem ω ℓ _ hN] at e1 e2
  have hm := ENNReal.toReal_mono (core_arithmetic_eq_lem_16174.witt_subspace_ne_of_prime_lem_2 ω hb ℓ a' h_lt_hyp_2124 S')
    (core_arithmetic_eq_lem_16174.witt_subspace_le_of_prime_lem_14 ω hb ℓ a' h_lt_hyp_2124 h)
  have hl := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone h
  have core_arithmetic_eq_lem_15176 : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have h0 := core_arithmetic_eq_lem_16174.padic_val_prime_card_ne_zero_lem S
  have h_deriv_hyp_28 := core_arithmetic_eq_lem_16174.padic_val_prime_card_ne_zero_lem S'
  have r1 := congrArg ENNReal.toReal e1
  have r2 := congrArg ENNReal.toReal e2
  rw [ENNReal.toReal_ofReal (mul_nonneg core_arithmetic_eq_lem_15176 (mul_nonneg hd h0)),
    ENNReal.toReal_add (core_arithmetic_eq_lem_16174.witt_subspace_ne_of_prime_lem_2 ω hb ℓ a ha S) (core_arithmetic_eq_lem_16174.witt_subspace_ne_of_prime_lem_2 ω hb ℓ a' h_lt_hyp_2124 S)] at r1
  rw [ENNReal.toReal_ofReal (mul_nonneg core_arithmetic_eq_lem_15176 (mul_nonneg hd h_deriv_hyp_28)),
    ENNReal.toReal_add (core_arithmetic_eq_lem_16174.witt_subspace_ne_of_prime_lem_2 ω hb ℓ a ha S') (core_arithmetic_eq_lem_16174.witt_subspace_ne_of_prime_lem_2 ω hb ℓ a' h_lt_hyp_2124 S')] at r2
  rw [← ENNReal.ofReal_toReal (core_arithmetic_eq_lem_16174.witt_subspace_ne_of_prime_lem_2 ω hb ℓ a ha S'),
    ← ENNReal.ofReal_toReal (core_arithmetic_eq_lem_16174.witt_subspace_ne_of_prime_lem_2 ω hb ℓ a ha S),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg (mul_nonneg core_arithmetic_eq_lem_15176 hd) (sub_nonneg.mpr hl))]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

theorem padic_val_card_le_of_prime_lem (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : core_arithmetic_eq_lem_16174.W.M.Sub κ} (h : S ≤ S') :
    (core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S).toReal ≤ (core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S').toReal ∧
      (core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S').toReal ≤ (core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S).toReal +
        padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * (ConvexMeasureNs826.matrixLinearDef_900 S' - ConvexMeasureNs826.matrixLinearDef_900 S) := by
  have core_arithmetic_eq_lem_15176 : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have hl := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone h
  refine ⟨ENNReal.toReal_mono (core_arithmetic_eq_lem_16174.witt_subspace_ne_of_prime_lem_2 ω hb ℓ a ha S') (core_arithmetic_eq_lem_16174.witt_subspace_le_of_prime_lem_14 ω hb ℓ a ha h), ?_⟩
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨core_arithmetic_eq_lem_16174.witt_subspace_ne_of_prime_lem_2 ω hb ℓ a ha S,
    ENNReal.ofReal_ne_top⟩) (core_arithmetic_eq_lem_16174.padic_val_card_le_of_prime_lem_4 ω hb ℓ a ha h)
  rwa [ENNReal.toReal_add (core_arithmetic_eq_lem_16174.witt_subspace_ne_of_prime_lem_2 ω hb ℓ a ha S) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg core_arithmetic_eq_lem_15176 hd) (sub_nonneg.mpr hl))] at this

theorem padic_val_card_le_of_prime_lem_6 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    (S S' : core_arithmetic_eq_lem_16174.W.M.Sub κ) :
    |(core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S).toReal - (core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S').toReal| ≤
      padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * ConvexMeasureNs2062.convexMeasureDef_34 S S' := by
  obtain ⟨h1, h2⟩ := core_arithmetic_eq_lem_16174.padic_val_card_le_of_prime_lem ω hb ℓ a ha (inf_le_left : S ⊓ S' ≤ S)
  obtain ⟨h3, h4⟩ := core_arithmetic_eq_lem_16174.padic_val_card_le_of_prime_lem ω hb ℓ a ha (inf_le_right : S ⊓ S' ≤ S')
  have absDef_164 := ConvexMeasureNs826.convex_measure_eq_lem_6674 S S'
  have core_arithmetic_eq_lem_3242 : ConvexMeasureNs2062.convexMeasureDef_34 S S' = ConvexMeasureNs826.matrixLinearDef_900 (S ⊔ S') - ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ S') := by
    simp [ConvexMeasureNs2062.convexMeasureDef_34, ConvexMeasureNs826.convex_measure_eq_lem_1920]
  have core_arithmetic_eq_lem_15176 : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have val_fld_1682 := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (inf_le_left : S ⊓ S' ≤ S)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (inf_le_right : S ⊓ S' ≤ S')
  have h_eq_hyp_6104 := mul_nonneg core_arithmetic_eq_lem_15176 hd
  rw [core_arithmetic_eq_lem_3242, abs_sub_le_iff]
  constructor <;> nlinarith [mul_nonneg h_eq_hyp_6104 (sub_nonneg.mpr val_fld_1682), mul_nonneg h_eq_hyp_6104 (sub_nonneg.mpr polynomial_rings_mem_of_mvpoly_poly_lem_170)]

end WittSubspaceNs622

end AnalyticZeroFree.Field
