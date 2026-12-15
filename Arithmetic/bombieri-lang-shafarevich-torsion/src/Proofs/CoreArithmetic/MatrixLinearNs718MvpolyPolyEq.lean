import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.ComplexAnalytic.PolynomialRingsNs410AbelianHeightsNs112
import Proofs.CoreArithmetic.KConvexMeasureNs1594
import Proofs.CombinatoricsGraph.MatrixLinearNs718Matrix726

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K.MatrixLinearNs718

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
variable {M M' : End ℂ (MatrixLinearNs1568 (Fin g) r → ℂ)}

theorem CoreArithmeticNs2062.mvpoly_poly_eq_lem : CoreArithmeticNs2062 (1 : End ℂ (MatrixLinearNs1568 (Fin g) r → ℂ)) :=
  ⟨⟨1, fun _ => 1, fun _ => one_pow _, fun _ _ h => h, fun _ _ => (one_mul _).symm⟩, fun _ h => h⟩

theorem CoreArithmeticNs2062.mul (h : CoreArithmeticNs2062 M) (h' : CoreArithmeticNs2062 M') : CoreArithmeticNs2062 (M * M') := by
  obtain ⟨⟨π, ε, a, b, c⟩, d⟩ := h
  obtain ⟨⟨π', ε', a', b', c'⟩, d'⟩ := h'
  refine ⟨⟨π.trans π', fun x => ε x * ε' (π x), fun x => by rw [mul_pow, a, a', one_mul],
    fun x y k => b' _ _ (b _ _ k), fun y x => ?_⟩, fun y k => d _ (d' _ k)⟩
  rw [End.mul_apply, c, c', mul_assoc, Equiv.trans_apply]

theorem CoreArithmeticNs2062.norm (z : r ≠ 0) (h : CoreArithmeticNs2062 M) (y) : ‖M y‖ = ‖y‖ := by
  obtain ⟨⟨π, ε, a, -, c⟩, -⟩ := h
  have k : ∀ b, ‖M y b‖ = ‖y (π b)‖ := fun b => by
    rw [c, norm_mul, Complex.norm_eq_one_of_pow_eq_one (a b) (by positivity), one_mul]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
  · rw [k]; exact norm_le_pi_norm y _
  · rw [← π.apply_symm_apply b, ← k]; exact norm_le_pi_norm _ _

theorem CoreArithmeticNs2062.core_arithmetic_ne_zero_lem_632 (h : CoreArithmeticNs2062 M) {y} (k : CoreArithmeticNs1482 (M y · ≠ 0)) : CoreArithmeticNs1482 (y · ≠ 0) := by
  obtain ⟨⟨π, ε, -, a, c⟩, -⟩ := h
  intro b
  obtain ⟨b', h1, h2⟩ := k (π.symm b)
  refine ⟨π b', by simpa only [Equiv.apply_symm_apply] using a _ _ h1, ?_⟩
  rw [c] at h2
  exact right_ne_zero_of_mul h2

theorem ncard_abs_le_lem_48 (z : r ≠ 0) : {M : End ℂ (MatrixLinearNs1568 (Fin g) r → ℂ) | CoreArithmeticNs2062 M}.Finite ∧
    {M : End ℂ (MatrixLinearNs1568 (Fin g) r → ℂ) | CoreArithmeticNs2062 M}.ncard ≤ (r ^ g * r ^ g * (2 * r ^ 2)) ^ (r ^ g * r ^ g) := by
  have n0 : 2 * r ^ 2 ≠ 0 := by positivity
  have : NeZero (2 * r ^ 2) := ⟨n0⟩
  have hζ := Complex.isPrimitiveRoot_exp _ n0
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (2 * r ^ 2 : ℕ))
  let F : (MatrixLinearNs1568 (Fin g) r → MatrixLinearNs1568 (Fin g) r × Fin (2 * r ^ 2)) → End ℂ (MatrixLinearNs1568 (Fin g) r → ℂ) := fun p =>
    LinearMap.pi fun b => ζ ^ ((p b).2 : ℕ) • LinearMap.proj (p b).1
  have s : {M : End ℂ (MatrixLinearNs1568 (Fin g) r → ℂ) | CoreArithmeticNs2062 M} ⊆ F '' Set.univ := by
    rintro M ⟨⟨π, ε, a, -, c⟩, -⟩
    choose i h1 h2 using fun b => hζ.eq_pow_of_pow_eq_one (a b)
    refine ⟨fun b => (π b, ⟨i b, h1 b⟩), trivial, LinearMap.ext fun y => funext fun b => ?_⟩
    simp [F, c, h2]
  refine ⟨(Set.finite_univ.image F).subset s, (Set.ncard_le_ncard s (Set.finite_univ.image F)).trans
    ((Set.ncard_image_le Set.finite_univ).trans_eq ?_)⟩
  simp [Set.ncard_univ]

theorem CoreArithmeticNs2062.core_arithmetic_eq_lem_90 (z : r ≠ 0) (h : CoreArithmeticNs2062 M) : ∃ M', CoreArithmeticNs2062 M' ∧ M' * M = 1 := by
  have p : ∀ n : ℕ, CoreArithmeticNs2062 (M ^ n) := fun n => by
    induction n with
    | zero => exact pow_zero M ▸ CoreArithmeticNs2062.mvpoly_poly_eq_lem
    | succ n k => exact pow_succ M n ▸ k.mul h
  obtain ⟨i, j, e, k⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => M ^ n)
    p (ncard_abs_le_lem_48 z).1
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt e
  refine ⟨M ^ t, p t, LinearMap.ext fun y => ?_⟩
  have e1 : (M ^ i) ((M ^ t * M) y - y) = 0 := by
    rw [map_sub, ← End.mul_apply, ← pow_succ, ← pow_add, ← add_assoc, ← k, sub_self]
  have e2 := (p i).norm z ((M ^ t * M) y - y)
  rw [e1, norm_zero] at e2
  exact sub_eq_zero.1 (norm_eq_zero.1 e2.symm)

theorem core_arithmetic_eq_lem_19316 (z : r ≠ 0) {b b' : MatrixLinearNs1568 (Fin g) r} (h : polynomialRingsDef_1072 b' - polynomialRingsDef_1072 b ∈ MatrixLinearNs2444 (Fin g)) : b = b' := by
  obtain ⟨l, hl⟩ := complex_analytic_iff_lem_32.1 h
  have abelianHeightsDef_526 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  have key : ∀ (x y : Fin r) (m : ℤ), (y : ℚ) / r - (x : ℚ) / r = m → x = y := fun x y m e => by
    have e1 : ((y : ℕ) : ℤ) - (x : ℕ) = r * m := by
      have : ((y : ℕ) : ℚ) - (x : ℕ) = r * m := by rw [← e]; field_simp
      exact_mod_cast this
    have a := x.2
    have b := y.2
    have : m = 0 := by
      rcases lt_trichotomy m 0 with k | k | k
      · nlinarith
      · exact k
      · nlinarith
    rw [this] at e1
    exact Fin.ext (by omega)
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (congrFun (congrArg Prod.snd hl) i))

theorem core_arithmetic_ne_zero_lem_414 (b : MatrixLinearNs1568 (Fin g) r) (z : r ≠ 0) : r • polynomialRingsDef_1072 b ∈ MatrixLinearNs2444 (Fin g) := by
  have abelianHeightsDef_526 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine complex_analytic_iff_lem_32.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i <;> simp [IsComplexAnalyticIffPred8, polynomialRingsDef_1072] <;> field_simp

theorem core_arithmetic_eq_lem_12616 (q : ℚ) (m : ℕ) (k : ℤ) (h : m * q = k) : ex q ^ (2 * m) = 1 := by
  rw [← sum_prod_mem_lem_78 k, ex, ex, ← Complex.exp_nat_mul]
  congr 1
  have : (k : ℂ) = m * q := by exact_mod_cast h.symm
  rw [this]; push_cast; ring

theorem core_arithmetic_prop_lem_2070 (d : 2 ∣ r) (z : r ≠ 0) (T : PolynomialRingsStruct384 (Fin g) → PolynomialRingsStruct384 (Fin g)) (φ : PolynomialRingsStruct384 (Fin g) → ℚ)
    (h₁ : ∀ a a' (m : ℕ), m • (a' - a) ∈ MatrixLinearNs2444 _ ↔ m • (T a' - T a) ∈ MatrixLinearNs2444 _) (h₂ : 2 • T 0 ∈ MatrixLinearNs2444 _)
    (h₃ : ∀ a, r • a ∈ MatrixLinearNs2444 _ → ∃ k : ℤ, r ^ 2 * φ a = k)
    (h₄ : ∀ Ω, MatrixLinearNs1282 Ω → ∃ (Ω' : _) (c : ℂ), MatrixLinearNs1282 Ω' ∧ c ≠ 0 ∧ ∀ a, CoreArithmeticNs1748 Ω' (linear_recurrence_eq_of_computable_lem a) = c * ex (φ a) * CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (T a))) :
    ∃ M : End ℂ (MatrixLinearNs1568 (Fin g) r → ℂ), CoreArithmeticNs2062 M ∧ ∀ Ω Ω' (c : ℂ), MatrixLinearNs1282 Ω →
      (∀ a, CoreArithmeticNs1748 Ω' (linear_recurrence_eq_of_computable_lem a) = c * ex (φ a) * CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (T a))) → matrixDef_726 r Ω' = c • M (matrixDef_726 r Ω) := by
  have t : ∀ b : MatrixLinearNs1568 (Fin g) r, r • T (polynomialRingsDef_1072 b) ∈ MatrixLinearNs2444 (Fin g) := fun b => by
    have e1 := (h₁ 0 (polynomialRingsDef_1072 b) r).1 (by rw [sub_zero]; exact core_arithmetic_ne_zero_lem_414 b z)
    obtain ⟨s, hs⟩ := d
    have e2 : r • T 0 ∈ MatrixLinearNs2444 (Fin g) := by
      rw [hs, mul_comm, mul_smul]; exact nsmul_mem h₂ _
    simpa only [smul_sub, sub_add_cancel] using add_mem e1 e2
  choose π l hl using fun b => complex_analytic_exists_lem_42 z (t b)
  have k : ∀ b b' (m : ℕ), m • (polynomialRingsDef_1072 b' - polynomialRingsDef_1072 b) ∈ MatrixLinearNs2444 _ ↔ m • (polynomialRingsDef_1072 (π b') - polynomialRingsDef_1072 (π b)) ∈ MatrixLinearNs2444 _ :=
    fun b b' m => by
      rw [h₁, hl, hl, add_sub_add_comm, smul_add]
      exact add_mem_cancel_right (nsmul_mem (sub_mem (complex_analytic_iff_lem_32.2 ⟨_, rfl⟩) (complex_analytic_iff_lem_32.2 ⟨_, rfl⟩)) _)
  have inj : Function.Injective π := fun b b' e => core_arithmetic_eq_lem_19316 z (by
    simpa only [one_smul] using (k b b' 1).2 (by rw [e, sub_self, smul_zero]; exact zero_mem _))
  let ψ : MatrixLinearNs1568 (Fin g) r → ℚ := fun b =>
    φ (polynomialRingsDef_1072 b) + (((l b).1 ⬝ᵥ (l b).2 : ℤ) - IsMatrixSumEqPred2 (IsComplexAnalyticIffPred8 (l b)) (polynomialRingsDef_1072 (π b)))
  let M : End ℂ (MatrixLinearNs1568 (Fin g) r → ℂ) := LinearMap.pi fun b => ex (ψ b) • LinearMap.proj (π b)
  have e : ∀ Ω Ω' (c : ℂ), MatrixLinearNs1282 Ω → (∀ a, CoreArithmeticNs1748 Ω' (linear_recurrence_eq_of_computable_lem a) = c * ex (φ a) * CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (T a))) →
      matrixDef_726 r Ω' = c • M (matrixDef_726 r Ω) := fun Ω Ω' c s h => funext fun b => by
    have : M (matrixDef_726 r Ω) b = ex (ψ b) * matrixDef_726 r Ω (π b) := rfl
    rw [Pi.smul_apply, this, matrixDef_726, matrixDef_726, h, hl, complex_analytic_lt_lem_44, complex_analytic_lt_lem_48, complex_analytic_eq_lem_16 s, ← complex_analytic_lt_lem_48, complex_analytic_exists_lem_10]
    simp only [ψ, smul_eq_mul]
    rw [Rat.cast_add, matrix_linear_eq_lem_4958]
    push_cast
    ring
  refine ⟨M, ⟨⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 inj), fun b => ex (ψ b),
    fun b => ?_, fun b b' h => (k b b' 4).1 h, fun y b => rfl⟩, ?_⟩, e⟩
  · obtain ⟨u, hu⟩ := h₃ _ (core_arithmetic_ne_zero_lem_414 b z)
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := complex_analytic_iff_lem_32.1 (core_arithmetic_ne_zero_lem_414 (π b) z)
    have : r * IsMatrixSumEqPred2 (IsComplexAnalyticIffPred8 (l b)) (polynomialRingsDef_1072 (π b)) = ((l b).1 ⬝ᵥ v.2 - (l b).2 ⬝ᵥ v.1 : ℤ) := by
      have : r * IsMatrixSumEqPred2 (IsComplexAnalyticIffPred8 (l b)) (polynomialRingsDef_1072 (π b)) = IsMatrixSumEqPred2 (IsComplexAnalyticIffPred8 (l b)) (r • polynomialRingsDef_1072 (π b)) := by
        rw [IsMatrixSumEqPred2, IsMatrixSumEqPred2, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, dotProduct_smul, nsmul_eq_mul,
          nsmul_eq_mul, mul_sub]
      rw [this, core_arithmetic_eq_lem_15176]
      simp [IsMatrixSumEqPred2, IsComplexAnalyticIffPred8, dotProduct]
    refine core_arithmetic_eq_lem_12616 _ _ (u + r ^ 2 * ((l b).1 ⬝ᵥ (l b).2) - r * ((l b).1 ⬝ᵥ v.2 - (l b).2 ⬝ᵥ v.1)) ?_
    simp only [ψ]
    rw [Int.cast_sub, Int.cast_mul (r : ℤ), ← this, Int.cast_add, ← hu, Int.cast_mul]
    generalize (((l b).1 ⬝ᵥ (l b).2 : ℤ) : ℚ) = w
    push_cast
    ring
  · rintro _ ⟨Ω, c, s, c0, rfl⟩
    obtain ⟨Ω', c', s', c1, h⟩ := h₄ Ω s
    refine ⟨Ω', c * c'⁻¹, s', mul_ne_zero c0 (inv_ne_zero c1), ?_⟩
    rw [e Ω Ω' c' s h, map_smul, smul_smul, inv_mul_cancel_right₀ c1]

end CoreArithmeticNs1650.K.MatrixLinearNs718

end
