import Proofs.MatrixLinear.ComplexAnalyticNs108MatrixEq2256
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
variable {g : ℕ}

theorem polynomial_rings_eq_lem_4788 (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (γ : IsMultiplicativeSpectrumPoint g) (v : complexAnalyticDef_90 g) (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs2080 g) : sym (complexAnalyticDef_36 γ v) = arithmeticAction γ.1 (sym v) := by
  obtain ⟨hd, -, e, -⟩ := (core_arithmetic_eq_lem_9840 g).2.2.2 γ v core_arithmetic_eq_lem_15176
  rw [← Matrix.fromBlocks_toBlocks (complexAnalyticDef_30 ℂ γ), Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul] at e
  have e1 := (Matrix.fromRows_inj e).1
  rw [Matrix.mul_one] at e1
  have e2 : arithmeticAction γ.1 (sym v) = ((complexAnalyticDef_30 ℂ γ).toBlocks₁₁ * sym v + (complexAnalyticDef_30 ℂ γ).toBlocks₁₂) * (den γ.1 (sym v))⁻¹ := rfl
  rw [e2, e1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd.isUnit, Matrix.mul_one]

theorem norm_sum_exists_lem_2 (A : AbelianHeightsNs14 g ℝ) : ∃ B, AbelianHeightsNs314 B A :=
  ⟨∑ p : artinGaloisDef_1040 g × artinGaloisDef_1040 g, ‖A p.1 p.2‖, fun i j =>
    Finset.single_le_sum (f := fun p : artinGaloisDef_1040 g × artinGaloisDef_1040 g => ‖A p.1 p.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, j))⟩

theorem polynomial_rings_le_lem_764 (τ : ArtinGaloisNs1088 g) (hτ : τ ∈ absDef_314 g) (x : artinGaloisDef_1040 g → ℝ) : 0 ≤ complexAnalyticDef τ x := by
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | i) <;> rfl
  rw [hx, matrix_linear_eq_lem_1002 τ hτ.1]
  exact add_nonneg (hτ.2.inv.posSemidef.dotProduct_mulVec_nonneg _) (hτ.2.posSemidef.dotProduct_mulVec_nonneg _)

theorem abs_eq_lem_734 {R : Type} [Ring R] (ν : R) (h : ν * ν = 0) (n : ℕ) : (1 + ν) ^ n = 1 + n • ν := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, h, smul_zero, succ_nsmul]; abel

theorem prod_eq_lem_506 : IsComplexAnalyticEqPred128 := by
  intro core_arithmetic_eq_lem_9840 prop_fld_68 matrix_linear_le_lem_506 polynomial_rings_eq_lem_5864 threeSiteGhzOrWittVar convex_measure_exists_lem_240 g m β T han hm hm0 hT hper
  obtain ⟨C, val_fld_5610, hC⟩ := matrix_linear_le_lem_506 g
  have hyI : ∀ y : ℝ, 0 < y → (y : ℂ) * I ∈ MatrixLinearNs4 := fun y hy => by simpa [MatrixLinearNs4] using hy
  have matrix_linear_le_lem_250 : ∀ u ∈ MatrixLinearNs4, ∀ n : ℕ, u + n * m ∈ MatrixLinearNs4 := fun u hu n => by simpa [MatrixLinearNs4] using hu
  have iter : ∀ u ∈ MatrixLinearNs4, ∀ n : ℕ, β (u + n * m) = complexAnalyticDef_36 (T ^ n) (β u) := by
    intro u hu n
    induction n with
    | zero => rw [pow_zero, (core_arithmetic_eq_lem_9840 g).2.2.1 _ (hm hu)]; simp
    | succ n ih =>
      rw [pow_succ', ((core_arithmetic_eq_lem_9840 g).2.2.2 _ _ (hm hu)).2.2.2, ← ih, ← hper _ (matrix_linear_le_lem_250 u hu n)]
      congr 1
      push_cast
      ring
  have eqv : ∀ y : ℝ, 0 < y → ∀ n : ℕ,
      Eqv ((n * m / y) ^ 2 + 4) (sym (β (y * I))) (sym (complexAnalyticDef_36 (T ^ n) (β (y * I)))) := by
    intro y hy n
    have h := polynomial_rings_eq_lem_5864 g β han hm _ (hyI y hy) _ (matrix_linear_le_lem_250 _ (hyI y hy) n)
    rw [iter _ (hyI y hy)] at h
    have e : ‖(y : ℂ) * I + n * m - (starRingEnd ℂ) (y * I)‖ ^ 2 / (((y : ℂ) * I + n * m).im * ((y : ℂ) * I).im) =
        (n * m / y) ^ 2 + 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      field_simp
      ring
    rwa [e] at h
  have submodule_mem_lem_284 : ∀ y : ℝ, 0 < y → ∀ (n : ℕ) x,
      complexAnalyticDef (sym (β (y * I))) (complexAnalyticDef_30 ℝ (T ^ n) *ᵥ x) ≤ ((n * m / y) ^ 2 + 4) * complexAnalyticDef (sym (β (y * I))) x := by
    intro y hy n x
    rw [← matrix_linear_eq_lem_3594 prop_fld_68 (T ^ n) _ (hm (hyI y hy)) x]
    exact (eqv y hy n _).2
  have hν : (T.1 - 1) * (T.1 - 1) = 0 := by
    have h1 : sym (β ((1 : ℝ) * I)) ∈ absDef_314 g := hm (hyI 1 one_pos)
    obtain ⟨B, hB⟩ := norm_sum_exists_lem_2 (artinGaloisDef_132 (sym (β ((1 : ℝ) * I))))
    refine threeSiteGhzOrWittVar _ T.1 (C * B * (m + 2)) hT fun n i j => ?_
    have := ((hC _ h1).2.2.2 _ h1).1 B ((m + 2) * (n + 1)) (complexAnalyticDef_30 ℝ (T ^ n)) (by positivity) hB hB (fun x =>
      (submodule_mem_lem_284 1 one_pos n x).trans (mul_le_mul_of_nonneg_right (by
        have a1 : (0 : ℝ) ≤ n := by positivity
        have a2 : (0 : ℝ) ≤ m := by positivity
        have a3 : (n * m + 2 : ℝ) ≤ (m + 2) * (n + 1) := by nlinarith
        have polynomial_rings_le_lem_1128 := pow_le_pow_left₀ (by positivity) a3 2
        rw [div_one]
        nlinarith [mul_nonneg a1 a2]) (polynomial_rings_le_lem_764 _ h1 x))) i j
    rw [mul_assoc (C * B), ← SubmonoidClass.coe_pow, ← Int.norm_cast_real]
    exact this
  have matrix_linear_le_lem_796 : T = 1 → ∃ b, MatrixLinearNs2860 β b ∧ Eqv (4 * m) (sym (β I)) (sym b) := fun h =>
    convex_measure_exists_lem_240 g m β han hm hm0 fun u hu => by rw [hper u hu, h, (core_arithmetic_eq_lem_9840 g).2.2.1 _ (hm hu)]
  have hrec : CombinatoricsGraphNs544 β → T = 1 := by
    rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (C * B * 4) 0)
    have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
    obtain ⟨y, ⟨γ, hγ⟩, hy⟩ := (hB.and_eventually (eventually_ge_atTop ((n : ℝ) * m))).exists
    have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
    have core_arithmetic_eq_lem_15176 := hm (hyI y hy0)
    have hv' : sym (complexAnalyticDef_36 γ (β (y * I))) ∈ absDef_314 g := ((core_arithmetic_eq_lem_9840 g).2.2.2 γ _ core_arithmetic_eq_lem_15176).2.1
    have h_eq_zero_hyp_88 : (complexAnalyticDef_30 ℝ T - 1) * (complexAnalyticDef_30 ℝ T - 1) = 0 := by
      have := congrArg (Int.castRingHom ℝ).mapMatrix hν
      rw [map_mul, map_sub, map_one, map_zero] at this
      exact this
    have hp : complexAnalyticDef_30 ℝ (T ^ n) = 1 + n • (complexAnalyticDef_30 ℝ T - 1) := by
      rw [← abs_eq_lem_734 _ h_eq_zero_hyp_88, add_sub_cancel]
      exact map_pow (Int.castRingHom ℝ).mapMatrix T.1 n
    have h1 : ∀ x, complexAnalyticDef (sym (β (y * I))) ((complexAnalyticDef_30 ℝ T - 1) *ᵥ x) ≤ (4 / n) ^ 2 * complexAnalyticDef (sym (β (y * I))) x := by
      intro x
      have a1 := submodule_mem_lem_284 y hy0 n x
      have a2 := polynomial_rings_le_lem_764 _ core_arithmetic_eq_lem_15176 x
      have a3 : ((n * m / y) ^ 2 + 4 : ℝ) ≤ 5 := by
        have := pow_le_one₀ (n := 2) (by positivity) ((div_le_one hy0).2 hy)
        linarith
      have polynomial_rings_le_lem_1128 := polynomial_rings_le_lem_764 _ core_arithmetic_eq_lem_15176 ((2 : ℝ) • x + (n : ℝ) • ((complexAnalyticDef_30 ℝ T - 1) *ᵥ x))
      rw [hp, ← Nat.cast_smul_eq_nsmul ℝ, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at a1
      generalize (complexAnalyticDef_30 ℝ T - 1) *ᵥ x = z at a1 polynomial_rings_le_lem_1128 ⊢
      have polynomial_rings_le_lem_1056 := a1.trans (mul_le_mul_of_nonneg_right a3 a2)
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      simp only [complexAnalyticDef, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul] at a2 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 ⊢
      nlinarith
    have hi : complexAnalyticDef_30 ℝ γ * complexAnalyticDef_30 ℝ γ⁻¹ = 1 := by rw [← matrix_eq_lem_2256, mul_inv_cancel, matrix_eq_lem_336]
    have e : complexAnalyticDef_30 ℝ (γ * T * γ⁻¹) - 1 = complexAnalyticDef_30 ℝ γ * ((complexAnalyticDef_30 ℝ T - 1) * complexAnalyticDef_30 ℝ γ⁻¹) := by
      rw [matrix_eq_lem_2256, matrix_eq_lem_2256, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, hi, Matrix.mul_assoc]
    have h2 := ((hC _ hv').2.2.2 _ hv').1 B (4 / n) (complexAnalyticDef_30 ℝ (γ * T * γ⁻¹) - 1) (by positivity) hγ hγ fun x => by
      rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, matrix_linear_eq_lem_3594 prop_fld_68 γ _ core_arithmetic_eq_lem_15176]
      refine (h1 _).trans (le_of_eq ?_)
      rw [← matrix_linear_eq_lem_3594 prop_fld_68 γ _ core_arithmetic_eq_lem_15176, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
    have h3 : C * B * (4 / n) < 1 := by
      rw [← mul_div_assoc, div_lt_one core_arithmetic_le_lem_1142]
      exact lt_of_le_of_lt (le_max_left _ _) hn
    have h4 : γ * T * γ⁻¹ = 1 := by
      refine Subtype.ext (sub_eq_zero.1 (Matrix.ext fun i j => ?_))
      have a1 := lt_of_le_of_lt (h2 i j) h3
      have a2 : (complexAnalyticDef_30 ℝ (γ * T * γ⁻¹) - 1) i j = ((((γ * T * γ⁻¹).1 - (1 : IsMultiplicativeSpectrumPoint g).1) i j : ℤ) : ℝ) := by
        rw [← matrix_eq_lem_336, Matrix.sub_apply, Matrix.sub_apply, Int.cast_sub]
        rfl
      rw [a2, Real.norm_eq_abs, ← Int.cast_abs] at a1
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast a1)
    simpa using h4
  refine ⟨hν, ?_, fun h => (matrix_linear_le_lem_796 h).imp fun _ h => h.1, hrec, ?_, fun b hb => ?_⟩
  · have h1 := SymplecticGroup.mem_iff'.1 T.2
    have h2 : T.1 * (1 - (T.1 - 1)) = 1 := by
      have : T.1 * (1 - (T.1 - 1)) = 1 - (T.1 - 1) * (T.1 - 1) := by noncomm_ring
      rw [this, hν, sub_zero]
    have h3 : T.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * (1 - (T.1 - 1)) := by
      conv_rhs => rw [← h1, Matrix.mul_assoc, h2, Matrix.mul_one]
    unfold PolynomialRingsNs660
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, h3]
    noncomm_ring
  · have := eqv 1 one_pos 1
    rw [pow_one, polynomial_rings_eq_lem_4788 core_arithmetic_eq_lem_9840 _ _ (hm (hyI 1 one_pos))] at this
    simpa using this
  · obtain ⟨B, hB⟩ := norm_sum_exists_lem_2 (IsAbsExistsPred380 b)
    have h1 : ∀ᶠ y : ℝ in atTop, ∀ i j, ‖IsAbsExistsPred380 (β (y * I)) i j‖ ≤ B + 1 := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      have := (((prop_fld_68 g).2.1 i j b hb.1).continuousAt.tendsto.comp hb.2).norm
      exact this.eventually_le_const (lt_of_le_of_lt (hB i j) (lt_add_one B))
    obtain ⟨b', hb', hE⟩ := matrix_linear_le_lem_796 (hrec ⟨B + 1, ((h1.and (eventually_gt_atTop 0)).mono fun y hy =>
      ⟨1, by rw [(core_arithmetic_eq_lem_9840 g).2.2.1 _ (hm (hyI y hy.2))]; exact hy.1⟩).frequently⟩)
    rwa [tendsto_nhds_unique hb.2 hb'.2]

end MatrixLinearNs2372.ComplexAnalyticNs108
