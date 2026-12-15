import Proofs.ConvexMeasure.MatrixLinearNs110WittSubspaceEq

noncomputable section

open Metric Set

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem matrix_linear_eq_lem_8074 (U : MatrixLinearNs626 X n) : U.AbelianHeightsNs8 id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ _, isOpen_univ, isOpen_univ, (Homeomorph.prodPUnit (univ : Set X)).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private theorem MatrixLinearNs626.matrix_linear_prop_lem_822 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) {U V : MatrixLinearNs626 X n} {J : X → ℂ} (hU : U.IsMatrixLinearEqPred1430)
    (hV : U.IsCoeffEqZeroPred6 V J) {f : X → ℂ} (hf : U.ComplexAnalyticNs154 f) : V.ComplexAnalyticNs154 f :=
  ((witt_subspace_eq_of_mvpoly_poly_lem_350.change n X U V J hU hV).2.2.2 X id 1 (matrix_linear_eq_lem_8074 U)).2.1 f hf

private theorem core_arithmetic_le_lem_4646 {d : ℕ} (w : Space2 d) (l : Fin d) (h : w l = 1) : 1 ≤ matrixNormSumDef w := by
  unfold Hyperbolic.matrixNormSumDef
  calc (1 : ℝ) = ‖w l‖ ^ 2 := by simp [h]
    _ ≤ ∑ i, ‖w i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ l)

private theorem norm_sum_le_lem_18 {d : ℕ} (w : Space2 d) {C : ℝ} (h : ‖w‖ ≤ C) : matrixNormSumDef w ≤ d * C ^ 2 := by
  unfold Hyperbolic.matrixNormSumDef
  calc ∑ i, ‖w i‖ ^ 2 ≤ ∑ _i : Fin d, C ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm w i).trans h) 2
    _ = d * C ^ 2 := by simp

private theorem norm_le_lem_182 {d : ℕ} (t : ℂ) (w : Space2 d) : matrixNormSumDef (t • w) = ‖t‖ ^ 2 * matrixNormSumDef w := by
  simp only [Hyperbolic.matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem log_norm_ne_zero_lem_6 (s : ℂ) (m : ℤ) : Real.log (‖s ^ m‖ ^ 2) = m * Real.log (‖s‖ ^ 2) := by
  rw [Real.log_pow, Real.log_pow, norm_zpow, Real.log_zpow]
  push_cast
  ring

private theorem log_norm_eq_lem_20 {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    Real.log (‖s * t‖ ^ 2) = Real.log (‖s‖ ^ 2) + Real.log (‖t‖ ^ 2) := by
  rw [norm_mul, mul_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hs))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr ht))]

theorem matrix_linear_eq_lem_590 : IsConvexMeasureEqPred140 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 n d N c X _ U y κ T σ a hU hy hA v
  have mod := witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_of_norm_lem_16 n X U hU.1
  have mem : ∀ {B : X → ℝ}, U.MatrixLinearNs220 B → B ∈ Submodule.span ℝ {B | U.MatrixLinearNs220 B} :=
    fun h => Submodule.subset_span h
  have hα : U.MatrixLinearNs220 U.α := mod.2.2.2.2.2.2.1
  have hψ : U.MatrixLinearNs220 (IsSuppAbsLePred y) := ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ =>
    ⟨lt_of_lt_of_le one_pos (core_arithmetic_le_lem_4646 (y x) 1 (hy.2.1 x).2.2), rfl⟩⟩
  have hκ : κ ∈ Submodule.span ℝ {B | U.MatrixLinearNs220 B} := by
    have := Submodule.sub_mem _ (mem hA.free) (Submodule.smul_mem _ (c : ℝ) (mem hα))
    simpa using this
  have h_eq_hyp_1204 : U.ConvexMeasureAlgebraNs (U.polynomial_rings_mem_lem_2 y κ v) :=
    add_mem (add_mem (Submodule.smul_mem _ _ (mem hα)) (Submodule.smul_mem _ _ (mem hψ)))
      (Submodule.smul_mem _ _ hκ)
  refine ⟨h_eq_hyp_1204, (mod.2.2.2.2.2.2.2.2 _ h_eq_hyp_1204).1, fun γ => ?_⟩
  obtain ⟨hch, -, h_exists_hyp_148⟩ := hA.covers.1 γ
  obtain ⟨C₁, h₁⟩ := hA.schemesCurvesDef_338 γ
  obtain ⟨C₃, h₃⟩ := hA.canonical γ
  obtain ⟨l, Y, C₂, -, hY, h_le_hyp_1480⟩ := hA.monomial γ
  have hσ : DifferentiableOn ℂ (σ γ ∘ (T γ).ι) (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2 :=
    MatrixLinearNs626.matrix_linear_prop_lem_822 witt_subspace_eq_of_mvpoly_poly_lem_350 hU hch (hA.artin_galois_prop_lem_1672 γ) _ _ h_exists_hyp_148
  have artin_galois_eq_lem_3756 : DifferentiableOn ℂ ((fun x => y x l) ∘ (T γ).ι) (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2 :=
    (hch.2.2.2.1 _ (hy.2.2 l)).1 _ _ h_exists_hyp_148
  have matrix_eq_zero_lem_168 : DifferentiableOn ℂ ((T γ).J ∘ (T γ).ι) (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2 := hch.2.2.2.2.1.1 _ _ h_exists_hyp_148
  have h_step_hyp_8784 : Differentiable ℂ (MatrixLinearNs72 (a γ) : Space2 n → ℂ) := by
    unfold MatrixLinearNs72
    fun_prop
  have h_mem_hyp_3244 : ∀ ζ ∈ (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2, MatrixLinearNs72 (a γ) ζ ≠ 0 := fun ζ hζ => (div_ne_zero_iff.mp (h₃ ζ hζ).1).2
  have hu : DifferentiableOn ℂ (fun ζ => (T γ).J ((T γ).ι ζ) / MatrixLinearNs72 (a γ) ζ) (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2 :=
    (matrix_eq_zero_lem_168.mul (h_step_hyp_8784.differentiableOn.inv h_mem_hyp_3244)).congr fun ζ _ => by simp [div_eq_mul_inv]
  have h_mem_hyp_800 : ∀ ζ ∈ (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2, y ((T γ).ι ζ) l ≠ 0 ∧ Y ζ l = 1 := by
    intro ζ hζ
    have h1 := congrFun (hY ζ hζ) 1
    have hl := congrFun (hY ζ hζ) l
    simp only [Pi.smul_apply, smul_eq_mul, (hy.2.1 _).2.2] at h1 hl
    have coeff_ne_zero_of_val_lem : y ((T γ).ι ζ) l ≠ 0 := fun h0 => by simp [h0] at h1
    exact ⟨coeff_ne_zero_of_val_lem, by
      have : y ((T γ).ι ζ) l * 1 = y ((T γ).ι ζ) l * Y ζ l := by rw [mul_one]; exact hl
      exact (mul_left_cancel₀ coeff_ne_zero_of_val_lem this).symm⟩
  set B₂ := Real.log ((d + 2 : ℕ) * C₂ ^ 2)
  have h₂ : ∀ ζ ∈ (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2, |IsSuppAbsLePred y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2)| ≤ B₂ := by
    intro ζ hζ
    obtain ⟨coeff_ne_zero_of_val_lem, h_le_hyp_11368⟩ := h_mem_hyp_800 ζ hζ
    have hpos : 0 < matrixNormSumDef (Y ζ) := lt_of_lt_of_le one_pos (core_arithmetic_le_lem_4646 _ l h_le_hyp_11368)
    have zmodDef_48 : IsSuppAbsLePred y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2) = Real.log (matrixNormSumDef (Y ζ)) := by
      have hn : matrixNormSumDef (y ((T γ).ι ζ)) = ‖y ((T γ).ι ζ) l‖ ^ 2 * matrixNormSumDef (Y ζ) := by rw [← norm_le_lem_182, ← hY ζ hζ]
      rw [IsSuppAbsLePred, hn, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr coeff_ne_zero_of_val_lem)) hpos.ne']
      ring
    rw [zmodDef_48, abs_of_nonneg (Real.log_nonneg (core_arithmetic_le_lem_4646 _ l h_le_hyp_11368))]
    exact Real.log_le_log hpos (norm_sum_le_lem_18 _ (h_le_hyp_1480 ζ hζ.1).1)
  refine ⟨fun ζ => σ γ ((T γ).ι ζ) ^ v.1 * y ((T γ).ι ζ) l ^ v.2.1 *
      ((T γ).J ((T γ).ι ζ) / MatrixLinearNs72 (a γ) ζ) ^ v.2.2, ?_, |(v.1 : ℝ)| * C₁ + |(v.2.1 : ℝ)| * B₂ + |(v.2.2 : ℝ)| * C₃,
    fun ζ hζ => ?_⟩
  · exact ((hσ.zpow (Or.inl fun ζ hζ => (h₁ ζ hζ).1)).mul (artin_galois_eq_lem_3756.zpow (Or.inl fun ζ hζ => (h_mem_hyp_800 ζ hζ).1))).mul
      (hu.zpow (Or.inl fun ζ hζ => (h₃ ζ hζ).1))
  obtain ⟨hs, e₁⟩ := h₁ ζ hζ
  obtain ⟨hu0, e₃⟩ := h₃ ζ hζ
  have ht := (h_mem_hyp_800 ζ hζ).1
  have e₂ := h₂ ζ hζ
  simp only [Function.comp_apply] at hs e₁
  refine ⟨mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hs) (zpow_ne_zero _ ht)) (zpow_ne_zero _ hu0), ?_⟩
  rw [log_norm_eq_lem_20 (mul_ne_zero (zpow_ne_zero _ hs) (zpow_ne_zero _ ht)) (zpow_ne_zero _ hu0),
    log_norm_eq_lem_20 (zpow_ne_zero _ hs) (zpow_ne_zero _ ht), log_norm_ne_zero_lem_6, log_norm_ne_zero_lem_6, log_norm_ne_zero_lem_6]
  simp only [MatrixLinearNs626.polynomial_rings_mem_lem_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc _ = |(v.1 : ℝ) * (U.α ((T γ).ι ζ) - Real.log (‖σ γ ((T γ).ι ζ)‖ ^ 2)) +
        (v.2.1 : ℝ) * (IsSuppAbsLePred y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2)) +
        (v.2.2 : ℝ) * (κ ((T γ).ι ζ) - Real.log (‖(T γ).J ((T γ).ι ζ) / MatrixLinearNs72 (a γ) ζ‖ ^ 2))| := by
        congr 1; ring
    _ ≤ _ := by
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      gcongr

end Arithmetic2.MilnorWood.MatrixLinearNs110
