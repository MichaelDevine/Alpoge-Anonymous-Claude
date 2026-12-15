import Proofs.MatrixLinear.CoreArithmeticNs3312MatrixLinearIff
import Proofs.MatrixLinear.CoreArithmeticNs3312MatrixMem60
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem convex_measure_eq_of_matrix_lem_84 {R R' : Type} [Field R] [Field R'] (f : R →+* R') (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R)
    (v' : Matrix (Fin r) (artinGaloisDef_1040 g) R) (S c d : MatrixLinearNs1734 r R) :
    (core_arithmetic_eq_lem_17920 a v v' S c d).map f = core_arithmetic_eq_lem_17920 (a.map f) (v.map f) (v'.map f) (S.map f) (c.map f) (d.map f) := by
  ext i j
  obtain ⟨i, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  obtain ⟨j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j
  simp only [core_arithmetic_eq_lem_17920, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp
theorem core_arithmetic_lt_lem_194 : OptimalSubvarieties.toC (1 : AbelianHeightsNs14 g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrix_linear_eq_lem_10686 (v : MatrixLinearNs2262 g r ℚ) (s : MatrixLinearNs1734 r ℚ) : OptimalSubvarieties.toC (combinatorics_graph_eq_lem_20 1 v s) = combinatorics_graph_eq_lem_20 1 (v.map Rat.cast) (s.map Rat.cast) := by
  have h : (vᵀ * J (Fin g) ℚ).map (Rat.cast : ℚ → ℂ) = (v.map (Rat.cast : ℚ → ℂ))ᵀ * J (Fin g) ℂ :=
    matrix_linear_eq_of_matrix_lem_1104 (Rat.castHom ℂ).toAddMonoidHom vᵀ
  have o : (1 : MatrixLinearNs1734 r ℚ).map (Rat.castHom ℂ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  refine (convex_measure_eq_of_matrix_lem_84 (Rat.castHom ℂ) _ _ _ _ _ _).trans ?_
  rw [combinatorics_graph_eq_lem_20, o, ← h, ← core_arithmetic_eq_of_matrix_lem, Matrix.mul_one, Matrix.mul_one]
  congr 1
  · exact core_arithmetic_lt_lem_194
  · ext i j; simp
  · ext i j; simp
theorem matrix_linear_eq_lem_7666 {G : ℕ} (γ : IsMultiplicativeSpectrumPoint G) : OptimalSubvarieties.toC (combinatoricsGraphDef_32 γ.1) = complexAnalyticDef_30 ℂ γ := by ext i j; simp [OptimalSubvarieties.toC, combinatoricsGraphDef_32, complexAnalyticDef_30]

structure MatrixLinearNs718 (α α' : AbelianHeightsNs14 (g + r) ℚ) : Prop where
  polynomialRingsDef_1072 : IsMatrixLinearMemPred2 α
  mul : α * α' = 1
  conj : ∀ t a x (S : MatrixLinearNs1734 r ℂ), PolynomialRingsNs660 a → S.IsSymm → ∃ x' S', S'.IsSymm ∧
    OptimalSubvarieties.toC α * linearRecurrenceDef t a x S * OptimalSubvarieties.toC α' = linearRecurrenceDef t a x' S'
theorem matrix_linear_exists_lem (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (v : MatrixLinearNs2262 g r ℚ) {s : MatrixLinearNs1734 r ℚ} (hs : s.IsSymm) : MatrixLinearNs718 (combinatorics_graph_eq_lem_20 1 v s) (combinatorics_graph_eq_lem_20 1 (-v) (-s)) := by
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := (log_sum_prod_exists_lem g r).1 ℚ
  have h : combinatorics_graph_eq_lem_20 1 v s * combinatorics_graph_eq_lem_20 1 (-v) (-s) = 1 := by
    rw [(linear_recurrence_eq_lem_320 1 (one_mem _) v s).2.1, ← matrix_linear_eq_lem_12076, Matrix.one_mul, Matrix.one_mul, map_neg, matrix_linear_eq_lem_12076, matrix_linear_eq_zero_lem_718,
      add_neg_cancel, add_neg_cancel, neg_zero, smul_zero, add_zero, linear_recurrence_eq_lem_500]
  refine ⟨(linear_recurrence_eq_lem_486 _).2 ⟨1, one_mem _, v, s, hs, rfl⟩, h, fun t a x S ha hS => ⟨_, _, ?_, by
    rw [matrix_linear_eq_lem_10686 v s, ((((log_sum_prod_exists_lem g r).1 ℂ).2.2 1 (one_mem _) _ _).2.2 t a x S ha), ← matrix_linear_eq_lem_10686, Matrix.mul_assoc, ← matrix_eq_lem_460,
      h, core_arithmetic_lt_lem_194, Matrix.mul_one, inv_one, Matrix.mul_one, Matrix.one_mul a]⟩⟩
  exact ((hS.add (matrix_card_abs_le_lem_8 m1 _ _)).sub ((matrix_card_abs_le_lem_8 m1 _ _).smul _)).add ((hs.map _).smul _)
theorem matrix_linear_exists_lem_1044 (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (v : MatrixLinearNs2262 g r ℚ) {s : MatrixLinearNs1734 r ℚ} (hs : s.IsSymm) :
    ∃ α', MatrixLinearNs718 (combinatorics_graph_eq_lem_20 1 v s) α' ∧ MatrixLinearNs718 α' (combinatorics_graph_eq_lem_20 1 v s) :=
  ⟨_, matrix_linear_exists_lem m1 log_sum_prod_exists_lem v hs, by simpa only [neg_neg] using matrix_linear_exists_lem m1 log_sum_prod_exists_lem (-v) hs.neg⟩
theorem MatrixLinearNs718.core_arithmetic_eq_lem_146 {α α' : AbelianHeightsNs14 (g + r) ℚ} (h : MatrixLinearNs718 α α') : OptimalSubvarieties.toC α * OptimalSubvarieties.toC α' = 1 := by rw [← matrix_eq_lem_460, h.mul, core_arithmetic_lt_lem_194]
def val_lt_lem_128 {K : Type} [Field K] (a a' : AbelianHeightsNs14 g K) : AbelianHeightsNs14 g K →ₗ[K] AbelianHeightsNs14 g K :=
  LinearMap.mulRight K a' ∘ₗ LinearMap.mulLeft K a
theorem matrix_linear_eq_lem_2560 {K : Type} [Field K] (a a' y : AbelianHeightsNs14 g K) : val_lt_lem_128 a a' y = a * y * a' := rfl
theorem matrix_eq_lem_942 {K : Type} [Field K] {a a' : AbelianHeightsNs14 g K} (h : a' * a = 1) (y z : AbelianHeightsNs14 g K) :
    val_lt_lem_128 a a' (y * z) = val_lt_lem_128 a a' y * val_lt_lem_128 a a' z := by
  simp only [matrix_linear_eq_lem_2560, Matrix.mul_assoc, ← Matrix.mul_assoc a' a, h, Matrix.one_mul]
theorem artin_galois_mem_lem_802 {K : Type} [Field K] {a a' : AbelianHeightsNs14 g K} (h : a * a' = 1) (y : AbelianHeightsNs14 g K) : val_lt_lem_128 a a' (val_lt_lem_128 a' a y) = y := by
  simp only [matrix_linear_eq_lem_2560, Matrix.mul_assoc, ← Matrix.mul_assoc a a', h, Matrix.one_mul, Matrix.mul_one]
theorem matrix_eq_lem_2062 (a a' y : AbelianHeightsNs14 g ℚ) : OptimalSubvarieties.toC (val_lt_lem_128 a a' y) = val_lt_lem_128 (OptimalSubvarieties.toC a) (OptimalSubvarieties.toC a') (OptimalSubvarieties.toC y) := by
  rw [matrix_linear_eq_lem_2560, matrix_linear_eq_lem_2560, matrix_eq_lem_460, matrix_eq_lem_460]

theorem matrix_linear_mem_of_submodule_lem_20 (m1 : IsMatrixLinearIffPred110) {Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))} {A : AbelianHeightsNs14 (g + r) ℚ} (h : IsSumExistsPred34 Γ A) (V : Submodule ℂ (AbelianHeightsNs14 (g + r) ℂ))
    {t : ℂ} {a : AbelianHeightsNs14 g ℂ} {v : MatrixLinearNs2262 g r ℂ} {S : MatrixLinearNs1734 r ℂ} (ha : PolynomialRingsNs660 a) (hS : S.IsSymm)
    (hV : ∀ γ ∈ Γ, complexAnalyticDef_136 ℂ γ (linearRecurrenceDef t a v S) - linearRecurrenceDef t a v S ∈ V) : OptimalSubvarieties.toC A * linearRecurrenceDef t a v S - linearRecurrenceDef t a v S * OptimalSubvarieties.toC A ∈ V := by
  obtain ⟨n, c, γ, hγ, h⟩ := h
  have h1 := matrix_linear_mem_of_submodule_matrix_lem_36 (LinearMap.eqLocus (LinearMap.mulLeft ℂ (OptimalSubvarieties.toC A) - LinearMap.mulRight ℂ (OptimalSubvarieties.toC A))
    (∑ i, (c i : ℂ) • (val_lt_lem_128 (complexAnalyticDef_30 ℂ (γ i)) (complexAnalyticDef_30 ℂ (γ i)⁻¹) - LinearMap.id))) (linearRecurrenceDef t a v S) fun l => by
      have h2 := ((m1 g r).2.1 ℚ _ (l t)).2 ⟨_, _, _, mvpoly_poly_coeff_lt_lem_20 l.toAddMonoidHom ha, hS.map _,
        matrix_linear_eq_lem_10452 l.toAddMonoidHom t a v S⟩
      have h3 := congrArg (Algebra.linearMap ℚ ℂ).mapMatrix (h _ ⟨h2.1, _, h2.2⟩)
      have e : ∀ x : AbelianHeightsNs14 (g + r) ℚ, (Algebra.linearMap ℚ ℂ).mapMatrix x = OptimalSubvarieties.toC x := fun _ => rfl
      rw [map_sum] at h3
      simp only [map_smul] at h3
      simp only [e, matrix_linear_eq_lem_13344, matrix_eq_lem_460, matrix_linear_eq_lem_7666, ← Rat.cast_smul_eq_qsmul ℂ] at h3
      rw [LinearMap.mem_eqLocus, LinearMap.sum_apply]
      exact h3
  rw [LinearMap.mem_eqLocus, LinearMap.sum_apply] at h1
  exact (congrArg (· ∈ V) h1).mpr (V.sum_mem fun i _ => V.smul_mem _ (hV _ (hγ i)))

theorem matrix_linear_prop_lem_2282 : IsWittSubspaceEqPred426 := by
  intro m1 log_sum_prod_exists_lem val_fld_1812 val_fld_2816 matrix_linear_eq_lem_8636 g r B Γ 𝔩 𝔫 H M hH h_step_hyp_44432 hUp T hT A hA
  obtain ⟨v₀, s₀, B₁, L, hs, det_eq_lem_342, hC⟩ := M.shape
  obtain ⟨α', F, F'⟩ := matrix_linear_exists_lem_1044 m1 log_sum_prod_exists_lem v₀ hs
  generalize combinatorics_graph_eq_lem_20 1 v₀ s₀ = α at *
  have val_fld_5610 : ∀ X, X ∈ mk false 𝔫 B₁ L ↔ val_lt_lem_128 α α' X ∈ 𝔩 := fun X => by
    rw [hC X, Matrix.inv_eq_right_inv F.mul]; rfl
  have val_fld_1540 : CoreArithmeticNs3204 α' 𝔩 (mk false 𝔫 B₁ L) := fun X => by
    rw [val_fld_5610, Matrix.inv_eq_right_inv F'.mul, ← matrix_linear_eq_lem_2560, artin_galois_mem_lem_802 F.mul]
  have hm : T ∈ absDef_574 g r := (M.matrix_linear_prop_lem_2132 T hT).1.1
  obtain ⟨d1, -, -, k⟩ := val_fld_1812 g r T hm
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := k α' F'.polynomialRingsDef_1072
  obtain ⟨x, hx, e⟩ := matrix_linear_eq_lem_8636 g r 𝔫 B₁ L (artinGaloisDef_1512 α' T) (H.comap (val_lt_lem_128 (OptimalSubvarieties.toC α) (OptimalSubvarieties.toC α'))) det_eq_lem_342
    ((((val_fld_2816 g r α' F'.polynomialRingsDef_1072).2.2.2 _ _ val_fld_1540).2.2 T hm).1 (M.matrix_linear_prop_lem_2132 T hT).1) M.abs_eq_lem_542
    (fun a ha b hb => by
      rw [Submodule.mem_comap, map_sub, matrix_eq_lem_942 F'.core_arithmetic_eq_lem_146, matrix_eq_lem_942 F'.core_arithmetic_eq_lem_146]
      exact hH _ ha _ hb)
    (fun y hy => by
      obtain ⟨a, v, S, h1, h2, h3, h4⟩ := hUp _ hy
      obtain ⟨v', S', h5, core_arithmetic_eq_lem_23628⟩ := F'.conj 0 a v S h1 h2
      exact ⟨a, v', S', h1, h5, by rw [← core_arithmetic_eq_lem_23628, ← h3, ← matrix_linear_eq_lem_2560, artin_galois_mem_lem_802 F'.core_arithmetic_eq_lem_146], h4⟩)
    (fun X hX V t a v S ha hS h1 h2 => by
      obtain ⟨v', S', h5, core_arithmetic_eq_lem_23628⟩ := F.conj t a v S ha hS
      have h7 : ∀ x ∈ H, val_lt_lem_128 (OptimalSubvarieties.toC α') (OptimalSubvarieties.toC α) x ∈ H.comap (val_lt_lem_128 (OptimalSubvarieties.toC α) (OptimalSubvarieties.toC α')) := fun x hx => by
        rwa [Submodule.mem_comap, artin_galois_mem_lem_802 F.core_arithmetic_eq_lem_146]
      have h_dvd_hyp_98 := matrix_linear_mem_of_submodule_lem_20 m1 (M.span _ ((val_fld_5610 X).1 hX)) (V.comap (val_lt_lem_128 (OptimalSubvarieties.toC α') (OptimalSubvarieties.toC α))) (t := t) (v := v') ha h5
        fun γ hγ => h_step_hyp_44432 γ hγ _ _ (fun x hx z hz => by
          rw [Submodule.mem_comap, map_sub, matrix_eq_lem_942 F.core_arithmetic_eq_lem_146, matrix_eq_lem_942 F.core_arithmetic_eq_lem_146]
          exact h1 _ (h7 x hx) _ hz) fun x hx => by
          rw [Submodule.mem_comap, map_sub, matrix_eq_lem_942 F.core_arithmetic_eq_lem_146, matrix_eq_lem_942 F.core_arithmetic_eq_lem_146, ← core_arithmetic_eq_lem_23628, ← matrix_linear_eq_lem_2560, artin_galois_mem_lem_802 F'.core_arithmetic_eq_lem_146]
          exact h2 _ (h7 x hx)
      rwa [Submodule.mem_comap, map_sub, matrix_eq_lem_942 F.core_arithmetic_eq_lem_146, matrix_eq_lem_942 F.core_arithmetic_eq_lem_146, ← core_arithmetic_eq_lem_23628, ← matrix_linear_eq_lem_2560, matrix_eq_lem_2062, artin_galois_mem_lem_802 F'.core_arithmetic_eq_lem_146,
        artin_galois_mem_lem_802 F'.core_arithmetic_eq_lem_146] at h_dvd_hyp_98)
    (val_lt_lem_128 α' α A) ((val_fld_5610 _).2 (by rwa [artin_galois_mem_lem_802 F.mul]))
  refine ⟨_, hx, ?_⟩
  rw [← sub_eq_zero, ← core_arithmetic_eq_lem_15990, poly_iff_lem_26 (val_fld_1812 g r _ linear_recurrence_eq_lem_486).1, linear_recurrence_eq_lem_500, Matrix.inv_eq_right_inv F'.core_arithmetic_eq_lem_146, ← matrix_linear_eq_lem_2560 (OptimalSubvarieties.toC α'),
    matrix_eq_lem_2062] at e
  have h1 := congrArg (val_lt_lem_128 (OptimalSubvarieties.toC α) (OptimalSubvarieties.toC α')) e
  have o : val_lt_lem_128 (OptimalSubvarieties.toC α) (OptimalSubvarieties.toC α') 1 = 1 := by rw [matrix_linear_eq_lem_2560, Matrix.mul_one, F.core_arithmetic_eq_lem_146]
  rw [matrix_eq_lem_942 F'.core_arithmetic_eq_lem_146, matrix_eq_lem_942 F'.core_arithmetic_eq_lem_146, map_sub, map_sub, map_add, map_smul, o, artin_galois_mem_lem_802 F.core_arithmetic_eq_lem_146, artin_galois_mem_lem_802 F.core_arithmetic_eq_lem_146,
    map_zero] at h1
  rwa [← sub_eq_zero, ← core_arithmetic_eq_lem_15990, poly_iff_lem_26 d1]

theorem matrix_linear_exists_lem_1000 (m1 : IsMatrixLinearIffPred110) (val_fld_1812 : IsDetIffPred6) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) :
    ∃ v S, S.IsSymm ∧ matrixLinearDef_1292 T = linearRecurrenceDef I (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T))) v S := by
  refine ⟨_, _, IsSymm.sub (IsSymm.smul ?_ _) (((matrix_card_abs_le_lem_8 m1 _ _).map _).smul _), (val_fld_1812 g r T hT).2.2.1⟩
  refine (hT.1.submatrix _).add (IsSymm.smul ?_ _)
  rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, add_comm]

theorem matrix_linear_eq_lem_4998 : IsComplexAnalyticEqPred136 := by
  intro sqrtNormIntegralDef _ _ m1 log_sum_prod_exists_lem val_fld_1812 _ _ g r B Γ 𝔩 𝔫 M T hT h_step_hyp_27536 hB
  obtain ⟨v₀, s₀, B₁, L, hs, det_eq_lem_342, hC⟩ := M.shape
  obtain ⟨α', F, F'⟩ := matrix_linear_exists_lem_1044 m1 log_sum_prod_exists_lem v₀ hs
  generalize combinatorics_graph_eq_lem_20 1 v₀ s₀ = α at *
  have val_fld_5610 : ∀ X, X ∈ mk false 𝔫 B₁ L ↔ val_lt_lem_128 α α' X ∈ 𝔩 := fun X => by
    rw [hC X, Matrix.inv_eq_right_inv F.mul]; rfl
  have hm : ∀ T ∈ B, T ∈ absDef_574 g r := fun T hT => (M.matrix_linear_prop_lem_2132 T hT).1.1
  have hG : ∀ T ∈ B, ∃ v S, val_lt_lem_128 (OptimalSubvarieties.toC α) (OptimalSubvarieties.toC α') (linearRecurrenceDef I (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T))) v S) = matrixLinearDef_1292 T := fun T hT => by
    obtain ⟨v, S, h1, h2⟩ := matrix_linear_exists_lem_1000 m1 val_fld_1812 (hm T hT)
    obtain ⟨v', S', -, h3⟩ := F'.conj I _ v S (matrix_linear_eq_lem_11126 (τ := tau_2 T) (hm T hT).2.1) h1
    exact ⟨v', S', by rw [← h3, ← matrix_linear_eq_lem_2560, artin_galois_mem_lem_802 F.core_arithmetic_eq_lem_146, h2]⟩
  have down : ∀ (𝔨 : Lie (g + r)) a v S, val_lt_lem_128 (OptimalSubvarieties.toC α) (OptimalSubvarieties.toC α') (linearRecurrenceDef 0 a v S) ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔨 → ∀ l : ℂ →ₗ[ℚ] ℚ,
      val_lt_lem_128 α α' (linearRecurrenceDef 0 (a.map l) (v.map l) (S.map l)) ∈ 𝔨 := fun 𝔨 a v S h l => by
    have h1 := artin_galois_iff_lem_156 h l
    have h2 : (linearRecurrenceDef 0 a v S).map l = linearRecurrenceDef (l 0) (a.map l) (v.map l) (S.map l) := matrix_linear_eq_lem_10452 l.toAddMonoidHom 0 a v S
    rwa [matrix_linear_eq_lem_2560, OptimalSubvarieties.toC, OptimalSubvarieties.toC, matrix_linear_eq_of_matrix_lem_1412, matrix_linear_eq_of_matrix_lem_1268, h2, map_zero] at h1
  have h_step_hyp_47926 : ∀ A ∈ 𝔩, OptimalSubvarieties.toC A * matrixLinearDef_1292 T - matrixLinearDef_1292 T * OptimalSubvarieties.toC A ∈ OptimalSubvarieties.core_arithmetic_le_lem h_step_hyp_27536 := fun A hA => by
    obtain ⟨v, S, h1, h2⟩ := matrix_linear_exists_lem_1000 m1 val_fld_1812 (hm T hT)
    rw [h2]
    refine matrix_linear_mem_of_submodule_lem_20 m1 (M.span A hA) _ (matrix_linear_eq_lem_11126 (τ := tau_2 T) (hm T hT).2.1) h1 fun γ hγ => ?_
    have h3 := (hB ((M.schemes_curves_eq_lem_248 γ hγ).2.1 T hT)).2
    rwa [(sqrtNormIntegralDef _).1, ((val_fld_1812 g r T (hm T hT)).2.2.2 _ ((log_sum_prod_exists_lem g r).2.2.1 γ (M.schemes_curves_eq_lem_248 γ hγ).1).1).2.1, matrix_linear_eq_lem_7666, matrix_eq_lem_544,
      h2] at h3
  obtain ⟨l, hl⟩ := matrix_linear_eq_lem_316
  obtain ⟨v₁, S₁, val_fld_2938⟩ := hG T hT
  have matrix_eq_zero_lem_168 : PolynomialRingsNs660 (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T))) := matrix_linear_eq_lem_11126 (τ := tau_2 T) (hm T hT).2.1
  have key : ∀ v ∈ B₁, ∀ S ∈ L, ∃ S', (v = 0 → S' = (2 : ℚ) • S) ∧ S' ∈ L ∧ val_lt_lem_128 α α' (linearRecurrenceDef 0 0 v S') ∈ h_step_hyp_27536 := by
    intro v core_arithmetic_eq_lem_15176 S hS
    have hA := (val_fld_5610 _).1 ((matrix_linear_iff_lem_14 m1 det_eq_lem_342 _).2 ⟨0, 𝔫.zero_mem, v, core_arithmetic_eq_lem_15176, S, hS, rfl⟩)
    have h1 := h_step_hyp_47926 _ hA
    have h2 := (OptimalSubvarieties.core_arithmetic_le_lem 𝔩).neg_mem ((M.matrix_linear_prop_lem_2132 T hT).1.2.2 _ hA)
    rw [neg_sub] at h2
    rw [← val_fld_2938, matrix_eq_lem_2062, ← matrix_eq_lem_942 F'.core_arithmetic_eq_lem_146, ← matrix_eq_lem_942 F'.core_arithmetic_eq_lem_146, ← map_sub, matrix_linear_eq_lem_3590, matrix_linear_eq_zero_lem_104, matrix_linear_eq_lem_6970 m1 tendsto_sum_mem_lem_12 matrix_eq_zero_lem_168,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, sub_self] at h1 h2
    have h3 := down _ _ _ _ h1 (l ∘ₗ imLm.restrictScalars ℚ)
    have h4 := down _ _ _ _ h2 (l ∘ₗ imLm.restrictScalars ℚ)
    have e : (0 - matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T)) * v.map (Rat.cast : ℚ → ℂ) + I • v.map (Rat.cast : ℚ → ℂ) - (0 : ℂ) • v₁).map
        (l ∘ₗ imLm.restrictScalars ℚ) = v := by
      rw [← matrix_linear_exists_of_matrix_lem_26, ← matrix_eq_lem_692]
      ext i j
      simp [matrixMatrixDef_14, hl]
    rw [e, Matrix.map_zero _ (map_zero _)] at h3 h4
    obtain ⟨_, -, _, -, S', hS', h5⟩ := (matrix_linear_iff_lem_14 m1 det_eq_lem_342 _).1 ((val_fld_5610 _).2 h4)
    refine ⟨_, fun h0 => ?_, (core_arithmetic_eq_lem_3184 m1 h5).2.2 ▸ hS', h3⟩
    rw [h0, matrix_eq_zero_lem_232, matrix_linear_eq_zero_lem_1576]
    ext i j
    simpa using hl (2 * S i j)
  have hL : ∀ S ∈ L, val_lt_lem_128 α α' (linearRecurrenceDef 0 0 0 S) ∈ h_step_hyp_27536 := fun S hS => by
    obtain ⟨S', h1, -, h2⟩ := key 0 B₁.zero_mem _ (L.smul_mem (2 : ℚ)⁻¹ hS)
    rwa [h1 rfl, smul_inv_smul₀ two_ne_zero] at h2
  have hV : ∀ v ∈ B₁, ∀ S ∈ L, val_lt_lem_128 α α' (linearRecurrenceDef 0 0 v S) ∈ h_step_hyp_27536 := fun v core_arithmetic_eq_lem_15176 S hS => by
    obtain ⟨S', -, h1, h2⟩ := key v core_arithmetic_eq_lem_15176 S hS
    have h3 := h_step_hyp_27536.add_mem h2 (hL _ (L.sub_mem hS h1))
    rwa [← map_add, matrix_linear_eq_lem_9472 m1, add_zero, add_zero, add_zero, add_sub_cancel] at h3
  let 𝔪 : Lie g :=
    { submoduleDef_240 g ℚ ⊓ h_step_hyp_27536.toSubmodule.comap (val_lt_lem_128 α α' ∘ₗ matrixLinearDef_1478 m1 ℚ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) with
      lie_mem' := fun {x y} hx hy => by
        have h1 : val_lt_lem_128 α α' (linearRecurrenceDef 0 x 0 0) * val_lt_lem_128 α α' (linearRecurrenceDef 0 y 0 0) - val_lt_lem_128 α α' (linearRecurrenceDef 0 y 0 0) * val_lt_lem_128 α α' (linearRecurrenceDef 0 x 0 0) ∈ h_step_hyp_27536 :=
          h_step_hyp_27536.lie_mem hx.2 hy.2
        have h2 : xᵀ * J (Fin g) ℚ + J (Fin g) ℚ * x = 0 := hx.1
        have h3 : yᵀ * J (Fin g) ℚ + J (Fin g) ℚ * y = 0 := hy.1
        rw [← matrix_eq_lem_942 F'.mul, ← matrix_eq_lem_942 F'.mul, ← map_sub, matrix_linear_eq_lem_6586 m1 hx.1 hy.1, Matrix.mul_zero, Matrix.mul_zero,
          sub_self, matrix_linear_eq_zero_lem_1008] at h1
        refine ⟨?_, h1⟩
        change (x * y - y * x)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (x * y - y * x) = 0
        rw [transpose_sub, transpose_mul, transpose_mul]
        linear_combination (norm := noncomm_ring) yᵀ * h2 - xᵀ * h3 + h2 * y - h3 * x }
  have hn : 𝔫 ≤ 𝔪 := M.least 𝔪 fun T₁ h₁ T₂ h₂ => matrix_linear_mem_of_submodule_matrix_lem_36 _ _ fun l' => by
    refine matrix_linear_iff_of_submodule_matrix_lem_4 (U := 𝔪.toSubmodule) ?_
    obtain ⟨w₁, R₁, e₁⟩ := hG T₁ h₁
    obtain ⟨w₂, R₂, e₂⟩ := hG T₂ h₂
    have h1 := (OptimalSubvarieties.core_arithmetic_le_lem h_step_hyp_27536).sub_mem (hB h₂).2 (hB h₁).2
    have h2 := ((M.matrix_linear_prop_lem_2132 T₁ h₁).2.1 h₂).2
    rw [sub_sub_sub_cancel_right] at h1
    rw [← e₁, ← e₂, ← map_sub, polynomial_rings_mem_lem_640 m1, sub_self, ← matrix_eq_lem_682] at h1 h2
    have h3 := down _ _ _ _ h1 (l' ∘ₗ reLm.restrictScalars ℚ)
    obtain ⟨a, ha, v, core_arithmetic_eq_lem_15176, S, hS, h5⟩ := (matrix_linear_iff_lem_14 m1 det_eq_lem_342 _).1 ((val_fld_5610 _).2 (down _ _ _ _ h2 (l' ∘ₗ reLm.restrictScalars ℚ)))
    have core_arithmetic_eq_lem_23628 : (artinGaloisDef_132 (tau_2 T₂) - artinGaloisDef_132 (tau_2 T₁)).map l' = a := (core_arithmetic_eq_lem_3184 m1 h5).1
    rw [h5] at h3
    have h7 := h_step_hyp_27536.sub_mem h3 (hV v core_arithmetic_eq_lem_15176 S hS)
    rw [← map_sub, polynomial_rings_mem_lem_640 m1, sub_self, sub_self, sub_self, sub_zero] at h7
    rw [core_arithmetic_eq_lem_23628]
    exact ⟨det_eq_lem_342.1 a ha, h7⟩
  intro A hA
  obtain ⟨a, ha, v, core_arithmetic_eq_lem_15176, S, hS, e⟩ := (matrix_linear_iff_lem_14 m1 det_eq_lem_342 _).1 ((val_fld_5610 (val_lt_lem_128 α' α A)).2 (by rwa [artin_galois_mem_lem_802 F.mul]))
  have h1 : val_lt_lem_128 α α' (linearRecurrenceDef 0 a 0 0) ∈ h_step_hyp_27536 := (hn ha).2
  have h2 := h_step_hyp_27536.add_mem h1 (hV v core_arithmetic_eq_lem_15176 S hS)
  rwa [← map_add, matrix_linear_eq_lem_9472 m1, add_zero, add_zero, zero_add, zero_add, ← e, artin_galois_mem_lem_802 F.mul] at h2

theorem artin_galois_prop_lem_1174 : IsComplexAnalyticEqPred204 := by
  intro sqrtNormIntegralDef val_fld_3436 complex_analytic_eq_lem_634 c2 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 g r B Γ 𝔩 𝔫 M ⟨T, hT⟩ γ hγ h4
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := M.schemes_curves_eq_lem_248 γ hγ
  obtain ⟨witt_subspace_eq_lem_336, γ₀, -, -, core_arithmetic_exists_lem_182, -⟩ := (log_sum_prod_exists_lem g r).2.2.1 γ p1
  obtain ⟨⟨hm, -⟩, -, ht, hw⟩ := M.matrix_linear_prop_lem_2132 T hT
  obtain ⟨linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500⟩ := (log_sum_prod_exists_lem g r).1 ℚ
  obtain ⟨γ', h1, b, c, h2, h3⟩ := (linear_recurrence_eq_lem_486 _).1 witt_subspace_eq_lem_336
  have h5 : γ' = combinatoricsGraphDef_32 γ₀.1 := by rw [← (linear_recurrence_eq_lem_500 γ' h1 b c).1, ← h3, core_arithmetic_exists_lem_182]; rfl
  subst h5
  have core_arithmetic_eq_lem_23628 : tau_2 (arithmeticAction γ.1 T) = artinGaloisDef_1512 (combinatoricsGraphDef_32 γ₀.1) (tau_2 T) := by
    obtain ⟨a1, a2, -⟩ := (abelian_heights_eq_lem_2914 g r).1 T hm
    conv_lhs => rw [(sqrtNormIntegralDef _).1, h3, ← a1, ((abelian_heights_eq_lem_2914 g r).2.1 _ ht.1.1 _ _ a2).2.2.2.2 _ h1 b c h2]
    ext i j
    simp [tau_2, IsConvexMeasureExistsPred2]
  rw [← core_arithmetic_exists_lem_182] at core_arithmetic_ne_zero_lem_70 h4
  have h7 : arithmeticAction γ₀.1 '' MatrixLinearNs2372.submoduleAbsDef 𝔫 (tau_2 T) = MatrixLinearNs2372.submoduleAbsDef 𝔫 (tau_2 T) := by
    rw [funext ((sqrtNormIntegralDef g).1 γ₀.1), (((complex_analytic_eq_lem_634 g _ h1).2.2 _ _ core_arithmetic_ne_zero_lem_70).2.2 _ ht.1.1).2.2.2.1, ← core_arithmetic_eq_lem_23628]
    exact ((val_fld_3436 g 𝔫 _ ht.1).2.1 _ (hw _ (p2 T hT))).2.1
  have h_dvd_hyp_98 : artin_galois_mem_lem_1100 (complexAnalyticDef_30 ℂ γ) = complexAnalyticDef_30 ℂ γ₀ := by rw [complexAnalyticDef_30, complexAnalyticDef_30, core_arithmetic_exists_lem_182]; rfl
  rw [h_dvd_hyp_98]
  refine ⟨fun z hz => by rw [← matrix_linear_eq_lem_7666, ← matrix_eq_lem_460, ← matrix_eq_lem_460, (c2 g 𝔫 _ γ₀ ht h7).2 h4 z hz], fun a ha => ?_⟩
  rw [matrix_eq_lem_544]
  refine submodule_le_lem_38 ((OptimalSubvarieties.core_arithmetic_le_lem 𝔫).comap (val_lt_lem_128 (complexAnalyticDef_30 ℂ γ₀) (complexAnalyticDef_30 ℂ γ₀⁻¹))) (fun A hA => ?_) ha
  have h_eq_hyp_32 := (core_arithmetic_ne_zero_lem_70 A).1 hA
  rw [show (combinatoricsGraphDef_32 γ₀.1)⁻¹ = combinatoricsGraphDef_32 γ₀⁻¹.1 from matrix_eq_lem_544 ℚ γ₀] at h_eq_hyp_32
  rw [Submodule.mem_comap, ← matrix_linear_eq_lem_7666, ← matrix_linear_eq_lem_7666, ← matrix_eq_lem_2062]
  exact submodule_mem_lem_172 h_eq_hyp_32

end OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
