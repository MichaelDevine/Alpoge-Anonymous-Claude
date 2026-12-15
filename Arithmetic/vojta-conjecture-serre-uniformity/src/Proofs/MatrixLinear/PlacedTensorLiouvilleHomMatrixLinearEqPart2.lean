module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart29

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
namespace MatrixLinearHomNs
open ConvexMeasureNs2062
variable {K : Type} [Field K] {Λ : ConvexMeasureNs412 K} {M N : ConvexMeasureNs826.{0} K}

section Hom
variable (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)
include hφ

theorem matrix_linear_eq_lem_4724 (𝔟 : MatrixLinearNs1896 M) (f : ℕ) (s : OnePoint K) : (𝔟.hom φ).at Λ f s = φ.app Unit (𝔟.at Λ f s) :=
  𝔟.matrix_eq_lem_2718 φ hφ _

theorem matrix_linear_prop_lem_1906 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : MatrixLinearNs1896 M} {ε : ℝ} (h : MatrixLinearExpansionNs Λ x f 𝔟 ε) :
    MatrixLinearExpansionNs Λ (M := N) (fun s => φ.app Unit (x s)) f (𝔟.hom φ) ε :=
  ⟨(𝔟.convex_measure_iff_lem_358 φ hφ).2.1.2 h.1, fun s => by
    rw [matrix_linear_eq_lem_4724 φ hφ]
    exact (core_arithmetic_le_of_matrix_lem_52 (L' := N.Sub Unit) (OrderHomClass.mono (φ.app Unit)) hφ _ _).trans (h.2 s)⟩

theorem matrix_linear_eq_lem_4730 (𝔟 : MatrixLinearNs1896 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.hom φ).convexMeasureDef_384 Λ f s (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ z) = 𝔟.convexMeasureDef_384 Λ f s z := by
  rw [MatrixLinearNs1896.convexMeasureDef_384, ← ConvexMeasureNs826.convex_measure_eq_zero_lem_1064, MatrixLinearNs1896.convex_measure_eq_lem_1708 (by simp [det_ne_zero_lem_108]), MatrixLinearNs1896.convexMeasureDef_384]
end Hom

section h_step_hyp_48266
variable [DecidableEq K]

theorem matrix_eq_lem_2592 (ψ : K →+* K) (γ : GL (Fin 2) K) (s : OnePoint K) :
    OnePoint.map ψ (γ • s) = Matrix.GeneralLinearGroup.map ψ γ • OnePoint.map ψ s := by
  cases s with
  | infty =>
    rw [OnePoint.map_infty, OnePoint.smul_infty_eq_ite, OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0 <;> simp [h]
  | coe a =>
    have e : ∀ i, Matrix.GeneralLinearGroup.map ψ γ i 0 * ψ a + Matrix.GeneralLinearGroup.map ψ γ i 1 =
        ψ (γ i 0 * a + γ i 1) := fun i => by simp
    rw [OnePoint.map_some, OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite, e, e, ← map_div₀]
    by_cases h : γ 1 0 * a + γ 1 1 = 0 <;> simp only [h, map_eq_zero, ite_true, ite_false] <;> rfl

def mvpolyPolyDef_18 (Λ : ConvexMeasureNs412 K) (f : ℕ) (γ : GL (Fin 2) K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ

theorem matrix_linear_eq_lem_9202 (f : ℕ) (γ : GL (Fin 2) K) (s : OnePoint K) :
    Λ.matrix_linear_exists_of_poly_lem f (γ • s) = mvpolyPolyDef_18 Λ f γ • Λ.matrix_linear_exists_of_poly_lem f s := by
  simpa only [ConvexMeasureNs412.matrix_linear_exists_of_poly_lem, mvpolyPolyDef_18, RingHom.coe_pow, RingHom.coe_coe] using matrix_eq_lem_2592 ((Λ.φ.symm : K →+* K) ^ f) γ s

theorem matrix_linear_eq_lem_2672 (γ : GL (Fin 2) K) (𝔟 : MatrixLinearNs1896 M) (f : ℕ) (s : OnePoint K) :
    (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (mvpolyPolyDef_18 Λ f γ)).at Λ f s = 𝔟.at Λ f (γ • s) := by
  obtain ⟨c, hc, e⟩ := convex_measure_eq_lem_1706 (mvpolyPolyDef_18 Λ f γ) (Λ.matrix_linear_exists_of_poly_lem f s)
  rw [MatrixLinearNs1896.at, MatrixLinearNs1896.at, MatrixLinearNs1896.convex_measure_eq_lem_1338, e, MatrixLinearNs1896.convex_measure_le_lem_1786 _ _ hc, matrix_linear_eq_lem_9202]

theorem matrix_linear_eq_lem_6610 (γ : GL (Fin 2) K) {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : MatrixLinearNs1896 M} {ε : ℝ}
    (h : MatrixLinearExpansionNs Λ x f 𝔟 ε) : MatrixLinearExpansionNs Λ (fun s => x (γ • s)) f (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (mvpolyPolyDef_18 Λ f γ)) ε :=
  ⟨(𝔟.convex_measure_iff_lem_18 _).2.1.2 h.1, fun s => (matrix_linear_eq_lem_2672 γ 𝔟 f s).symm ▸ h.2 (γ • s)⟩

omit [DecidableEq K] in
theorem matrix_linear_eq_lem_2556 {r : Fin 2 → K} {s : OnePoint K} (h : r 0 * (IsConvexMeasureExistsPred2 s).1 + r 1 * (IsConvexMeasureExistsPred2 s).2 = 0) :
    ∃ a : K, r = a • matrixDef_26 s 0 := by
  cases s with
  | infty => exact ⟨r 1, funext (Fin.forall_fin_two.2 ⟨by simpa [IsConvexMeasureExistsPred2, matrixDef_26] using h, by simp [matrixDef_26]⟩)⟩
  | coe a =>
    refine ⟨r 0, funext (Fin.forall_fin_two.2 ⟨by simp [matrixDef_26], ?_⟩)⟩
    simpa [IsConvexMeasureExistsPred2, matrixDef_26] using eq_neg_of_add_eq_zero_right h

theorem matrix_linear_eq_lem_9314 (γ : GL (Fin 2) K) (𝔟 : MatrixLinearNs1896 M) (s : OnePoint K) (z : M.F) :
    (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).convex_measure_le_lem_46 (matrixDef_26 s) z = 𝔟.convex_measure_le_lem_46 (matrixDef_26 (γ • s)) z := by
  have det : ∀ v : OnePoint K, (matrixDef_26 v).det ≠ 0 := fun v => by simp [det_ne_zero_lem_108]
  obtain ⟨c, -, e⟩ := convex_measure_eq_lem_1706 γ s
  obtain ⟨a, ha⟩ := matrix_linear_eq_lem_2556 (r := (matrixDef_26 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0) (s := s) <| by
    have h₀ := congrArg Prod.fst e
    have h₁ := congrArg Prod.snd e
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₀ h₁
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination matrixDef_26 (γ • s) 0 0 * h₀ + matrixDef_26 (γ • s) 0 1 * h₁ +
      c * (matrix_linear_iff_lem_114 (γ • s) (γ • s)).2 rfl
  rw [← MatrixLinearNs1896.convex_measure_eq_lem_2664 (det (γ • s)) 𝔟 γ,
    MatrixLinearNs1896.matrix_linear_eq_of_matrix_det_lem_120 (det s) _ (by rw [Matrix.det_mul]; exact mul_ne_zero (det _) γ.det_ne_zero) ha]

theorem matrix_linear_eq_lem_4080 (γ : GL (Fin 2) K) (𝔟 : MatrixLinearNs1896 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (mvpolyPolyDef_18 Λ f γ)).convexMeasureDef_384 Λ f s z = 𝔟.convexMeasureDef_384 Λ f (γ • s) z := by
  rw [MatrixLinearNs1896.convexMeasureDef_384, MatrixLinearNs1896.convexMeasureDef_384, matrix_linear_eq_lem_9314, matrix_linear_eq_lem_9202]
end h_step_hyp_48266

theorem matrix_linear_eq_lem_7602 (𝔟 : MatrixLinearNs1896 M) (f : ℕ) (s : OnePoint K) : (𝔟.pull Λ).at Λ f s = 𝔟.at Λ f (Λ.up 1 s) := by
  rw [MatrixLinearNs1896.at, MatrixLinearNs1896.at, MatrixLinearNs1896.matrix_eq_lem_2380 _ _ _ (convex_measure_ne_zero_lem_80 _), ← ConvexMeasureNs412.matrix_linear_lt_lem_428, ConvexMeasureNs412.abs_eq_lem_1236]

theorem matrix_linear_lt_lem_32 (𝔟 : MatrixLinearNs1896 M) (f : ℕ) (s : OnePoint K) : 𝔟.at Λ (f + 1) s = 𝔟.at Λ f (Λ.matrix_linear_exists_of_poly_lem 1 s) := by
  cases s <;> rfl

theorem zmod_eq_lem_698 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : MatrixLinearNs1896 M} {ε : ℝ} (h : MatrixLinearExpansionNs Λ x f 𝔟 ε) :
    MatrixLinearExpansionNs Λ (fun s => x (Λ.up 1 s)) f (𝔟.pull Λ) ε :=
  ⟨(𝔟.combinatorics_graph_eq_lem_660 Λ).2.1.2 h.1, fun s => (matrix_linear_eq_lem_7602 𝔟 f s).symm ▸ h.2 (Λ.up 1 s)⟩

theorem core_arithmetic_prop_lem_3970 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : MatrixLinearNs1896 M} {ε : ℝ} (h : MatrixLinearExpansionNs Λ x f 𝔟 ε) :
    MatrixLinearExpansionNs Λ (fun s => x (Λ.matrix_linear_exists_of_poly_lem 1 s)) (f + 1) 𝔟 ε :=
  ⟨h.1, fun s => (matrix_linear_lt_lem_32 𝔟 f s).symm ▸ h.2 (Λ.matrix_linear_exists_of_poly_lem 1 s)⟩

theorem core_arithmetic_eq_lem_19176 (𝔟 : MatrixLinearNs1896 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).convexMeasureDef_384 Λ f s ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.convexMeasureDef_384 Λ f (Λ.up 1 s) z := by
  rw [MatrixLinearNs1896.convexMeasureDef_384, MatrixLinearNs1896.convexMeasureDef_384, ← mul_smul, mul_comm (Λ.Q f), mul_smul, MatrixLinearNs1896.matrix_linear_eq_lem_13182, ConvexMeasureNs412.abs_eq_lem_1236, mul_div_assoc]

theorem matrix_linear_ne_zero_lem_368 (D : ℝ) (f : ℕ) : Λ.q * (D / Λ.Q (f + 1)) = D / Λ.Q f := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  simp only [ConvexMeasureNs412.Q, pow_succ]
  push_cast
  field_simp

theorem matrix_linear_le_lem_2414 {x : ConvexMeasureNs1758 Λ M} {y : ConvexMeasureNs1758 Λ N} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ ε f 𝔟, MatrixLinearExpansionNs Λ x.1 f 𝔟 ε → ∃ g 𝔠, MatrixLinearExpansionNs Λ y.1 g 𝔠 ε ∧ a * (𝔠.matrix_linear_le_lem_12 / Λ.Q g) ≤ b * (𝔟.matrix_linear_le_lem_12 / Λ.Q f)) :
    a * y.matrix_linear_le_lem_12 ≤ b * x.matrix_linear_le_lem_12 := by
  simp only [ConvexMeasureNs1758.matrix_linear_le_lem_12, ENNReal.mul_iSup, ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 ha) (ENNReal.natCast_ne_top a),
    ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 hb) (ENNReal.natCast_ne_top b)]
  refine iSup₂_mono fun ε _ => le_iInf₂ fun f 𝔟 => le_iInf fun sum_ne_zero_of_abs_lem => ?_
  obtain ⟨g, 𝔠, mvpoly_poly_val_iff_lem_2, le⟩ := h ε f 𝔟 sum_ne_zero_of_abs_lem
  refine iInf₂_le_of_le g 𝔠 (iInf_le_of_le mvpoly_poly_val_iff_lem_2 ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul a.cast_nonneg,
    ← ENNReal.ofReal_mul b.cast_nonneg]
  exact ENNReal.ofReal_le_ofReal le

theorem matrix_linear_le_lem_882 {x : ConvexMeasureNs1758 Λ M} {y : ConvexMeasureNs1758 Λ N}
    (h : ∀ ε f 𝔟, MatrixLinearExpansionNs Λ x.1 f 𝔟 ε → ∃ 𝔠, MatrixLinearExpansionNs Λ y.1 f 𝔠 ε ∧ 𝔠.matrix_linear_le_lem_12 ≤ 𝔟.matrix_linear_le_lem_12) : y.matrix_linear_le_lem_12 ≤ x.matrix_linear_le_lem_12 := by
  simpa using matrix_linear_le_lem_2414 one_ne_zero one_ne_zero fun ε f 𝔟 hb => (h ε f 𝔟 hb).elim fun 𝔠 hc =>
    ⟨f, 𝔠, hc.1, by simpa using div_le_div_of_nonneg_right hc.2 (Λ.Q f).coe_nonneg⟩

variable [Infinite K]

theorem convex_measure_le_of_cont_lem_8 {c c' : ConvexMeasureNs1758 Λ M → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hc : ∀ x y, c x - c y ≤ A * √(convexMeasureDef_34 x y)) (hc' : ∀ x y, c' x - c' y ≤ A' * √(convexMeasureDef_34 x y))
    (h : ∀ f 𝔟 h, c (ConvexMeasureNs1758.gen Λ f 𝔟 h) ≤ c' (ConvexMeasureNs1758.gen Λ f 𝔟 h)) (x : ConvexMeasureNs1758 Λ M) : c x ≤ c' x := by
  have lim : Tendsto (fun ε : ℝ => c' x + (A + A') * √ε) (𝓝[>] 0) (𝓝 (c' x)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  obtain ⟨f, 𝔟, hb⟩ := x.2 ε hε
  have sum_ne_zero_of_abs_lem : √(convexMeasureDef_34 x (ConvexMeasureNs1758.gen Λ f 𝔟 hb.1)) ≤ √ε := Real.sqrt_le_sqrt ((ConvexMeasureNs1758.convex_measure_iff_lem_326 ..).2 hb.2)
  have h₁ := (hc x _).trans (mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem hA)
  have h₂ := (hc' _ x).trans (mul_le_mul_of_nonneg_left (convex_measure_le_lem_2826 x _ ▸ sum_ne_zero_of_abs_lem) hA')
  linarith [h f 𝔟 hb.1]

theorem matrix_linear_eq_of_mono_lem_4 {F : ConvexMeasureNs1758 Λ M → ConvexMeasureNs1758 Λ N} (hF : Monotone F) (core_arithmetic_eq_lem_15176 : ∀ x, val (F x) = val x) {k : ℝ} (hk : 0 ≤ k)
    {s s' : OnePoint K} {z : M.F} {z' : N.F}
    (h : ∀ f 𝔟 h, ConvexMeasureNs1758.convex_measure_le_lem_46 s' z' (F (ConvexMeasureNs1758.gen Λ f 𝔟 h)) = k * 𝔟.convexMeasureDef_384 Λ f s z) (x : ConvexMeasureNs1758 Λ M) :
    ConvexMeasureNs1758.convex_measure_le_lem_46 s' z' (F x) = k * ConvexMeasureNs1758.convex_measure_le_lem_46 s z x := by
  have left : ∀ x y, ConvexMeasureNs1758.convex_measure_le_lem_46 s' z' (F x) - ConvexMeasureNs1758.convex_measure_le_lem_46 s' z' (F y) ≤ norm_integral_eq_of_measurable_lem z' * √(convexMeasureDef_34 x y) := fun x y =>
    (ConvexMeasureNs1758.matrix_linear_le_lem_660 ..).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (core_arithmetic_le_of_matrix_lem_52 hF core_arithmetic_eq_lem_15176 x y)) (convex_measure_eq_zero_lem_728 _))
  have right : ∀ x y : ConvexMeasureNs1758 Λ M, k * ConvexMeasureNs1758.convex_measure_le_lem_46 s z x - k * ConvexMeasureNs1758.convex_measure_le_lem_46 s z y ≤ k * norm_integral_eq_of_measurable_lem z * √(convexMeasureDef_34 x y) := fun x y => by
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ConvexMeasureNs1758.matrix_linear_le_lem_660 ..) hk
  have hz := mul_nonneg hk (convex_measure_eq_zero_lem_728 z)
  exact le_antisymm (convex_measure_le_of_cont_lem_8 (convex_measure_eq_zero_lem_728 _) hz left right (fun f 𝔟 hb => by rw [h, ConvexMeasureNs1758.convex_measure_eq_lem_1518]) x)
    (convex_measure_le_of_cont_lem_8 hz (convex_measure_eq_zero_lem_728 _) right left (fun f 𝔟 hb => by rw [h, ConvexMeasureNs1758.convex_measure_eq_lem_1518]) x)

section ConvexMeasureNs2184
variable (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N)

omit [Infinite K] in
theorem matrix_linear_le_lem_846 (A B : M.Sub Unit) : convexMeasureDef_34 (d.matrixLinearDef_1292 Unit A) (d.matrixLinearDef_1292 Unit B) ≤ convexMeasureDef_34 A B :=
  core_arithmetic_le_of_matrix_lem_52 (L' := N.Sub Unit) (d.matrixLinearDef_1292 Unit).monotone (d.matrix_linear_eq_lem_8036 Unit) A B

theorem tendsto_eq_lem_594 {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) (f : ℕ) :
    Tendsto (fun s => convexMeasureDef_34 ((𝔟.core_arithmetic_le_of_poly_lem_2 d).at Λ f s) (d.matrixLinearDef_1292 Unit (𝔟.at Λ f s))) cofinite (𝓝 0) :=
  (𝔟.tendsto_le_lem_58 d h).2.2.2.comp (Function.LeftInverse.injective (Λ.abs_eq_lem_736 f)).tendsto_cofinite

theorem tendsto_eq_lem_122 (x : ConvexMeasureNs1758 Λ M) :
    ∃ c : ConvexMeasureNs1758 Λ N, Tendsto (fun s => convexMeasureDef_34 (c.1 s) (d.matrixLinearDef_1292 Unit (x.1 s))) cofinite (𝓝 0) :=
  ConvexMeasureNs1758.mvpoly_poly_eq_zero_lem_108 fun ε hε => by
    obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
    refine ⟨ConvexMeasureNs1758.gen Λ f _ (𝔟.tendsto_le_lem_58 d hb.1).1, ?_⟩
    filter_upwards [(tendsto_eq_lem_594 (Λ := Λ) d hb.1 f).eventually_lt_const (half_pos hε)] with s hs
    have h₁ := convex_measure_eq_zero_lem_780 ((𝔟.core_arithmetic_le_of_poly_lem_2 d).at Λ f s) (d.matrixLinearDef_1292 Unit (𝔟.at Λ f s)) (d.matrixLinearDef_1292 Unit (x.1 s))
    have h₂ := matrix_linear_le_lem_846 d (𝔟.at Λ f s) (x.1 s)
    exact h₁.trans (by linarith [hb.2 s, convex_measure_le_lem_2826 (x.1 s) (𝔟.at Λ f s)])
end ConvexMeasureNs2184

section ArtinGaloisNs1996
variable {x y : ConvexMeasureNs1758 Λ M} {g g' : OnePoint K → M.Sub Unit}

theorem matrix_linear_le_of_tendsto_lem_4 (hx : Tendsto (fun s => convexMeasureDef_34 (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => convexMeasureDef_34 (y.1 s) (g' s)) cofinite (𝓝 0)) (h : ∀ s, g s ≤ g' s) : x ≤ y := by
  refine ConvexMeasureNs1758.core_arithmetic_le_of_tendsto_lem_10 (squeeze_zero (fun _ => convex_measure_le_lem_3808 _ _) (fun s => ?_) (by simpa using hx.add hy))
  linarith [convex_measure_le_lem_2974 (x.1 s) (g s) (y.1 s), convex_measure_le_lem_2076 (h s) (y.1 s), convex_measure_le_lem_906 (x.1 s) (g s),
    convex_measure_le_lem_906 (y.1 s) (g' s), convex_measure_le_lem_3808 (g s) (x.1 s), convex_measure_le_lem_3808 (y.1 s) (g' s)]

theorem schemes_curves_le_of_scheme_lem_102 (hx : Tendsto (fun s => convexMeasureDef_34 (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => convexMeasureDef_34 (y.1 s) (g s)) cofinite (𝓝 0)) : x = y :=
  (matrix_linear_le_of_tendsto_lem_4 hx hy fun _ => le_rfl).antisymm (matrix_linear_le_of_tendsto_lem_4 hy hx fun _ => le_rfl)

theorem matrix_linear_eq_of_tendsto_lem_16 (hx : Tendsto (fun s => convexMeasureDef_34 (x.1 s) (g s)) cofinite (𝓝 0)) {r : ℝ} (h : ∀ s, val (g s) = r) :
    val x = r :=
  sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hx fun s => by
    rw [← ConvexMeasureNs1758.core_arithmetic_eq_lem_11058 s x, ← h s]
    exact abs_le_lem_772 _ _))
end ArtinGaloisNs1996

end MatrixLinearHomNs
end ConvexMeasureNs2026
end PlacedTensorLiouville
