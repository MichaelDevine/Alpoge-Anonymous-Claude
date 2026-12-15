module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart60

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
    MatrixLinearExpansionNs Λ (M := N) (fun s => φ.app Unit (x s)) f (𝔟.hom φ) ε := by
  refine ⟨(𝔟.convex_measure_iff_lem_358 φ hφ).2.1.2 h.1, fun s => ?_⟩
  rw [matrix_linear_eq_lem_4724 φ hφ]
  exact (core_arithmetic_le_of_matrix_lem_52 (OrderHomClass.mono (φ.app Unit)) hφ _ _).trans (h.2 s)

theorem matrix_linear_eq_lem_4730 (𝔟 : MatrixLinearNs1896 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.hom φ).convexMeasureDef_384 Λ f s (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ z) = 𝔟.convexMeasureDef_384 Λ f s z := by
  have e : Λ.Q f • ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ z = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (Λ.Q f • z) := (FilteredRingGrading.convex_measure_eq_zero_lem_1044 _ _ _ _ _).symm
  simp only [MatrixLinearNs1896.convexMeasureDef_384, e]
  rw [MatrixLinearNs1896.convex_measure_eq_lem_1708 (by rw [det_ne_zero_lem_108]; exact one_ne_zero) 𝔟 φ hφ]
end Hom

section h_step_hyp_48266
variable [DecidableEq K]

theorem matrix_eq_lem_2592 (ψ : K →+* K) (γ : GL (Fin 2) K) (s : OnePoint K) :
    OnePoint.map ψ (γ • s) = Matrix.GeneralLinearGroup.map ψ γ • OnePoint.map ψ s :=
  OnePoint.map_smul ψ γ s

def mvpolyPolyDef_18 (Λ : ConvexMeasureNs412 K) (f : ℕ) (γ : GL (Fin 2) K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ

omit [DecidableEq K] in
private theorem convex_measure_eq_lem_2540 (f : ℕ) (s : OnePoint K) :
    Λ.matrix_linear_exists_of_poly_lem f s = OnePoint.map (((Λ.φ.symm : K →+* K) ^ f : K →+* K)) s := by
  rw [ConvexMeasureNs412.matrix_linear_exists_of_poly_lem, RingHom.coe_pow]; rfl

theorem matrix_linear_eq_lem_9202 (f : ℕ) (γ : GL (Fin 2) K) (s : OnePoint K) :
    Λ.matrix_linear_exists_of_poly_lem f (γ • s) = mvpolyPolyDef_18 Λ f γ • Λ.matrix_linear_exists_of_poly_lem f s := by
  rw [convex_measure_eq_lem_2540, convex_measure_eq_lem_2540]
  exact OnePoint.map_smul _ γ s

theorem matrix_linear_eq_lem_2672 (γ : GL (Fin 2) K) (𝔟 : MatrixLinearNs1896 M) (f : ℕ) (s : OnePoint K) :
    (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (mvpolyPolyDef_18 Λ f γ)).at Λ f s = 𝔟.at Λ f (γ • s) := by
  obtain ⟨c, hc, e⟩ := convex_measure_eq_lem_1706 (mvpolyPolyDef_18 Λ f γ) (Λ.matrix_linear_exists_of_poly_lem f s)
  simp only [MatrixLinearNs1896.at]
  rw [MatrixLinearNs1896.convex_measure_eq_lem_1338, e, MatrixLinearNs1896.convex_measure_le_lem_1786 _ _ hc, matrix_linear_eq_lem_9202]

theorem matrix_linear_eq_lem_6610 (γ : GL (Fin 2) K) {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : MatrixLinearNs1896 M} {ε : ℝ}
    (h : MatrixLinearExpansionNs Λ x f 𝔟 ε) : MatrixLinearExpansionNs Λ (fun s => x (γ • s)) f (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (mvpolyPolyDef_18 Λ f γ)) ε :=
  ⟨(𝔟.convex_measure_iff_lem_18 _).2.1.2 h.1, fun s => by rw [matrix_linear_eq_lem_2672]; exact h.2 _⟩

omit [DecidableEq K] in
theorem matrix_linear_eq_lem_2556 {r : Fin 2 → K} {s : OnePoint K} (h : r 0 * (IsConvexMeasureExistsPred2 s).1 + r 1 * (IsConvexMeasureExistsPred2 s).2 = 0) :
    ∃ a : K, r = a • matrixDef_26 s 0 := by
  induction s using OnePoint.rec
  · refine ⟨r 1, funext fun i => ?_⟩
    simp [IsConvexMeasureExistsPred2] at h
    fin_cases i <;> simp [matrixDef_26, h]
  · refine ⟨r 0, funext fun i => ?_⟩
    simp [IsConvexMeasureExistsPred2] at h
    fin_cases i <;> simp [matrixDef_26]
    linear_combination h

theorem matrix_linear_eq_lem_9314 (γ : GL (Fin 2) K) (𝔟 : MatrixLinearNs1896 M) (s : OnePoint K) (z : M.F) :
    (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).convex_measure_le_lem_46 (matrixDef_26 s) z = 𝔟.convex_measure_le_lem_46 (matrixDef_26 (γ • s)) z := by
  obtain ⟨c, -, e⟩ := convex_measure_eq_lem_1706 γ s
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e
  have z₀ := (matrix_linear_iff_lem_114 (γ • s) (γ • s)).2 rfl
  have hn : ∀ t : OnePoint K, (matrixDef_26 t).det ≠ 0 := fun t => by simp [det_ne_zero_lem_108]
  obtain ⟨a, ha⟩ := matrix_linear_eq_lem_2556 (r := (matrixDef_26 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0) (s := s) (by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination matrixDef_26 (γ • s) 0 0 * e.1 + matrixDef_26 (γ • s) 0 1 * e.2 + c * z₀)
  have hd : (matrixDef_26 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
    rw [Matrix.det_mul, det_ne_zero_lem_108, one_mul]; exact γ.det_ne_zero
  rw [← MatrixLinearNs1896.matrix_linear_eq_of_matrix_det_lem_120 (hn s) _ hd ha, MatrixLinearNs1896.convex_measure_eq_lem_2664 (hn _)]

theorem matrix_linear_eq_lem_4080 (γ : GL (Fin 2) K) (𝔟 : MatrixLinearNs1896 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (mvpolyPolyDef_18 Λ f γ)).convexMeasureDef_384 Λ f s z = 𝔟.convexMeasureDef_384 Λ f (γ • s) z := by
  simp only [MatrixLinearNs1896.convexMeasureDef_384]
  rw [matrix_linear_eq_lem_9314, matrix_linear_eq_lem_9202]
end h_step_hyp_48266

theorem matrix_linear_eq_lem_7602 (𝔟 : MatrixLinearNs1896 M) (f : ℕ) (s : OnePoint K) : (𝔟.pull Λ).at Λ f s = 𝔟.at Λ f (Λ.up 1 s) := by
  simp only [MatrixLinearNs1896.at]
  rw [MatrixLinearNs1896.matrix_eq_lem_2380 _ _ _ (convex_measure_ne_zero_lem_80 _), ← ConvexMeasureNs412.matrix_linear_lt_lem_428, ConvexMeasureNs412.abs_eq_lem_1236]

theorem matrix_linear_lt_lem_32 (𝔟 : MatrixLinearNs1896 M) (f : ℕ) (s : OnePoint K) : 𝔟.at Λ (f + 1) s = 𝔟.at Λ f (Λ.matrix_linear_exists_of_poly_lem 1 s) := by
  rcases s with _ | a <;> rfl

theorem zmod_eq_lem_698 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : MatrixLinearNs1896 M} {ε : ℝ} (h : MatrixLinearExpansionNs Λ x f 𝔟 ε) :
    MatrixLinearExpansionNs Λ (fun s => x (Λ.up 1 s)) f (𝔟.pull Λ) ε :=
  ⟨(𝔟.combinatorics_graph_eq_lem_660 Λ).2.1.2 h.1, fun s => by rw [matrix_linear_eq_lem_7602]; exact h.2 _⟩

theorem core_arithmetic_prop_lem_3970 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : MatrixLinearNs1896 M} {ε : ℝ} (h : MatrixLinearExpansionNs Λ x f 𝔟 ε) :
    MatrixLinearExpansionNs Λ (fun s => x (Λ.matrix_linear_exists_of_poly_lem 1 s)) (f + 1) 𝔟 ε :=
  ⟨h.1, fun s => by rw [matrix_linear_lt_lem_32]; exact h.2 _⟩

theorem core_arithmetic_eq_lem_19176 (𝔟 : MatrixLinearNs1896 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).convexMeasureDef_384 Λ f s ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.convexMeasureDef_384 Λ f (Λ.up 1 s) z := by
  simp only [MatrixLinearNs1896.convexMeasureDef_384]
  rw [smul_comm (Λ.Q f) (Λ.q : ℝ≥0) z, MatrixLinearNs1896.matrix_linear_eq_lem_13182, ← ConvexMeasureNs412.abs_eq_lem_1236, mul_div_assoc]

theorem matrix_linear_ne_zero_lem_368 (D : ℝ) (f : ℕ) : Λ.q * (D / Λ.Q (f + 1)) = D / Λ.Q f := by
  have hq : (0 : ℝ) < Λ.q := by exact_mod_cast Λ.q_pos
  simp only [ConvexMeasureNs412.Q, pow_succ, Nat.cast_mul, Nat.cast_pow, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]
  field_simp

theorem matrix_linear_le_lem_2414 {x : ConvexMeasureNs1758 Λ M} {y : ConvexMeasureNs1758 Λ N} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ ε f 𝔟, MatrixLinearExpansionNs Λ x.1 f 𝔟 ε → ∃ g 𝔠, MatrixLinearExpansionNs Λ y.1 g 𝔠 ε ∧ a * (𝔠.matrix_linear_le_lem_12 / Λ.Q g) ≤ b * (𝔟.matrix_linear_le_lem_12 / Λ.Q f)) :
    a * y.matrix_linear_le_lem_12 ≤ b * x.matrix_linear_le_lem_12 := by
  have hb' : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb
  unfold ConvexMeasureNs1758.matrix_linear_le_lem_12
  simp only [ENNReal.mul_iSup]
  refine iSup₂_le fun ε hε => le_iSup₂_of_le ε hε ?_
  simp only [ENNReal.mul_iInf_of_ne hb' (ENNReal.natCast_ne_top b)]
  refine le_iInf fun f => le_iInf fun 𝔟 => le_iInf fun hx => ?_
  obtain ⟨g, 𝔠, hy, hle⟩ := h ε f 𝔟 hx
  refine (mul_le_mul' le_rfl ((iInf₂_le g 𝔠).trans (iInf_le _ hy))).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast b, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hle

theorem matrix_linear_le_lem_882 {x : ConvexMeasureNs1758 Λ M} {y : ConvexMeasureNs1758 Λ N}
    (h : ∀ ε f 𝔟, MatrixLinearExpansionNs Λ x.1 f 𝔟 ε → ∃ 𝔠, MatrixLinearExpansionNs Λ y.1 f 𝔠 ε ∧ 𝔠.matrix_linear_le_lem_12 ≤ 𝔟.matrix_linear_le_lem_12) : y.matrix_linear_le_lem_12 ≤ x.matrix_linear_le_lem_12 := by
  simpa using matrix_linear_le_lem_2414 (a := 1) (b := 1) one_ne_zero one_ne_zero fun ε f 𝔟 hx =>
    let ⟨𝔠, hy, hle⟩ := h ε f 𝔟 hx
    ⟨f, 𝔠, hy, by simpa using div_le_div_of_nonneg_right hle (Λ.Q f).2⟩

variable [Infinite K]

theorem convex_measure_le_of_cont_lem_8 {c c' : ConvexMeasureNs1758 Λ M → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hc : ∀ x y, c x - c y ≤ A * √(convexMeasureDef_34 x y)) (hc' : ∀ x y, c' x - c' y ≤ A' * √(convexMeasureDef_34 x y))
    (h : ∀ f 𝔟 h, c (ConvexMeasureNs1758.gen Λ f 𝔟 h) ≤ c' (ConvexMeasureNs1758.gen Λ f 𝔟 h)) (x : ConvexMeasureNs1758 Λ M) : c x ≤ c' x := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hB : 0 < A + A' + 1 := by positivity
  obtain ⟨f, 𝔞, -, ha, -, hx, -⟩ := ConvexMeasureNs1758.convex_measure_exists_lem_326 x x (pow_pos (div_pos hε hB) 2)
  have hr := (Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq (div_pos hε hB).le)
  have h₂ := hc' (ConvexMeasureNs1758.gen Λ f 𝔞 ha) x
  rw [convex_measure_le_lem_2826] at h₂
  have h₄ : (A + A') * (ε / (A + A' + 1)) ≤ ε := by
    rw [mul_div_assoc']; exact (div_le_iff₀ hB).2 (by nlinarith)
  nlinarith [hc x (ConvexMeasureNs1758.gen Λ f 𝔞 ha), h f 𝔞 ha, mul_le_mul_of_nonneg_left hr hA,
    mul_le_mul_of_nonneg_left hr hA']

theorem matrix_linear_eq_of_mono_lem_4 {F : ConvexMeasureNs1758 Λ M → ConvexMeasureNs1758 Λ N} (hF : Monotone F) (core_arithmetic_eq_lem_15176 : ∀ x, val (F x) = val x) {k : ℝ} (hk : 0 ≤ k)
    {s s' : OnePoint K} {z : M.F} {z' : N.F}
    (h : ∀ f 𝔟 h, ConvexMeasureNs1758.convex_measure_le_lem_46 s' z' (F (ConvexMeasureNs1758.gen Λ f 𝔟 h)) = k * 𝔟.convexMeasureDef_384 Λ f s z) (x : ConvexMeasureNs1758 Λ M) :
    ConvexMeasureNs1758.convex_measure_le_lem_46 s' z' (F x) = k * ConvexMeasureNs1758.convex_measure_le_lem_46 s z x := by
  have l₁ : ∀ x y, ConvexMeasureNs1758.convex_measure_le_lem_46 s' z' (F x) - ConvexMeasureNs1758.convex_measure_le_lem_46 s' z' (F y) ≤ norm_integral_eq_of_measurable_lem z' * √(convexMeasureDef_34 x y) := fun x y =>
    (ConvexMeasureNs1758.matrix_linear_le_lem_660 s' z' _ _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (core_arithmetic_le_of_matrix_lem_52 hF core_arithmetic_eq_lem_15176 x y)) (convex_measure_eq_zero_lem_728 _))
  have l₂ : ∀ x y : ConvexMeasureNs1758 Λ M, k * ConvexMeasureNs1758.convex_measure_le_lem_46 s z x - k * ConvexMeasureNs1758.convex_measure_le_lem_46 s z y ≤ k * norm_integral_eq_of_measurable_lem z * √(convexMeasureDef_34 x y) := fun x y => by
    rw [← mul_sub, mul_assoc]; exact mul_le_mul_of_nonneg_left (ConvexMeasureNs1758.matrix_linear_le_lem_660 s z x y) hk
  have e : ∀ f 𝔟 h, ConvexMeasureNs1758.convex_measure_le_lem_46 s' z' (F (ConvexMeasureNs1758.gen Λ f 𝔟 h)) = k * ConvexMeasureNs1758.convex_measure_le_lem_46 s z (ConvexMeasureNs1758.gen Λ f 𝔟 h) := fun f 𝔟 h' => by
    rw [h, ConvexMeasureNs1758.convex_measure_eq_lem_1518]
  have n₁ := convex_measure_eq_zero_lem_728 z'
  have n₂ := mul_nonneg hk (convex_measure_eq_zero_lem_728 z)
  exact le_antisymm (convex_measure_le_of_cont_lem_8 n₁ n₂ l₁ l₂ (fun f 𝔟 h' => (e f 𝔟 h').le) x)
    (convex_measure_le_of_cont_lem_8 n₂ n₁ l₂ l₁ (fun f 𝔟 h' => (e f 𝔟 h').ge) x)

section ConvexMeasureNs2184
variable (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N)

omit [Infinite K] in
theorem matrix_linear_le_lem_846 (A B : M.Sub Unit) : convexMeasureDef_34 (d.matrixLinearDef_1292 Unit A) (d.matrixLinearDef_1292 Unit B) ≤ convexMeasureDef_34 A B :=
  core_arithmetic_le_of_matrix_lem_52 (d.matrixLinearDef_1292 Unit).monotone (d.matrix_linear_eq_lem_8036 Unit) A B

omit [Infinite K] in
private theorem inj_eq_lem_326 (f : ℕ) : Function.Injective (Λ.matrix_linear_exists_of_poly_lem f) :=
  Option.map_injective (Λ.φ.symm.injective.iterate f)

theorem tendsto_eq_lem_594 {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) (f : ℕ) :
    Tendsto (fun s => convexMeasureDef_34 ((𝔟.core_arithmetic_le_of_poly_lem_2 d).at Λ f s) (d.matrixLinearDef_1292 Unit (𝔟.at Λ f s))) cofinite (𝓝 0) :=
  (𝔟.tendsto_le_lem_58 d h).2.2.2.comp (inj_eq_lem_326 f).tendsto_cofinite

theorem tendsto_eq_lem_122 (x : ConvexMeasureNs1758 Λ M) :
    ∃ c : ConvexMeasureNs1758 Λ N, Tendsto (fun s => convexMeasureDef_34 (c.1 s) (d.matrixLinearDef_1292 Unit (x.1 s))) cofinite (𝓝 0) := by
  refine ConvexMeasureNs1758.mvpoly_poly_eq_zero_lem_108 fun ε hε => ?_
  obtain ⟨f, 𝔟, hn⟩ := x.2 (ε / 2) (half_pos hε)
  refine ⟨ConvexMeasureNs1758.gen Λ f (𝔟.core_arithmetic_le_of_poly_lem_2 d) (𝔟.tendsto_le_lem_58 d hn.1).1, ?_⟩
  filter_upwards [(tendsto_order.1 (tendsto_eq_lem_594 (Λ := Λ) d hn.1 f)).2 _ (half_pos hε)] with s hs
  have h₁ := matrix_linear_le_lem_846 d (𝔟.at Λ f s) (x.1 s)
  have h₂ := hn.2 s
  rw [convex_measure_le_lem_2826] at h₂
  calc convexMeasureDef_34 ((𝔟.core_arithmetic_le_of_poly_lem_2 d).at Λ f s) (d.matrixLinearDef_1292 Unit (x.1 s)) ≤ _ := convex_measure_eq_zero_lem_780 _ (d.matrixLinearDef_1292 Unit (𝔟.at Λ f s)) _
    _ ≤ ε := by linarith
end ConvexMeasureNs2184

section ArtinGaloisNs1996
variable {x y : ConvexMeasureNs1758 Λ M} {g g' : OnePoint K → M.Sub Unit}

theorem matrix_linear_le_of_tendsto_lem_4 (hx : Tendsto (fun s => convexMeasureDef_34 (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => convexMeasureDef_34 (y.1 s) (g' s)) cofinite (𝓝 0)) (h : ∀ s, g s ≤ g' s) : x ≤ y := by
  have t : Tendsto (fun s => convexMeasureDef_34 (x.1 s) (g s) + convexMeasureDef_34 (y.1 s) (g' s)) cofinite (𝓝 0) := by
    simpa using hx.add hy
  refine ConvexMeasureNs1758.core_arithmetic_le_of_tendsto_lem_10 (squeeze_zero (fun s => convex_measure_le_lem_3808 _ _) (fun s => ?_) t)
  show _ ≤ convexMeasureDef_34 (x.1 s) (g s) + convexMeasureDef_34 (y.1 s) (g' s)
  linarith [convex_measure_le_lem_2974 (x.1 s) (g s) (y.1 s), convex_measure_le_lem_2974 (g s) (g' s) (y.1 s), convex_measure_eq_zero_lem_766 (h s),
    convex_measure_le_lem_906 (x.1 s) (g s), convex_measure_le_lem_3808 (g s) (x.1 s), convex_measure_le_lem_906 (y.1 s) (g' s), convex_measure_le_lem_3808 (y.1 s) (g' s)]

theorem schemes_curves_le_of_scheme_lem_102 (hx : Tendsto (fun s => convexMeasureDef_34 (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => convexMeasureDef_34 (y.1 s) (g s)) cofinite (𝓝 0)) : x = y :=
  le_antisymm (matrix_linear_le_of_tendsto_lem_4 hx hy fun _ => le_rfl) (matrix_linear_le_of_tendsto_lem_4 hy hx fun _ => le_rfl)

theorem matrix_linear_eq_of_tendsto_lem_16 (hx : Tendsto (fun s => convexMeasureDef_34 (x.1 s) (g s)) cofinite (𝓝 0)) {r : ℝ} (h : ∀ s, val (g s) = r) :
    val x = r := by
  have : |val x - r| ≤ 0 := ge_of_tendsto' hx fun s => by
    rw [← ConvexMeasureNs1758.core_arithmetic_eq_lem_11058 s x, ← h s]; exact abs_le_lem_772 _ _
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
end ArtinGaloisNs1996

end MatrixLinearHomNs
end ConvexMeasureNs2026
end PlacedTensorLiouville
