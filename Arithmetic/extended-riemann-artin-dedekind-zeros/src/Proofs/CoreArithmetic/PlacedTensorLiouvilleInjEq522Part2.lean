module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExistsPart11
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart14

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace CoreArithmeticLevelNs2
open ConvexMeasureNs2062 ConvexMeasureNs1758
variable {K : Type} [Field K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

theorem inj_eq_lem_522 (Λ : ConvexMeasureNs412 K) (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  rw [ConvexMeasureNs412.Q, ConvexMeasureNs412.Q, pow_succ', Nat.cast_mul]

theorem det_ne_zero_lem_76 (Λ : ConvexMeasureNs412 K) (f : ℕ) : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.core_arithmetic_le_lem_6550 f)

theorem det_ne_zero_of_fin_place_matrix_lem (s : OnePoint K) : (matrixDef_26 s).det ≠ 0 := by
  rw [det_ne_zero_lem_108]; exact one_ne_zero

theorem core_arithmetic_ne_zero_lem_58 (𝔟 : MatrixLinearNs1896 M) (f : ℕ) : (𝔟.pull Λ).matrix_linear_le_lem_12 / Λ.Q (f + 1) = 𝔟.matrix_linear_le_lem_12 / Λ.Q f := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  rw [(𝔟.combinatorics_graph_eq_lem_660 Λ).2.2, inj_eq_lem_522, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq.ne']

theorem core_arithmetic_eq_lem_19176 (𝔟 : MatrixLinearNs1896 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).convexMeasureDef_384 Λ (f + 1) s z = 𝔟.convexMeasureDef_384 Λ f s z := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  rw [MatrixLinearNs1896.convexMeasureDef_384, MatrixLinearNs1896.convexMeasureDef_384, inj_eq_lem_522, mul_smul, MatrixLinearNs1896.matrix_linear_eq_lem_13182, Λ.abs_eq_lem_1388, NNReal.coe_mul,
    NNReal.coe_natCast, mul_div_mul_left _ _ hq.ne']

variable [Infinite K]

omit [Infinite K] in
private theorem core_arithmetic_eq_lem_11538 {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
    ENNReal.ofReal_toReal hb]

theorem convex_measure_prop_lem_20 {f g : ℕ} {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) (hfg : f ≤ g) : ∃ 𝔠 hc, gen Λ g 𝔠 hc = gen Λ f 𝔟 h ∧
    𝔠.matrix_linear_le_lem_12 / Λ.Q g = 𝔟.matrix_linear_le_lem_12 / Λ.Q f ∧ ∀ s z, 𝔠.convexMeasureDef_384 Λ g s z = 𝔟.convexMeasureDef_384 Λ f s z := by
  induction g, hfg using Nat.le_induction with
  | base => exact ⟨𝔟, h, rfl, rfl, fun _ _ => rfl⟩
  | succ g _ ih =>
    obtain ⟨𝔠, hc, e, d, c⟩ := ih
    exact ⟨𝔠.pull Λ, (𝔠.combinatorics_graph_eq_lem_660 Λ).2.1.2 hc, (inj_eq_lem_528 g hc).trans e, (core_arithmetic_ne_zero_lem_58 𝔠 g).trans d,
      fun s z => (core_arithmetic_eq_lem_19176 𝔠 g s z).trans (c s z)⟩

theorem abs_iff_lem_180 {x : ConvexMeasureNs1758 Λ M} {f : ℕ} {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) {ε : ℝ} :
    MatrixLinearExpansionNs Λ x.1 f 𝔟 ε ↔ convexMeasureDef_34 x (gen Λ f 𝔟 h) ≤ ε := by
  rw [ConvexMeasureNs1758.convex_measure_iff_lem_326]; exact and_iff_right h

theorem core_arithmetic_eq_lem_2462 (S : M.Sub Unit) : IsAbelianHeightsLePred24 Λ S = gen Λ 0 (MatrixLinearNs1896.const S) (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 S).1 :=
    ConvexMeasureNs1758.ext fun _ => (MatrixLinearNs1896.convex_measure_eq_lem_1444 S _).symm

def coreArithmeticDef_492 (x : ConvexMeasureNs1758 Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : MatrixLinearNs1896 M) (_ : MatrixLinearExpansionNs Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.matrix_linear_le_lem_12 / Λ.Q f)

omit [Infinite K] in
theorem finrank_lt_lem_72 (x : ConvexMeasureNs1758 Λ M) : matrix_linear_le_lem_12 x = ⨆ ε ∈ Set.Ioi (0 : ℝ), coreArithmeticDef_492 x ε := rfl

theorem core_arithmetic_le_lem_6182 {x : ConvexMeasureNs1758 Λ M} {f : ℕ} {𝔟 : MatrixLinearNs1896 M} {h : 𝔟.ConvexMeasureNs128} {ε : ℝ} (sum_ne_zero_of_abs_lem : convexMeasureDef_34 x (gen Λ f 𝔟 h) ≤ ε) :
    coreArithmeticDef_492 x ε ≤ ENNReal.ofReal (𝔟.matrix_linear_le_lem_12 / Λ.Q f) := by
  unfold coreArithmeticDef_492; exact iInf₂_le_of_le f 𝔟 (iInf_le_of_le ((abs_iff_lem_180 h).2 sum_ne_zero_of_abs_lem) le_rfl)

theorem core_arithmetic_le_lem_900 (f : ℕ) (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) : matrix_linear_le_lem_12 (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.matrix_linear_le_lem_12 / Λ.Q f) := by
  rw [finrank_lt_lem_72]; exact iSup₂_le fun ε hε => core_arithmetic_le_lem_6182 ((convex_measure_eq_zero_lem_548 _).le.trans (le_of_lt hε))

theorem polynomial_rings_prop_of_mvpoly_poly_lem_470 (x : ConvexMeasureNs1758 Λ M) (hx : matrix_linear_le_lem_12 x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, convexMeasureDef_34 x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.matrix_linear_le_lem_12 / Λ.Q g ≤ (matrix_linear_le_lem_12 x).toReal + ε := by
  have le : coreArithmeticDef_492 x ε ≤ matrix_linear_le_lem_12 x := by rw [finrank_lt_lem_72]; exact le_iSup₂_of_le ε hε le_rfl
  have lt : coreArithmeticDef_492 x ε < ENNReal.ofReal ((matrix_linear_le_lem_12 x).toReal + ε) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal hx]
    exact le.trans_lt (ENNReal.lt_add_right hx (ENNReal.ofReal_pos.2 hε).ne')
  simp only [coreArithmeticDef_492, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, n, lt⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, d, -⟩ := convex_measure_prop_lem_20 n.1 hg
  refine ⟨𝔠, hc, ?_, ?_⟩
  · rw [e]; exact (abs_iff_lem_180 n.1).1 n
  · rw [d]
    exact ((ENNReal.ofReal_lt_ofReal_iff
      (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε)).1 lt).le

theorem core_arithmetic_le_lem_3596 {x : ConvexMeasureNs1758 Λ M} {c : ℝ}
    (h : ∀ ε > 0, ∃ f 𝔟 hb, convexMeasureDef_34 x (gen Λ f 𝔟 hb) ≤ ε ∧ 𝔟.matrix_linear_le_lem_12 / Λ.Q f ≤ c + ε) : matrix_linear_le_lem_12 x ≤ ENNReal.ofReal c := by
  rw [finrank_lt_lem_72]
  refine iSup₂_le fun ε hε => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔟, hb, n, d⟩ := h (min ε δ) (lt_min hε (NNReal.coe_pos.2 hδ))
  calc coreArithmeticDef_492 x ε ≤ ENNReal.ofReal (𝔟.matrix_linear_le_lem_12 / Λ.Q f) := core_arithmetic_le_lem_6182 (n.trans (min_le_left _ _))
  _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε (δ : ℝ)])
  _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem core_arithmetic_le_of_tendsto_lem_14 (x : ℕ → ConvexMeasureNs1758 Λ M) (y : ConvexMeasureNs1758 Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => convexMeasureDef_34 (x i) y) atTop (𝓝 0))
    (hc : ∀ i, matrix_linear_le_lem_12 (x i) ≤ c) : matrix_linear_le_lem_12 y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  rw [← ENNReal.ofReal_toReal hc']
  refine core_arithmetic_le_lem_3596 fun ε hε => ?_
  obtain ⟨i, hi⟩ := (h.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨f, 𝔟, hb, n, d⟩ :=
    (polynomial_rings_prop_of_mvpoly_poly_lem_470 (x i) (ne_top_of_le_ne_top hc' (hc i)) (half_pos hε)).exists
  refine ⟨f, 𝔟, hb, ?_, d.trans ?_⟩
  · linarith [convex_measure_eq_zero_lem_780 y (x i) (gen Λ f 𝔟 hb), convex_measure_le_lem_2826 y (x i)]
  · linarith [ENNReal.toReal_mono hc' (hc i)]

theorem core_arithmetic_le_lem_3808 {u v : ConvexMeasureNs1758 Λ M} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε > 0, ∃ f 𝔞 𝔟 ha hb, convexMeasureDef_34 u (gen Λ f 𝔞 ha) ≤ ε ∧ convexMeasureDef_34 v (gen Λ f 𝔟 hb) ≤ ε ∧
      𝔞.matrix_linear_le_lem_12 / Λ.Q f + 𝔟.matrix_linear_le_lem_12 / Λ.Q f + r ≤ c + ε) : matrix_linear_le_lem_12 u + matrix_linear_le_lem_12 v + ENNReal.ofReal r ≤ ENNReal.ofReal c := by
  have key : ∀ ε ∈ Set.Ioi (0 : ℝ), ∀ δ ∈ Set.Ioi (0 : ℝ),
      coreArithmeticDef_492 u ε + ENNReal.ofReal r + coreArithmeticDef_492 v δ ≤ ENNReal.ofReal c := by
    intro ε hε δ hδ
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨f, 𝔞, 𝔟, ha, hb, nu, matrixDef_726, d⟩ := h _ (lt_min (lt_min hε hδ) (NNReal.coe_pos.2 hη))
    have a0 := div_nonneg 𝔞.tendsto_le_lem_40 (det_ne_zero_lem_76 Λ f).le
    have matrix_linear_eq_lem_4104 := div_nonneg 𝔟.tendsto_le_lem_40 (det_ne_zero_lem_76 Λ f).le
    calc _ ≤ ENNReal.ofReal (𝔞.matrix_linear_le_lem_12 / Λ.Q f) + ENNReal.ofReal r +
            ENNReal.ofReal (𝔟.matrix_linear_le_lem_12 / Λ.Q f) := by
          gcongr
          exacts [core_arithmetic_le_lem_6182 (nu.trans ((min_le_left _ _).trans (min_le_left _ _))),
            core_arithmetic_le_lem_6182 (matrixDef_726.trans ((min_le_left _ _).trans (min_le_right _ _)))]
    _ = ENNReal.ofReal (𝔞.matrix_linear_le_lem_12 / Λ.Q f + 𝔟.matrix_linear_le_lem_12 / Λ.Q f + r) := by
          rw [← ENNReal.ofReal_add a0 hr, ← ENNReal.ofReal_add (add_nonneg a0 hr) matrix_linear_eq_lem_4104,
            add_right_comm]
    _ ≤ ENNReal.ofReal (c + η) :=
        ENNReal.ofReal_le_ofReal (d.trans (by linarith [min_le_right (min ε δ) (η : ℝ)]))
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])
  rw [finrank_lt_lem_72, finrank_lt_lem_72, add_right_comm, ENNReal.biSup_add Set.nonempty_Ioi]
  exact ENNReal.biSup_add_biSup_le Set.nonempty_Ioi Set.nonempty_Ioi key

theorem core_arithmetic_le_lem_6370 {x y : ConvexMeasureNs1758 Λ M} {f : ℕ} {𝔞 𝔟 : MatrixLinearNs1896 M} {ha : 𝔞.ConvexMeasureNs128} {hb : 𝔟.ConvexMeasureNs128} {η : ℝ}
    (IsCombinatoricsGraphLePred60 : convexMeasureDef_34 x (gen Λ f 𝔞 ha) ≤ η) (ny : convexMeasureDef_34 y (gen Λ f 𝔟 hb) ≤ η) :
    convexMeasureDef_34 (x ⊔ y) (gen Λ f _ (ha.core_arithmetic_eq_lem_224 hb)) ≤ 2 * η ∧ convexMeasureDef_34 (x ⊓ y) (gen Λ f _ (ha.convex_measure_prop_lem_8 hb)) ≤ 2 * η := by
  rw [convex_measure_eq_lem_4150 f ha hb, convex_measure_eq_lem_492 f ha hb]
  have h1 : convexMeasureDef_34 (x ⊔ y) (gen Λ f 𝔞 ha ⊔ gen Λ f 𝔟 hb) + convexMeasureDef_34 (x ⊓ y) (gen Λ f 𝔞 ha ⊓ gen Λ f 𝔟 hb) ≤
      convexMeasureDef_34 x (gen Λ f 𝔞 ha) + convexMeasureDef_34 y (gen Λ f 𝔟 hb) := core_arithmetic_le_lem_3204 _ _ _ _
  have h2 : convexMeasureDef_34 x (gen Λ f 𝔞 ha) + convexMeasureDef_34 y (gen Λ f 𝔟 hb) ≤ 2 * η := by
    rw [two_mul]; exact add_le_add IsCombinatoricsGraphLePred60 ny
  exact ⟨(le_add_of_nonneg_right (convex_measure_le_lem_3026 _ _)).trans (h1.trans h2),
    (le_add_of_nonneg_left (convex_measure_le_lem_3026 _ _)).trans (h1.trans h2)⟩

theorem abs_le_lem_768 (x y : ConvexMeasureNs1758 Λ M) : matrix_linear_le_lem_12 (x ⊔ y) + matrix_linear_le_lem_12 (x ⊓ y) ≤ matrix_linear_le_lem_12 x + matrix_linear_le_lem_12 y := by
  rcases eq_or_ne (matrix_linear_le_lem_12 x) ∞ with hx | hx; · simp [hx]
  rcases eq_or_ne (matrix_linear_le_lem_12 y) ∞ with hy | hy; · simp [hy]
  suffices H : matrix_linear_le_lem_12 (x ⊔ y) + matrix_linear_le_lem_12 (x ⊓ y) + ENNReal.ofReal 0 ≤
      ENNReal.ofReal ((matrix_linear_le_lem_12 x).toReal + (matrix_linear_le_lem_12 y).toReal) by
    rwa [ENNReal.ofReal_zero, add_zero, core_arithmetic_eq_lem_11538 hx hy] at H
  refine core_arithmetic_le_lem_3808 le_rfl fun ε hε => ?_
  obtain ⟨f, ⟨𝔞, ha, sum_le_lem_288, artin_galois_eq_lem_276⟩, 𝔟, hb, nb, cont_sum_eq_lem_2⟩ :=
    ((polynomial_rings_prop_of_mvpoly_poly_lem_470 x hx (half_pos hε)).and (polynomial_rings_prop_of_mvpoly_poly_lem_470 y hy (half_pos hε))).exists
  have hd : (𝔞.core_arithmetic_eq_lem_224 𝔟).matrix_linear_le_lem_12 + (𝔞.convex_measure_prop_lem_8 𝔟).matrix_linear_le_lem_12 ≤ 𝔞.matrix_linear_le_lem_12 + 𝔟.matrix_linear_le_lem_12 := by simpa using MatrixLinearNs1896.drop ha hb ∅
  have h1 := div_le_div_of_nonneg_right hd (det_ne_zero_lem_76 Λ f).le
  rw [add_div, add_div] at h1
  refine ⟨f, _, _, ha.core_arithmetic_eq_lem_224 hb, ha.convex_measure_prop_lem_8 hb, ?_, ?_, by linarith⟩
  · linarith [(core_arithmetic_le_lem_6370 sum_le_lem_288 nb).1]
  · linarith [(core_arithmetic_le_lem_6370 sum_le_lem_288 nb).2]

theorem convex_measure_le_lem_512 (x y : ConvexMeasureNs1758 Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) := by
  rw [← core_arithmetic_eq_lem_11058 s (x ⊓ y)]
  exact convex_measure_le_lem_2072 (le_inf ((inf_le_left : x ⊓ y ≤ x) s) ((inf_le_right : x ⊓ y ≤ y) s))

theorem drop (x y : ConvexMeasureNs1758 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M) (T : Finset (OnePoint K)) :
    matrix_linear_le_lem_12 (x ⊔ y) + matrix_linear_le_lem_12 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ matrix_linear_le_lem_12 x + matrix_linear_le_lem_12 y := by
  rcases eq_or_ne (matrix_linear_le_lem_12 x) ∞ with hx | hx; · simp [hx]
  rcases eq_or_ne (matrix_linear_le_lem_12 y) ∞ with hy | hy; · simp [hy]
  have abelianHeightsDef_526 : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) :=
    fun s _ => sub_nonneg.2 (convex_measure_le_lem_512 x y s)
  rw [← ENNReal.ofReal_sum_of_nonneg abelianHeightsDef_526, ← core_arithmetic_eq_lem_11538 hx hy]
  refine core_arithmetic_le_lem_3808 (Finset.sum_nonneg abelianHeightsDef_526) fun ε hε => ?_
  have hε' : (4 * (T.card : ℝ) + 2) * (ε / (4 * T.card + 2)) = ε :=
    mul_div_cancel₀ _ (by positivity)
  set δ := ε / (4 * (T.card : ℝ) + 2)
  have hδ : 0 < δ := by positivity
  have h2 : 2 * δ ≤ ε := by nlinarith [(Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)]
  obtain ⟨f, ⟨𝔞, ha, sum_le_lem_288, artin_galois_eq_lem_276⟩, 𝔟, hb, nb, cont_sum_eq_lem_2⟩ :=
    ((polynomial_rings_prop_of_mvpoly_poly_lem_470 x hx hδ).and (polynomial_rings_prop_of_mvpoly_poly_lem_470 y hy hδ)).exists
  have hj := core_arithmetic_le_lem_6370 sum_le_lem_288 nb
  have hs : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (ConvexMeasureNs826.matrixLinearDef_900 (𝔞.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) ⊓ 𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) - (𝔞.convex_measure_prop_lem_8 𝔟).artinGaloisDef_56) + 4 * δ := by
    intro s _
    have e1 := (ConvexMeasureNs1758.convex_measure_iff_lem_326 _ _ _).1 sum_le_lem_288 s
    have e2 := (ConvexMeasureNs1758.convex_measure_iff_lem_326 _ _ _).1 nb s
    change convexMeasureDef_34 (x.1 s) (𝔞.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 ((ConvexMeasureNs412.mvpoly_poly_eq_lem K).matrix_linear_exists_of_poly_lem f s))) ≤ δ at e1
    change convexMeasureDef_34 (y.1 s) (𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 ((ConvexMeasureNs412.mvpoly_poly_eq_lem K).matrix_linear_exists_of_poly_lem f s))) ≤ δ at e2
    rw [ConvexMeasureNs412.abs_eq_lem_814] at e1 e2
    have matrix_linear_eq_lem_9940 := core_arithmetic_le_lem_3204 (x.1 s) (𝔞.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) (y.1 s) (𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))
    have matrix_linear_eq_lem_662 := abs_le.1 (abs_le_lem_772 (x.1 s ⊓ y.1 s) (𝔞.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) ⊓ 𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)))
    have matrix_linear_eq_lem_8308 := abs_le.1 (abs_le_lem_772 (x ⊓ y) (gen (ConvexMeasureNs412.mvpoly_poly_eq_lem K) f _ (ha.convex_measure_prop_lem_8 hb)))
    have core_arithmetic_eq_lem_18972 := convex_measure_le_lem_3026 (x.1 s ⊔ y.1 s) (𝔞.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) ⊔ 𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))
    rw [convex_measure_eq_lem_2384] at matrix_linear_eq_lem_8308
    change _ ≤ val (𝔞.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) ⊓ 𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) - _ + _
    linarith [hj.2]
  have hsum := Finset.sum_le_sum hs
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hd := MatrixLinearNs1896.drop ha hb T
  simp only [ConvexMeasureNs412.convex_measure_eq_lem_7286, NNReal.coe_one, div_one] at artin_galois_eq_lem_276 cont_sum_eq_lem_2 ⊢
  exact ⟨f, _, _, ha.core_arithmetic_eq_lem_224 hb, ha.convex_measure_prop_lem_8 hb, hj.1.trans h2, hj.2.trans h2, by linarith⟩

end CoreArithmeticLevelNs2
end ConvexMeasureNs2026
end PlacedTensorLiouville
