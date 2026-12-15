module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExistsPart5
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart4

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
  simp [ConvexMeasureNs412.Q, pow_succ']

theorem det_ne_zero_lem_76 (Λ : ConvexMeasureNs412 K) (f : ℕ) : (0 : ℝ) < Λ.Q f := Λ.core_arithmetic_le_lem_6550 f

theorem det_ne_zero_of_fin_place_matrix_lem (s : OnePoint K) : (matrixDef_26 s).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero

theorem core_arithmetic_ne_zero_lem_58 (𝔟 : MatrixLinearNs1896 M) (f : ℕ) : (𝔟.pull Λ).matrix_linear_le_lem_12 / Λ.Q (f + 1) = 𝔟.matrix_linear_le_lem_12 / Λ.Q f := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [(𝔟.combinatorics_graph_eq_lem_660 Λ).2.2, inj_eq_lem_522, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]

theorem core_arithmetic_eq_lem_19176 (𝔟 : MatrixLinearNs1896 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).convexMeasureDef_384 Λ (f + 1) s z = 𝔟.convexMeasureDef_384 Λ f s z := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [MatrixLinearNs1896.convexMeasureDef_384, MatrixLinearNs1896.convexMeasureDef_384, inj_eq_lem_522, mul_smul, MatrixLinearNs1896.matrix_linear_eq_lem_13182, ConvexMeasureNs412.abs_eq_lem_1388, NNReal.coe_mul, NNReal.coe_natCast,
    mul_div_mul_left _ _ hq]

variable [Infinite K]

theorem convex_measure_prop_lem_20 {f g : ℕ} {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) (hfg : f ≤ g) : ∃ 𝔠 hc, gen Λ g 𝔠 hc = gen Λ f 𝔟 h ∧
    𝔠.matrix_linear_le_lem_12 / Λ.Q g = 𝔟.matrix_linear_le_lem_12 / Λ.Q f ∧ ∀ s z, 𝔠.convexMeasureDef_384 Λ g s z = 𝔟.convexMeasureDef_384 Λ f s z := by
  induction hfg with
  | refl => exact ⟨𝔟, h, rfl, rfl, fun _ _ => rfl⟩
  | step _ ih =>
    obtain ⟨𝔠, hc, e, deg, con⟩ := ih
    exact ⟨𝔠.pull Λ, _, (inj_eq_lem_528 _ hc).trans e, (core_arithmetic_ne_zero_lem_58 𝔠 _).trans deg,
      fun s z => (core_arithmetic_eq_lem_19176 𝔠 _ s z).trans (con s z)⟩

theorem abs_iff_lem_180 {x : ConvexMeasureNs1758 Λ M} {f : ℕ} {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) {ε : ℝ} :
    MatrixLinearExpansionNs Λ x.1 f 𝔟 ε ↔ convexMeasureDef_34 x (gen Λ f 𝔟 h) ≤ ε :=
  (and_iff_right h).trans (convex_measure_iff_lem_326 x (gen Λ f 𝔟 h) ε).symm

theorem core_arithmetic_eq_lem_2462 (S : M.Sub Unit) : IsAbelianHeightsLePred24 Λ S = gen Λ 0 (MatrixLinearNs1896.const S) (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 S).1 :=
  ConvexMeasureNs1758.ext fun _ => (MatrixLinearNs1896.convex_measure_eq_lem_1444 S _).symm

def coreArithmeticDef_492 (x : ConvexMeasureNs1758 Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : MatrixLinearNs1896 M) (_ : MatrixLinearExpansionNs Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.matrix_linear_le_lem_12 / Λ.Q f)

omit [Infinite K] in
theorem finrank_lt_lem_72 (x : ConvexMeasureNs1758 Λ M) : matrix_linear_le_lem_12 x = ⨆ ε ∈ Set.Ioi (0 : ℝ), coreArithmeticDef_492 x ε := rfl

theorem core_arithmetic_le_lem_6182 {x : ConvexMeasureNs1758 Λ M} {f : ℕ} {𝔟 : MatrixLinearNs1896 M} {h : 𝔟.ConvexMeasureNs128} {ε : ℝ} (sum_ne_zero_of_abs_lem : convexMeasureDef_34 x (gen Λ f 𝔟 h) ≤ ε) :
    coreArithmeticDef_492 x ε ≤ ENNReal.ofReal (𝔟.matrix_linear_le_lem_12 / Λ.Q f) :=
  iInf_le_of_le f (iInf_le_of_le 𝔟 (iInf_le_of_le ((abs_iff_lem_180 h).2 sum_ne_zero_of_abs_lem) le_rfl))

theorem core_arithmetic_le_lem_900 (f : ℕ) (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) : matrix_linear_le_lem_12 (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.matrix_linear_le_lem_12 / Λ.Q f) :=
  iSup₂_le fun _ hε => core_arithmetic_le_lem_6182 (h := h) ((convex_measure_eq_zero_lem_548 _).trans_le hε.le)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_470 (x : ConvexMeasureNs1758 Λ M) (hx : matrix_linear_le_lem_12 x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, convexMeasureDef_34 x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.matrix_linear_le_lem_12 / Λ.Q g ≤ (matrix_linear_le_lem_12 x).toReal + ε := by
  have lt : coreArithmeticDef_492 x ε < ENNReal.ofReal ((matrix_linear_le_lem_12 x).toReal + ε) :=
    calc coreArithmeticDef_492 x ε ≤ matrix_linear_le_lem_12 x := le_iSup₂_of_le ε hε le_rfl
      _ = ENNReal.ofReal (matrix_linear_le_lem_12 x).toReal := (ENNReal.ofReal_toReal hx).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_of_pos_right _ hε)
  simp only [coreArithmeticDef_492, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, sum_ne_zero_of_abs_lem, deg⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, deg_tot_deg_le_lem_6, -⟩ := convex_measure_prop_lem_20 (Λ := Λ) sum_ne_zero_of_abs_lem.1 hg
  exact ⟨𝔠, hc, e ▸ (abs_iff_lem_180 sum_ne_zero_of_abs_lem.1).1 sum_ne_zero_of_abs_lem,
    deg_tot_deg_le_lem_6 ▸ ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 deg).le⟩

theorem core_arithmetic_le_lem_3596 {x : ConvexMeasureNs1758 Λ M} {c : ℝ}
    (h : ∀ ε > 0, ∃ f 𝔟 hb, convexMeasureDef_34 x (gen Λ f 𝔟 hb) ≤ ε ∧ 𝔟.matrix_linear_le_lem_12 / Λ.Q f ≤ c + ε) : matrix_linear_le_lem_12 x ≤ ENNReal.ofReal c := by
  refine iSup₂_le fun ε hε => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔟, hb, sum_ne_zero_of_abs_lem, deg⟩ := h (min ε δ) (lt_min hε hδ)
  calc coreArithmeticDef_492 x ε ≤ ENNReal.ofReal (𝔟.matrix_linear_le_lem_12 / Λ.Q f) := core_arithmetic_le_lem_6182 (sum_ne_zero_of_abs_lem.trans (min_le_left ..))
    _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem core_arithmetic_le_of_tendsto_lem_14 (x : ℕ → ConvexMeasureNs1758 Λ M) (y : ConvexMeasureNs1758 Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => convexMeasureDef_34 (x i) y) atTop (𝓝 0))
    (hc : ∀ i, matrix_linear_le_lem_12 (x i) ≤ c) : matrix_linear_le_lem_12 y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | fin
  · exact le_top
  refine (core_arithmetic_le_lem_3596 fun ε hε => ?_).trans_eq (ENNReal.ofReal_toReal fin)
  obtain ⟨i, hi⟩ := (h.eventually_lt_const (half_pos hε)).exists
  obtain ⟨f, 𝔟, hb, sum_ne_zero_of_abs_lem, deg⟩ := (polynomial_rings_prop_of_mvpoly_poly_lem_470 (x i) (ne_top_of_le_ne_top fin (hc i)) (half_pos hε)).exists
  refine ⟨f, 𝔟, hb, ?_, ?_⟩
  · linarith [convex_measure_eq_zero_lem_780 y (x i) (gen Λ f 𝔟 hb), convex_measure_le_lem_2826 y (x i)]
  · linarith [ENNReal.toReal_mono fin (hc i)]

theorem core_arithmetic_le_lem_3808 {u v : ConvexMeasureNs1758 Λ M} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε > 0, ∃ f 𝔞 𝔟 ha hb, convexMeasureDef_34 u (gen Λ f 𝔞 ha) ≤ ε ∧ convexMeasureDef_34 v (gen Λ f 𝔟 hb) ≤ ε ∧
      𝔞.matrix_linear_le_lem_12 / Λ.Q f + 𝔟.matrix_linear_le_lem_12 / Λ.Q f + r ≤ c + ε) : matrix_linear_le_lem_12 u + matrix_linear_le_lem_12 v + ENNReal.ofReal r ≤ ENNReal.ofReal c := by
  rw [finrank_lt_lem_72, finrank_lt_lem_72, add_assoc, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε hε => ?_
  rw [add_left_comm, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε' hε' => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb, nu, matrixDef_726, deg⟩ := h (min (min ε ε') δ) (lt_min (lt_min hε hε') hδ)
  have prop_fld_466 := div_nonneg 𝔞.tendsto_le_lem_40 (det_ne_zero_lem_76 Λ f).le
  have h_eq_hyp_258 := div_nonneg 𝔟.tendsto_le_lem_40 (det_ne_zero_lem_76 Λ f).le
  calc coreArithmeticDef_492 v ε' + (coreArithmeticDef_492 u ε + ENNReal.ofReal r)
      ≤ ENNReal.ofReal (𝔟.matrix_linear_le_lem_12 / Λ.Q f) + (ENNReal.ofReal (𝔞.matrix_linear_le_lem_12 / Λ.Q f) + ENNReal.ofReal r) :=
        add_le_add (core_arithmetic_le_lem_6182 (matrixDef_726.trans ((min_le_left ..).trans (min_le_right ..))))
          (add_le_add_left (core_arithmetic_le_lem_6182 (nu.trans ((min_le_left ..).trans (min_le_left ..)))) _)
    _ = ENNReal.ofReal (𝔟.matrix_linear_le_lem_12 / Λ.Q f + (𝔞.matrix_linear_le_lem_12 / Λ.Q f + r)) := by
        rw [ENNReal.ofReal_add h_eq_hyp_258 (add_nonneg prop_fld_466 hr), ENNReal.ofReal_add prop_fld_466 hr]
    _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right (min ε ε') δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem core_arithmetic_le_lem_6370 {x y : ConvexMeasureNs1758 Λ M} {f : ℕ} {𝔞 𝔟 : MatrixLinearNs1896 M} {ha : 𝔞.ConvexMeasureNs128} {hb : 𝔟.ConvexMeasureNs128} {η : ℝ}
    (IsCombinatoricsGraphLePred60 : convexMeasureDef_34 x (gen Λ f 𝔞 ha) ≤ η) (ny : convexMeasureDef_34 y (gen Λ f 𝔟 hb) ≤ η) :
    convexMeasureDef_34 (x ⊔ y) (gen Λ f _ (ha.core_arithmetic_eq_lem_224 hb)) ≤ 2 * η ∧ convexMeasureDef_34 (x ⊓ y) (gen Λ f _ (ha.convex_measure_prop_lem_8 hb)) ≤ 2 * η := by
  have := core_arithmetic_le_lem_3204 x (gen Λ f 𝔞 ha) y (gen Λ f 𝔟 hb)
  rw [← convex_measure_eq_lem_4150, ← convex_measure_eq_lem_492] at this
  constructor <;> linarith [convex_measure_le_lem_3026 (x ⊔ y) (gen Λ f _ (ha.core_arithmetic_eq_lem_224 hb)), convex_measure_le_lem_3026 (x ⊓ y) (gen Λ f _ (ha.convex_measure_prop_lem_8 hb))]

omit [Infinite K] in
private theorem core_arithmetic_eq_lem_11538 {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [← ENNReal.toReal_add ha hb, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ha, hb⟩)]

theorem abs_le_lem_768 (x y : ConvexMeasureNs1758 Λ M) : matrix_linear_le_lem_12 (x ⊔ y) + matrix_linear_le_lem_12 (x ⊓ y) ≤ matrix_linear_le_lem_12 x + matrix_linear_le_lem_12 y := by
  rcases eq_or_ne (matrix_linear_le_lem_12 x + matrix_linear_le_lem_12 y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  rw [← core_arithmetic_eq_lem_11538 hx hy, ← add_zero (matrix_linear_le_lem_12 (x ⊔ y) + _), ← ENNReal.ofReal_zero]
  refine core_arithmetic_le_lem_3808 le_rfl fun ε hε => ?_
  obtain ⟨f, ⟨𝔞, ha, IsCombinatoricsGraphLePred60, derivDef_58⟩, 𝔟, hb, ny, matrix_exists_lem_224⟩ :=
    ((polynomial_rings_prop_of_mvpoly_poly_lem_470 x hx (half_pos hε)).and (polynomial_rings_prop_of_mvpoly_poly_lem_470 y hy (half_pos hε))).exists
  obtain ⟨IsAbsExistsPred342, core_arithmetic_eq_lem_18448⟩ := core_arithmetic_le_lem_6370 IsCombinatoricsGraphLePred60 ny
  have drop := div_le_div_of_nonneg_right (MatrixLinearNs1896.drop ha hb ∅) (det_ne_zero_lem_76 Λ f).le
  rw [Finset.sum_empty, add_zero, add_div, add_div] at drop
  exact ⟨f, _, _, _, _, by linarith, by linarith, by linarith⟩

theorem convex_measure_le_lem_512 (x y : ConvexMeasureNs1758 Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) :=
  (core_arithmetic_eq_lem_11058 s _).ge.trans (convex_measure_le_lem_2072 ((ev s).monotone.map_inf_le x y))

theorem drop (x y : ConvexMeasureNs1758 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M) (T : Finset (OnePoint K)) :
    matrix_linear_le_lem_12 (x ⊔ y) + matrix_linear_le_lem_12 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ matrix_linear_le_lem_12 x + matrix_linear_le_lem_12 y := by
  rcases eq_or_ne (matrix_linear_le_lem_12 x + matrix_linear_le_lem_12 y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  have pos : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) := fun s _ => sub_nonneg.2 (convex_measure_le_lem_512 x y s)
  rw [← core_arithmetic_eq_lem_11538 hx hy, ← ENNReal.ofReal_sum_of_nonneg pos]
  refine core_arithmetic_le_lem_3808 (Finset.sum_nonneg pos) fun ε hε => ?_
  obtain ⟨η, hη, small⟩ : ∃ η > 0, 2 * η + T.card * (4 * η) = ε :=
    ⟨ε / (2 + T.card * 4), by positivity, by field_simp⟩
  have hT : 0 ≤ T.card * (4 * η) := by positivity
  obtain ⟨f, ⟨𝔞, ha, IsCombinatoricsGraphLePred60, derivDef_58⟩, 𝔟, hb, ny, matrix_exists_lem_224⟩ := ((polynomial_rings_prop_of_mvpoly_poly_lem_470 x hx hη).and (polynomial_rings_prop_of_mvpoly_poly_lem_470 y hy hη)).exists
  obtain ⟨IsAbsExistsPred342, core_arithmetic_eq_lem_18448⟩ := core_arithmetic_le_lem_6370 IsCombinatoricsGraphLePred60 ny
  have term : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔞.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) ⊓ 𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) - (𝔞.convex_measure_prop_lem_8 𝔟).artinGaloisDef_56) + 4 * η := fun s _ => by
    have h₁ := (convex_measure_iff_lem_326 ..).1 IsCombinatoricsGraphLePred60 s
    have h₂ := (convex_measure_iff_lem_326 ..).1 ny s
    simp only [gen, MatrixLinearNs1896.at, ConvexMeasureNs412.abs_eq_lem_814] at h₁ h₂
    have h₃ := core_arithmetic_le_lem_3204 (x.1 s) (𝔞.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) (y.1 s) (𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))
    have h₄ := (abs_le.1 (abs_le_lem_772 (x.1 s ⊓ y.1 s) (𝔞.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) ⊓ 𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)))).2
    have h₅ := (abs_le.1 ((abs_le_lem_772 _ _).trans core_arithmetic_eq_lem_18448)).1
    rw [convex_measure_eq_lem_2384] at h₅
    rw [← ConvexMeasureNs826.convex_measure_eq_lem_1920]
    linarith [convex_measure_le_lem_3026 (x.1 s ⊔ y.1 s) (𝔞.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) ⊔ 𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))]
  have sum := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at sum
  refine ⟨f, _, _, _, _, IsAbsExistsPred342.trans (by linarith), core_arithmetic_eq_lem_18448.trans (by linarith), ?_⟩
  simp only [ConvexMeasureNs412.convex_measure_eq_lem_7286, NNReal.coe_one, div_one] at derivDef_58 matrix_exists_lem_224 ⊢
  linarith [MatrixLinearNs1896.drop ha hb T]

end CoreArithmeticLevelNs2
end ConvexMeasureNs2026
end PlacedTensorLiouville
