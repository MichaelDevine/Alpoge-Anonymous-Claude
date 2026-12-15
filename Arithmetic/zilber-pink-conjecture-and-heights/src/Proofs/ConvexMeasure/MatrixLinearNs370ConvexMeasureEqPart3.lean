module
public import Proofs.ConvexMeasure.MatrixLinearNs370LogCardLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasure846Part2
import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs16SitesConvexMeasureSites
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureEventually
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart10
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart50

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable [Arithmetic2.ConvexMeasureNs16.ConvexMeasureSitesNs]
open CoreArithmeticNs3666 ConvexMeasureNs506
private theorem convex_measure_eq_lem_244 {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by unfold ex; omega
private theorem exp_lt_lem_30 (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by unfold ex; omega
private theorem combinatorics_graph_le_lem_722 (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
private theorem convex_measure_le_lem_2562 (s : Sc) (n C₀ k : ℕ) : s.ArtinGaloisStruct12 n C₀ ≤ s.matrix_linear_le_lem_4 n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)
private theorem convex_measure_eq_lem_6230 {s : Sc} {n C₀ p : ℕ} (h : CombinatoricsGraphNs s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / s.rho (2 * a)) = s.coreArithmeticDef_1504 a * s.lam := by
  have ht : 0 < s.t := by linarith [h.prop_fld_270]
  have := h.tendsto_eventually_lem_46
  rw [(h.convex_measure_le_lem_3906 _).2, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by unfold Sc.coreArithmeticDef_1504; positivity), Sc.coreArithmeticDef_1504, inv_pow]
  field_simp
  ring
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.Arithmetic2.ConvexMeasureNs16.zmod_lt_lem_32
    [Arithmetic2.ConvexMeasureNs16.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureNs16.AbelianHeightsNs314 (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureNs16.val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1) [W.IsDense] (T : TowerConstants W n s.lam s.IsConvexMeasureLePred)
    (j : ℕ), j < n → ∀ (δ : ℝ) (yo : (towerBound → ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1))) → W.M.F), PolynomialRingsNs1658 T j δ yo →
    ConvexMeasureNs2114 T s j δ (s.matrix_linear_le_lem_4 n C₀ (ex n j)) yo → ConvexMeasureNs742 T j (10 * δ + 1) (2 * s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_3576 n h₀,
    Arithmetic2.ConvexMeasureNs16.zmod_le_lem_88 n (by omega : 1 ≤ C₀)] with s num submoduleDef_50 p W _ T j hj δ yo hS hP
  have h := num p
  have hq := h.log_card_zmod_le_lem_6 (combinatorics_graph_le_lem_722 n j)
  have matrix_linear_exists_of_submodule_lem := fun (Y : towerBound → ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n j))) hY =>
    (submoduleDef_50 _ Y (by rw [exp_lt_lem_30 n j]; exact convex_measure_le_lem_2562 s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, submoduleDef_44, -⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1))) (Z := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', h_step_hyp_9118, h_step_hyp_53114⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1))) submoduleDef_44.1
    exact dist_nonneg.trans (hS.up E' E (matrix_linear_prop_of_lin_indep_zmod_lem_2 h_step_hyp_9118 submoduleDef_44 h_step_hyp_53114))
  refine ⟨fun X V hX hi hV => (convex_measure_le_of_abs_zmod_lem_4 h hj hq hS hP matrix_linear_exists_of_submodule_lem ?_ hX hi hV).trans (by linarith),
    fun X E hu => (convex_measure_le_of_zmod_lem_158 h hj hq hS hP matrix_linear_exists_of_submodule_lem ?_ hu).trans (by linarith)⟩
  · exact h.combinatorics_graph_le_lem_12 (by exact_mod_cast NeZero.pos _) (by rw [convex_measure_eq_lem_244 hj]; exact h.ratio _)
  · rw [exp_lt_lem_30 n j]
    exact_mod_cast h.convex_measure_le_lem_3118 _
theorem _root_.Arithmetic2.ConvexMeasureNs16.zmod_eventually_lem_8 (a' : ℕ)
    [Arithmetic2.ConvexMeasureNs16.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureNs16.AbelianHeightsNs314 (C₀ : ℝ)] (h_le_hyp_2918 : 6 * a' + 9 ≤ Arithmetic2.ConvexMeasureNs16.ConvexMeasureSitesNs.al) : ∃ r a : ℕ, r = 2 * a' + 2 ∧ a = 6 * a' + 8 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureNs16.val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1) [W.IsDense]
    (T : TowerConstants W n s.lam s.IsConvexMeasureLePred) (j : ℕ), j < n → ∀ (yo : (towerBound → ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1))) → W.M.F)
    (X : towerBound → ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1))) (X' : towerBound → ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1))),
    PolynomialRingsNs1658 T j (s.coreArithmeticDef_1504 a * s.lam) yo → ConvexMeasureNs742 T j (s.coreArithmeticDef_1504 a * s.lam) (2 * s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1)) yo →
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X X') →
    let v := absDef_484 X' (s.rho r • yo X ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 X')))
    norm_integral_eq_of_measurable_lem (absDef_564 v) ≤ s.coreArithmeticDef_1504 a * s.lam →
    ∃ yh, CoreArithmeticNs2922 T j (s.coreArithmeticDef_1504 a' * s.lam) yh ∧ ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 X') → dist v (yh E) ≤ s.coreArithmeticDef_1504 a' * s.lam) := by
  refine ⟨2 * (a' + 1), 2 * (a' + 1) + (2 * (2 * (a' + 1)) + 1) + 1, by omega, by omega, ?_⟩
  set r := 2 * (a' + 1) with hr
  filter_upwards [Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_3576 n h₀,
    Arithmetic2.ConvexMeasureNs16.zmod_le_lem_88 n (by omega : 1 ≤ C₀),
    Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_138 (r + (2 * r + 1) + 1) (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureNs16.convex_measure_lt_lem_288,
    Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_116 10 r (a' + 1) (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_116 30 (2 * r + 1) r (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_116 5 0 a' (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num))]
    with s num submoduleDef_50 one ⟨pos, anti, _⟩ lin convexMeasureDef_116 last p W _ T j hj yo X X' hS hP hu v core_arithmetic_eq_lem_15176
  clear h_le_hyp_2918
  have h := num p
  have hl := h.tendsto_eventually_lem_46
  have ht : 0 < s.t := by linarith [h.prop_fld_270]
  obtain ⟨E₀, h_step_hyp_30172, h_step_hyp_17668⟩ := (submoduleDef_50 _ X' (convex_measure_le_lem_2562 s n C₀ _) (convex_measure_iff_lem_102.1 hu).2.1).2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.convex_measure_le_lem_3906 r
  have e₁ : 10 * (s.rho r * (s.coreArithmeticDef_1504 (r + (2 * r + 1) + 1) * s.lam)) ≤ s.coreArithmeticDef_1504 (a' + 1) * s.lam := by
    have := anti (show a' + 1 + r + 1 ≤ r + (2 * r + 1) + 1 by omega)
    calc _ = 10 * s.t ^ r * s.coreArithmeticDef_1504 (r + (2 * r + 1) + 1) * s.lam := by rw [ρ₂]; ring
      _ ≤ 10 * s.t ^ r * s.coreArithmeticDef_1504 (a' + 1 + r + 1) * s.lam := by gcongr
      _ ≤ _ := by gcongr
  have e₂ : √(2 * (3 * s.rho r * s.lam * s.t) * (5 * (s.rho r * (s.coreArithmeticDef_1504 (r + (2 * r + 1) + 1) * s.lam)))) ≤
      s.coreArithmeticDef_1504 (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (pos _) hl).le, ?_⟩
    calc _ = 30 * s.t ^ (2 * r + 1) * s.coreArithmeticDef_1504 (r + (2 * r + 1) + 1) * s.lam ^ 2 := by rw [ρ₂]; ring
      _ ≤ s.coreArithmeticDef_1504 r * s.lam ^ 2 := by gcongr
      _ = _ := by rw [hr, Sc.coreArithmeticDef_1504, Sc.coreArithmeticDef_1504]; ring
  obtain ⟨yh, hM, hd⟩ := primeCardDef h hj (h.log_card_zmod_le_lem_6 (combinatorics_graph_le_lem_722 n j)) (h.convex_measure_le_lem_3118 _) (h.convex_measure_le_lem_326 _) ρ₁ one e₁ e₂
    (convex_measure_eq_lem_6230 h (a' + 1)).le hS hP hu h_step_hyp_30172 h_step_hyp_17668 core_arithmetic_eq_lem_15176
  have fin : 5 * (s.coreArithmeticDef_1504 (a' + 1) * s.lam) ≤ s.coreArithmeticDef_1504 a' * s.lam := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using last) hl.le
  exact ⟨yh, hM.mono fin, fun E hE => (hd E hE).trans fin⟩
theorem _root_.Arithmetic2.ConvexMeasureNs16.zmod_eventually_lem_6 (a' : ℕ)
    [Arithmetic2.ConvexMeasureNs16.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureNs16.AbelianHeightsNs314 (C₀ : ℝ)] (h_le_hyp_2918 : 2 * a' + 3 ≤ Arithmetic2.ConvexMeasureNs16.ConvexMeasureSitesNs.al) : ∃ r : ℕ, r = 2 * a' + 2 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureNs16.val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1) [W.IsDense]
    (T : TowerConstants W n s.lam s.IsConvexMeasureLePred) (j : ℕ), j < n → ∀ (X' : towerBound → ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1))) (V : towerBound → ℤ),
    MatrixLinearNs1134 X' → Indep X' V → ArtinGaloisNs1154 s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1))) →
    ∃ E₀, ConvexMeasureNs1482 s E₀ (core_arithmetic_iff_lem_206 X') ∧ ∀ E, ConvexMeasureNs1482 s E V →
      dist (absDef_484 V (s.rho r • T.q j E₀ ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 X' V))) (s.idealNormIdealDiscrDef_2 • T.G (j + 1) E) ≤ s.coreArithmeticDef_1504 a' * s.lam) := by
  refine ⟨2 * (a' + 1), by omega, ?_⟩
  filter_upwards [Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_3576 n h₀,
    Arithmetic2.ConvexMeasureNs16.zmod_le_lem_88 n (by omega : 1 ≤ C₀),
    Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_138 (a' + 1) (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_116 4 0 a' (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_3816 1 (2 * (a' + 1)) (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_54 (by intro _ _; omega))] with s num submoduleDef_50 one last hρ p W _ T j hj X' V hX hi hV hm
  clear h_le_hyp_2918
  have h := num p
  obtain ⟨X₀, h_step_hyp_52420, h_step_hyp_90⟩ := (submoduleDef_50 _ X' (convex_measure_le_lem_2562 s n C₀ _) hX).2 p
  obtain ⟨L₀, h_step_hyp_59308, h_step_hyp_5094⟩ := hV.2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.convex_measure_le_lem_3906 (2 * (a' + 1))
  have hP0 : (0 : ℝ) ≤ ((p.1 : ℕ) : ℝ) ^ n := by positivity
  have hle : (p.1 : ℕ) ^ n ≤ s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1) := by
    exact_mod_cast (by linarith [h.convex_measure_le_lem_326 (ex n (j + 1)), h.convex_measure_le_lem_4378] :
      ((p.1 : ℕ) : ℝ) ^ n ≤ s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1))
  have matrix_linear_iff_lem_194 : (s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1)) : ℝ) / s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 := by
    refine h.combinatorics_graph_le_lem_12 (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.ratio _))
    have : 0 < s.J := by linarith [h.combinatorics_graph_le_lem_480]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1)))]
  obtain ⟨E₀, h_step_hyp_40588, hd⟩ := zmod_exists_lem_60 h (T := T) hj (h.log_le_fld_42 _ (combinatorics_graph_le_lem_722 n (j + 1))) (h.convex_measure_le_lem_3118 _) hle ρ₁
    (by rw [ρ₂]; linarith) hX hi hm matrix_linear_iff_lem_194 h_step_hyp_52420 h_step_hyp_90 h_step_hyp_59308 h_step_hyp_5094
  refine ⟨E₀, h_step_hyp_40588, fun E hE => (hd E hE).trans ?_⟩
  have := mul_le_mul_of_nonneg_right last h.tendsto_eventually_lem_46.le
  simp only [pow_zero, mul_one, add_zero] at this
  rw [convex_measure_eq_lem_6230 h]
  linarith
theorem _root_.Arithmetic2.ConvexMeasureNs16.zmod_prop_lem_46 (c : ℕ)
    [Arithmetic2.ConvexMeasureNs16.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureNs16.AbelianHeightsNs314 (C₀ : ℝ)] (h_le_hyp_4588 : 4 * c + 5 ≤ Arithmetic2.ConvexMeasureNs16.ConvexMeasureSitesNs.be) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureNs16.val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1) [W.IsDense]
    (x x' : (towerBound → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : towerBound → ℤ) (Q : ℤ) (E' : towerBound → ZMod ((p.1 : ℕ) ^ n)),
    ConvexMeasureStruct116 x → ConvexMeasureStruct116 x' → Le x (IsMvpolyPolyIdealEqZeroPred12 W) → Le x' (IsMvpolyPolyIdealEqZeroPred12 W) → Loc X → Loc Y → ArtinGaloisNs1154 s n C₀ (fun ω => X ω + Q * Y ω) →
    MatrixLinearNs1134 E' → Indep E' (fun ω => X ω + Q * Y ω) → card_abs_prod_le_lem (fun ω => E' ω ≠ matrixLinearDef_666 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) ∧ card_abs_prod_le_lem (fun ω => E₁ ω ≠ matrixLinearDef_666 _ X ω ∨ E₂ ω ≠ matrixLinearDef_666 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, ConvexMeasureNs1482 s E (fun ω => X ω + Q * Y ω) →
        dist (absDef_484 (fun ω => X ω + Q * Y ω) (x (mvpolyPolyDef_42 E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.convexMeasureDef_126 c := by
  filter_upwards [Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_3576 n h₀,
    Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_58 (c + 1) (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_106 8 0 c (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_46 1 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ submoduleDef_50 h_step_hyp_9118 hi h_step_hyp_42814
  clear h_le_hyp_4588
  obtain ⟨L₀, h_step_hyp_59308, h_step_hyp_5094⟩ := submoduleDef_50.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := matrixDef_316 (num p) hx hx' le h_step_hyp_59308 h_step_hyp_5094 h_step_hyp_9118 hi h_step_hyp_42814
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (sqrt_le_lem_72 s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end PlacedTensorLiouville.MatrixLinearNs370
