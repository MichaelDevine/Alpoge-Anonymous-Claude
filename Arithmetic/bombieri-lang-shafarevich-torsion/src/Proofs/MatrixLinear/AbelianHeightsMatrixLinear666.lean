module
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic1820
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart20
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

private theorem matrix_linear_prop_lem_666 {M d : ℕ} {G F : combinatoricsGraphDef_64 g} (hG : G ∈ IsAbsMemPred30 g M)
    (Γ : MatrixLinearNs1210 g M) (hΓ : Γ.matrixLinearDef_40 G = F) (hF : WittSubspaceNs1122 d F) : WittSubspaceNs1122 d G := by
  obtain ⟨D, H, hH, rfl⟩ := matrix_linear_eq_lem_878 g M G hG
  set H' : ℕ → combinatoricsGraphDef_64 g := fun e => if e < D then H e else 0 with h_lt_hyp_1960
  have h_step_hyp_31326 : ∀ e, WittSubspaceNs1122 e (H' e) := fun e => by
    by_cases he : e < D
    · simpa [h_lt_hyp_1960, he] using (hH e).2
    · simpa [h_lt_hyp_1960, he] using matrix_linear_eq_lem_8462 (g := g) e
  have hsum : ∑ e ∈ Finset.range D, H e = ∑ e ∈ Finset.range (max D (d + 1)), H' e := by
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_left D (d + 1)),
      Finset.sum_eq_zero (s := Finset.Ico D _) fun e he => by
        simp [h_lt_hyp_1960, not_lt.2 (Finset.mem_Ico.1 he).1], add_zero]
    exact Finset.sum_congr rfl fun e he => by simp [h_lt_hyp_1960, Finset.mem_range.1 he]
  set K : ℕ → combinatoricsGraphDef_64 g := fun e => Γ.matrixLinearDef_40 (H' e) + (-1 : ℂ) • (if e = d then F else 0) with hK
  have hKf : ∀ e, WittSubspaceNs1122 e (K e) := fun e => by
    refine (Γ.matrix_linear_prop_lem_1490 (h_step_hyp_31326 e)).add (WittSubspaceNs1122.smul ?_ _)
    split_ifs with h
    · subst h
      exact hF
    · exact matrix_linear_eq_lem_8462 e
  have h_sum_mem_hyp_132 : ∑ e ∈ Finset.range (max D (d + 1)), K e = 0 := by
    have hd : d ∈ Finset.range (max D (d + 1)) := Finset.mem_range.2 (lt_max_of_lt_right (Nat.lt_succ_self d))
    simp only [hK, Finset.sum_add_distrib, ← map_sum, ← hsum, hΓ, neg_one_smul]
    rw [Finset.sum_neg_distrib, Finset.sum_ite_eq']
    simp [hd]
  have hK0 := matrix_linear_eq_zero_of_sum_lem_20 hKf h_sum_mem_hyp_132
  rw [hsum, Finset.sum_eq_single d]
  · exact h_step_hyp_31326 d
  · intro e he hed
    apply Γ.inj_eq_lem_470
    have h0 := hK0 e (Finset.mem_range.1 he)
    simpa [hK, hed] using h0
  · intro hd
    exact absurd (Finset.mem_range.2 (lt_max_of_lt_right (Nat.lt_succ_self d))) hd

private theorem matrix_linear_prop_lem_2040 {M d : ℕ} {G : combinatoricsGraphDef_64 g} (hG : G ∈ submoduleAbsDef_6 g M d) :
    WittSubspaceNs1122 d G := by
  induction hG using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => exact matrix_linear_eq_lem_8462 d
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.smul a

private theorem norm_le_lem_860 {M d : ℕ}
    (hb : ∀ F : combinatoricsGraphDef_64 g, F ∈ IsAbsMemPred30 g M → WittSubspaceNs1122 d F →
      ∃ C : ℝ, ∀ x : absDef_104 g, ‖F.1 x‖ ≤ C * ‖fun a => (matrixSumMatrixDef_10 M a).1 x‖ ^ d)
    {G : combinatoricsGraphDef_64 g} (hG : G ∈ submoduleAbsDef_6 g M d) :
    ∃ C : ℝ, ∀ x : absDef_104 g, ‖G.1 x‖ ≤ C * ‖fun a => (matrixSumMatrixDef_10 M a).1 x‖ ^ d := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact hb F hF.1 hF.2
  | zero => exact ⟨0, fun x => by
      rw [show (0 : combinatoricsGraphDef_64 g).1 x = 0 from rfl, norm_zero, zero_mul]⟩
  | add F G _ _ hF hG =>
    obtain ⟨C, hC⟩ := hF
    obtain ⟨D, hD⟩ := hG
    refine ⟨C + D, fun x => ?_⟩
    show ‖F.1 x + G.1 x‖ ≤ _
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC x) (hD x))
  | smul a F _ hF =>
    obtain ⟨C, hC⟩ := hF
    refine ⟨‖a‖ * C, fun x => ?_⟩
    show ‖a * F.1 x‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg a)

private theorem matrix_linear_exists_lem_26 {M d : ℕ} {F : combinatoricsGraphDef_64 g}
    (hF : F ∈ submoduleAbsDef_6 g M d) : ∃ T : Finset (combinatoricsGraphDef_64 g), (∀ G ∈ T, G ∈ submoduleAbsDef_6 g M d) ∧
      ∀ Γ : MatrixLinearNs1210 g M, ∃ G ∈ T, Γ.matrixLinearDef_40 G = F := by
  classical
  obtain ⟨n, a, P, rfl⟩ := Submodule.mem_span_set'.1 hF
  have hS : ∀ i, ∃ S : Finset (combinatoricsGraphDef_64 g), (∀ G ∈ S, G ∈ submoduleAbsDef_6 g M d) ∧
      ∀ Γ : MatrixLinearNs1210 g M, ∃ G ∈ S, Γ.matrixLinearDef_40 G = (P i).1 := by
    intro i
    obtain ⟨hPR, h_eq_hyp_4996⟩ := (P i).2
    obtain ⟨S, hSR, hS⟩ := matrix_linear_exists_lem_1518 hPR
    refine ⟨S.filter fun G => WittSubspaceNs1122 d G, fun G hG => ?_, fun Γ => ?_⟩
    · obtain ⟨h_step_hyp_45194, h_eq_hyp_7670⟩ := Finset.mem_filter.1 hG
      exact Submodule.subset_span ⟨hSR G h_step_hyp_45194, h_eq_hyp_7670⟩
    · obtain ⟨G, h_step_hyp_45194, h_le_hyp_14450⟩ := hS Γ
      exact ⟨G, Finset.mem_filter.2 ⟨h_step_hyp_45194, matrix_linear_prop_lem_666 (hSR G h_step_hyp_45194) Γ h_le_hyp_14450 h_eq_hyp_4996⟩, h_le_hyp_14450⟩
  choose S h_step_hyp_27914 hS using hS
  refine ⟨(Fintype.piFinset S).image fun G => ∑ i, a i • G i, fun G hG => ?_, fun Γ => ?_⟩
  · obtain ⟨G', hG', rfl⟩ := Finset.mem_image.1 hG
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_step_hyp_27914 i _ (Fintype.mem_piFinset.1 hG' i))
  · choose G h_step_hyp_45194 h_le_hyp_14450 using fun i => hS i Γ
    refine ⟨∑ i, a i • G i, Finset.mem_image.2 ⟨G, Fintype.mem_piFinset.2 h_step_hyp_45194, rfl⟩, ?_⟩
    simp only [map_sum, map_smul, h_le_hyp_14450]

theorem norm_le_lem_600 {g M : ℕ} {c : ℝ} (hL : CoreArithmeticNs422 g c M) :
    ∀ (d : ℕ) (F : combinatoricsGraphDef_64 g), F ∈ submoduleAbsDef_6 g M d → F ≠ 0 →
      ∃ (Γ : MatrixLinearNs1210 g M) (G : combinatoricsGraphDef_64 g) (x₀ : absDef_104 g) (S : ℝ),
        G ∈ submoduleAbsDef_6 g M d ∧ Γ.matrixLinearDef_40 G = F ∧ x₀.1 none = 1 ∧ CombinatoricsGraphNs200 c (matrixDef_182 x₀.1) ∧ G.1 x₀ ≠ 0 ∧
        S / 2 * ‖fun a => (matrixSumMatrixDef_10 M a).1 x₀‖ ^ d ≤ ‖G.1 x₀‖ ∧
        ∀ y : absDef_104 g, ‖G.1 y‖ ≤ S * ‖fun a => (matrixSumMatrixDef_10 M a).1 y‖ ^ d := by
  classical
  intro d F hF hF0
  have h_step_hyp_26672 : CoreArithmeticNs2814 g M c := hL.core_arithmetic_prop_lem_2412 le_rfl
  have hden : ∀ x : absDef_104 g, 0 ≤ ‖fun a => (matrixSumMatrixDef_10 M a).1 x‖ ^ d := fun x => by positivity
  have h_eq_hyp_4880 : ∀ G ∈ submoduleAbsDef_6 g M d, BddAbove (Set.range fun x : absDef_104 g =>
      ‖G.1 x‖ / ‖fun a => (matrixSumMatrixDef_10 M a).1 x‖ ^ d) ∧ ∀ x : absDef_104 g,
      ‖G.1 x‖ = ‖G.1 x‖ / ‖fun a => (matrixSumMatrixDef_10 M a).1 x‖ ^ d * ‖fun a => (matrixSumMatrixDef_10 M a).1 x‖ ^ d := by
    intro G hG
    obtain ⟨C, hC⟩ := norm_le_lem_860 (norm_le_lem_678 hL d) hG
    refine ⟨⟨max C 0, ?_⟩, fun x => ?_⟩
    · rintro _ ⟨x, rfl⟩
      dsimp only
      rcases (hden x).eq_or_lt with hx | hx
      · rw [← hx, div_zero]
        exact le_max_right _ _
      · exact (div_le_iff₀ hx).2 ((hC x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le))
    · rcases (hden x).eq_or_lt with hx | hx
      · have h1 := hC x
        rw [← hx, mul_zero] at h1
        rw [← hx, mul_zero]
        exact le_antisymm h1 (norm_nonneg _)
      · rw [div_mul_cancel₀ _ hx.ne']
  let s : combinatoricsGraphDef_64 g → ℝ := fun G => ⨆ x : absDef_104 g, ‖G.1 x‖ / ‖fun a => (matrixSumMatrixDef_10 M a).1 x‖ ^ d
  have hs : ∀ G ∈ submoduleAbsDef_6 g M d, ∀ x : absDef_104 g,
      ‖G.1 x‖ ≤ s G * ‖fun a => (matrixSumMatrixDef_10 M a).1 x‖ ^ d :=
    fun G hG x => ((h_eq_hyp_4880 G hG).2 x).trans_le
      (mul_le_mul_of_nonneg_right (le_ciSup (h_eq_hyp_4880 G hG).1 x) (hden x))
  obtain ⟨T, h_ideal_hyp_54, hT⟩ := matrix_linear_exists_lem_26 hF
  set T' := T.filter fun G => ∃ Γ : MatrixLinearNs1210 g M, Γ.matrixLinearDef_40 G = F with hT'
  have hmem : ∀ (Γ : MatrixLinearNs1210 g M) (G : combinatoricsGraphDef_64 g), G ∈ T → Γ.matrixLinearDef_40 G = F → G ∈ T' :=
    fun Γ G hG h_le_hyp_14450 => Finset.mem_filter.2 ⟨hG, Γ, h_le_hyp_14450⟩
  obtain ⟨t, ht⟩ := abs_eq_lem_376 (g := g)
  let x₁ : absDef_104 g := ⟨fun o => o.elim 0 t, ht⟩
  have : Nonempty (absDef_104 g) := ⟨x₁⟩
  obtain ⟨Γ₀, -⟩ := h_step_hyp_26672 (matrixDef_182 x₁.1) x₁.2
  obtain ⟨G₀, h_step_hyp_60132, h_step_hyp_51712⟩ := hT Γ₀
  have coeff_ne_zero_of_val_lem : T'.Nonempty := ⟨G₀, hmem Γ₀ G₀ h_step_hyp_60132 h_step_hyp_51712⟩
  obtain ⟨G₁, hG₁, hS⟩ := Finset.exists_mem_eq_sup' coeff_ne_zero_of_val_lem s
  set S := T'.sup' coeff_ne_zero_of_val_lem s with h_step_hyp_43226
  have hle : ∀ G ∈ T', s G ≤ S := fun G hG => Finset.le_sup' s hG
  obtain ⟨y₀, hy₀⟩ : ∃ y : absDef_104 g, G₀.1 y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hF0
    have h0 : G₀ = 0 := Subtype.ext (funext fun y => (hcon y).trans rfl)
    rw [← h_step_hyp_51712, h0, map_zero]
  have h_lt_hyp_2038 : 0 < S := by
    have h_eq_hyp_4636 := h_ideal_hyp_54 G₀ h_step_hyp_60132
    have hpos : 0 < ‖G₀.1 y₀‖ := norm_pos_iff.2 hy₀
    have core_arithmetic_exists_lem_828 : 0 < ‖fun a => (matrixSumMatrixDef_10 M a).1 y₀‖ ^ d := by
      refine (hden y₀).lt_of_ne fun h0 => hpos.ne' ?_
      rw [(h_eq_hyp_4880 G₀ h_eq_hyp_4636).2 y₀, ← h0, mul_zero]
    calc 0 < ‖G₀.1 y₀‖ / ‖fun a => (matrixSumMatrixDef_10 M a).1 y₀‖ ^ d := div_pos hpos core_arithmetic_exists_lem_828
      _ ≤ s G₀ := le_ciSup (h_eq_hyp_4880 G₀ h_eq_hyp_4636).1 y₀
      _ ≤ S := hle G₀ (hmem Γ₀ G₀ h_step_hyp_60132 h_step_hyp_51712)
  obtain ⟨y, hy⟩ : ∃ y : absDef_104 g, S / 2 < ‖G₁.1 y‖ / ‖fun a => (matrixSumMatrixDef_10 M a).1 y‖ ^ d :=
    exists_lt_of_lt_ciSup (show S / 2 < s G₁ by rw [← hS]; exact half_lt_self h_lt_hyp_2038)
  obtain ⟨Γ₁, h_le_hyp_8134⟩ := (Finset.mem_filter.1 hG₁).2
  have h_eq_hyp_5326 := h_ideal_hyp_54 G₁ (Finset.mem_filter.1 hG₁).1
  have hy2 : S / 2 * ‖fun a => (matrixSumMatrixDef_10 M a).1 y‖ ^ d ≤ ‖G₁.1 y‖ :=
    (mul_le_mul_of_nonneg_right hy.le (hden y)).trans_eq ((h_eq_hyp_4880 G₁ h_eq_hyp_5326).2 y).symm
  have hy1 : G₁.1 y ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_div] at hy
    linarith
  obtain ⟨Γ', h_step_hyp_63162⟩ := h_step_hyp_26672 (matrixDef_182 y.1) y.2
  obtain ⟨G, h_step_hyp_14776, h_le_hyp_14450⟩ := hT (Γ'.IsMatrixLinearEqPred2 Γ₁)
  have h_step_hyp_19070 : Γ'.matrixLinearDef_40 G = G₁ :=
    Γ₁.inj_eq_lem_470 (by rw [← MatrixLinearNs1210.matrix_linear_eq_lem_13928, h_le_hyp_14450, h_le_hyp_8134])
  have h_le_hyp_6126 := h_ideal_hyp_54 G h_step_hyp_14776
  obtain ⟨f, hf⟩ := matrix_linear_prop_lem_2040 h_le_hyp_6126
  let y' : absDef_104 g := ⟨Γ'.map y.1, Γ'.mapsTo y.2⟩
  have h_step_hyp_51470 : matrixDef_182 y'.1 = Γ'.act (matrixDef_182 y.1) := Γ'.prop_fld_2376 y
  obtain ⟨x₀, h_step_hyp_45024, h_step_hyp_42354⟩ := combinatorics_graph_eq_of_matrix_lem_146 (τ := matrixDef_182 y'.1) y'.2 1
  have h_tendsto_hyp_40 : G.1 y' = G₁.1 y := by
    rw [← h_step_hyp_19070]
    rfl
  have hθ : (fun a => (matrixSumMatrixDef_10 M a).1 y') = y'.1 none • fun a => (matrixSumMatrixDef_10 M a).1 x₀ := by
    funext a
    rw [Pi.smul_apply, smul_eq_mul, combinatorics_graph_eq_lem_210, combinatorics_graph_eq_lem_210, h_step_hyp_45024, h_step_hyp_42354, one_mul]
  have h_step_hyp_50010 : G.1 y' = y'.1 none ^ d * G.1 x₀ := by
    rw [hf y', hf x₀, h_step_hyp_45024, h_step_hyp_42354, one_pow, one_mul]
  have h_ne_zero_hyp_1812 : y'.1 none ^ d * G.1 x₀ ≠ 0 := h_step_hyp_50010 ▸ h_tendsto_hyp_40 ▸ hy1
  have hκ : 0 < ‖y'.1 none‖ ^ d := by
    rw [← norm_pow]
    exact norm_pos_iff.2 (left_ne_zero_of_mul h_ne_zero_hyp_1812)
  have h1 : S / 2 * ‖fun a => (matrixSumMatrixDef_10 M a).1 y'‖ ^ d ≤ ‖G.1 y'‖ := by
    rw [h_tendsto_hyp_40, show ‖fun a => (matrixSumMatrixDef_10 M a).1 y'‖ = ‖fun a => (matrixSumMatrixDef_10 M a).1 y‖ from
      Γ'.norm_eq_lem_76 y]
    exact hy2
  refine ⟨Γ'.IsMatrixLinearEqPred2 Γ₁, G, x₀, S, h_le_hyp_6126, h_le_hyp_14450, h_step_hyp_42354, ?_, right_ne_zero_of_mul h_ne_zero_hyp_1812, ?_, fun z => ?_⟩
  · rw [h_step_hyp_45024, h_step_hyp_51470]
    exact h_step_hyp_63162
  · refine le_of_mul_le_mul_left ?_ hκ
    calc ‖y'.1 none‖ ^ d * (S / 2 * ‖fun a => (matrixSumMatrixDef_10 M a).1 x₀‖ ^ d)
        = S / 2 * ‖fun a => (matrixSumMatrixDef_10 M a).1 y'‖ ^ d := by
          rw [hθ, norm_smul, mul_pow]
          ring
      _ ≤ ‖G.1 y'‖ := h1
      _ = ‖y'.1 none‖ ^ d * ‖G.1 x₀‖ := by rw [h_step_hyp_50010, norm_mul, norm_pow]
  · exact (hs G h_le_hyp_6126 z).trans (mul_le_mul_of_nonneg_right (hle G (hmem _ G h_step_hyp_14776 h_le_hyp_14450)) (hden z))

theorem norm_le_lem_970 (h : IsMatrixLinearExistsPred10) (g : ℕ) : ∃ (c : ℝ) (M₀ : ℕ), 0 < c ∧
    ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → ∀ (d : ℕ) (F : combinatoricsGraphDef_64 g), F ∈ submoduleAbsDef_6 g M d → F ≠ 0 →
      ∃ (Γ : MatrixLinearNs1210 g M) (G : combinatoricsGraphDef_64 g) (x₀ : absDef_104 g) (S : ℝ),
        G ∈ submoduleAbsDef_6 g M d ∧ Γ.matrixLinearDef_40 G = F ∧ x₀.1 none = 1 ∧ CombinatoricsGraphNs200 c (matrixDef_182 x₀.1) ∧ G.1 x₀ ≠ 0 ∧
        S / 2 * ‖fun a => (matrixSumMatrixDef_10 M a).1 x₀‖ ^ d ≤ ‖G.1 x₀‖ ∧
        ∀ y : absDef_104 g, ‖G.1 y‖ ≤ S * ‖fun a => (matrixSumMatrixDef_10 M a).1 y‖ ^ d := by
  obtain ⟨c, M₀, hL⟩ := core_arithmetic_le_lem_1884 h g
  have hc : 0 < c := (hL (4 * (M₀ + 1)) (by omega) (by omega) (dvd_mul_right 4 _)).core_arithmetic_lt_lem_192
  exact ⟨c, M₀, hc, fun M h_le_hyp_6800 hM h4 => norm_le_lem_600 (hL M h_le_hyp_6800 hM h4)⟩

end Arithmetic2.AbelianHeights
