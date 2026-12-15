module

public import Proofs.ConvexMeasure.CutOutInWeightMapConvexMeasure68
public import Proofs.ConvexMeasure.ConvexMeasureNs2170SumEqDisjoint
public import Proofs.ConvexMeasure.ConvexMeasureNs2170ConvexMeasure384
public import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIffPart2
public import Proofs.CoreArithmetic.ConvexMeasureNs182DisjointExists10Part2
public import Proofs.CoreArithmetic.AnalyticZeroFreeSumEq394
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogLe308

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1382

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

private theorem convex_measure_eq_lem_7206 (g : convexMeasureDef_312) (a b : w.A.M.F) : dist (g • a) (g • b) = dist a b := by
  rw [PlacedTensorLiouville.ConvexMeasureNs210.convex_measure_eq_lem_14, PlacedTensorLiouville.ConvexMeasureNs210.convex_measure_eq_lem_14]
  exact (w.A.toConvexMeasureNs210.convex_measure_eq_lem_2734 g).dist_eq a b

private theorem convex_measure_prop_lem_1152 {Δ : Type} {g : convexMeasureDef_312} {I I' : Finset CombinatoricsGraphNs16} (hg : CombinatoricsGraphNs702 g I I')
    {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16)) : DependsOn (convex_measure_eq_lem_1760 g Z) (I' : Set CombinatoricsGraphNs16) := by
  obtain ⟨τ, hτ, -, h_step_hyp_6472, -⟩ := hg
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hτ]
  apply IsConvexMeasureExistsPred82
  intro n hn
  rw [CombinatoricsGraphNs104.combinatorics_graph_eq_lem_5152, CombinatoricsGraphNs104.combinatorics_graph_eq_lem_5152]
  apply hω
  rw [← h_step_hyp_6472, Finset.coe_image]
  exact Set.mem_image_of_mem _ hn

private theorem convex_measure_eq_lem_7566 {Γ : Type} {Z : towerBound → Γ} {a : w.A.M.F} (h : MatrixLinearNs370.ConvexMeasureConeNs2 Z a ∧ a.integrable_integral_eq_of_tendsto_lem = 0) (c : ℝ≥0) :
    MatrixLinearNs370.ConvexMeasureConeNs2 Z (c • a) ∧ (c • a).integrable_integral_eq_of_tendsto_lem = 0 := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [smul_comm, h.1 g hg]
  · rw [FilteredRingGrading.integral_le_lem_12, h.2, mul_zero]

private theorem artin_galois_prop_lem_1894 {I : Finset CombinatoricsGraphNs16} {a : w.A.M.F} (h : ConvexMeasureConeNs26 I a ∧ a.integrable_integral_eq_of_tendsto_lem = 0) (c : ℝ≥0) :
    ConvexMeasureConeNs26 I (c • a) ∧ (c • a).integrable_integral_eq_of_tendsto_lem = 0 :=
  ⟨(closed_disjoint_abs_exists_lem I).1.smul c a h.1, by rw [FilteredRingGrading.integral_le_lem_12, h.2, mul_zero]⟩

private theorem sum_eq_zero_of_submodule_card_lem {Γ : Type} [Fintype Γ] {y : ConvexMeasureNs1988 w Γ} {R D o : ℝ} (h : WittSubspaceNs42 y R D o) {N : ℕ}
    (hN : 0 < N) (X₀ : towerBound → (Fin N → Γ)) (h_step_hyp_40824 : MatrixLinearNs1134 X₀) (c : Fin N → ℝ≥0) (hc : ∀ i, c i ≤ 1) :
    ∃ X : towerBound → (Fin N → Γ), MatrixLinearNs1134 X ∧ ∃ u : Fin N → w.A.M.F, (∀ i, IsRat w.d (u i) R D) ∧
      dist (core_arithmetic_prop_lem_1546 Finset.univ fun i => c i • u i) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun i => y.smul (c i)).Y X) ≤ Real.sqrt N * o := by
  have hU := (convex_measure_iff_lem_316 (E := fun i ω => X₀ ω i)).1 h_step_hyp_40824
  have hX₁ : MatrixLinearNs1134 fun ω => X₀ ω ⟨0, hN⟩ := hU.1 ⟨0, hN⟩
  obtain ⟨u₀, h_ne_zero_hyp_810, hd₀⟩ := h _ hX₁
  obtain ⟨I, hI⟩ := h_ne_zero_hyp_810.fin.convex_measure_exists_lem_58
  obtain ⟨I₂, hI₂⟩ := hX₁.1
  obtain ⟨σ, J, hσ, -, matrix_eq_zero_lem_168⟩ := ConvexMeasureNs182.disjoint_exists_lem_10 (I ∪ I₂) ∅
  have hw₀ := hI (I ∪ I₂) Finset.subset_union_left
  have IsConvexMeasureExistsPred82 : DependsOn (fun ω => X₀ ω ⟨0, hN⟩) ((I ∪ I₂ : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := fun ω ω' h' =>
    hI₂ fun n hn => h' n (by rw [Finset.coe_union]; exact Or.inr hn)
  have h_le_hyp_6646 : ∀ i : Fin N, DependsOn (convex_measure_eq_lem_1760 (σ i) fun ω => X₀ ω ⟨0, hN⟩) (J i : Set CombinatoricsGraphNs16) :=
    fun i => convex_measure_prop_lem_1152 (hσ i) IsConvexMeasureExistsPred82
  have hJ' : Pairwise fun i j : Fin N => Disjoint (J i) (J j) := fun i j hij => matrix_eq_zero_lem_168 (Fin.val_injective.ne hij)
  have hX : MatrixLinearNs1134 fun ω (i : Fin N) => convex_measure_eq_lem_1760 (σ i) (fun ω => X₀ ω ⟨0, hN⟩) ω :=
    (convex_measure_iff_lem_316 (E := fun (i : Fin N) => convex_measure_eq_lem_1760 (σ i) fun ω => X₀ ω ⟨0, hN⟩)).2
      ⟨fun i => hX₁.convex_measure_eq_lem_1760 (σ i), CombinatoricsGraphNs104.convex_measure_prop_of_disjoint_lem_26 h_le_hyp_6646 hJ'⟩
  have hU' := (convex_measure_iff_lem_316 (E := fun (i : Fin N) => convex_measure_eq_lem_1760 (σ i) fun ω => X₀ ω ⟨0, hN⟩)).1 hX
  have hdist : ∀ i : Fin N, dist (σ i • u₀) (y.Y (convex_measure_eq_lem_1760 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o := fun i => by
    rw [← y.eqv (σ i) _ hX₁, convex_measure_eq_lem_7206]
    exact hd₀
  have ho : 0 ≤ o := dist_nonneg.trans hd₀
  refine ⟨_, hX, fun i => σ i • u₀, fun i => IsRat.g w.witt_subspace_eq_of_mvpoly_poly_lem_350 h_ne_zero_hyp_810 (σ i), ?_⟩
  have hx : ∀ i : Fin N, ConvexMeasureConeNs26 (J i) (c i • σ i • u₀) ∧ (c i • σ i • u₀).integrable_integral_eq_of_tendsto_lem = 0 := fun i =>
    artin_galois_prop_lem_1894 ⟨convex_measure_prop_lem_890 fun a => ConvexMeasureNs826.convex_measure_mem_lem_376
      (ConvexMeasureNs950.ConvexMeasureNs2170.convex_measure_prop_lem_384 (hσ i) hw₀ a), (IsRat.g w.witt_subspace_eq_of_mvpoly_poly_lem_350 h_ne_zero_hyp_810 (σ i)).mean⟩ (c i)
  have hx' : ∀ i : Fin N, ConvexMeasureConeNs26 (J i) (c i • y.Y (convex_measure_eq_lem_1760 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ∧
      (c i • y.Y (convex_measure_eq_lem_1760 (σ i) fun ω => X₀ ω ⟨0, hN⟩)).integrable_integral_eq_of_tendsto_lem = 0 := fun i =>
    artin_galois_prop_lem_1894 ⟨ConvexMeasureConeNs2.convex_measure_prop_lem_1182 (fun g hg => y.fix _ (hU'.1 i) g hg) (h_le_hyp_6646 i), y.mean _ (hU'.1 i)⟩ (c i)
  have hb := ConvexMeasureNs950.ConvexMeasureNs2170.sum_eq_of_disjoint_lem_2 hJ' hx hx'
  change dist (core_arithmetic_prop_lem_1546 Finset.univ fun i => c i • σ i • u₀)
    (core_arithmetic_prop_lem_1546 Finset.univ fun i => c i • y.Y (convex_measure_eq_lem_1760 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ _
  have hsum : ∑ i, dist (c i • σ i • u₀) (c i • y.Y (convex_measure_eq_lem_1760 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ^ 2 ≤
      N * o ^ 2 := by
    calc _ ≤ ∑ _i : Fin N, o ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
          have h1 : (c i : ℝ) ≤ 1 := hc i
          have h2 := hdist i
          have h3 : 0 ≤ dist (σ i • u₀) (y.Y (convex_measure_eq_lem_1760 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) := dist_nonneg
          have h4 : (c i : ℝ) * dist (σ i • u₀) (y.Y (convex_measure_eq_lem_1760 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o :=
            le_trans (mul_le_of_le_one_left h3 h1) h2
          exact pow_le_pow_left₀ (mul_nonneg (c i).2 h3) h4 2
      _ = N * o ^ 2 := by simp
  calc _ ≤ |dist (core_arithmetic_prop_lem_1546 Finset.univ fun i => c i • σ i • u₀)
        (core_arithmetic_prop_lem_1546 Finset.univ fun i => c i • y.Y (convex_measure_eq_lem_1760 (σ i) fun ω => X₀ ω ⟨0, hN⟩))| := le_abs_self _
    _ ≤ Real.sqrt (N * o ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
    _ = Real.sqrt N * o := by rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq ho]

private theorem convex_measure_le_lem_3818 (l : Fin (convexMeasureDef_68 β r + 1)) : convexMeasureDef_380 β r l ≤ 1 := by
  unfold convexMeasureDef_380
  apply div_le_one_of_le₀ _ (by positivity)
  have hl := l.isLt
  exact_mod_cast (show convexMeasureDef_68 β r - (l : ℕ) + r ≤ convexMeasureDef_276 β r by unfold convexMeasureDef_276; omega)

private theorem convex_measure_eq_zero_lem_176 {ι : Type} (s : Finset ι) : core_arithmetic_prop_lem_1546 s (fun _ : ι => (0 : w.A.M.F)) = 0 := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    exact CoreArithmeticNs3666.convex_measure_eq_lem_2852 0

private theorem convex_measure_prop_lem_1758 {q : ℕ} [NeZero q] (y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q))
    (h_step_hyp_53746 : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => q) (X : towerBound → (Fin (convexMeasureDef_68 β r + 1) → CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q))
    (hX : MatrixLinearNs1134 X) (g : convexMeasureDef_312) (hg : convex_measure_eq_lem_1760 g X = fun ω => convexMeasureDef_354 q (h_step_hyp_53746 ω)) :
    (artinGaloisDef_42 (β := β) y).Y h_step_hyp_53746 = g • (ConvexMeasureNs1988.coreArithmeticDef_34 fun l => y.smul (convexMeasureDef_380 β r l)).Y X := by
  rw [(ConvexMeasureNs1988.coreArithmeticDef_34 fun l => y.smul (convexMeasureDef_380 β r l)).eqv g X hX, hg]
  rfl

theorem convex_measure_prop_of_log_lem_60 {S S₁ δ : ℝ} (hr : ConvexMeasureStruct30 S S₁ δ) {q : ℕ} [NeZero q]
    {y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q)} {R D o : ℝ}
    (hR : ((convexMeasureDef_68 β r : ℝ) + 1) * (R + 1) ≤ S₁)
    (hD : ((convexMeasureDef_68 β r : ℝ) + 1) * D + ((convexMeasureDef_68 β r : ℝ) + 1) * S₁ ^ 6 * Real.log S ≤ S) (h : WittSubspaceNs42 y R D o) :
    WittSubspaceNs42 (artinGaloisDef_42 (β := β) y) (((convexMeasureDef_68 β r : ℝ) + 1) * (R + δ))
      ((∑ l, (convexMeasureDef_380 β r l : ℝ)) * D + ((convexMeasureDef_68 β r : ℝ) + 1) * S₁ ^ 6 * Real.log S)
      (Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * o + δ) := by
  intro h_step_hyp_53746 h_mvpoly_poly_hyp_44
  have hX' : MatrixLinearNs1134 fun ω => convexMeasureDef_354 (Φ := Φ) (β := β) (r := r) q (h_step_hyp_53746 ω) :=
    convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 _) h_step_hyp_53746 h_mvpoly_poly_hyp_44
  obtain ⟨X, hX, u, hu, hd⟩ := sum_eq_zero_of_submodule_card_lem h (Nat.succ_pos _) _ hX' (fun l => convexMeasureDef_380 β r l) convex_measure_le_lem_3818
  obtain ⟨g, hg⟩ := MatrixLinearNs1134.conj hX hX'
  obtain ⟨ω, hΛ⟩ := hr.coeff_nat_deg_sum_iff_lem
  have hS := hr.prop_fld_1016
  have hS₁ := hr.prop_fld_2148
  have h_eq_hyp_6340 := hr.prop_fld_396
  have hS0 : (0 : ℝ) < S := by linarith
  have h_le_hyp_12680 : (0 : ℝ) < S₁ := by linarith
  have prop_fld_1244 : 0 ≤ δ := le_trans (by positivity) hr.prop_fld_1112
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_step_hyp_14068 : 0 ≤ R := (hu 0).range.convex_measure_le_lem_52 (convex_measure_eq_lem_2252 w.A)
  set n : ℝ := (convexMeasureDef_68 β r : ℝ) + 1 with hn
  have hn1 : 1 ≤ n := by rw [hn]; linarith [(Nat.cast_nonneg (convexMeasureDef_68 β r) : (0 : ℝ) ≤ convexMeasureDef_68 β r)]
  have h_card_le_hyp_74 : ((Finset.univ : Finset (Fin (convexMeasureDef_68 β r + 1))).card : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_fin, hn]; push_cast; ring
  have hc1 : ∀ l, (convexMeasureDef_380 β r l : ℝ) ≤ 1 := fun l => by exact_mod_cast convex_measure_le_lem_3818 l
  have hc0 : ∀ l, (0 : ℝ) ≤ convexMeasureDef_380 β r l := fun l => (convexMeasureDef_380 β r l).2
  have hnR : n * R + 1 ≤ S₁ := by nlinarith
  have hRS : R ≤ S := by nlinarith
  have h_mem_hyp_3828 : D ≤ S := by
    have core_arithmetic_eq_lem_23628 : 0 ≤ n * S₁ ^ 6 * Real.log S := by positivity
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith
    · linarith
  have hcard : ((Finset.univ : Finset (Fin (convexMeasureDef_68 β r + 1))).card : ℝ) ≤ S := by
    rw [h_card_le_hyp_74]; nlinarith
  have h_le_hyp_6056 : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le h_le_hyp_12680 h_eq_hyp_6340) hr.prop_fld_1112
  have h_eq_hyp_8132 : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_42908, -⟩ := log_card_sum_exists_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω hS h_le_hyp_6056 hr.prop_fld_2226 Finset.univ hcard
    (u := fun l => convexMeasureDef_380 β r l • u l) (R := fun l => (convexMeasureDef_380 β r l : ℝ) * R)
    (B := fun l => (convexMeasureDef_380 β r l : ℝ) * D) (fun l _ => IsRat.smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 (hu l) _)
    (fun l _ => le_trans (mul_le_of_le_one_left h_step_hyp_14068 (hc1 l)) hRS)
    (fun l _ => by
      rcases le_or_gt 0 D with hD0 | hD0
      · exact le_trans (mul_le_of_le_one_left hD0 (hc1 l)) h_mem_hyp_3828
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (hc0 l) hD0.le) hS0.le) h_eq_hyp_8132
  have h_sum_mem_hyp_98 : ∑ l, (convexMeasureDef_380 β r l : ℝ) * R ≤ n * R := by
    calc ∑ l, (convexMeasureDef_380 β r l : ℝ) * R ≤ ∑ _l : Fin (convexMeasureDef_68 β r + 1), R :=
          Finset.sum_le_sum fun l _ => mul_le_of_le_one_left h_step_hyp_14068 (hc1 l)
      _ = n * R := by rw [Finset.sum_const, nsmul_eq_mul, h_card_le_hyp_74]
  have h_sum_le_hyp_144 : 0 ≤ ∑ l, (convexMeasureDef_380 β r l : ℝ) * R :=
    Finset.sum_nonneg fun l _ => mul_nonneg (hc0 l) h_step_hyp_14068
  have h5 : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
  have h_eq_hyp_7622 : 2 * 10 ^ 5 * (∑ l, (convexMeasureDef_380 β r l : ℝ) * R + 1) ≤ S₁ ^ 6 := by
    calc 2 * 10 ^ 5 * (∑ l, (convexMeasureDef_380 β r l : ℝ) * R + 1) ≤ S₁ ^ 5 * S₁ :=
          mul_le_mul h5 (by linarith) (by positivity) (by positivity)
      _ = S₁ ^ 6 := by ring
  refine ⟨g • v, (IsRat.g w.witt_subspace_eq_of_mvpoly_poly_lem_350 core_arithmetic_eq_lem_15176 g).mono ?_ ?_, ?_⟩
  · nlinarith
  · rw [h_card_le_hyp_74, Finset.sum_mul]
    have := mul_le_mul_of_nonneg_left h_eq_hyp_7622 (mul_nonneg (by linarith : (0 : ℝ) ≤ n) diff_on_diff_exists_lem_8)
    nlinarith
  · rw [convex_measure_prop_lem_1758 y h_step_hyp_53746 X hX g hg, convex_measure_eq_lem_7206]
    have hN : Real.sqrt ((convexMeasureDef_68 β r + 1 : ℕ) : ℝ) = Real.sqrt n := by rw [hn]; push_cast; ring_nf
    rw [hN] at hd
    calc _ ≤ dist v (core_arithmetic_prop_lem_1546 Finset.univ fun l => convexMeasureDef_380 β r l • u l) +
          dist (core_arithmetic_prop_lem_1546 Finset.univ fun l => convexMeasureDef_380 β r l • u l)
            ((ConvexMeasureNs1988.coreArithmeticDef_34 fun l => y.smul (convexMeasureDef_380 β r l)).Y X) := dist_triangle _ _ _
      _ ≤ δ + Real.sqrt n * o := add_le_add h_step_hyp_42908 hd
      _ = Real.sqrt n * o + δ := by ring

theorem convex_measure_prop_lem_534 {q : ℕ} [NeZero q] (y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q)) :
    coreArithmeticDef_414 (artinGaloisDef_42 (β := β) y) ≤ Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * coreArithmeticDef_414 y := by
  have hy0 : 0 ≤ coreArithmeticDef_414 y := by
    unfold coreArithmeticDef_414
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  by_cases hex : ∃ X : towerBound → CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => q), MatrixLinearNs1134 X
  · obtain ⟨h_step_hyp_53746, h_mvpoly_poly_hyp_44⟩ := hex
    have hX' : MatrixLinearNs1134 fun ω => convexMeasureDef_354 (Φ := Φ) (β := β) (r := r) q (h_step_hyp_53746 ω) :=
      convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 _) h_step_hyp_53746 h_mvpoly_poly_hyp_44
    have hU := (convex_measure_iff_lem_316 (E := fun l ω => convexMeasureDef_354 (Φ := Φ) (β := β) (r := r) q (h_step_hyp_53746 ω) l)).1 hX'
    have hx : ∀ l : Fin (convexMeasureDef_68 β r + 1),
        MatrixLinearNs370.ConvexMeasureConeNs2 (fun ω => convexMeasureDef_354 (Φ := Φ) (β := β) (r := r) q (h_step_hyp_53746 ω) l)
          (convexMeasureDef_380 β r l • y.Y fun ω => convexMeasureDef_354 (Φ := Φ) (β := β) (r := r) q (h_step_hyp_53746 ω) l) ∧
        (convexMeasureDef_380 β r l • y.Y fun ω => convexMeasureDef_354 (Φ := Φ) (β := β) (r := r) q (h_step_hyp_53746 ω) l).integrable_integral_eq_of_tendsto_lem = 0 :=
      fun l => convex_measure_eq_lem_7566 ⟨y.fix _ (hU.1 l), y.mean _ (hU.1 l)⟩ _
    have hx0 : ∀ l : Fin (convexMeasureDef_68 β r + 1),
        MatrixLinearNs370.ConvexMeasureConeNs2 (fun ω => convexMeasureDef_354 (Φ := Φ) (β := β) (r := r) q (h_step_hyp_53746 ω) l) (0 : w.A.M.F) ∧
        (0 : w.A.M.F).integrable_integral_eq_of_tendsto_lem = 0 := fun l => ⟨fun g _ => convex_measure_eq_zero_lem_972 g, FilteredRingGrading.convex_measure_eq_zero_lem_854⟩
    have hb := (sum_eq_lem_394 w.A hU.2 hx hx0).1
    rw [convex_measure_eq_zero_lem_176] at hb
    rw [matrix_linear_exists_lem_1344 _ h_step_hyp_53746 h_mvpoly_poly_hyp_44]
    change norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun l => convexMeasureDef_380 β r l • y.Y fun ω => convexMeasureDef_354 (Φ := Φ) (β := β) (r := r) q (h_step_hyp_53746 ω) l) ≤ _
    have h_abs_hyp_36 : ∀ l : Fin (convexMeasureDef_68 β r + 1),
        dist (convexMeasureDef_380 β r l • y.Y fun ω => convexMeasureDef_354 (Φ := Φ) (β := β) (r := r) q (h_step_hyp_53746 ω) l) 0 ^ 2 ≤ coreArithmeticDef_414 y ^ 2 := by
      intro l
      have e1 : dist (convexMeasureDef_380 β r l • y.Y fun ω => convexMeasureDef_354 (Φ := Φ) (β := β) (r := r) q (h_step_hyp_53746 ω) l) 0 =
          (convexMeasureDef_380 β r l : ℝ) * coreArithmeticDef_414 y := by
        rw [matrix_linear_exists_lem_1344 y _ (hU.1 l), ← CoreArithmeticNs3666.convex_measure_eq_lem_6884]
        rfl
      rw [e1]
      have h1 : (convexMeasureDef_380 β r l : ℝ) ≤ 1 := by exact_mod_cast convex_measure_le_lem_3818 l
      have h2 : (convexMeasureDef_380 β r l : ℝ) * coreArithmeticDef_414 y ≤ coreArithmeticDef_414 y := mul_le_of_le_one_left hy0 h1
      exact pow_le_pow_left₀ (mul_nonneg (convexMeasureDef_380 β r l).2 hy0) h2 2
    have hsum : ∑ l : Fin (convexMeasureDef_68 β r + 1),
        dist (convexMeasureDef_380 β r l • y.Y fun ω => convexMeasureDef_354 (Φ := Φ) (β := β) (r := r) q (h_step_hyp_53746 ω) l) 0 ^ 2 ≤
        ((convexMeasureDef_68 β r : ℝ) + 1) * coreArithmeticDef_414 y ^ 2 := by
      calc _ ≤ ∑ _l : Fin (convexMeasureDef_68 β r + 1), coreArithmeticDef_414 y ^ 2 := Finset.sum_le_sum fun l _ => h_abs_hyp_36 l
        _ = ((convexMeasureDef_68 β r : ℝ) + 1) * coreArithmeticDef_414 y ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1 := by positivity
    calc norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun l => convexMeasureDef_380 β r l • y.Y fun ω => convexMeasureDef_354 (Φ := Φ) (β := β) (r := r) q (h_step_hyp_53746 ω) l)
        ≤ |dist (core_arithmetic_prop_lem_1546 Finset.univ fun l => convexMeasureDef_380 β r l • y.Y fun ω =>
            convexMeasureDef_354 (Φ := Φ) (β := β) (r := r) q (h_step_hyp_53746 ω) l) 0| := le_abs_self _
      _ ≤ Real.sqrt (((convexMeasureDef_68 β r : ℝ) + 1) * coreArithmeticDef_414 y ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
      _ = Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * coreArithmeticDef_414 y := by rw [Real.sqrt_mul core_arithmetic_le_lem_1142, Real.sqrt_sq hy0]
  · have h0 : coreArithmeticDef_414 (artinGaloisDef_42 (β := β) y) = 0 := by
      unfold coreArithmeticDef_414
      simp [hex]
    rw [h0]
    positivity

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1382
