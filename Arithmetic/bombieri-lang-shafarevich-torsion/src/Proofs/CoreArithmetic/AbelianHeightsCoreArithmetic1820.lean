module
public import Proofs.CombinatoricsGraph.AbelianHeightsNormLe1084
public import Proofs.CoreArithmetic.AbelianHeightsNormLeMatrix
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart20
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear1504
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

private theorem core_arithmetic_prop_lem_1820 {M d : ℕ} {G F : combinatoricsGraphDef_64 g} (hG : G ∈ IsAbsMemPred30 g M)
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

private theorem norm_le_lem_834 {M d : ℕ} {G : combinatoricsGraphDef_64 g} (hG : G ∈ combinatoricsGraphDef_102 g M)
    (hd : WittSubspaceNs1122 d G) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : absDef_104 g,
      CombinatoricsGraphNs200 c (matrixDef_182 y.1) → ‖G.1 y‖ ≤ K * ‖y.1 none‖ ^ d := by
  obtain ⟨C, D, hC⟩ := norm_le_lem_870 hG hc
  obtain ⟨f, hf⟩ := hd
  refine ⟨max C 0 * 2 ^ D, by positivity, fun y hy => ?_⟩
  obtain ⟨z, h_step_hyp_514, matrix_linear_eq_lem_13028⟩ := combinatorics_graph_eq_of_matrix_lem_146 hy.1 1
  have h1 := hC z (h_step_hyp_514 ▸ hy)
  rw [hf z, matrix_linear_eq_lem_13028, h_step_hyp_514, one_pow, one_mul, norm_one] at h1
  rw [hf y, norm_mul, norm_pow, mul_comm]
  gcongr
  calc ‖f (matrixDef_182 y.1)‖ ≤ C * (1 + 1) ^ D := h1
    _ ≤ max C 0 * 2 ^ D := by
      norm_num

theorem norm_le_lem_678 {g M : ℕ} {c : ℝ} (hL : CoreArithmeticNs422 g c M) :
    ∀ (d : ℕ) (F : combinatoricsGraphDef_64 g), F ∈ IsAbsMemPred30 g M → WittSubspaceNs1122 d F →
      ∃ C : ℝ, ∀ x : absDef_104 g, ‖F.1 x‖ ≤ C * ‖fun a => (matrixSumMatrixDef_10 M a).1 x‖ ^ d := by
  have hc := hL.core_arithmetic_lt_lem_192
  have hM := hL.nat_deg_exists_lem_2
  have hA := hL.core_arithmetic_eq_lem_1726
  intro d F hF h_diff_hyp_104
  set c₀ : ℝ := 1 / 2 with h_step_hyp_44500
  have hc₀ : 0 < c₀ := by norm_num [h_step_hyp_44500]
  obtain ⟨S, hSR, hS⟩ := matrix_linear_exists_lem_1518 hF
  have hK : ∀ G ∈ S, ∃ K : ℝ, 0 ≤ K ∧ (WittSubspaceNs1122 d G → ∀ y : absDef_104 g,
      CombinatoricsGraphNs200 c (matrixDef_182 y.1) → ‖G.1 y‖ ≤ K * ‖y.1 none‖ ^ d) := by
    intro G hG
    by_cases hd : WittSubspaceNs1122 d G
    · obtain ⟨K, hK0, hK⟩ :=
        norm_le_lem_834 (combinatorics_graph_le_lem_2118 g M (hSR G hG)) hd hc
      exact ⟨K, hK0, fun _ => hK⟩
    · exact ⟨0, le_rfl, fun h => absurd h hd⟩
  choose K hK0 hK using hK
  have h_step_hyp_1454 : 0 ≤ ∑ G ∈ S.attach, K G.1 G.2 := Finset.sum_nonneg fun G _ => hK0 G.1 G.2
  refine ⟨(∑ G ∈ S.attach, K G.1 G.2) * c₀⁻¹ ^ d, fun x => ?_⟩
  obtain ⟨Γ, hΓ⟩ := hL.core_arithmetic_prop_lem_2412 le_rfl (matrixDef_182 x.1) x.2
  obtain ⟨G, h_step_hyp_45194, h_le_hyp_14450⟩ := hS Γ
  have h_eq_hyp_7670 := core_arithmetic_prop_lem_1820 (hSR G h_step_hyp_45194) Γ h_le_hyp_14450 h_diff_hyp_104
  let x' : absDef_104 g := ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  have hx' : matrixDef_182 x'.1 = Γ.act (matrixDef_182 x.1) := Γ.prop_fld_2376 x
  have h_ne_zero_hyp_1302 : F.1 x = G.1 x' := by
    rw [← h_le_hyp_14450]
    rfl
  have hb := hK G h_step_hyp_45194 h_eq_hyp_7670 x' (hx' ▸ hΓ)
  obtain ⟨a, ha⟩ := norm_le_of_matrix_lem_36 hM hA _ hΓ
  have hn : ‖fun a => (matrixSumMatrixDef_10 M a).1 x'‖ = ‖fun a => (matrixSumMatrixDef_10 M a).1 x‖ := Γ.norm_eq_lem_76 x
  have hκ : ‖x'.1 none‖ ≤ c₀⁻¹ * ‖fun a => (matrixSumMatrixDef_10 M a).1 x‖ := by
    have h1 : ‖(matrixSumMatrixDef_10 M a).1 x'‖ ≤ ‖fun a => (matrixSumMatrixDef_10 M a).1 x'‖ :=
      norm_le_pi_norm (fun a => (matrixSumMatrixDef_10 M a).1 x') a
    rw [combinatorics_graph_eq_lem_210, norm_mul, hx', hn] at h1
    rw [le_inv_mul_iff₀ hc₀]
    calc c₀ * ‖x'.1 none‖ ≤ ‖matrixDef_668 M (Γ.act (matrixDef_182 x.1)) a‖ * ‖x'.1 none‖ := by gcongr
      _ ≤ _ := by rw [mul_comm]; exact h1
  have hKG : K G h_step_hyp_45194 ≤ ∑ G ∈ S.attach, K G.1 G.2 :=
    Finset.single_le_sum (f := fun G : S => K G.1 G.2) (fun G _ => hK0 G.1 G.2) (Finset.mem_attach S ⟨G, h_step_hyp_45194⟩)
  rw [h_ne_zero_hyp_1302]
  calc ‖G.1 x'‖ ≤ K G h_step_hyp_45194 * ‖x'.1 none‖ ^ d := hb
    _ ≤ (∑ G ∈ S.attach, K G.1 G.2) * (c₀⁻¹ * ‖fun a => (matrixSumMatrixDef_10 M a).1 x‖) ^ d := by gcongr
    _ = _ := by rw [mul_pow, mul_assoc]

theorem norm_le_lem_586 (h : IsMatrixLinearExistsPred10) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∀ (d : ℕ) (F : combinatoricsGraphDef_64 g), F ∈ IsAbsMemPred30 g M → WittSubspaceNs1122 d F →
      ∃ C : ℝ, ∀ x : absDef_104 g, ‖F.1 x‖ ≤ C * ‖fun a => (matrixSumMatrixDef_10 M a).1 x‖ ^ d := by
  obtain ⟨c, M₀, h_step_hyp_8892⟩ := core_arithmetic_le_lem_1884 h g
  exact ⟨M₀, fun M h_le_hyp_6800 hM h4 => norm_le_lem_678 (h_step_hyp_8892 M h_le_hyp_6800 hM h4)⟩

end Arithmetic2.AbelianHeights
