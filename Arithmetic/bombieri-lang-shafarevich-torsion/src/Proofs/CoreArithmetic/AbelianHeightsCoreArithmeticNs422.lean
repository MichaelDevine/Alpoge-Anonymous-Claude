module
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraph674
public import Proofs.CombinatoricsGraph.AbelianHeightsSumEqMatrixPart2
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear1310

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

def CoreArithmeticNs422 (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  0 < c ∧ 0 < M ∧ 4 ∣ M ∧ (∀ g' ≤ g, CoreArithmeticNs2814 g' M c) ∧ CombinatoricsGraphNs476 g c M ∧ CombinatoricsGraphNs476 g c (M / 2)

theorem CoreArithmeticNs422.core_arithmetic_lt_lem_192 {g M : ℕ} {c : ℝ} (h : CoreArithmeticNs422 g c M) : 0 < c := h.1

theorem CoreArithmeticNs422.nat_deg_exists_lem_2 {g M : ℕ} {c : ℝ} (h : CoreArithmeticNs422 g c M) : 0 < M := h.2.1

theorem CoreArithmeticNs422.core_arithmetic_le_lem_490 {g M : ℕ} {c : ℝ} (h : CoreArithmeticNs422 g c M) : 4 ∣ M := h.2.2.1

theorem CoreArithmeticNs422.core_arithmetic_prop_lem_2412 {g M : ℕ} {c : ℝ} (h : CoreArithmeticNs422 g c M) {g' : ℕ} (hg : g' ≤ g) :
    CoreArithmeticNs2814 g' M c := h.2.2.2.1 g' hg

theorem CoreArithmeticNs422.core_arithmetic_eq_lem_1726 {g M : ℕ} {c : ℝ} (h : CoreArithmeticNs422 g c M) : CombinatoricsGraphNs476 g c M := h.2.2.2.2.1

theorem CoreArithmeticNs422.core_arithmetic_le_lem_1698 {g M : ℕ} {c : ℝ} (h : CoreArithmeticNs422 g c M) : CombinatoricsGraphNs476 g c (M / 2) :=
  h.2.2.2.2.2

theorem CoreArithmeticNs2814.norm_sum_le_lem {g M : ℕ} {c c' : ℝ} (h : CoreArithmeticNs2814 g M c) (hc : c' ≤ c) : CoreArithmeticNs2814 g M c' :=
  fun τ hτ => (h τ hτ).imp fun _ hΓ => CombinatoricsGraphNs200.norm_sum_le_lem hc hΓ

theorem CoreArithmeticNs422.mono {g g' M : ℕ} {c : ℝ} (h : CoreArithmeticNs422 g c M) (hg : g' ≤ g) : CoreArithmeticNs422 g' c M := by
  obtain ⟨hc, hM, h4, hr, ha, matrix_linear_eq_lem_2406⟩ := h
  exact ⟨hc, hM, h4, fun g'' h_step_hyp_62804 => hr g'' (h_step_hyp_62804.trans hg), ha.mono hg le_rfl, matrix_linear_eq_lem_2406.mono hg le_rfl⟩

theorem core_arithmetic_le_lem_2570 {g D M : ℕ} (hD : 0 < D) (hM : combinatoricsGraphDef_54 g D ≤ M) : CombinatoricsGraphNs476 g (1 / D) M := by
  intro g' hg'
  have deriv_coeff_nat_deg_le_lem_6 : 3 ^ (g' + 16 * g' * D ^ 2) ≤ 3 ^ (g + 16 * g * D ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (by gcongr)
  have hle : combinatoricsGraphDef_54 g' D ≤ M := le_trans (by unfold combinatoricsGraphDef_54; gcongr; exact combinatorics_graph_le_lem_1116 hg') hM
  have he : 0 < combinatoricsGraphDef_428 g' := lt_of_lt_of_le (by norm_num) (combinatorics_graph_le_lem_2850 g')
  refine ⟨combinatorics_graph_prop_lem_534 (g := g') hD he hle, combinatorics_graph_prop_lem_758 (g := g') hD (le_trans ?_ hle)⟩
  unfold combinatoricsGraphDef_54
  have h1 : 4 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 2 ≤ 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 := by
    gcongr <;> norm_num
  have h2 : 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 ≤ 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 * combinatoricsGraphDef_428 g' :=
    Nat.le_mul_of_pos_right _ he
  omega

theorem core_arithmetic_le_lem_4414 (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → CombinatoricsGraphNs476 g c M := by
  have hD : 0 < ⌈1 / c⌉₊ + 1 := Nat.succ_pos _
  have hlt : 1 / c < ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  have h_step_hyp_3686 : 1 / ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) ≤ c := ((one_div_lt hc (by positivity)).mp hlt).le
  exact ⟨combinatoricsGraphDef_54 g (⌈1 / c⌉₊ + 1), fun M hM => (core_arithmetic_le_lem_2570 hD hM).mono le_rfl h_step_hyp_3686⟩

theorem core_arithmetic_le_lem_1884 (h : IsMatrixLinearExistsPred10) (g : ℕ) :
    ∃ (c : ℝ) (M₀ : ℕ), ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → CoreArithmeticNs422 g c M := by
  choose c hc h_step_hyp_26672 using h
  have coeff_ne_zero_of_val_lem : (Finset.range (g + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos g)⟩
  have hpos : 0 < (Finset.range (g + 1)).inf' coeff_ne_zero_of_val_lem c :=
    (Finset.lt_inf'_iff coeff_ne_zero_of_val_lem).mpr fun b _ => hc b
  have hle : ∀ g' ≤ g, (Finset.range (g + 1)).inf' coeff_ne_zero_of_val_lem c ≤ c g' := fun g' hg' =>
    Finset.inf'_le c (Finset.mem_range.mpr (Nat.lt_succ_of_le hg'))
  obtain ⟨M₀, h_step_hyp_8892⟩ := core_arithmetic_le_lem_4414 g hpos
  exact ⟨_, 2 * M₀, fun M hM prop_fld_1538 h4 =>
    ⟨hpos, prop_fld_1538, h4, fun g' hg' => (h_step_hyp_26672 g' M prop_fld_1538 h4).norm_sum_le_lem (hle g' hg'), h_step_hyp_8892 M (by omega),
      h_step_hyp_8892 (M / 2) (by omega)⟩⟩

end Arithmetic2.AbelianHeights
