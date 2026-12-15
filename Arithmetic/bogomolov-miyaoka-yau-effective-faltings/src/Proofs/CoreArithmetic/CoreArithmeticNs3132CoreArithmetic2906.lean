module
public import Proofs.AbelianHeights.CompleteVarietiesWittSubspaceNs188

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs3132
open AbcStatement NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

variable {G : ℕ → ℕ}

def coreArithmeticDef_2906 (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[3] (g + 1)

def coreArithmeticDef_1508 (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * G (coreArithmeticDef_2906 G g)

def IsCoreArithmeticLePred236 (G : ℕ → ℕ) (e : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := e (coreArithmeticDef_1508 G g) d + G (coreArithmeticDef_1508 G g)

private theorem polynomial_rings_le_lem_1586 (hG : CoreArithmeticNs3170 G) (c : ℕ) : c + 2 ≤ G c :=
  (Nat.le_self_pow (by omega) (c + 2)).trans (hG.2 c)

private theorem witt_subspace_le_lem_1242 (hG : CoreArithmeticNs3170 G) (c : ℕ) : (c + 2) * (c + 2) ≤ G c := by
  calc (c + 2) * (c + 2) = (c + 2) ^ 2 := (sq _).symm
    _ ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G c := hG.2 c

private theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  hG.1.monotone_iterate_of_le_map (by have := polynomial_rings_le_lem_1586 hG b; omega) hij

private theorem core_arithmetic_le_lem_3804 (hG : CoreArithmeticNs3170 G) {x b k : ℕ} (hx : x ≤ G^[k] b) :
    G x ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem core_arithmetic_le_lem_4478 (hG : CoreArithmeticNs3170 G) {x y b k : ℕ} (hx : x ≤ G^[k] b)
    (hy : y ≤ G^[k] b) :
    x + y ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  have := witt_subspace_le_lem_1242 hG (G^[k] b)
  nlinarith

private theorem core_arithmetic_le_lem_6196 (hG : CoreArithmeticNs3170 G) {x y b k : ℕ} (hx : x ≤ G^[k] b)
    (hy : y ≤ G^[k] b) :
    x * y ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  have := witt_subspace_le_lem_1242 hG (G^[k] b)
  have := Nat.mul_le_mul hx hy
  nlinarith

private theorem core_arithmetic_le_lem_1488 (hG : CoreArithmeticNs3170 G) (n : ℕ) : n.factorial ≤ G n :=
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G n := hG.2 n

private theorem core_arithmetic_le_lem_5008 (hG : CoreArithmeticNs3170 G) {g b : ℕ} (hg : g ≤ b) :
    g + 1 ≤ G^[1] b ∧ G (coreArithmeticDef_2906 G g) ≤ G^[5] b ∧ coreArithmeticDef_1508 G g ≤ G^[6] b := by
  have h1 : g + 1 ≤ G^[1] b := by
    have := polynomial_rings_le_lem_1586 hG g
    have := hG.1 hg
    simp only [Function.iterate_one]
    omega
  have h4 : coreArithmeticDef_2906 G g ≤ G^[4] b := by
    unfold coreArithmeticDef_2906
    rw [show 4 = 3 + 1 from rfl, Function.iterate_add_apply]
    exact hG.1.iterate 3 h1
  have h5 : G (coreArithmeticDef_2906 G g) ≤ G^[5] b := core_arithmetic_le_lem_3804 hG h4
  refine ⟨h1, h5, ?_⟩
  exact core_arithmetic_le_lem_6196 hG (h1.trans (combinatorics_graph_le_lem_1586 hG b (by omega))) h5

private theorem abelian_heights_le_lem_836 (hG : CoreArithmeticNs3170 G) {g d b : ℕ} (hg : g ≤ b) (hd : d ≤ b) :
    G (coreArithmeticDef_1508 G g + d) + (d * G (coreArithmeticDef_2906 G g) + 2 * d * (G (coreArithmeticDef_2906 G g)).factorial) ≤
      G^[9] b := by
  obtain ⟨-, h5, core_arithmetic_eq_lem_23628⟩ := core_arithmetic_le_lem_5008 hG hg
  have h_le_hyp_10114 : d ≤ G^[5] b := hd.trans (combinatorics_graph_le_lem_1586 hG b (Nat.zero_le 5))
  have h_eq_hyp_34 : d ≤ G^[6] b := hd.trans (combinatorics_graph_le_lem_1586 hG b (Nat.zero_le 6))
  have hf : (G (coreArithmeticDef_2906 G g)).factorial ≤ G^[6] b :=
    (core_arithmetic_le_lem_1488 hG _).trans (core_arithmetic_le_lem_3804 hG h5)
  have h_step_hyp_43548 : 2 * d ≤ G^[6] b := by
    rw [two_mul]
    exact core_arithmetic_le_lem_4478 hG h_le_hyp_10114 h_le_hyp_10114
  have hdn : d * G (coreArithmeticDef_2906 G g) ≤ G^[7] b :=
    (core_arithmetic_le_lem_6196 hG h_le_hyp_10114 h5).trans (combinatorics_graph_le_lem_1586 hG b (by omega))
  have artin_galois_eq_lem_6832 : 2 * d * (G (coreArithmeticDef_2906 G g)).factorial ≤ G^[7] b := core_arithmetic_le_lem_6196 hG h_step_hyp_43548 hf
  have hsum : d * G (coreArithmeticDef_2906 G g) + 2 * d * (G (coreArithmeticDef_2906 G g)).factorial ≤ G^[8] b :=
    core_arithmetic_le_lem_4478 hG hdn artin_galois_eq_lem_6832
  have hs : G (coreArithmeticDef_1508 G g + d) ≤ G^[8] b :=
    core_arithmetic_le_lem_3804 hG (core_arithmetic_le_lem_4478 hG core_arithmetic_eq_lem_23628 h_eq_hyp_34)
  exact core_arithmetic_le_lem_4478 hG hs hsum

private theorem log_le_lem_1136 (d N : ℕ) :
    (d : ℝ) * N + 2 * d * Real.log (N.factorial : ℝ) ≤ (d : ℝ) * N + 2 * d * (N.factorial : ℝ) := by
  have hpos : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have diff_on_diff_exists_lem_8 := Real.log_le_sub_one_of_pos hpos
  have hd : (0 : ℝ) ≤ 2 * d := by positivity
  nlinarith

theorem abelian_heights_le_lem_248 (hG : CoreArithmeticNs3170 G) (e : ℕ → ℕ → ℕ) (g d : ℕ) :
    g + 1 ≤ coreArithmeticDef_2906 G g ∧ G (G (G g)) ≤ coreArithmeticDef_2906 G g ∧ 0 < G (coreArithmeticDef_2906 G g) ∧ G (coreArithmeticDef_2906 G g) ≤ coreArithmeticDef_1508 G g ∧
      (g + 1) * G (coreArithmeticDef_2906 G g) ≤ coreArithmeticDef_1508 G g + 1 ∧ e (coreArithmeticDef_1508 G g) d ≤ IsCoreArithmeticLePred236 G e g d ∧
      G (coreArithmeticDef_2906 G g) ≤ IsCoreArithmeticLePred236 G e g d := by
  have hc : ∀ c, c + 2 ≤ G c := polynomial_rings_le_lem_1586 hG
  have hi : g + 1 ≤ coreArithmeticDef_2906 G g := by
    have := combinatorics_graph_le_lem_1586 hG (g + 1) (Nat.zero_le 3)
    simpa [coreArithmeticDef_2906] using this
  have h3 : G (G (G g)) ≤ coreArithmeticDef_2906 G g := by
    have : G^[3] g ≤ G^[3] (g + 1) := hG.1.iterate 3 (Nat.le_succ g)
    simpa [coreArithmeticDef_2906] using this
  have hp : 0 < G (coreArithmeticDef_2906 G g) := by have := hc (coreArithmeticDef_2906 G g); omega
  have h12 : G (coreArithmeticDef_2906 G g) ≤ coreArithmeticDef_1508 G g := by
    unfold coreArithmeticDef_1508
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos g)
  refine ⟨hi, h3, hp, h12, ?_, Nat.le_add_right _ _, ?_⟩
  · unfold coreArithmeticDef_1508; omega
  · unfold IsCoreArithmeticLePred236
    have : coreArithmeticDef_2906 G g ≤ coreArithmeticDef_1508 G g := by have := hc (coreArithmeticDef_2906 G g); omega
    have := hG.1 this
    omega

theorem core_arithmetic_le_lem_1214 {H X S E₀ : ℝ} {g a b d : ℕ} (hH : 0 ≤ H) (ha : 0 < a) (hab : (g + 1) * a ≤ b + 1)
    (h_cont_hyp_184 : H ≤ a * (X + d * a)) (hS : S ≤ 1 / (b + 1) * H + E₀) : S ≤ 1 / (g + 1) * X + (E₀ + d * a) := by
  have hb : (0 : ℝ) < (g + 1) * a := by positivity
  have hab' : ((g + 1 : ℕ) : ℝ) * a ≤ (b + 1 : ℕ) := by exact_mod_cast hab
  push_cast at hab'
  have hb1 : (0 : ℝ) < b + 1 := by linarith
  have hda : (0 : ℝ) ≤ d * a := by positivity
  have h1 : 1 / (b + 1) * H ≤ 1 / ((g + 1) * a) * H := by
    apply mul_le_mul_of_nonneg_right _ hH
    exact one_div_le_one_div_of_le hb hab'
  have h2 : 1 / ((g + 1) * a) * H ≤ 1 / (g + 1) * X + d * a / (g + 1) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hb]
    have : (1 / (g + 1 : ℝ) * X + d * a / (g + 1)) * ((g + 1) * a) = a * (X + d * a) := by
      field_simp
    rw [this]; exact h_cont_hyp_184
  have h3 : d * a / (g + 1 : ℝ) ≤ d * a := div_le_self hda (by linarith)
  linarith

theorem log_le_lem_706 {G' : ℕ → ℕ} (h : Lift G G') (g d : ℕ) :
    G (IsCoreArithmeticLePred236 G (wittSubspaceDef_390 G) g d) ≤ wittSubspaceDef_390 G' g d ∧ ∀ L : ℝ, 0 ≤ L →
      L + G (coreArithmeticDef_1508 G g + d) + (d * G (coreArithmeticDef_2906 G g) + 2 * d * Real.log (G (coreArithmeticDef_2906 G g)).factorial) ≤
        L + G' (g + d) := by
  have hG := h.1
  have hb : G^[9] (g + d) ≤ G' (g + d) := (combinatorics_graph_le_lem_1586 hG _ (by omega)).trans (h.2 _)
  refine ⟨?_, fun L _ => ?_⟩
  · obtain ⟨-, -, core_arithmetic_eq_lem_23628⟩ := core_arithmetic_le_lem_5008 hG (Nat.le_add_right g d)
    have h_eq_hyp_34 : d ≤ G^[6] (g + d) :=
      (Nat.le_add_left d g).trans (combinatorics_graph_le_lem_1586 hG _ (Nat.zero_le 6))
    have h_dvd_hyp_98 : G (coreArithmeticDef_1508 G g + d) ≤ G^[8] (g + d) :=
      core_arithmetic_le_lem_3804 hG (core_arithmetic_le_lem_4478 hG core_arithmetic_eq_lem_23628 h_eq_hyp_34)
    have h_eq_hyp_8048 : G (coreArithmeticDef_1508 G g) ≤ G^[8] (g + d) :=
      (core_arithmetic_le_lem_3804 hG core_arithmetic_eq_lem_23628).trans (combinatorics_graph_le_lem_1586 hG _ (by omega))
    have h_step_hyp_48100 := core_arithmetic_le_lem_3804 hG (core_arithmetic_le_lem_4478 hG h_dvd_hyp_98 h_eq_hyp_8048)
    unfold IsCoreArithmeticLePred236 wittSubspaceDef_390
    exact h_step_hyp_48100.trans ((combinatorics_graph_le_lem_1586 hG _ (by omega)).trans (h.2 _))
  · have hn := (abelian_heights_le_lem_836 hG (Nat.le_add_right g d) (Nat.le_add_left d g)).trans hb
    have hn' := (Nat.cast_le (α := ℝ)).2 hn
    have hE := log_le_lem_1136 d (G (coreArithmeticDef_2906 G g))
    push_cast at hn'
    linarith

theorem log_le_lem_196 {G' : ℕ → ℕ} (h : Lift G G') (g d : ℕ) :
    G (IsCoreArithmeticLePred236 G (fun g _ => G g) g d) ≤ G' g ∧ ∀ L : ℝ, 0 ≤ L →
      G (coreArithmeticDef_1508 G g + d) * (1 + L) + (d * G (coreArithmeticDef_2906 G g) + 2 * d * Real.log (G (coreArithmeticDef_2906 G g)).factorial) ≤
        G' (g + d) * (1 + L) := by
  have hG := h.1
  refine ⟨?_, fun L hL => ?_⟩
  · obtain ⟨-, -, core_arithmetic_eq_lem_23628⟩ := core_arithmetic_le_lem_5008 hG (le_refl g)
    have h7 : G (coreArithmeticDef_1508 G g) ≤ G^[7] g := core_arithmetic_le_lem_3804 hG core_arithmetic_eq_lem_23628
    have h_eq_hyp_32 := core_arithmetic_le_lem_3804 hG (core_arithmetic_le_lem_4478 hG h7 h7)
    unfold IsCoreArithmeticLePred236
    exact h_eq_hyp_32.trans ((combinatorics_graph_le_lem_1586 hG _ (by omega)).trans (h.2 _))
  · have hb : G^[9] (g + d) ≤ G' (g + d) := (combinatorics_graph_le_lem_1586 hG _ (by omega)).trans (h.2 _)
    have hn := (abelian_heights_le_lem_836 hG (Nat.le_add_right g d) (Nat.le_add_left d g)).trans hb
    have hn' := (Nat.cast_le (α := ℝ)).2 hn
    have hE := log_le_lem_1136 d (G (coreArithmeticDef_2906 G g))
    have diff_on_diff_exists_lem_8 : 0 ≤ Real.log ((G (coreArithmeticDef_2906 G g)).factorial : ℝ) := Real.log_natCast_nonneg _
    push_cast at hn'
    have h_step_hyp_4904 : (0 : ℝ) ≤
        d * G (coreArithmeticDef_2906 G g) + 2 * d * Real.log ((G (coreArithmeticDef_2906 G g)).factorial : ℝ) := by
      positivity
    nlinarith

end Arithmetic2.CompleteVarieties.CoreArithmeticNs3132
