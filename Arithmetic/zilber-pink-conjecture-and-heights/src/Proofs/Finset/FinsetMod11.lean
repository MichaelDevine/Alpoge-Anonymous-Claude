module
public import Proofs.Matrix.MatrixComplexNorm11
public import Proofs.Matrix.MatrixComplexNormEq6
public import Proofs.Matrix.MatrixDetLinearMap12

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

def AuxNs805 (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  0 < c ∧ 0 < M ∧ 4 ∣ M ∧ (∀ g' ≤ g, AuxNs4809 g' M c) ∧ AuxNs3072 g c M ∧ AuxNs3072 g c (M / 2)

theorem AuxNs805.aux_lem_7816 {g M : ℕ} {c : ℝ} (h : AuxNs805 g c M) : 0 < c := h.1

theorem AuxNs805.aux_sym_233 {g M : ℕ} {c : ℝ} (h : AuxNs805 g c M) : 0 < M := h.2.1

theorem AuxNs805.aux_sym_909 {g M : ℕ} {c : ℝ} (h : AuxNs805 g c M) : 4 ∣ M := h.2.2.1

theorem AuxNs805.aux_lem_20195 {g M : ℕ} {c : ℝ} (h : AuxNs805 g c M) {g' : ℕ} (hg : g' ≤ g) :
    AuxNs4809 g' M c := h.2.2.2.1 g' hg

theorem AuxNs805.aux_lem_2385 {g M : ℕ} {c : ℝ} (h : AuxNs805 g c M) : AuxNs3072 g c M := h.2.2.2.2.1

theorem AuxNs805.aux_lem_7955 {g M : ℕ} {c : ℝ} (h : AuxNs805 g c M) : AuxNs3072 g c (M / 2) :=
  h.2.2.2.2.2

theorem AuxNs4809.aux_sym_19 {g M : ℕ} {c c' : ℝ} (h : AuxNs4809 g M c) (hc : c' ≤ c) : AuxNs4809 g M c' :=
  fun τ hτ => (h τ hτ).imp fun _ hΓ => AuxNs1503.aux_sym_19 hc hΓ

theorem AuxNs805.mono {g g' M : ℕ} {c : ℝ} (h : AuxNs805 g c M) (hg : g' ≤ g) : AuxNs805 g' c M := by
  obtain ⟨hc, hM, h4, hr, ha, aux_sym_2090⟩ := h
  exact ⟨hc, hM, h4, fun g'' h_step_55590 => hr g'' (h_step_55590.trans hg), ha.mono hg le_rfl, aux_sym_2090.mono hg le_rfl⟩

theorem aux_lem_12344 {g D M : ℕ} (hD : 0 < D) (hM : auxDef_565 g D ≤ M) : AuxNs3072 g (1 / D) M := by
  intro g' hg'
  have aux_sym_5406 : 3 ^ (g' + 16 * g' * D ^ 2) ≤ 3 ^ (g + 16 * g * D ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (by gcongr)
  have hle : auxDef_565 g' D ≤ M := le_trans (by unfold auxDef_565; gcongr; exact aux_le_lem_3919 hg') hM
  have he : 0 < auxDef_8532 g' := lt_of_lt_of_le (by norm_num) (aux_le_lem_9677 g')
  refine ⟨aux_lem_11814 (g := g') hD he hle, aux_lem_16092 (g := g') hD (le_trans ?_ hle)⟩
  unfold auxDef_565
  have h1 : 4 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 2 ≤ 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 := by
    gcongr <;> norm_num
  have h2 : 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 ≤ 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 * auxDef_8532 g' :=
    Nat.le_mul_of_pos_right _ he
  omega

theorem aux_le_lem_6810 (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → AuxNs3072 g c M := by
  have hD : 0 < ⌈1 / c⌉₊ + 1 := Nat.succ_pos _
  have hlt : 1 / c < ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  have h_step_3241 : 1 / ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) ≤ c := ((one_div_lt hc (by positivity)).mp hlt).le
  exact ⟨auxDef_565 g (⌈1 / c⌉₊ + 1), fun M hM => (aux_lem_12344 hD hM).mono le_rfl h_step_3241⟩

theorem aux_le_lem_2818 (h : auxDef_358) (g : ℕ) :
    ∃ (c : ℝ) (M₀ : ℕ), ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → AuxNs805 g c M := by
  choose c hc h_step_23599 using h
  have aux_sym_8036 : (Finset.range (g + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos g)⟩
  have hpos : 0 < (Finset.range (g + 1)).inf' aux_sym_8036 c :=
    (Finset.lt_inf'_iff aux_sym_8036).mpr fun b _ => hc b
  have hle : ∀ g' ≤ g, (Finset.range (g + 1)).inf' aux_sym_8036 c ≤ c g' := fun g' hg' =>
    Finset.inf'_le c (Finset.mem_range.mpr (Nat.lt_succ_of_le hg'))
  obtain ⟨M₀, h_step_7816⟩ := aux_le_lem_6810 g hpos
  exact ⟨_, 2 * M₀, fun M hM aux_sym_7333 h4 =>
    ⟨hpos, aux_sym_7333, h4, fun g' hg' => (h_step_23599 g' M aux_sym_7333 h4).aux_sym_19 (hle g' hg'), h_step_7816 M (by omega),
      h_step_7816 (M / 2) (by omega)⟩⟩

end aux_sym_5167.aux_sym_6953
