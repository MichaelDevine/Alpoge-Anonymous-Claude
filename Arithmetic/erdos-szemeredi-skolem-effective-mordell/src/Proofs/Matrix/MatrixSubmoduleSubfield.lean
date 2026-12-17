module
public import Proofs.Matrix.MatrixComplexDeriv7
public import Proofs.Matrix.MatrixSubmoduleComplex4
public import Proofs.Measure.MeasureIntegralMatrixLe2
public import Proofs.IntermediateField.IntermediateFieldMatrixRingHomMem
public import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

private theorem aux_lem_21249 {M d : ℕ} (hM : 0 < M) {G : aux_sym_765 g}
    (hG : G ∈ submoduleDef_18 g M d) : AuxNs3064 ⊤ M G ∧ AuxNs6355 d G := by
  induction hG using Submodule.span_induction with
  | mem F hF =>
    exact ⟨(aux_lem_32849 hM (aux_le_lem_7236 g M hF.1)).mono le_top, hF.2⟩
  | zero =>
    exact ⟨by simpa using alg_hom_complex_of_subfield_lem (g := g) (L := ⊤) M (Subfield.zero_mem _),
      aux_lem_19906 d⟩
  | add F G _ _ hF hG => exact ⟨hF.1.add hG.1, hF.2.add hG.2⟩
  | smul a F _ hF => exact ⟨hF.1.smul (Subfield.mem_top a), hF.2.smul a⟩

private theorem eq_zero_of_complex_norm_lem_9 {g M : ℕ} {c C : ℝ} (hL : AuxNs805 g c M) (aux_sym_9176 : 0 ≤ C)
    (hC₁ : ∀ (H : aux_sym_765 g) (B e : ℕ) (S : ℝ) (x₀ : aux_sym_1936 g), AuxNs3064 ⊤ M H →
      (∀ d m, aux_sym_5547 m < B → measureIntegralLinearMapDef M d m H = 0) → x₀.1 none = 1 →
      AuxNs1503 c (matrixDef_67 x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (aux_sym_3115 M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : aux_sym_7399 (fun p => x₀.1 (some p)) s ∈ aux_sym_1936 g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (aux_sym_3115 M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1))
    (d : ℕ) (F : aux_sym_765 g) (hF : F ∈ submoduleDef_18 g M d)
    (h_step_17180 : ∀ (Γ : AuxStruct158 g M) (G : aux_sym_765 g), G ∈ submoduleDef_18 g M d → Γ.aux_decl_258 G = F →
      ∀ m, (aux_sym_5547 m : ℝ) ≤ C * (d + 1) → measureIntegralLinearMapDef M d m G = 0) : F = 0 := by
  have hsup := norm_ne_zero_lem_5 hL
  have aux_sym_7333 : 0 < M := hL.aux_sym_233
  by_contra hF0
  obtain ⟨Γ, G, x₀, S, hG, hΓ, hx1, hS, h_step_41509, aux_sym_8976, aux_sym_10764⟩ := hsup d F hF hF0
  obtain ⟨h_step_16450, h_step_43943⟩ := aux_lem_21249 aux_sym_7333 hG
  have hx : 0 ≤ C * ((d : ℝ) + 1) := mul_nonneg aux_sym_9176 (by positivity)
  have h_step_36023 : ∀ d' m, aux_sym_5547 m < ((⌊C * ((d : ℝ) + 1)⌋₊ + 1 : ℕ) : ℤ) →
      measureIntegralLinearMapDef M d' m G = 0 := by
    intro d' m hm
    rcases eq_or_ne d' d with rfl | hd
    · refine h_step_17180 Γ G hG hΓ m ?_
      have hle : aux_sym_5547 m ≤ (⌊C * ((d' : ℝ) + 1)⌋₊ : ℤ) := by
        push_cast at hm
        omega
      calc (aux_sym_5547 m : ℝ) ≤ ((⌊C * ((d' : ℝ) + 1)⌋₊ : ℤ) : ℝ) := by exact_mod_cast hle
        _ = (⌊C * ((d' : ℝ) + 1)⌋₊ : ℝ) := by push_cast; rfl
        _ ≤ C * ((d' : ℝ) + 1) := Nat.floor_le hx
    · exact aux_eq_zero_lem_468 aux_sym_7333 h_step_16450 h_step_43943 hd m
  have hB := hC₁ G _ d S x₀ h_step_16450 h_step_36023 hx1 hS h_step_41509 aux_sym_8976 fun s hs => aux_sym_10764 _
  have hlt := Nat.lt_floor_add_one (C * ((d : ℝ) + 1))
  push_cast at hB
  linarith

theorem aux_eq_zero_lem_1068 {g M : ℕ} {c : ℝ} (hL : AuxNs805 g c M) : ∃ C : ℝ,
    ∀ (d : ℕ) (F : aux_sym_765 g), F ∈ submoduleDef_18 g M d →
      (∀ (Γ : AuxStruct158 g M) (G : aux_sym_765 g), G ∈ submoduleDef_18 g M d → Γ.aux_decl_258 G = F →
        ∀ m, (aux_sym_5547 m : ℝ) ≤ C * (d + 1) → measureIntegralLinearMapDef M d m G = 0) → F = 0 := by
  obtain ⟨C₁, hC₁⟩ := complex_norm_ne_zero_lem_7 hL.aux_lem_7816 hL.aux_sym_233 hL.aux_lem_2385
  refine ⟨max C₁ 0, eq_zero_of_complex_norm_lem_9 hL (le_max_right _ _) fun H B e S x₀ hH hB hx₀ hS aux_sym_8036 aux_sym_8976 aux_sym_10764 => ?_⟩
  exact (hC₁ H B e S x₀ hH hB hx₀ hS aux_sym_8036 aux_sym_8976 aux_sym_10764).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem aux_eq_zero_lem_587 {g M : ℕ} (hL : AuxNs805 g (1 / auxDef_8725 g) M) (d : ℕ) (F : aux_sym_765 g)
    (hF : F ∈ submoduleDef_18 g M d)
    (h : ∀ (Γ : AuxStruct158 g M) (G : aux_sym_765 g), G ∈ submoduleDef_18 g M d → Γ.aux_decl_258 G = F →
      ∀ m, aux_sym_5547 m ≤ (aux_sym_4217 g M : ℤ) * (d + 1) → measureIntegralLinearMapDef M d m G = 0) : F = 0 :=
  eq_zero_of_complex_norm_lem_9 hL (Nat.cast_nonneg _) (complex_norm_ne_zero_lem_10 hL.aux_sym_233 hL.aux_lem_2385) d F hF
    fun Γ G hG hΓ m hm => h Γ G hG hΓ m (by exact_mod_cast hm)

theorem aux_eq_zero_lem_1150 (h : auxDef_358) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → ∃ C : ℝ,
    ∀ (d : ℕ) (F : aux_sym_765 g), F ∈ submoduleDef_18 g M d →
      (∀ (Γ : AuxStruct158 g M) (G : aux_sym_765 g), G ∈ submoduleDef_18 g M d → Γ.aux_decl_258 G = F →
        ∀ m, (aux_sym_5547 m : ℝ) ≤ C * (d + 1) → measureIntegralLinearMapDef M d m G = 0) → F = 0 := by
  obtain ⟨c, M₀, hL⟩ := aux_le_lem_2818 h g
  exact ⟨M₀, fun M hM aux_sym_7333 h4 => aux_eq_zero_lem_1068 (hL M hM aux_sym_7333 h4)⟩

end aux_sym_5167.aux_sym_6953
