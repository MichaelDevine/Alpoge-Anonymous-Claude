import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open Filter

namespace aux_sym_5167.aux_sym_7962.aux_sym_116

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma aux_lem_9344 (hM : mvpolyPolyComplexDef_9) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {B : X → ℝ}
    (hB : U.AuxNs670 B) (m : ℕ) : U.AuxNs670 ((m : ℝ) • B) := by
  obtain ⟨-, -, -, -, -, h0, -, aux_sym_1264, -⟩ := hM n X U hU
  induction m with
  | zero => simpa using h0
  | succ m ih => simpa [add_smul] using aux_sym_1264 _ _ ih hB

private lemma aux_lem_31806 (hM : mvpolyPolyComplexDef_9) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9)
    {φ χ : X → ℝ} (hφ : U.AuxNs179 φ) (hχ : U.AuxNs179 χ) (m : ℕ) : U.AuxNs179 (φ + (m : ℝ) • χ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hχ
  have aux_sym_1264 := (hM n X U hU).2.2.2.2.2.2.2.1
  refine ⟨B + (m : ℝ) • C, B' + (m : ℝ) • C', aux_sym_1264 _ _ hB (aux_lem_9344 hM hU hC m),
    aux_sym_1264 _ _ hB' (aux_lem_9344 hM hU hC' m), ?_⟩
  rw [smul_sub]
  abel

private lemma aux_lem_23556 {U : aux_sym_2191 X n} {φ : X → ℝ} (h : U.AuxNs179 φ) : U.AuxNs627 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma of_complex_lem_20 (hC : auxDef_12298) {U V : aux_sym_2191 X n} {J : X → ℂ} (hU : U.auxDef_10289)
    (hV : U.auxDef_8378 V J) {φ : X → ℝ} (h : U.AuxNs179 φ) : V.AuxNs179 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  obtain ⟨-, h_step_31574, -⟩ := hC n X U V J hU hV
  exact ⟨B, B', h_step_31574 B hB, h_step_31574 B' hB', rfl⟩

private lemma le_of_frequently_lem (hH : auxDef_10079) {W : aux_sym_2191 X (n + 1)} (hW : W.mvpolyEvalDef_9) {φ ψ : X → ℝ}
    (hφ : W.AuxNs627 φ) (hψ : W.AuxNs627 ψ)
    (h_step_25427 : ∃ᶠ l in aux_sym_51 n, (W.aux_sym_215 l).aux_sym_327 ψ ≤ 2 * (W.aux_sym_215 l).aux_sym_327 φ) :
    0 ≤ W.aux_sym_8850 (φ - (1 / 2 : ℝ) • ψ) := by
  obtain ⟨h_step_53332, -⟩ := hH n X W hW
  have hφ' := h_step_53332 φ hφ
  have hψ' := h_step_53332 ψ hψ
  obtain ⟨l, hl, hlφ, h_step_9456⟩ := (h_step_25427.and_eventually (hφ'.1.and hψ'.1)).exists
  have hneg : W.AuxNs627 ((-(1 / 2 : ℝ)) • ψ) := Submodule.smul_mem _ _ hψ
  rw [sub_eq_add_neg, ← neg_smul, hφ'.2.2 _ hneg, hψ'.2.1]
  rw [hlφ, h_step_9456] at hl
  linarith

theorem aux_lem_9744 : auxDef_10808 := by
  intro h_step_4500 h_step_46273 h_step_13557 h_step_41311 h_step_1103 h_step_26079 n d μ E X _ U y L hE hU hy hL hμ η hη
  obtain ⟨Λ, h_step_35466⟩ : ∃ Λ : X → ℝ, Λ = L - (1 / 2 : ℝ) • aux_sym_18 y + U.α := ⟨_, rfl⟩
  obtain ⟨h_step_26246, -, -, h_step_43591, hcover, -⟩ := h_step_26079 (n + 1) d X U y hU.1 hy
  have h_step_13895 : U.AuxNs670 U.α := (h_step_4500.aux_sym_11016 (n + 1) X U hU.1).2.2.2.2.2.2.1
  have h_step_44441 : U.AuxNs627 L := aux_lem_23556 hL
  have hΛ : U.AuxNs627 Λ := by
    rw [h_step_35466]
    exact Submodule.add_mem _ (Submodule.sub_mem _ h_step_44441 (Submodule.smul_mem _ _ (Submodule.subset_span h_step_26246)))
      (Submodule.subset_span h_step_13895)
  obtain ⟨r, ξ, h_step_15221, h_step_16057, h_step_36602, hσ⟩ := h_step_41311 n μ X U Λ hU hΛ hμ
  obtain ⟨V, χ, hUV, h_step_30129, hχ, aux_sym_9549, hdim⟩ := h_step_1103 n r X U ξ hU h_step_15221 h_step_16057
  have hV : V.auxDef_10289 := (h_step_4500.change (n + 1) X U V 1 hU hUV).1
  have h_step_55460 : V.AuxNs179 (L + (μ : ℝ) • χ) :=
    aux_lem_31806 h_step_4500.aux_sym_11016 hV.1 (of_complex_lem_20 h_step_4500.change hU hUV hL) hχ μ
  by_cases hfr : ∃ᶠ j in atTop,
      η * (E j).deg ≤ (dim ((V.pull ((E j).proj y)).aux_decl_379 ((L + (μ : ℝ) • χ) ∘ (E j).proj y)) : ℝ)
  · exfalso
    have hyV : V.continuousDef_25 y := h_step_43591 V 1 hUV
    obtain ⟨h_step_14081, -, -, -, h_step_5351, -⟩ := h_step_26079 (n + 1) d X V y hV.1 hyV
    have hβ : V.AuxNs627 (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • aux_sym_18 y) :=
      Submodule.sub_mem _ (aux_lem_23556 h_step_55460) (Submodule.smul_mem _ _ (Submodule.subset_span h_step_14081))
    have h_step_10762 : ∀ V' J, V.auxDef_8378 V' J → 0 ≤ V'.aux_sym_8850 (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • aux_sym_18 y) := by
      intro V' J h_step_14616
      obtain ⟨hV', -, -, h_step_31133⟩ := h_step_4500.change (n + 1) X V V' J hV h_step_14616
      have h_step_44112 : V'.continuousDef_25 y := (h_step_26079 (n + 1) d X V y hV.1 hyV).2.2.2.1 V' J h_step_14616
      have h_step_14092 : V'.AuxNs670 (aux_sym_18 y) := (h_step_26079 (n + 1) d X V' y hV'.1 h_step_44112).1
      have h_step_22477 : V'.AuxNs179 (L + (μ : ℝ) • χ) := of_complex_lem_20 h_step_4500.change hV h_step_14616 h_step_55460
      refine le_of_frequently_lem h_step_46273 hV'.1 (aux_lem_23556 h_step_22477) (Submodule.subset_span h_step_14092) ?_
      refine hE n X V' y (L + (μ : ℝ) • χ) η hV' h_step_44112 h_step_22477 hη ?_
      refine hfr.mono fun j hj => ?_
      obtain ⟨h_step_11239, h_step_41121⟩ := h_step_5351 (E j)
      have hcont : ContinuousOn ((L + (μ : ℝ) • χ) ∘ (E j).proj y) ((E j).proj y ⁻¹' V.Ω) :=
        ((h_step_4500.aux_sym_11016 (n + 1) X V hV.1).2.2.2.2.2.2.2.2 _ (aux_lem_23556 h_step_55460)).1.comp
          h_step_11239.continuousOn fun _ hz => hz
      rw [((h_step_31133 _ ((E j).proj y) (E j).deg h_step_41121).2.2.2.2 _ hcont).2.2.2]
      exact hj
    obtain ⟨k, hk, h, hh, aux_sym_8602⟩ := h_step_13557 n X V _ hV hβ (Or.inr h_step_10762) 1 one_pos
    have h_step_30271 : V.α = U.α := by
      funext x
      simp only [aux_sym_2191.α, h_step_30129]
    have h_step_55675 : (k : ℝ) • (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • aux_sym_18 y + (1 : ℝ) • V.α) =
        (k : ℝ) • Λ + ((k * μ : ℕ) : ℝ) • χ := by
      rw [h_step_30271, h_step_35466]
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      ring
    rw [h_step_55675] at hh
    obtain ⟨g, hg, hgf, h_step_13826⟩ := aux_sym_9549 ((k : ℝ) • Λ) (k * μ) (Submodule.smul_mem _ _ hΛ) h hh
    have hg0 : g = 0 := hσ k hk g hg h_step_13826
    apply aux_sym_8602
    funext x
    by_cases hx : x ∈ V.Ω
    · rw [← hgf hx, hg0]
    · exact hh.2.1 x hx
  · rw [not_frequently] at hfr
    filter_upwards [hfr] with j hj
    rw [not_le] at hj
    have hd := hdim ((E j).Over y) ((E j).proj y) (E j).deg μ L (hcover (E j)).2 h_step_44441
    have hd' : (dim ((U.pull ((E j).proj y)).aux_decl_379 (L ∘ (E j).proj y)) : ℝ) ≤
        dim ((V.pull ((E j).proj y)).aux_decl_379 ((L + (μ : ℝ) • χ) ∘ (E j).proj y)) +
          r * ((E j).deg * U.aux_sym_377 * (μ + n).choose (n + 1)) := by
      exact_mod_cast hd
    have hvol : U.aux_sym_10069 (Λ + (μ : ℝ) • U.α) = U.aux_sym_10069 (L - (1 / 2 : ℝ) • aux_sym_18 y + (μ + 1 : ℝ) • U.α) := by
      rw [h_step_35466, add_smul, one_smul]
      congr 1
      abel
    rw [hvol] at h_step_36602
    have hP : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
    have h1 : 0 ≤ ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) := by positivity
    have key : (r : ℝ) * ((E j).deg * U.aux_sym_377 * (μ + n).choose (n + 1)) ≤
        (E j).deg * ((μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
          U.aux_sym_10069 (L - (1 / 2 : ℝ) • aux_sym_18 y + (μ + 1 : ℝ) • U.α)) := by
      calc (r : ℝ) * ((E j).deg * U.aux_sym_377 * (μ + n).choose (n + 1))
          = ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) * (r * U.aux_sym_377 * (μ : ℝ) ^ (n + 1)) := by
            field_simp
        _ ≤ ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
            U.aux_sym_10069 (L - (1 / 2 : ℝ) • aux_sym_18 y + (μ + 1 : ℝ) • U.α) := mul_le_mul_of_nonneg_left h_step_36602 h1
        _ = _ := by ring
    nlinarith [hd', hj, key]

end aux_sym_5167.aux_sym_7962.aux_sym_116
