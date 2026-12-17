import Proofs.Measure.MeasureIntermediateFieldMvpoly8

noncomputable section

open Filter

namespace aux_sym_5167.aux_sym_7962.Core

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

private lemma of_complex_lem_405 (hC : auxDef_12298) {U V : aux_sym_2191 X n} {J : X → ℂ} (hU : U.auxDef_10289)
    (hV : U.auxDef_8378 V J) {φ : X → ℝ} (h : U.AuxNs627 φ) : V.AuxNs627 φ :=
  (hC n X U V J hU hV).2.2.1 φ h

private lemma aux_subset_lem_88 {U V : aux_sym_2191 X n} {J : X → ℂ} (hV : U.auxDef_8378 V J) : V.Ω ⊆ U.Ω := by
  obtain ⟨-, -, ⟨h, -, h_step_54887, -⟩, -⟩ := hV
  rw [h_step_54887]
  exact fun x hx => hx.1

private lemma of_complex_lem_330 (hM : mvpolyPolyComplexDef_9) {U V : aux_sym_2191 X n} {J : X → ℂ} (hU : U.mvpolyEvalDef_9)
    (hV : U.auxDef_8378 V J) (l : Fin n) : V.AuxNs3221 fun x => U.p x l := by
  have h := (hM n X U hU).1 (MvPolynomial.X l)
  simp only [MvPolynomial.eval_X] at h
  exact hV.2.2.2.1 _ h

private lemma le_of_frequently_lem (hH : aux_sym_116.auxDef_10079) {W : aux_sym_2191 X (n + 1)} (hW : W.mvpolyEvalDef_9) {φ ψ : X → ℝ}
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
  intro h_step_4500 hE aux_sym_4697 h_step_41311 h_step_1103 n c μ t i X _ A U ψ W L hB hW hWU hWp hψ hL hμ ht h_step_39555 η hη
  obtain ⟨Λ, h_step_35466⟩ : ∃ Λ : A.AuxNs345 i → ℝ, Λ = L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (1 / t : ℝ) • W.α := ⟨_, rfl⟩
  have h_step_13895 : W.AuxNs670 W.α := (h_step_4500.aux_sym_11016 (n + 1) _ W hW.1).2.2.2.2.2.2.1
  have h_step_44441 : W.AuxNs627 L := aux_lem_23556 hL
  have hΛ : W.AuxNs627 Λ := by
    rw [h_step_35466]
    exact Submodule.add_mem _ (Submodule.sub_mem _ h_step_44441 (Submodule.smul_mem _ _ hψ))
      (Submodule.smul_mem _ _ (Submodule.subset_span h_step_13895))
  obtain ⟨r, x, h_step_42557, hxW, h_step_36602, hσ⟩ := h_step_41311 n c μ t _ W Λ hW hΛ hμ ht h_step_39555
  obtain ⟨V, χ, hWV, h_step_30129, hχ, aux_sym_9549, hdim⟩ := h_step_1103 n r _ W x hW h_step_42557 hxW
  have hV : V.auxDef_10289 := (h_step_4500.change (n + 1) _ W V 1 hW hWV).1
  have h_step_55460 : V.AuxNs179 (L + (μ : ℝ) • χ) :=
    aux_lem_31806 h_step_4500.aux_sym_11016 hV.1 (of_complex_lem_20 h_step_4500.change hW hWV hL) hχ μ
  have h_step_5024 : ∀ j (h : i ≤ j), W.AuxNs151 (A.aux_sym_302 h) ((A.N j).relIndex (A.N i)) :=
    fun j h => ((aux_sym_4697 X A j).2.2.2.2.2 i h).2.2 (n + 1) W
  by_cases hfr : ∃ᶠ j in atTop, ∃ h : i ≤ j,
      η * (A.N j).relIndex (A.N i) ≤ (dim ((V.pull (A.aux_sym_302 h)).aux_decl_379 ((L + (μ : ℝ) • χ) ∘ A.aux_sym_302 h)) : ℝ)
  · exfalso
    have h_step_14081 : V.AuxNs627 (ψ ∘ A.proj i) := of_complex_lem_405 h_step_4500.change hW hWV hψ
    have hβ : V.AuxNs627 (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i)) :=
      Submodule.sub_mem _ (aux_lem_23556 h_step_55460) (Submodule.smul_mem _ _ h_step_14081)
    have h_step_12289 : 0 < (A.N i).index := (aux_sym_4697 X A i).1
    have h_step_10762 : ∀ V' J, V.auxDef_8378 V' J → 0 ≤ V'.aux_sym_8850 (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i)) := by
      intro V' J h_step_14616
      obtain ⟨hV', -, -, h_step_31133⟩ := h_step_4500.change (n + 1) _ V V' J hV h_step_14616
      have h_step_22477 : V'.AuxNs179 (L + (μ : ℝ) • χ) := of_complex_lem_20 h_step_4500.change hV h_step_14616 h_step_55460
      have h_step_14092 : V'.AuxNs627 (ψ ∘ A.proj i) := of_complex_lem_405 h_step_4500.change hV h_step_14616 h_step_14081
      refine le_of_frequently_lem hE.aux_sym_8654 hV'.1 (aux_lem_23556 h_step_22477) h_step_14092 ?_
      have hmaps : Set.MapsTo (A.proj i) V'.Ω U.Ω :=
        fun y hy => hWU (aux_subset_lem_88 hWV (aux_subset_lem_88 h_step_14616 hy))
      have aux_sym_3024 : ∀ l, V'.AuxNs3221 fun y => U.p (A.proj i y) l := by
        intro l
        have h := of_complex_lem_330 h_step_4500.aux_sym_11016 hV.1 h_step_14616 l
        simpa [h_step_30129, hWp] using h
      refine hB i n V' (L + (μ : ℝ) • χ) (η / (A.N i).index) hV' hmaps aux_sym_3024 h_step_22477 (by positivity) ?_
      refine hfr.mono fun j ⟨h, hj⟩ => ⟨h, ?_⟩
      have h_step_53038 : V.AuxNs151 (A.aux_sym_302 h) ((A.N j).relIndex (A.N i)) :=
        ((h_step_4500.change (n + 1) _ W V 1 hW hWV).2.2.2 _ (A.aux_sym_302 h) _ (h_step_5024 j h)).1
      have hcont : ContinuousOn ((L + (μ : ℝ) • χ) ∘ A.aux_sym_302 h) (A.aux_sym_302 h ⁻¹' V.Ω) :=
        ((h_step_4500.aux_sym_11016 (n + 1) _ V hV.1).2.2.2.2.2.2.2.2 _ (aux_lem_23556 h_step_55460)).1.comp
          ((aux_sym_4697 X A j).2.2.2.2.2 i h).2.1.continuous.continuousOn fun _ hz => hz
      rw [((h_step_31133 _ (A.aux_sym_302 h) _ h_step_53038).2.2.2.2 _ hcont).2.2.2]
      have hidx : ((A.N j).index : ℝ) = (A.N j).relIndex (A.N i) * (A.N i).index := by
        exact_mod_cast (Subgroup.relIndex_mul_index (A.anti h)).symm
      have hI : ((A.N i).index : ℝ) ≠ 0 := by positivity
      rw [hidx, show η / (A.N i).index * ((A.N j).relIndex (A.N i) * (A.N i).index : ℝ) =
        η * (A.N j).relIndex (A.N i) by field_simp]
      exact hj
    obtain ⟨k, hk, g, hg, hg0⟩ := hE.dual n _ V _ hV hβ (Or.inr h_step_10762) (1 / t) (by positivity)
    have h_step_30271 : V.α = W.α := by
      funext y
      simp only [aux_sym_2191.α, h_step_30129]
    have h_step_55675 : (k : ℝ) • (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (1 / t : ℝ) • V.α) =
        (k : ℝ) • Λ + ((k * μ : ℕ) : ℝ) • χ := by
      rw [h_step_30271, h_step_35466]
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      ring
    rw [h_step_55675] at hg
    obtain ⟨g', hg', hgg', h_step_17180⟩ := aux_sym_9549 ((k : ℝ) • Λ) (k * μ) (Submodule.smul_mem _ _ hΛ) g hg
    have h_step_32055 : g' = 0 := hσ k hk g' hg' h_step_17180
    apply hg0
    funext y
    by_cases hy : y ∈ V.Ω
    · rw [← hgg' hy, h_step_32055]
    · exact hg.2.1 y hy
  · rw [not_frequently] at hfr
    filter_upwards [hfr] with j hj h
    have hj' : (dim ((V.pull (A.aux_sym_302 h)).aux_decl_379 ((L + (μ : ℝ) • χ) ∘ A.aux_sym_302 h)) : ℝ) <
        η * (A.N j).relIndex (A.N i) := by
      by_contra hc
      exact hj ⟨h, not_lt.mp hc⟩
    have hd := hdim (A.AuxNs345 j) (A.aux_sym_302 h) ((A.N j).relIndex (A.N i)) μ L (h_step_5024 j h) h_step_44441
    have hd' : (dim ((W.pull (A.aux_sym_302 h)).aux_decl_379 (L ∘ A.aux_sym_302 h)) : ℝ) ≤
        dim ((V.pull (A.aux_sym_302 h)).aux_decl_379 ((L + (μ : ℝ) • χ) ∘ A.aux_sym_302 h)) +
          r * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1)) := by
      exact_mod_cast hd
    have hvol : W.aux_sym_10069 (Λ + (c / t : ℝ) • W.α) =
        W.aux_sym_10069 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α) := by
      rw [h_step_35466]
      congr 1
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hvol] at h_step_36602
    have hP : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
    have h1 : 0 ≤ ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) := by positivity
    have key : (r : ℝ) * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1)) ≤
        (A.N j).relIndex (A.N i) * ((μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
          W.aux_sym_10069 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α)) := by
      calc (r : ℝ) * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1))
          = ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
              (r * (μ : ℝ) ^ (n + 1)) := by
            field_simp
        _ ≤ ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
            W.aux_sym_10069 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α) := by
            gcongr
        _ = _ := by ring
    nlinarith [hd', hj', key]

end aux_sym_5167.aux_sym_7962.Core
