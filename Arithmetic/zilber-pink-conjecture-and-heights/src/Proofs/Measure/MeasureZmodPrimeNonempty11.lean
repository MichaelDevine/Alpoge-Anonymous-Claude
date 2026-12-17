module
public import Proofs.Measure.MeasureSubgroupZmod6
public import Proofs.Measure.MeasureZmodPrime171

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxStruct27
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone aux_sym_9833.AuxNs6633 aux_sym_9833.AuxNs1532

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

theorem eventually_filter_nonempty_of_zmod_lem (aux_sym_9860 : aux_sym_10109 D) (hw : auxDef_5356) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : NnrealStruct4 t lam e S k i₀ n om) {I₀ : Finset aux_sym_247} {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)} (hU : AuxNs2909 (aux_sym_352 h_step_36706 h_step_26997))
    {V : Fin 2 → aux_sym_1797 → ℤ} (hV : ∀ i, DependsOn (V i) (I₀ : Set aux_sym_247)) {τ₀ : ℝ} (aux_sym_1041 : AuxNs1163 τ₀ ![h_step_36706, h_step_26997] V)
    {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J] {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ}
    {Lv : Λ → aux_sym_1797 → ℤ} {η δ ζ ρ : ℝ} (hL : aux_sym_57 W n h_step_36706 h_step_26997 I₀ N' η ζ ρ S ν a a' sl Lv) (hcard : N'.card = k)
    (hS : 1 ≤ S) (hn : (n : ℝ) ≤ S) (hnp : n * Real.log p ≤ S) (h_step_33908 : aux_sym_2804 (aux_sym_9505 W (aux_sym_9859 I₀)) + 1 ≤ S)
    (ht : 1 ≤ t) (hζ : ζ ≤ 1) (aux_sym_4691 : 0 ≤ ζ) (aux_sym_9068 : 3 ≤ k) (aux_sym_7550 : k * t ≤ p) (hτ : τ₀ ≤ 1 / 8)
    (aux_sym_6897 : 8 * (S + n + 2) * Real.sqrt (Real.binEntropy (4 * τ₀) + 4 * τ₀ * (n * Real.log p)) ≤ δ ^ 2 / 4)
    (hη : 0 ≤ η) (aux_sym_6355 : δ ^ 2 / 4 + 2 * η + AuxNs4950.aux_decl_880 S k ≤ δ ^ 2) (hδ1 : δ ^ 2 ≤ 1) (aux_sym_6035 : 0 < δ) :
    ∀ᶠ I in atTop, ∀ [Fintype (Lift.subgroupFinsetDef_8 (aux_sym_9859 I₀) I)],
      Nonempty (SubgroupZmodDistStruct aux_sym_9860 n h_step_36706 h_step_26997 t lam e S k i₀ om I₀ (Lift.subgroupFinsetDef_8 (aux_sym_9859 I₀) I) N' ν a a' sl Lv
        (AuxNs4950.aux_decl_880 S k) (1 / k) δ S η (δ ^ 2 / 4) ζ ρ) := by
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h_step_2350 : (0 : ℝ) ≤ S + n + 2 := by positivity
  have h_step_36042 := log_sqrt_of_zmod_lem_2 aux_sym_9860 hV aux_sym_1041 hτ h_step_2350
  have hHN : zmodNnrealFinsetDef_9 aux_sym_9860 n I₀ ![h_step_36706, h_step_26997] (δ ^ 2 / 4) (S + n + 2) := by
    intro a c ha hc ha' hc' v
    exact (h_step_36042 a c ha hc ha' hc' v).mono aux_sym_6897
  have h_step_8109 : (aux_sym_9833.Field.AuxNs305.AuxStruct27.zmodFinsetDef_16 N').card = k := by
    classical
    unfold aux_sym_9833.Field.AuxNs305.AuxStruct27.zmodFinsetDef_16
    rw [Finset.card_image_of_injective _ OnePoint.coe_injective]
    exact hcard
  have h_step_23905 : (0 : ℝ) < 1 / k := by positivity
  obtain ⟨T⟩ := card_nonempty_of_zmod_log_lem (aux_sym_9860 := aux_sym_9860) hw h hU (N' := aux_sym_9833.Field.AuxNs305.AuxStruct27.zmodFinsetDef_16 N') (by omega) h_step_23905 hS hn hnp
    le_rfl ht
  have eT : 10 * S ^ 2 * (((aux_sym_9833.Field.AuxNs305.AuxStruct27.zmodFinsetDef_16 N').card : ℝ)⁻¹ + 1 / k) = AuxNs4950.aux_decl_880 S k := by
    rw [h_step_8109]
    simp [AuxNs4950.aux_decl_880, one_div]
  rw [eT] at T
  have aux_sym_5513 : 1 / (k : ℝ) ≤ AuxNs4950.aux_decl_880 S k := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS
    have hki : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.2 aux_sym_6142.le
    simp only [AuxNs4950.aux_decl_880, one_div]
    nlinarith
  have aux_sym_398 : ∀ᶠ I in atTop, ∀ s : ZMod p,
      dist (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 (aux_sym_9859 I₀) I)
        (aux_decl_921 (aux_sym_9859 I₀) (zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_9 t lam e om n) (nnrealDef_130 t lam e om n) h_step_36706 h_step_26997
          (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • finsetDef_215 W I₀))
        (aux_decl_921 (aux_sym_9859 I₀) (aux_decl_921 (aux_sym_9859 I₀) (zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_9 t lam e om n)
          (nnrealDef_130 t lam e om n) h_step_36706 h_step_26997 (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • finsetDef_215 W I₀)) ≤
        δ ^ 2 / 4 :=
    Filter.eventually_all.2 fun s => Lift.eventually_filter_le_lem_116 (aux_sym_1069.of_finset_lem_390 _) _ (by positivity)
  filter_upwards [aux_sym_398] with I hI
  intro _
  refine ⟨?_⟩
  exact
    { hw := hw
      hyps := h
      aux_sym_4795 := hU
      T := T
      aux_sym_5513 := aux_sym_5513
      hM := hS
      hn := hn
      hnp := hnp
      hSM := le_rfl
      aux_sym_4066 := h_step_33908
      ht := ht
      hH := hHN
      lifts := hL
      hcard := hcard
      hζ := hζ
      aux_sym_9068 := aux_sym_9068
      aux_sym_7550 := aux_sym_7550
      hG := fun g hg => hg.1
      hpr := hI
      hη := hη
      aux_sym_6897 := by positivity
      aux_sym_6355 := aux_sym_6355
      hδ1 := hδ1
      aux_sym_6035 := aux_sym_6035.le
      aux_sym_6898 := h_step_23905.le
      aux_sym_4691 := aux_sym_4691 }

end aux_sym_9833.Field.AuxNs305.AuxStruct27
