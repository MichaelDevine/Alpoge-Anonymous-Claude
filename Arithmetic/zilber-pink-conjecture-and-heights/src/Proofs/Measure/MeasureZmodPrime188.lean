module
public import Proofs.Measure.MeasurableMeasureIntegral122
public import Proofs.Measure.MeasureLinIndepZmodEq3
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.ZMod.AlgHomZmodPrime4
public import Proofs.Measure.MeasureMatrixDetLe11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs5807
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs5099

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] (D : AuxNs413 W)

theorem of_zmod_lem_91 (v : OnePoint (ZMod p)) : aux_sym_5910 p 2 (zmodDef_275 v) := by
  intro i hi
  cases v with
  | infty =>
    have := Finsupp.support_single_subset hi
    simp_all
  | coe c =>
    have h := Finsupp.support_add hi
    rcases Finset.mem_union.1 h with h | h
    · have := Finsupp.support_single_subset h
      simp_all
    · have := Finsupp.support_single_subset (Finsupp.support_smul h)
      simp_all

theorem zmod_log_eq_lem {e₁ e₂ : aux_sym_1797 → ZMod p} (he : AuxNs2909 (aux_sym_352 e₁ e₂)) :
    ∃ B : AuxNs857 p W.M, B.m.real Set.univ = Real.log p ∧
      ∀ γ, aux_sym_5666 p γ → (∀ c : ZMod p, AuxNs5099.aux_sym_378 B γ c = D.aux_sym_2265 γ fun ω => e₁ ω + c * e₂ ω) ∧
        AuxNs5099.aux_sym_378 B γ OnePoint.infty = D.aux_sym_2265 γ e₂ := by
  set E : Fin 2 → aux_sym_1797 → ZMod p := ![e₁, e₂] with h_step_41183
  have hE : AuxNs2909 fun ω α => E α ω := by
    have h := he.comp (aux_lem_18682 (finTwoArrowEquiv (ZMod p)).symm)
    convert h using 1
    funext ω α
    fin_cases α <;> simp [h_step_41183, finTwoArrowEquiv]
  obtain ⟨aux_sym_9652, h_step_12468⟩ := AuxNs2909.aux_exists_lem_448 hE
  obtain ⟨B, aux_sym_6184, hF, -, -⟩ := D.zmod_finsupp_ne_zero_lem hE h_step_12468
  refine ⟨B, by rw [aux_sym_6184]; exact D.log_eq_zero_lem_7.2.2, fun γ hγ => ⟨fun c => ?_, ?_⟩⟩
  · rw [AuxNs5099.aux_sym_378, hF γ _ hγ (ne_zero_of_zmod_lem_21 _) (of_zmod_lem_91 _)]
    congr 1
    funext ω
    simp [Fin.sum_univ_two, zmodDef_275, e, h_step_41183, Finsupp.single_apply]
  · rw [AuxNs5099.aux_sym_378, hF γ _ hγ (ne_zero_of_zmod_lem_21 _) (of_zmod_lem_91 _)]
    congr 1
    funext ω
    simp [Fin.sum_univ_two, zmodDef_275, e, h_step_41183, Finsupp.single_apply]

theorem zmod_dist_le_lem_16 {k : ℕ} (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : aux_sym_5666 p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (h_step_28272 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) {e₁ e₂ : aux_sym_1797 → ZMod p} (he : AuxNs2909 (aux_sym_352 e₁ e₂))
    (s : ℤ) :
    dist (aux_sym_5944 p (AuxNs284.aux_sym_118 k) (fun v => D.aux_sym_2265 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s)
        ((k : ℝ≥0) • (D.aux_sym_2265 (nnreal_aux_2 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.aux_sym_2265 (f - nnreal_aux_2 k f) e₂)) ≤
      2 * k * hi * √(Real.log p) / p := by
  obtain ⟨B, hm, hl⟩ := zmod_log_eq_lem D he
  have hc : Function.Injective fun i : Fin k => ((AuxNs284.aux_sym_118 k i : ℤ) : ZMod p) :=
    AuxNs284.aux_injective_lem_112 (ZMod p) p hkp
  have hN : (aux_sym_5838.aux_decl_114 p (AuxNs284.aux_sym_118 k)).card = k := aux_sym_5838.card_eq_lem_126 hc
  have h_step_24193 : aux_sym_5944 p (AuxNs284.aux_sym_118 k) (fun v => D.aux_sym_2265 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s =
      aux_sym_312 p (aux_sym_5838.aux_decl_114 p (AuxNs284.aux_sym_118 k)) (AuxNs5099.aux_sym_378 B f) (aux_sym_5838.aux_sym_118 p s) := by
    apply aux_sym_5838.eq_of_zmod_lem_11
    intro i
    show AuxNs5099.aux_sym_378 B f ((((AuxNs284.aux_sym_118 k i : ℤ) : ZMod p)) : OnePoint (ZMod p)) = _
    rw [(hl f hf).1]
    congr 1
    funext ω
    simp only [AuxNs284.aux_sym_118]
    push_cast
    ring
  rw [h_step_24193, ← (hl _ (of_nnreal_lem_131 k hf)).1, ← (hl _ (of_nnreal_lem_144 k hf)).2]
  have h := dist_log_le_of_zmod_lem_6 B (aux_sym_5838.aux_decl_114 p (AuxNs284.aux_sym_118 k)) (by omega) (s : ZMod p) hm hf hfμ hhi h_step_28272
  rw [hN] at h
  exact h

end aux_sym_9833.AuxNs5807
