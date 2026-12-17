module
public import Proofs.Measure.MeasureLogNnreal21
public import Proofs.Measure.MeasureNnreal16
public import Proofs.Measure.MeasureZmodPrime195
public import Proofs.Measure.MeasureZmodPrime169
public import Proofs.Measure.MeasureZmodNnrealEq11
public import Proofs.Measure.MeasureIntegrableIntegralEq77
public import Proofs.Measure.MeasureSubgroupZmodEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem AuxNs1686.dist_log_le_of_zmod_lem_7 (w : AuxNs1686) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, AuxNs5949 n (A α)) {θ T : ℝ≥0} (hT : ∀ α μ, A α 0 μ ≤ T) {ϱ : ℝ≥0} (h_step_2350 : ∀ α i μ, A α i μ ≤ ϱ)
    {I I' : Finset aux_sym_247} (hd : Disjoint I I') {Γ Γ' : Type} {Z : aux_sym_1797 → Γ} {X' : aux_sym_1797 → Γ'} (h_step_40506 : Loc Z)
    (h_step_9377 : Loc X') (aux_sym_5944 : auxDef_10189 Z (aux_sym_9859 I)) (hZ' : auxDef_10189 (aux_sym_9859 I) Z) (hX : auxDef_10189 X' (aux_sym_9859 I')) (hX' : auxDef_10189 (aux_sym_9859 I') X')
    {Θ aux_sym_2771 : Type} [Fintype Θ] [Fintype aux_sym_2771] {F F' : aux_sym_1797 → σ → ZMod ((P : ℕ) ^ n)} {Q : aux_sym_1797 → Θ} {Q' : aux_sym_1797 → aux_sym_2771}
    (hU : AuxNs2909 (aux_sym_352 (aux_sym_352 F Q) (aux_sym_352 F' Q'))) {η₁ : ℝ}
    (h₁ : dist (aux_sym_9505 (w.core P).W' Z) (aux_sym_9505 (w.core P).W' (aux_sym_352 F Q)) ≤ η₁)
    (h₁' : dist (aux_sym_9505 (w.core P).W' X') (aux_sym_9505 (w.core P).W' (aux_sym_352 F' Q')) ≤ η₁)
    {f : σ → Γ → ZMod ((P : ℕ) ^ n)} {f' : σ → Γ' → ZMod ((P : ℕ) ^ n)} {τ' : ℝ} (h_step_13602 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4)
    (hf : ∀ α, aux_sym_297 (fun o => F o α ≠ f α (Z o)) ≤ τ') (hf' : ∀ α, aux_sym_297 (fun o => F' o α ≠ f' α (X' o)) ≤ τ') :
    dist ((((w.aux_decl_413 P n A (fun α o => F o α + F' o α) ⊞₂ θ • aux_sym_9505 (w.A.res P) X') ⊞₂ T • aux_sym_9505 (w.A.res P) Z) ⊞₂
        T • finsetDef_215 (w.A.res P) I) ⊞₂ θ • finsetDef_215 (w.A.res P) I')
      (w.aux_decl_413 P n (fun α i μ => min (A α i μ) θ) (fun α o => F o α) ⊞₂
        w.aux_decl_413 P n (fun α i μ => A α i μ - θ) (fun α o => F' o α)) ≤
      (2 * θ + 2 * T) * η₁ + 4 * (4 * ϱ * Fintype.card σ * aux_sym_406 (2 * τ') (n * Real.log P)) := by
  have h_step_41299 : AuxNs2909 F := (aux_sym_3104.1 (aux_sym_3104.1 hU).1).1
  have h_step_1377 : AuxNs2909 F' := (aux_sym_3104.1 (aux_sym_3104.1 hU).2.1).1
  have h_step_5902 : ∀ α, AuxNs5949 n (fun i μ => min (A α i μ) θ) := fun α =>
    ⟨fun m => (hA α).1 m |>.min measurable_const, ⟨θ, fun _ _ => min_le_right _ _⟩,
      fun m μ => min_le_min_right θ ((hA α).2.2.1 m μ),
      fun m hm => funext fun μ => by simp [(hA α).2.2.2 m hm]⟩
  have hAs : ∀ α, AuxNs5949 n (fun i μ => A α i μ - θ) := fun α =>
    ⟨fun m => ((continuous_sub_right θ).measurable).comp ((hA α).1 m),
      ⟨ϱ, fun m μ => tsub_le_self.trans (h_step_2350 α m μ)⟩,
      fun m μ => tsub_le_tsub_right ((hA α).2.2.1 m μ) θ,
      fun m hm => funext fun μ => by simp [(hA α).2.2.2 m hm]⟩
  have h₂ := dist_log_le_of_zmod_lem_9 (w.sys P hP) h_step_5902 (ϱ := ϱ)
    (fun α i μ => (min_le_left _ _).trans (h_step_2350 α i μ)) h_step_41299 h_step_40506 h_step_13602 hτ₁ hf
  have h₂' := dist_log_le_of_zmod_lem_9 (w.sys P hP) hAs (ϱ := ϱ)
    (fun α i μ => tsub_le_self.trans (h_step_2350 α i μ)) h_step_1377 h_step_9377 h_step_13602 hτ₁ hf'
  have key := dist_le_of_zmod_nnreal_lem_8 (w.sys P hP) hA (θ := θ) (fun α μ _ => hT α μ) hd aux_sym_5944 hZ' hX hX' hU h₁ h₁' h₂ h₂'
  rw [AuxNs1686.eq_of_zmod_nnreal_lem_21 w P hP, AuxNs1686.eq_of_zmod_nnreal_lem_21 w P hP, AuxNs1686.eq_of_zmod_nnreal_lem_21 w P hP,
    ← (w.core P).aux_eq_lem_12468 h_step_9377, ← (w.core P).aux_eq_lem_12468 h_step_40506, ← eq_of_finset_lem_386 (w.core P) I, ← eq_of_finset_lem_386 (w.core P) I',
    ← (w.core P).eq_of_nnreal_lem_250, ← (w.core P).eq_of_nnreal_lem_250, ← (w.core P).eq_of_nnreal_lem_250, ← (w.core P).eq_of_nnreal_lem_250,
    ← (w.core P).aux_eq_lem_1073, ← (w.core P).aux_eq_lem_1073, ← (w.core P).aux_eq_lem_1073, ← (w.core P).aux_eq_lem_1073,
    ← (w.core P).aux_eq_lem_1073, (w.core P).aux_lem_6748.dist_eq]
  exact key

end aux_sym_9833
