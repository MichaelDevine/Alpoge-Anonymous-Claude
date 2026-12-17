import Proofs.WittVector.MeasureWittZmod
import Proofs.Measure.MeasurableMeasureZmodEq3

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (zmodPrimeDef_17)

section Points
variable {ι V : Type} {p : ℕ} [Fact p.Prime]

open Classical in
private def auxDef_7152 (y : V → ι → AuxNs265 p) : aux_sym_7815 (AuxNs4792 ι V) → Finset (ι → AuxNs265 p)
  | .atom (.t v _ _) => {y v}
  | .atom (.c _ _) => ∅
  | .sup x x' => auxDef_7152 y x ∪ auxDef_7152 y x'
  | .inf x x' => auxDef_7152 y x ∪ auxDef_7152 y x'

private theorem eq_of_finset_lem_295 (y : V → ι → AuxNs265 p) {q : AuxNs4792 ι V → Prop} {s : Finset (ι → AuxNs265 p)} :
    ∀ {x : aux_sym_7815 (AuxNs4792 ι V)}, x.AuxNs366 q → auxDef_7152 y x ⊆ s →
      x.AuxNs366 fun a => q a ∧ ∀ v T θ, a = .t v T θ → y v ∈ s
  | .atom (.t v T θ), hx, hs => ⟨hx, fun v' T' θ' e => by
      cases e
      exact hs (by simp [auxDef_7152])⟩
  | .atom (.c _ _), hx, _ => ⟨hx, fun _ _ _ e => by cases e⟩
  | .sup _ _, hx, hs => ⟨eq_of_finset_lem_295 y hx.1 (fun _ h => hs (by simp [auxDef_7152, h])),
      eq_of_finset_lem_295 y hx.2 (fun _ h => hs (by simp [auxDef_7152, h]))⟩
  | .inf _ _, hx, hs => ⟨eq_of_finset_lem_295 y hx.1 (fun _ h => hs (by simp [auxDef_7152, h])),
      eq_of_finset_lem_295 y hx.2 (fun _ h => hs (by simp [auxDef_7152, h]))⟩
end Points

theorem aux_lem_30837 : auxDef_3355 := by
  classical
  intro h_step_23341 aux_sym_6647 aux_sym_1515 h_step_12206 h_step_25479 ι _ _ dep n k aux_sym_8036 h_step_32633 h_step_36732 ε hε aux_sym_3785 h_step_18298 h_step_47369 A ρ v₀ σ₀ hA aux_sym_6589 par
  have hne' : Nonempty (G.aux_sym_788 dep) := ⟨⟨(aux_sym_8036.some, 0), (h_step_32633 aux_sym_8036.some).1⟩⟩
  set b : ℝ := (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ)
  have h_step_38100 : 100 * (b + 1) * ε ≤ 1 := h_step_18298
  intro p _ _ W ζ ξ σ l E V y hC hU hσ hp
  obtain ⟨P, aux_sym_3450, aux_sym_476, aux_sym_2937, h_step_47036, ok, aux_sym_10069⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := aux_sym_5167.E.aux_sym_5792.aux_le_lem_4224 (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have h_step_21200 : P.Δ = ε * P.N := h_step_47036 ▸ ok.aux_sym_4008
  have h_step_26491 : P.R + P.Δ + 3 ≤ p := by
    rw [aux_sym_2937, h_step_21200, aux_sym_476, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have hdn : ∀ i, dep i ≤ n := fun i => (h_step_32633 i).2
  have base : ∀ (d : AuxStruct249 ζ (σ ^ 2) (aux_sym_10603 dep) E) (D : ℕ) (m : AuxNs462 d.aux_sym_3431 P D) (h : aux_decl_146 p (dep := dep) m.a.T D P.N),
      evalDef_17 ξ E (aux_decl_863 dep p) σ ⟨A, ε, hA, hε⟩ = (G.auxDef_7393 d ok h_step_26491 h).X.aux_sym_7933 (G.auxDef_7393 d ok h_step_26491 h).P := by
    intro d D m h
    rw [(aux_sym_6647 dep p W n ζ ξ (σ ^ 2) l E hC hU σ ⟨A, ε, hA, hε⟩).2.2.1]
    exact congrArg₂ AuxStruct315.rel (G.aux_lem_25749.aux_sym_2783 d hne' aux_sym_3450) (G.aux_lem_25749.aux_sym_2056 d hne' aux_sym_3450 aux_sym_476 h_step_21200)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · obtain ⟨d, D, m, h, -⟩ := h_step_23341 dep p W n ζ ξ (σ ^ 2) l E P ok h_step_26491 ∅ hp2 hdn hC hU
    let S := G.auxDef_7393 d ok h_step_26491 h
    have aux_sym_3679 := (abs_le.1 S.measure_card_le_lem_3).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [h_step_47036]; nlinarith
    have pos : 0 ≤ P.r * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) P.N) := aux_sym_6589.le.trans aux_sym_10069
    rw [base d D m h]
    change -(10 * b * P.ε * (P.r * volume.real (auxDef_11378 _ P.N))) ≤
      S.X.aux_sym_7933 S.P - P.r * volume.real (auxDef_11378 _ P.N) at aux_sym_3679
    nlinarith
  · obtain ⟨d, D, m, h, h_step_27897⟩ := h_step_23341 dep p W n ζ ξ (σ ^ 2) l E P ok h_step_26491 (auxDef_7152 y x ∪ auxDef_7152 y x') hp2 hdn
      hC hU
    let S := G.auxDef_7393 d ok h_step_26491 h
    have pr : ∀ a : AuxNs4792 ι V, (a.AuxNs149 k ∧ ∀ v T θ, a = .t v T θ → y v ∈ auxDef_7152 y x ∪ auxDef_7152 y x') →
        aux_decl_732 S ((G.AuxStruct286.S dep ⟨A, ε, hA, hε⟩ (G.auxDef_14061 (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
          (auxDef_2123 ξ E (aux_decl_863 dep p) σ)) (submoduleDef_4 p dep P.N y a) := fun a ha =>
      h_step_12206 dep p W n ζ ξ (σ ^ 2) l E d P ok h_step_26491 D m h ⟨A, ε, hA, hε⟩ σ k y a aux_sym_6647 aux_sym_1515 hC h_step_32633 aux_sym_3450 aux_sym_476 h_step_21200 ha.1
        fun v T θ e hT => h_step_27897 _ (ha.2 v T θ e) T hT
    have key := h_step_25479 dep S ((le_of_eq h_step_47036).trans aux_sym_3785) (AuxNs4792 ι V)
      (fun a => (G.AuxStruct286.S dep ⟨A, ε, hA, hε⟩ (G.auxDef_14061 (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
        (auxDef_2123 ξ E (aux_decl_863 dep p) σ)) (submoduleDef_4 p dep P.N y) x x'
      ((eq_of_finset_lem_295 y hx Finset.subset_union_left).mono pr)
      ((eq_of_finset_lem_295 y hx' Finset.subset_union_right).mono pr)
    have h_step_3846 : AuxStruct286.N ⟨A, ε, hA, hε⟩ * σ = P.N := aux_sym_476.symm
    simp only [evalDef_33, auxDef_13695, aux_sym_7815.eval_eq_lem_132]
    rw [h_step_3846, base d D m h]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.aux_lt_lem_442.le)
    change aux_sym_5167.E.aux_sym_5792.aux_sym_10846 (aux_sym_5167.E.aux_sym_5792.aux_sym_5 dep) * _ * P.ε ≤ 1 / (k : ℝ)
    rw [h_step_47036]
    have hw' : ((aux_decl_877 x : ℝ) + aux_decl_877 x') ≤ k := by exact_mod_cast hw
    have hw0 : (0 : ℝ) ≤ (aux_decl_877 x : ℝ) + aux_decl_877 x' := by positivity
    rcases le_or_gt 0 (aux_sym_5167.E.aux_sym_5792.aux_sym_10846 (aux_sym_5167.E.aux_sym_5792.aux_sym_5 dep)) with aux_sym_9176 | aux_sym_9176
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' aux_sym_9176) hε.le).trans h_step_47369
    · have : aux_sym_5167.E.aux_sym_5792.aux_sym_10846 (aux_sym_5167.E.aux_sym_5792.aux_sym_5 dep) * ((aux_decl_877 x : ℝ) + aux_decl_877 x') * ε ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg aux_sym_9176.le hw0) hε.le
      exact this.trans (by positivity)

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
