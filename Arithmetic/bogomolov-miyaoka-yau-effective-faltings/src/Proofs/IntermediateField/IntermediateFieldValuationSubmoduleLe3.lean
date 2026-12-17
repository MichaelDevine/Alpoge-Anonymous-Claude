import Proofs.Valuation.ValuationMatrixDet7
import Proofs.IntermediateField.IntermediateFieldValuationMatrix17

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair.AuxNs1236

open Module IntermediateField
open scoped NNReal

section Frames

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'}

theorem AuxNs3290.aux_le_lem_22 (hf : AuxNs3290 b ν f) (a : Fin r → Ω) (i : Fin r) : b (a i) ≤ ν (∑ l, a l • f l) := by
  rw [hf]
  exact Finset.le_sup (f := fun l => b (a l)) (Finset.mem_univ i)

theorem sum_le_of_submodule_nnreal_lem (hf : AuxNs3290 b ν f) (hf' : AuxNs3290 b ν' f') {p : V × V'}
    (h1 : p.1 ∈ Submodule.span Ω (Set.range f)) (h2 : p.2 ∈ Submodule.span Ω (Set.range f')) {s : ℝ≥0}
    (hs : ν p.1 ⊔ ν' p.2 ≤ s) (hs1 : s ≤ 1) :
    ∃ a x : Fin r → Ω, p = (∑ i, a i • f i, ∑ i, x i • f' i) ∧ ∀ i, b (x i) ≤ 1 ∧ b (a i - x i) ≤ s := by
  obtain ⟨a, ha⟩ := AuxNs3290.aux_sym_143 p.1 h1
  obtain ⟨x, hx⟩ := AuxNs3290.aux_sym_143 p.2 h2
  refine ⟨a, x, Prod.ext ha hx, fun i => ?_⟩
  have hai : b (a i) ≤ s := by
    have := AuxNs3290.aux_le_lem_22 hf a i
    rw [← ha] at this
    exact this.trans (le_sup_left.trans hs)
  have hxi : b (x i) ≤ s := by
    have := AuxNs3290.aux_le_lem_22 hf' x i
    rw [← hx] at this
    exact this.trans (le_sup_right.trans hs)
  exact ⟨hxi.trans hs1, (b.map_sub _ _).trans (max_le hai hxi)⟩

end Frames

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : AuxNs345 L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ} {j : V ≃+ V'}
  {ν : aux_sym_3292 L t → V → ℝ≥0} {ν' : aux_sym_3292 L t → V' → ℝ≥0} {e : Fin r → V}

theorem aux_sym_632 {b : aux_sym_3292 L t} {p : V × V'} :
    p ∈ aux_decl_353 N σ j ν ν' e b ↔ (p.1 ∈ aux_sym_138 N e ∧ p.2 = j p.1 ∧ ν b p.1 ≤ 1 ∧ ν' b p.2 ≤ 1) ∨
      (p.1 ∈ Submodule.span Ω (Set.range e) ∧ p.2 ∈ Submodule.span Ω (Set.range (j ∘ e)) ∧
        ((ν b p.1 ⊔ ν' b p.2 : ℝ≥0) : ℝ) ≤ Real.exp (-auxDef_11864 N σ b)) :=
  Iff.rfl

theorem submodule_subset_lem_2 : aux_sym_138 N e ⊆ Submodule.span Ω (Set.range e) := by
  rintro _ ⟨g, -, rfl⟩
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem submodule_mem_lem_2 (h_step_50472 : AuxNs6310 N σ j ν ν' e) {v : V} (aux_sym_6589 : v ∈ Submodule.span Ω (Set.range e)) :
    j v ∈ Submodule.span Ω (Set.range (j ∘ e)) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp aux_sym_6589
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [h_step_50472.aux_sym_1933]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem aux_subset_lem_110 (h_step_50472 : AuxNs6310 N σ j ν ν' e) (b : aux_sym_3292 L t) :
    aux_decl_353 N σ j ν ν' e b ⊆ both Ω j e := by
  intro p hp
  rcases aux_sym_632.mp hp with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -⟩
  · have aux_sym_6589 := submodule_subset_lem_2 h1
    exact Submodule.mem_prod.mpr ⟨aux_sym_6589, h2 ▸ submodule_mem_lem_2 h_step_50472 aux_sym_6589⟩
  · exact Submodule.mem_prod.mpr ⟨h1, h2⟩

theorem submodule_exp_le_of_prod_lem {b : aux_sym_3292 L t} {f : Fin r → V} {f' : Fin r → V'} {w : Ω}
    (aux_sym_6822 : Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e))
    (h_step_54320 : Submodule.span Ω (Set.range f') = Submodule.span Ω (Set.range (j ∘ e)))
    (aux_sym_4200 : ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-auxDef_11864 N σ b)) (hlg : aux_sym_6360 (b.1 w) = auxDef_11864 N σ b)
    (key : Submodule.span Ω (aux_decl_353 N σ j ν ν' e b) =
        (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) ∧
      AuxNs420 b.1 (aux_sym_156 b.1 (aux_decl_353 N σ j ν ν' e b))
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (aux_sym_156 b.1 (aux_decl_353 N σ j ν ν' e b))
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) = r * aux_sym_6360 (b.1 w) ∧
      ∀ p ∈ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')),
        ν b p.1 ⊔ ν' b p.2 ≤ aux_sym_156 b.1 (aux_decl_353 N σ j ν ν' e b) p ∧
          b.1 w * aux_sym_156 b.1 (aux_decl_353 N σ j ν ν' e b) p ≤ ν b p.1 ⊔ ν' b p.2) :
    Submodule.span Ω (aux_decl_353 N σ j ν ν' e b) = both Ω j e ∧ AuxNs420 b.1 (aux_sym_1470 N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (aux_sym_1470 N σ j ν ν' e b) (both Ω j e) = r * auxDef_11864 N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ aux_sym_1470 N σ j ν ν' e b p ∧
        Real.exp (-auxDef_11864 N σ b) * aux_sym_1470 N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  have h_step_20175 : both Ω j e = (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) := by
    rw [aux_sym_6822, h_step_54320]
    rfl
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := key
  rw [h_step_20175]
  unfold aux_sym_1470
  refine ⟨aux_sym_5336, aux_sym_5555, ?_, fun p hp => ⟨(aux_sym_9236 p hp).1, ?_⟩⟩
  · rw [← hlg]
    exact aux_sym_3657
  · rw [← aux_sym_4200]
    exact_mod_cast (aux_sym_9236 p hp).2

end aux_sym_5167.AuxNs6291.Pair.AuxNs1236
