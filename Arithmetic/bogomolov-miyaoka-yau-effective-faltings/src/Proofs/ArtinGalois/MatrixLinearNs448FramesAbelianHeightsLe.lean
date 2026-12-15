import Proofs.MatrixLinear.MatrixLinearNs448MatrixLinearEqPart2
import Proofs.ArtinGalois.MatrixLinearNs448SumEq2376

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs448

open Module IntermediateField
open scoped NNReal

section Frames

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'}

theorem MatrixLinearNs1310.abelian_heights_le_lem_8 (hf : MatrixLinearNs1310 b ν f) (a : Fin r → Ω) (i : Fin r) : b (a i) ≤ ν (∑ l, a l • f l) := by
  rw [hf]
  exact Finset.le_sup (f := fun l => b (a l)) (Finset.mem_univ i)

theorem sum_le_of_submodule_lem_6 (hf : MatrixLinearNs1310 b ν f) (hf' : MatrixLinearNs1310 b ν' f') {p : V × V'}
    (h1 : p.1 ∈ Submodule.span Ω (Set.range f)) (h2 : p.2 ∈ Submodule.span Ω (Set.range f')) {s : ℝ≥0}
    (hs : ν p.1 ⊔ ν' p.2 ≤ s) (hs1 : s ≤ 1) :
    ∃ a x : Fin r → Ω, p = (∑ i, a i • f i, ∑ i, x i • f' i) ∧ ∀ i, b (x i) ≤ 1 ∧ b (a i - x i) ≤ s := by
  obtain ⟨a, ha⟩ := MatrixLinearNs1310.submodule_mem_lem_4 p.1 h1
  obtain ⟨x, hx⟩ := MatrixLinearNs1310.submodule_mem_lem_4 p.2 h2
  refine ⟨a, x, Prod.ext ha hx, fun i => ?_⟩
  have hai : b (a i) ≤ s := by
    have := MatrixLinearNs1310.abelian_heights_le_lem_8 hf a i
    rw [← ha] at this
    exact this.trans (le_sup_left.trans hs)
  have hxi : b (x i) ≤ s := by
    have := MatrixLinearNs1310.abelian_heights_le_lem_8 hf' x i
    rw [← hx] at this
    exact this.trans (le_sup_right.trans hs)
  exact ⟨hxi.trans hs1, (b.map_sub _ _).trans (max_le hai hxi)⟩

end Frames

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : CoreArithmeticNs172 L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ} {j : V ≃+ V'}
  {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {ν' : ArtinGaloisDefsNs6 L t → V' → ℝ≥0} {e : Fin r → V}

theorem submodule_exp_iff_lem {b : ArtinGaloisDefsNs6 L t} {p : V × V'} :
    p ∈ core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b ↔ (p.1 ∈ linear_recurrence_le_lem N e ∧ p.2 = j p.1 ∧ ν b p.1 ≤ 1 ∧ ν' b p.2 ≤ 1) ∨
      (p.1 ∈ Submodule.span Ω (Set.range e) ∧ p.2 ∈ Submodule.span Ω (Set.range (j ∘ e)) ∧
        ((ν b p.1 ⊔ ν' b p.2 : ℝ≥0) : ℝ) ≤ Real.exp (-IsMatrixLinearMemPred78 N σ b)) :=
  Iff.rfl

theorem submodule_mem_lem_102 : linear_recurrence_le_lem N e ⊆ Submodule.span Ω (Set.range e) := by
  rintro _ ⟨g, -, rfl⟩
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem submodule_mem_lem_16 (h_step_hyp_57022 : PolynomialRingsNs2126 N σ j ν ν' e) {v : V} (core_arithmetic_eq_lem_15176 : v ∈ Submodule.span Ω (Set.range e)) :
    j v ∈ Submodule.span Ω (Set.range (j ∘ e)) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp core_arithmetic_eq_lem_15176
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [h_step_hyp_57022.mvpoly_poly_eq_lem_416]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem artin_galois_subset_lem_22 (h_step_hyp_57022 : PolynomialRingsNs2126 N σ j ν ν' e) (b : ArtinGaloisDefsNs6 L t) :
    core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b ⊆ both Ω j e := by
  intro p hp
  rcases submodule_exp_iff_lem.mp hp with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -⟩
  · have core_arithmetic_eq_lem_15176 := submodule_mem_lem_102 h1
    exact Submodule.mem_prod.mpr ⟨core_arithmetic_eq_lem_15176, h2 ▸ submodule_mem_lem_16 h_step_hyp_57022 core_arithmetic_eq_lem_15176⟩
  · exact Submodule.mem_prod.mpr ⟨h1, h2⟩

theorem artin_galois_prop_of_submodule_exp_lem {b : ArtinGaloisDefsNs6 L t} {f : Fin r → V} {f' : Fin r → V'} {w : Ω}
    (matrix_eq_lem_1888 : Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e))
    (h_eq_hyp_9520 : Submodule.span Ω (Set.range f') = Submodule.span Ω (Set.range (j ∘ e)))
    (matrix_linear_eq_lem_5150 : ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-IsMatrixLinearMemPred78 N σ b)) (hlg : matrixLinearDef_900 (b.1 w) = IsMatrixLinearMemPred78 N σ b)
    (key : Submodule.span Ω (core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b) =
        (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) ∧
      AbelianHeightsNs22 b.1 (expDef_2 b.1 (core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b))
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (expDef_2 b.1 (core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b))
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) = r * matrixLinearDef_900 (b.1 w) ∧
      ∀ p ∈ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')),
        ν b p.1 ⊔ ν' b p.2 ≤ expDef_2 b.1 (core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b) p ∧
          b.1 w * expDef_2 b.1 (core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b) p ≤ ν b p.1 ⊔ ν' b p.2) :
    Submodule.span Ω (core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b) = both Ω j e ∧ AbelianHeightsNs22 b.1 (matrixLinearDef_206 N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (matrixLinearDef_206 N σ j ν ν' e b) (both Ω j e) = r * IsMatrixLinearMemPred78 N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ matrixLinearDef_206 N σ j ν ν' e b p ∧
        Real.exp (-IsMatrixLinearMemPred78 N σ b) * matrixLinearDef_206 N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  have h_eq_hyp_3546 : both Ω j e = (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) := by
    rw [matrix_eq_lem_1888, h_eq_hyp_9520]
    rfl
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := key
  rw [h_eq_hyp_3546]
  unfold matrixLinearDef_206
  refine ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, ?_, fun p hp => ⟨(linear_recurrence_eq_lem_844 p hp).1, ?_⟩⟩
  · rw [← hlg]
    exact linear_recurrence_eq_lem_320
  · rw [← matrix_linear_eq_lem_5150]
    exact_mod_cast (linear_recurrence_eq_lem_844 p hp).2

end Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs448
