module

public import Proofs.Integration.IntegralZmodPrime3
public import Proofs.Measure.MeasureSubgroupZmodEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

def auxDef_363 {σ : Type} [DecidableEq σ] {m : ℕ} (i j : σ) (hij : i ≠ j) (s : ZMod m) :
    (σ → ZMod m) ≃ (σ → ZMod m) where
  toFun f := Function.update f i (f i + s * f j)
  invFun f := Function.update f i (f i - s * f j)
  left_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update_of_ne hij.symm]
    · simp [Function.update_of_ne h]
  right_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update_of_ne hij.symm]
    · simp [Function.update_of_ne h]

theorem zmod_lem_30 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {τ τ₀ τ' : ℝ}
    {E : σ → aux_sym_1797 → ZMod m} {V V' : σ → aux_sym_1797 → ℤ} (hE : AuxNs1163 τ E V) {i j : σ} (hij : i ≠ j) (u : ℤ)
    (h_step_41670 : aux_sym_297 (fun ω => V' i ω ≠ V i ω + u * V j ω) ≤ τ₀) (hV' : ∀ α, α ≠ i → V' α = V α)
    (hτ : 2 * τ + τ₀ ≤ τ') (h_step_31128 : 0 ≤ τ) : AuxNs1163 τ' (zmodDef_11 E i j (u : ZMod m)) V' := by
  obtain ⟨hU, hpr⟩ := hE
  have h_step_13602 : 0 ≤ τ₀ := le_trans (aux_sym_1069.aux_sym_9130 _) h_step_41670
  refine ⟨?_, fun α => ?_⟩
  · have h := aux_sym_1069.aux_lem_17925 hU (auxDef_363 i j hij (u : ZMod m))
    convert h using 1
    funext ω α
    by_cases hα : α = i
    · subst hα; simp [zmodDef_11, auxDef_363]
    · simp [zmodDef_11, auxDef_363, Function.update_of_ne hα]
  · by_cases hα : α = i
    · subst hα
      have hsub : {ω | zmodDef_11 E α j (u : ZMod m) α ω ≠ aux_sym_4713 m (V' α) ω} ⊆
          ({ω | E α ω ≠ aux_sym_4713 m (V α) ω} ∪ {ω | E j ω ≠ aux_sym_4713 m (V j) ω}) ∪
            {ω | V' α ω ≠ V α ω + u * V j ω} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra hc
        push Not at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply hω
        simp only [zmodDef_11, Function.update_self, aux_sym_4713] at h1 h2 ⊢
        rw [h1, h2, h3]
        push_cast
        ring
      calc aux_sym_297 (fun ω => zmodDef_11 E α j (u : ZMod m) α ω ≠ aux_sym_4713 m (V' α) ω)
          ≤ aux_sym_7730.real (({ω | E α ω ≠ aux_sym_4713 m (V α) ω} ∪ {ω | E j ω ≠ aux_sym_4713 m (V j) ω}) ∪
              {ω | V' α ω ≠ V α ω + u * V j ω}) := MeasureTheory.measureReal_mono hsub
        _ ≤ aux_sym_7730.real ({ω | E α ω ≠ aux_sym_4713 m (V α) ω} ∪ {ω | E j ω ≠ aux_sym_4713 m (V j) ω}) +
              aux_sym_7730.real {ω | V' α ω ≠ V α ω + u * V j ω} := MeasureTheory.measureReal_union_le _ _
        _ ≤ (aux_sym_7730.real {ω | E α ω ≠ aux_sym_4713 m (V α) ω} + aux_sym_7730.real {ω | E j ω ≠ aux_sym_4713 m (V j) ω}) +
              aux_sym_7730.real {ω | V' α ω ≠ V α ω + u * V j ω} := by
            gcongr; exact MeasureTheory.measureReal_union_le _ _
        _ ≤ (τ + τ) + τ₀ := by
            gcongr
            · exact hpr α
            · exact hpr j
            · exact h_step_41670
        _ ≤ τ' := by linarith
    · have h1 : zmodDef_11 E i j (u : ZMod m) α = E α := by
        simp [zmodDef_11, Function.update_of_ne hα]
      rw [h1, hV' α hα]
      exact (hpr α).trans (by linarith)

theorem AuxNs1686.eq_of_zmod_nnreal_lem_18 (w : AuxNs1686) (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} [Fintype σ]
    (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) :
    w.aux_decl_413 P n a E = (w.core P).aux_decl_62 (Cone.aux_decl_413 (w.sys P h) n a fun ω α => E α ω) := by
  simp only [AuxNs1686.aux_decl_413, AuxNs1686.aux_decl_194, dite_eq_left, h, Cone.aux_decl_413]
  rw [eq_of_finset_lem_235]

end aux_sym_9833
