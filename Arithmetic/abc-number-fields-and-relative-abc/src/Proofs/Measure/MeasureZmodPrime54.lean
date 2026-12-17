import Proofs.General.AuxLemmas296

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs6418
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96

theorem of_zmod_lem_125 {q : ℕ} [NeZero q] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod q}
    (h : aux_sym_1256.AuxNs2909 (fun ω α => E α ω)) (β : σ) : aux_sym_1256.AuxNs2909 (E β) :=
  h.comp (aux_sym_1256.aux_lem_30302 (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β) fun c =>
      ⟨fun _ => c, rfl⟩)

section
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n}
  {κ κ₁ : ℝ} {l : ℝ≥0}

theorem eq_of_zmod_nnreal_lem_57 (hz : ZmodDistNnrealStruct ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → aux_sym_1797 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hF : aux_sym_1256.AuxNs2909 (fun ω α => F α ω)) :
    ζ F (fun q => if q.1 = β then a q else 0) = ζ (fun _ : Unit => F β) (fun q => a (β, q.2)) := by
  let i : Unit ↪ σ := ⟨fun _ => β, fun x y _ => Subsingleton.elim x y⟩
  have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (if q.1 = β then a q else 0) = 0 := by
    intro q hq
    rw [if_neg]
    intro h
    exact hq ⟨(), h.symm⟩
  rw [hz.sub F i _ hF hc]
  congr 1
  funext q
  exact if_pos rfl

theorem dist_sum_le_of_zmod_lem_3 (hz : ZmodDistNnrealStruct ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → aux_sym_1797 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hE : aux_sym_1256.AuxNs2909 (fun ω α => E α ω)) (h_step_42058 : aux_sym_1256.AuxNs2909 (fun ω α => E' α ω)) :
    dist (ζ E (fun q => if q.1 = β then a q else 0)) (ζ E' (fun q => if q.1 = β then a q else 0))
      ≤ 4 * (l * ∑ j, a (β, j)) * √(aux_sym_1256.H fun ω => E β ω - E' β ω) := by
  rw [eq_of_zmod_nnreal_lem_57 hz E a β hE, eq_of_zmod_nnreal_lem_57 hz E' a β h_step_42058]
  exact hz.mod (E β) (E' β) (fun q => a (β, q.2)) (of_zmod_lem_125 hE β) (of_zmod_lem_125 h_step_42058 β)

theorem dist_sum_le_of_zmod_lem_2 (hz : ZmodDistNnrealStruct ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → aux_sym_1797 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : aux_sym_1256.AuxNs2909 (fun ω α => E α ω)) (h_step_42058 : aux_sym_1256.AuxNs2909 (fun ω α => E' α ω)) :
    dist (ζ E a) (ζ E' a) ≤ ∑ α, 4 * (l * ∑ j, a (α, j)) *
        √(aux_sym_1256.H fun ω => E α ω - E' α ω) := by
  have hsplit : ∀ s : Finset σ, dist (ζ E fun q => if q.1 ∈ s then a q else 0)
      (ζ E' fun q => if q.1 ∈ s then a q else 0)
      ≤ ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(aux_sym_1256.H fun ω => E α ω - E' α ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
      have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i →
          (if q.1 ∈ (∅ : Finset σ) then a q else 0) = 0 :=
        fun q _ => by simp
      rw [hz.sub E i _ hE hc, hz.sub E' i _ h_step_42058 hc, show E ∘ i = E' ∘ i from funext fun x => x.elim,
          dist_self]
      simp
    | insert β s hβ ih =>
      have aux_sym_2720 : (fun q : σ × Fin n => if q.1 ∈ insert β s then a q else 0) =
          (fun q => if q.1 = β then a q else 0) + fun q => if q.1 ∈ s then a q else 0 := by
        funext q
        by_cases h : q.1 = β
        · simp [h, hβ]
        · simp [h]
      rw [aux_sym_2720, hz.add E _ _ hE, hz.add E' _ _ h_step_42058, Finset.sum_insert hβ]
      exact (dist_lem_19 _ _ _ _).trans (add_le_add (dist_sum_le_of_zmod_lem_3 hz E E' a β hE h_step_42058) ih)
  simpa using hsplit Finset.univ

end

theorem aux_lem_24317 : auxDef_2993 := by
  intro hV h_step_14297
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_19486, -⟩ := hV
  intro A d n S σ _ _ Z P E E' p p' a hP hE h_step_42058 hpp
  obtain ⟨hu, hpr⟩ := hE
  obtain ⟨hu', h_step_40243⟩ := h_step_42058
  have hp0 : 0 ≤ p := le_trans (by exact MeasureTheory.measureReal_nonneg) hpr
  have h_step_33565 : 0 ≤ p' := le_trans (by exact MeasureTheory.measureReal_nonneg) h_step_40243
  have aux_sym_5417 : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.aux_sym_8911 := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
  have hH : ∀ α, aux_sym_1256.H (fun ω => E α ω - E' α ω) ≤
      Real.binEntropy (p + p') + (p + p') * (n * S.aux_sym_8911) := by
    intro α
    have h1 := h_step_19486 _ Z E E' p p' ⟨hu, hpr⟩ ⟨hu', h_step_40243⟩ hpp α
    have h2 := mul_le_mul_of_nonneg_left aux_sym_5417 (add_nonneg hp0 h_step_33565)
    linarith
  refine (dist_sum_le_of_zmod_lem_2 (S.aux_sym_9699 P hP) E E' a hu hu').trans ?_
  calc ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(aux_sym_1256.H fun ω => E α ω - E' α ω)
      ≤ ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(Real.binEntropy (p + p') + (p + p') * (n * S.aux_sym_8911)) := by
        gcongr with α
        exact hH α
    _ = (∑ x, (a x : ℝ)) * S.aux_sym_2300 (p + p') := by
        rw [AuxNs1460.aux_sym_2300, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        push_cast
        ring

end aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs6418
