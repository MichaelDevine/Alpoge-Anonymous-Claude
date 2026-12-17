module

public import Proofs.MvPolynomial.MvpolyLogSum
import Proofs.NumberField.NumberFieldPlaceIdealEq8

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs100
open NumberField MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892

variable {Z σ ν : Type} [Fintype σ] [DecidableEq σ]

private lemma place_log_lem_13 (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (a : InfinitePlace ℚ → σ → σ ⊕ ν) :
    ∑ w : InfinitePlace ℚ, w.mult * Real.log (w (matrixDetDef_2 x v (a w))) =
      Real.log |((matrixDetDef_2 x v (a Rat.infinitePlace) : ℚ) : ℝ)| := by
  rw [Fintype.sum_unique]
  rw [Subsingleton.elim (default : InfinitePlace ℚ) Rat.infinitePlace, Rat.isReal_infinitePlace.mult_eq_one,
    Rat.infinitePlace_apply]
  simp

open Classical in
private lemma place_log_ne_zero_of_ideal_lem (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧
      ∀ t : ℚ, w t = aux_sym_5167.V.aux_sym_6479.aux_sym_5179 (some (e w)) t)
    (z : Z → ℚ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (b : Nat.Primes → σ → σ ⊕ ν) :
    ∑ᶠ w : FinitePlace ℚ, (Real.log (w (matrixDetDef_2 x v (b (e w)))) -
        if (∀ j, z j ≠ 0 → w (z j) = 1) ∧ ∃ s, w (x (b (e w) s)) ≠ 1 then AuxNs6103.aux_sym_4393 w else 0) =
      ∑ᶠ q : Nat.Primes, (Real.log ((padicNorm q (matrixDetDef_2 x v (b q)) : ℚ) : ℝ) -
        if (∀ j, z j ≠ 0 → padicNorm q (z j) = 1) ∧ ∃ s, padicNorm q (x (b q s)) ≠ 1 then
          Real.log (q : ℕ) else 0) := by
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun w => ?_
  have aux_sym_1515 : ∀ t : ℚ, w t = ((padicNorm (e w) t : ℚ) : ℝ) := (he w).2
  simp only [aux_sym_1515, AuxNs6103.aux_sym_4393, (he w).1]
  have h_step_28198 : ((∀ j, z j ≠ 0 → ((padicNorm (e w) (z j) : ℚ) : ℝ) = 1) ∧
      ∃ s, ((padicNorm (e w) (x (b (e w) s)) : ℚ) : ℝ) ≠ 1) ↔
      ((∀ j, z j ≠ 0 → padicNorm (e w) (z j) = 1) ∧ ∃ s, padicNorm (e w) (x (b (e w) s)) ≠ 1) := by
    norm_cast
  rw [if_congr h_step_28198 rfl rfl]

theorem aux_lem_21383 : auxDef_2337 := by
  intro Z σ ν _ _ _ _ z x v E
  obtain ⟨e, he⟩ := aux_sym_5167.V.aux_sym_6479.AuxNs370.aux_lem_25216
  unfold numberFieldDef_32
  constructor
  · intro h I b hI hb
    have hsum := h (fun _ => I) (fun w => b (e w)) (fun _ => hI) (fun w => hb _)
    rw [place_log_lem_13, place_log_ne_zero_of_ideal_lem e he] at hsum
    exact hsum
  · intro h a b ha hb
    obtain ⟨c, rfl⟩ : ∃ c : Nat.Primes → σ → σ ⊕ ν, b = fun w => c (e w) :=
      ⟨fun q => b (e.symm q), by simp⟩
    rw [place_log_lem_13, place_log_ne_zero_of_ideal_lem e he]
    exact h (a Rat.infinitePlace) c (ha _) (fun q => by simpa using hb (e.symm q))

end aux_sym_5167.AuxNs6785.AuxNs100
