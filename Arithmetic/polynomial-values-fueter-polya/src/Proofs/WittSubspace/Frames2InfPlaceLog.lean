module

public import Proofs.WittSubspace.Frames2PadicNormLog
import Proofs.WittSubspace.WittSubspaceNs58IdealEq160

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.Frames2
open NumberField MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128

variable {Z σ ν : Type} [Fintype σ] [DecidableEq σ]

private lemma inf_place_log_eq_of_sum_lem_8 (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (a : InfinitePlace ℚ → σ → σ ⊕ ν) :
    ∑ w : InfinitePlace ℚ, w.mult * Real.log (w (matrixDetDef_4 x v (a w))) =
      Real.log |((matrixDetDef_4 x v (a Rat.infinitePlace) : ℚ) : ℝ)| := by
  rw [Fintype.sum_unique]
  rw [Subsingleton.elim (default : InfinitePlace ℚ) Rat.infinitePlace, Rat.isReal_infinitePlace.mult_eq_one,
    Rat.infinitePlace_apply]
  simp

open Classical in
private lemma prime_prop_of_fin_place_ideal_norm_lem (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧
      ∀ t : ℚ, w t = Arithmetic2.V.MatrixLinearNs1664.padicNormAbsPrimeDef (some (e w)) t)
    (z : Z → ℚ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (b : Nat.Primes → σ → σ ⊕ ν) :
    ∑ᶠ w : FinitePlace ℚ, (Real.log (w (matrixDetDef_4 x v (b (e w)))) -
        if (∀ j, z j ≠ 0 → w (z j) = 1) ∧ ∃ s, w (x (b (e w) s)) ≠ 1 then WittSubspaceNs1084.logNorm w else 0) =
      ∑ᶠ q : Nat.Primes, (Real.log ((padicNorm q (matrixDetDef_4 x v (b q)) : ℚ) : ℝ) -
        if (∀ j, z j ≠ 0 → padicNorm q (z j) = 1) ∧ ∃ s, padicNorm q (x (b q s)) ≠ 1 then
          Real.log (q : ℕ) else 0) := by
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun w => ?_
  have zmodDef_48 : ∀ t : ℚ, w t = ((padicNorm (e w) t : ℚ) : ℝ) := (he w).2
  simp only [zmodDef_48, WittSubspaceNs1084.logNorm, (he w).1]
  have h_diff_on_diff_eventually_hyp : ((∀ j, z j ≠ 0 → ((padicNorm (e w) (z j) : ℚ) : ℝ) = 1) ∧
      ∃ s, ((padicNorm (e w) (x (b (e w) s)) : ℚ) : ℝ) ≠ 1) ↔
      ((∀ j, z j ≠ 0 → padicNorm (e w) (z j) = 1) ∧ ∃ s, padicNorm (e w) (x (b (e w) s)) ≠ 1) := by
    norm_cast
  rw [if_congr h_diff_on_diff_eventually_hyp rfl rfl]

theorem witt_subspace_eq_lem_2282 : PrimeStruct18 := by
  intro Z σ ν _ _ _ _ z x v E
  obtain ⟨e, he⟩ := Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58.prime_spectrum_fin_place_ideal_eq_lem_6
  unfold IsPrimeSpectrumPropPred6
  constructor
  · intro h I b hI hb
    have hsum := h (fun _ => I) (fun w => b (e w)) (fun _ => hI) (fun w => hb _)
    rw [inf_place_log_eq_of_sum_lem_8, prime_prop_of_fin_place_ideal_norm_lem e he] at hsum
    exact hsum
  · intro h a b ha hb
    obtain ⟨c, rfl⟩ : ∃ c : Nat.Primes → σ → σ ⊕ ν, b = fun w => c (e w) :=
      ⟨fun q => b (e.symm q), by simp⟩
    rw [inf_place_log_eq_of_sum_lem_8, prime_prop_of_fin_place_ideal_norm_lem e he]
    exact h (a Rat.infinitePlace) c (ha _) (fun q => by simpa using hb (e.symm q))

end Arithmetic2.TorusFourierNs28.Frames2
