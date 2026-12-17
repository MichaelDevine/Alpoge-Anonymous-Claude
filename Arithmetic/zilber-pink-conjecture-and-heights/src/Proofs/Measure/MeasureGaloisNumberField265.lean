module
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasurableMeasureNnreal7

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

section AuxNs5963
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem AuxNs1686.AuxNs346.of_nnreal_lem_210 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ}
    (h : w.AuxNs346 ω S n a β q B e) (hab : ∀ P ∈ ω.S, a P = b P) : w.AuxNs346 ω S n b β q B e := by
  intro X hX
  obtain ⟨y, f, hy, aux_sym_706, hfe, hf⟩ := h X hX
  refine ⟨y, f, hy, aux_sym_706, hfe, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem AuxNs1686.AuxNs346.mono {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.AuxNs346 ω S n a β q B e)
    (hB : B ≤ B') (he : e ≤ e') : w.AuxNs346 ω S n a β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, aux_sym_706, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, aux_sym_706, hfe.trans he, hf⟩

theorem AuxNs1686.AuxNs346.of_nnreal_lem_238 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (h : w.AuxNs346 ω S n a β q B e) (hq : q = q') : w.AuxNs346 ω S n a β q' B e := by
  subst hq
  exact h

end AuxNs5963

end aux_sym_9833.Field.AuxNs305
