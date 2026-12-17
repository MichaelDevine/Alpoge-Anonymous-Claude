module
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasureGaloisNumberFieldLe417
public import Proofs.Measure.MeasureGaloisNumberFieldLe399
public import Proofs.Measure.MeasureGaloisNumberField327
import Proofs.Measure.MeasureFinsetCard2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs2014

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem of_nnreal_lem_442 {σ : Type} [Fintype σ] [DecidableEq σ] {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → aux_sym_1797 → 𝓞 L} {B e : ℝ} (h : w.AuxNs3528 ω S n a V B e)
    (hab : ∀ P ∈ ω.S, a P = b P) : w.AuxNs3528 ω S n b V B e := by
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem of_nnreal_lem_234 {σ : Type} [Fintype σ] [DecidableEq σ] {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.AuxNs346 ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.AuxNs346 ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem of_nnreal_lem_448 {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : AuxNs1686 L}
    {ω : AuxNs26} {S : ℝ} {n : ℕ} {β : L ≃ₐ[ℚ] L} (eq : σ ≃ σ') {q : σ' → ℕ} [∀ β, NeZero (q β)] {p : σ → ℕ}
    [∀ α, NeZero (p α)] (hp : ∀ α, p α = q (eq α)) {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : AuxNs2219 ω S n a) (aux_sym_9233 : ∀ P ∈ ω.S, ∀ α, a P α = a' P (eq α))
    {B e : ℝ} (h : w.AuxNs346 ω S n a β p B e) : w.AuxNs346 ω S n a' β q B e := by
  obtain rfl : p = fun α => q (eq α) := funext hp
  intro X hX
  have hX' : AuxNs2909 fun o (α : σ) => X (eq α) o := by
    have := aux_sym_1069.aux_lem_17925 hX (Equiv.piCongrLeft (fun β => aux_sym_8728 w.D (q β)) eq).symm
    convert this using 1
    funext o
    funext α
    simp [Equiv.piCongrLeft_symm_apply]
  have h1 := (h (fun α => X (eq α)) hX').aux_sym_89 hst eq
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → (fun o => aux_sym_1850 (w.aux_decl_33 β) (X β₁ o)) = fun o => aux_sym_1850 (w.aux_decl_33 β) (X β₂ o) := by
    rintro _ _ rfl; rfl
  have e1 : ((fun α o => aux_sym_1850 (w.aux_decl_33 β) (X (eq α) o)) ∘ eq.symm) = fun β' o => aux_sym_1850 (w.aux_decl_33 β) (X β' o) := by
    funext β'
    exact key _ _ (eq.apply_symm_apply β')
  rw [e1] at h1
  refine of_nnreal_lem_442 h1 fun P hP => ?_
  funext β'
  simp [aux_sym_9233 P hP]

end AuxNs2014

end aux_sym_9833.Field.AuxNs305
