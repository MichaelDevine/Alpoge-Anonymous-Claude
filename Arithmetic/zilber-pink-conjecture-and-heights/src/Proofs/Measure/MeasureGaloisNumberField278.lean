module
public import Proofs.Measure.MeasureGaloisNumberField327
public import Proofs.Measure.MeasureGaloisNumberFieldLe417
public import Proofs.Measure.MeasureGaloisNumberFieldLe399
public import Proofs.Measure.MeasureZmodNnreal32
public import Proofs.Measure.MeasureFinsetCard2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Reindex
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem AuxNs1686.AuxNs346.aux_sym_89 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : AuxNs2219 ω S n a) {σ' : Type} [Fintype σ'] [DecidableEq σ'] {β : L ≃ₐ[ℚ] L} {q' : σ' → ℕ}
    [∀ α, NeZero (q' α)] (eqv : σ ≃ σ') {B e : ℝ} (h : w.AuxNs346 ω S n a β (fun α => q' (eqv α)) B e) :
    w.AuxNs346 ω S n (fun P => a P ∘ eqv.symm) β q' B e := by
  intro X hX
  have hX' : AuxNs2909 fun o α => X (eqv α) o := by
    have := aux_sym_1069.aux_lem_17925 hX (Equiv.piCongrLeft (fun α => aux_sym_8728 w.D (q' α)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').aux_sym_89 hst eqv
  have key : ∀ α₁ α₂ : σ', α₁ = α₂ → (fun o => aux_sym_1850 (w.aux_decl_33 β) (X α₁ o)) = fun o => aux_sym_1850 (w.aux_decl_33 β) (X α₂ o) := by
    rintro _ _ rfl
    rfl
  have h2 : ((fun α o => aux_sym_1850 (w.aux_decl_33 β) (X (eqv α) o)) ∘ eqv.symm) = fun α o => aux_sym_1850 (w.aux_decl_33 β) (X α o) := by
    funext α
    exact key _ _ (eqv.apply_symm_apply α)
  rw [h2] at h1
  exact h1

theorem aux_lem_3515 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n Q : ℕ} (h : w.AuxNs2627 ω S n fun _ : Unit => Q)
    (ι : Type) : w.AuxNs2627 ω S n fun _ : ι => Q := by
  exact fun _ => h ()

theorem aux_lem_4221 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n q₀ q₁ Q : ℕ} (h₀ : w.AuxNs2627 ω S n fun _ : Unit => q₀)
    (h₁ : w.AuxNs2627 ω S n fun _ : Unit => q₁) (hq₀ : 0 < q₀) (hlo : q₀ ≤ Q) (hhi : Q ≤ q₁) :
    w.AuxNs2627 ω S n fun _ : Unit => Q := by
  intro _
  have hQ : (0 : ℝ) < Q := by exact_mod_cast hq₀.trans_le hlo
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hQ (by exact_mod_cast hhi))
    (Nat.cast_nonneg _)) (h₁ ()).1, fun P hP => ((h₀ ()).2 P hP).trans (by exact_mod_cast hlo)⟩

theorem aux_lem_20656 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ'] [DecidableEq σ']
    {q : σ → ℕ} {q' : σ' → ℕ} (h : w.AuxNs2627 ω S n q) (h' : w.AuxNs2627 ω S n q') : w.AuxNs2627 ω S n (Sum.elim q q') := by
  rintro (x | x)
  exacts [h x, h' x]

end Reindex

end aux_sym_9833.Field.AuxNs305
