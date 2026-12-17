module
public import Proofs.Measure.MeasurableMeasureIntegral115
public import Proofs.Measure.MeasureGaloisNumberField307
public import Proofs.Measure.MeasureGaloisNumberField327

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section

namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1094

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_nnreal_lem_418 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ} (hq : q = q') (h : w.AuxNs346 ω S n a β q B e) :
    w.AuxNs346 ω S n a β q' B e := by
  subst hq
  exact h

theorem of_nnreal_lem_130 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n A : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (h_step_5853 : σ ≃ Fin A × Fin A) {s : Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0}
    (hst : AuxNs2219 ω S n s) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ x, NeZero (q x)] {B e : ℝ}
    (h : w.AuxNs346 ω S n s β (fun p => q (h_step_5853.symm p)) B e) :
    w.AuxNs346 ω S n (fun P x => s P (h_step_5853 x)) β q B e := by
  intro X hX
  have hX' : AuxNs2909 (fun o (p : Fin A × Fin A) => X (h_step_5853.symm p) o) :=
    aux_sym_9833.AuxNs1094.aux_lem_10194 hX (Equiv.piCongrLeft' (fun x => aux_sym_8728 w.D (q x)) h_step_5853)
  have h2 := (h (fun p => X (h_step_5853.symm p)) hX').aux_sym_89 hst h_step_5853.symm
  have hV : ((fun p o => aux_sym_1850 (w.aux_decl_33 β) (X (h_step_5853.symm p) o)) ∘ h_step_5853.symm.symm) =
      fun x o => aux_sym_1850 (w.aux_decl_33 β) (X x o) := by
    funext x
    have key : ∀ y, y = x → (fun o => aux_sym_1850 (w.aux_decl_33 β) (X y o)) = fun o => aux_sym_1850 (w.aux_decl_33 β) (X x o) := by
      rintro y rfl; rfl
    exact key _ (h_step_5853.symm_apply_apply x)
  have ha : (fun P => s P ∘ h_step_5853.symm.symm) = fun P x => s P (h_step_5853 x) := by
    funext P x
    simp
  rw [hV, ha] at h2
  exact h2

theorem exp_le_lem_285 {w : AuxNs1686 L} {κ : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : w.AuxNs6346 κ ω g Lp m h k Y ℓ S G wd) :
    0 ≤ aux_sym_9833.AuxNs1094.aux_decl_391 g Lp m (m * wd) ∧
      aux_sym_9833.AuxNs1094.aux_decl_391 g Lp m (m * wd) ≤ aux_sym_9833.AuxNs1094.aux_decl_391 g Lp m ((m : ℝ) ^ 2 * wd) ∧
      g.auxDef_4211 Lp / 2 * Real.exp (((aux_sym_9833.AuxNs1094.aux_decl_391 g Lp m ((m : ℝ) ^ 2 * wd) : ℝ) +
        auxDef_1837 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
  exact aux_sym_9833.AuxNs1094.exp_le_lem_285 hR.1

end AuxNs1094

end aux_sym_9833.Field.AuxNs305
