module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs18
public import Proofs.Measure.MeasureGaloisNumberFieldEq160
public import Proofs.Measure.MeasureGaloisNumberFieldLe392
public import Proofs.Measure.MeasureGaloisNumberFieldLe311
public import Proofs.Measure.MeasureGaloisNumberField351

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs4082
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_card_le_of_alg_hom_lem {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ}
    {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172} {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → aux_sym_1797 → aux_sym_8728 w.D ω} (hG : AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W) {k : auxDef_4947} {aux_sym_6369 aux_sym_7144 : aux_sym_788}
    (hk : ∀ γ, aux_decl_574 k (X γ) = auxDef_5517 w X pos W γ) (h_step_4176 : ∀ α, aux_decl_574 k (W α) = W α)
    (hBX : aux_sym_6369.Is (fun o α => X (pos α) o)) (h_step_41714 : aux_sym_7144.Is (fun o α => W α o))
    (h_step_3508 : aux_sym_7144.auxDef_7216 (fun o γ => X γ o))
    (h_step_34770 : aux_sym_6369.auxDef_7216 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    dist (k • nnrealDef_53 w p X pos t ⊞₂ aux_sym_6369.top (w.A.res p.1.P)) 
      (aux_sym_4646 (w.A.res p.1.P) (fun α => auxDef_7175 p (W α)) t ⊞₂ aux_sym_6369.top (w.A.res p.1.P)) ≤
        Fintype.card κ * (2 * aux_sym_2300 (sc.τ / 4) sc.T) := by
  rw [AuxNs3726.eq_of_alg_hom_nnreal_lem_12 hG hk t]
  have aux_sym_903 := AuxNs3726.of_alg_hom_nnreal_lem_28 hG hBX t ht
  have hf : 0 ≤ 2 * aux_sym_2300 (sc.τ / 4) sc.T := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  calc _ = dist (aux_sym_4646 (w.A.res p.1.P) (fun α => auxDef_7175 p (auxDef_5517 w X pos W (pos α))) t ⊞₂ aux_sym_6369.top (w.A.res p.1.P))
          (aux_sym_4646 (w.A.res p.1.P) (fun α o => auxDef_7175 p (X (pos α)) o + auxDef_7175 p (W α) o) t ⊞₂ aux_sym_6369.top (w.A.res p.1.P)) := by rw [aux_sym_903]
    _ ≤ dist (aux_sym_4646 (w.A.res p.1.P) (fun α => auxDef_7175 p (auxDef_5517 w X pos W (pos α))) t)
          (aux_sym_4646 (w.A.res p.1.P) (fun α o => auxDef_7175 p (X (pos α)) o + auxDef_7175 p (W α) o) t) + dist (aux_sym_6369.top (w.A.res p.1.P)) (aux_sym_6369.top (w.A.res p.1.P)) := dist_lem_19 _ _ _ _
    _ ≤ ∑ α, (t α : ℝ) * (2 * aux_sym_2300 (sc.τ / 4) sc.T) := by
        rw [dist_self, add_zero]
        exact AuxNs3726.dist_sum_le_of_alg_hom_lem_2 hG t
    _ ≤ ∑ _α : κ, (1 : ℝ) * (2 * aux_sym_2300 (sc.τ / 4) sc.T) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right (by exact_mod_cast ht α) hf
    _ = Fintype.card κ * (2 * aux_sym_2300 (sc.τ / 4) sc.T) := by simp

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs4082
