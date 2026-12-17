module
public import Proofs.Measure.MeasureGaloisNumberFieldEq157
public import Proofs.Measure.MeasureGaloisNumberField293
public import Proofs.Measure.MeasureGaloisNumberFieldLe354
public import Proofs.Measure.MeasureGaloisNumberFieldLe419

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ring_hom_dist_le_of_alg_hom_lem {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ}
    {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172} {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → aux_sym_1797 → aux_sym_8728 w.D ω} (hG : AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W) {k : auxDef_4947} {aux_sym_6369 aux_sym_7144 : aux_sym_788}
    (hk : ∀ γ, aux_decl_574 k (X γ) = auxDef_5517 w X pos W γ) (h_step_4176 : ∀ α, aux_decl_574 k (W α) = W α)
    (hBX : aux_sym_6369.Is (fun o α => X (pos α) o)) (h_step_41714 : aux_sym_7144.Is (fun o α => W α o))
    (h_step_3508 : aux_sym_7144.auxDef_7216 (fun o γ => X γ o))
    (h_step_34770 : aux_sym_6369.auxDef_7216 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    k • aux_sym_7144.top (w.A.res p.1.P) = aux_sym_7144.top (w.A.res p.1.P) ∧
    ∃ aux_sym_9400 C : (w.A.res p.1.P).M.F, nnrealFinsetDef_9 w p W C ∧ aux_sym_9400 ⊞₂ C = aux_sym_7144.top (w.A.res p.1.P) ∧
      aux_sym_2804 (aux_sym_7144.top (w.A.res p.1.P)) ^ 2 - ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤
        aux_sym_6129 (aux_sym_7144.top (w.A.res p.1.P)) C ∧
      aux_sym_6440.AuxNs5301 (aux_sym_6369.top (w.A.res p.1.P)) (aux_sym_6369.aux_sym_191 (w.A.res p.1.P)) aux_sym_9400 ∧ aux_sym_6440.AuxNs5301 (aux_sym_6369.top (w.A.res p.1.P)) (aux_sym_6369.aux_sym_191 (w.A.res p.1.P)) (aux_sym_7144.top (w.A.res p.1.P)) ∧
      dist (k • nnrealDef_53 w p X pos t ⊞₂ aux_sym_6369.top (w.A.res p.1.P)) (aux_sym_9400 ⊞₂ aux_sym_6369.top (w.A.res p.1.P)) ≤
        Fintype.card κ * (2 * aux_sym_2300 (sc.τ / 4) sc.T) ∧
      0 ≤ aux_sym_6129 (aux_sym_7144.top (w.A.res p.1.P)) (nnrealDef_53 w p X pos t) := by
  have hWr : aux_sym_7144.top (w.A.res p.1.P) = aux_sym_9505 (w.A.res p.1.P) (fun o α => W α o) := by
    unfold aux_sym_788.top aux_sym_9505
    rw [show Setoid.ker (fun o α => W α o) = aux_sym_7144.aux_sym_353 from h_step_41714]
  obtain ⟨C, hC, aux_sym_903, h_step_14260⟩ := AuxNs4082.ring_hom_log_le_of_alg_hom_lem hG hk h_step_4176 hBX h_step_41714 h_step_3508 h_step_34770 t ht
  obtain ⟨h₁, h₂⟩ := AuxNs4082.of_alg_hom_nnreal_lem hG hk h_step_4176 hBX h_step_41714 h_step_3508 h_step_34770 t ht
  refine ⟨?_, _, C, hC, aux_sym_903, h_step_14260, h₁, h₂, AuxNs4082.dist_card_le_of_alg_hom_lem hG hk h_step_4176 hBX h_step_41714 h_step_3508 h_step_34770 t ht,
    AuxNs4082.le_of_alg_hom_nnreal_lem hG hk h_step_4176 hBX h_step_41714 h_step_3508 h_step_34770 t ht⟩
  rw [hWr, aux_sym_7913 k h_step_41714.aux_decl_367]
  congr 1
  funext o α
  exact congrFun (h_step_4176 α) o

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830
