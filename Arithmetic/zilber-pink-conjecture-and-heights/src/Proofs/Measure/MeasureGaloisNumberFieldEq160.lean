module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs18

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs3726
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eq_of_alg_hom_nnreal_lem_12 {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ}
    {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172} {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → aux_sym_1797 → aux_sym_8728 w.D ω} (hG : AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W) {k : auxDef_4947}
    (hk : ∀ γ, aux_decl_574 k (X γ) = auxDef_5517 w X pos W γ) (t : κ → ℝ≥0) :
    k • nnrealDef_53 w p X pos t = aux_sym_4646 (w.A.res p.1.P) (fun α => auxDef_7175 p (auxDef_5517 w X pos W (pos α))) t := by
  unfold nnrealDef_53 aux_sym_4646
  rw [eq_of_finset_lem_52]
  congr 1
  funext α
  have hloc : Loc (auxDef_7175 p (X (pos α))) := by
    obtain ⟨I, hI⟩ := hG.aux_sym_3607.1
    exact ⟨I, fun a b h => congrArg (fun z => p.1.ι (aux_sym_1850 (w.aux_decl_33 1) z)) (congrFun (hI h) (pos α))⟩
  rw [smul_comm, aux_sym_7913 k hloc]
  beta_reduce
  rw [← hk (pos α)]
  rfl

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs3726
