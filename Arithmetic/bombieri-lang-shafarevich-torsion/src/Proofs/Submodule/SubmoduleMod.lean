import Proofs.General.AuxDefs2
import Proofs.Derivation.DerivationMvpolyFinrank

noncomputable section

open Submodule Set

namespace aux_sym_7646.K

theorem aux_lem_16258 : AuxStruct310 → auxDef_10079 → AuxNs20 := by
  intro o hH k E _ _ _ _ n r z D η hF _ aux_sym_446 aux_sym_5952 f
  obtain ⟨C, hC⟩ := aux_sym_5952
  obtain ⟨A, hA, -, hz, δ, hδ⟩ := o.aux_sym_940 k E (Fin r) (range z) η hF.fg (finite_range z)
  obtain ⟨l, c, x, h1, h2⟩ := DerivationMvpolyNs35.aux_sym_4392 z η A hA (fun i => hz ⟨i, rfl⟩) fun i a ha => by
    have h := (δ i ⟨a, ha⟩).2
    rw [hδ] at h
    exact h
  obtain ⟨H, h_step_47210⟩ := hH k E n l x (by simpa using hF.tb.cardinalMk_eq_trdeg.symm)
  have hW : (1 : E) ∈ span k (range (aux_sym_4033.aux_sym_62 x)) := subset_span ⟨0, rfl⟩
  refine DerivationMvpolyNs35.aux_sym_216 z hF.tb.1 η aux_sym_446 (span k (range (aux_sym_4033.aux_sym_62 z))) (span k (range (aux_sym_4033.aux_sym_62 x))) (subset_span ⟨0, rfl⟩)
    (fun i => subset_span ⟨i.succ, rfl⟩) (z ∘ f) (fun i => subset_span ⟨(f i).succ, rfl⟩) hW
    (fg_span (finite_range _)) c H C (span_le.2 ?_) h2 h_step_47210 hC
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ?_ (fun i => h1 i) i
  exact DerivationMvpolyNs35.aux_sym_4375 hW (Nat.zero_le c) (by rw [pow_zero]; exact Submodule.one_le.1 le_rfl)

end aux_sym_7646.K
