module
public import Proofs.Metric.DistSqrtNnrealLe2
import Proofs.Measure.MeasurableMeasureFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

theorem dist_finset_eq_lem_2 (A : aux_sym_279) {σ : Type} [Fintype σ] {Γ : σ → Type} {aux_sym_924 : ∀ α, aux_sym_1797 → Γ α} (h : AuxNs2970 aux_sym_924)
    {x x' : σ → A.M.F} (hx : ∀ α, aux_sym_34 (aux_sym_924 α) (x α) ∧ (x α).aux_sym_181 = 0)
    (hx' : ∀ α, aux_sym_34 (aux_sym_924 α) (x' α) ∧ (x' α).aux_sym_181 = 0) :
    dist (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      aux_sym_6129 (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ x') = ∑ α, aux_sym_6129 (x α) (x' α) ∧
      aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ x' = aux_sym_4518 Finset.univ fun α => x α ⊞₂ x' α := by
  have hcone : ∀ α, AuxNs5943 {y : A.M.F | aux_sym_34 (aux_sym_924 α) y ∧ y.aux_sym_181 = 0} := by
    intro α
    refine ⟨⟨fun g _ => aux_sym_9332 g, aux_sym_6440.aux_sym_8397⟩, ?_, ?_⟩
    · rintro c y ⟨hy, hm⟩
      refine ⟨fun g hg => ?_, ?_⟩
      · rw [smul_comm, hy g hg]
      · rw [aux_sym_6440.aux_sym_1080, hm, mul_zero]
    · rintro y ⟨hy, hm⟩ z ⟨hz, hz'⟩
      refine ⟨fun g hg => ?_, ?_⟩
      · rw [aux_sym_5795, hy g hg, hz g hg]
      · rw [aux_sym_6440.aux_eq_lem_2289, hm, hz', add_zero]
  have hN : ∀ α, ∀ y ∈ {y : A.M.F | aux_sym_34 (aux_sym_924 α) y ∧ y.aux_sym_181 = 0}, AuxNs3846 y ∧ aux_sym_34 (aux_sym_924 α) y :=
    fun α y hy => ⟨aux_lem_17726 hy.2, hy.1⟩
  have h0 : aux_sym_34 (fun _ : aux_sym_1797 => ()) (0 : A.M.F) := fun g _ => aux_sym_9332 g
  obtain ⟨-, hd, hip, aux_sym_903⟩ := dist_finset_eq_lem_9 (W := A.toAuxStruct53) h (AuxNs325.aux_lem_29309 (Loc.aux_decl_151 h.1)) hcone hN hx hx' h0 h0
  simp only [aux_sym_4274, dist_self, aux_eq_zero_lem_235] at hd hip
  exact ⟨by simpa using hd, by simpa using hip, aux_sym_903⟩

end aux_sym_9833
