module
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Galois.GaloisNumberFieldDist19
import Proofs.Measure.MeasurableMeasureFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_finset_eq_lem_2 (h : AuxStruct6 L) {σ : Type} [Fintype σ] {Γ : σ → Type} {aux_sym_924 : ∀ α, aux_sym_1797 → Γ α} (hI : AuxNs2970 aux_sym_924)
    {x x' : σ → h.W.M.F} (hx : ∀ α, aux_sym_34 (aux_sym_924 α) (x α) ∧ AuxNs3846 (x α))
    (hx' : ∀ α, aux_sym_34 (aux_sym_924 α) (x' α) ∧ AuxNs3846 (x' α)) :
    dist (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      aux_sym_6129 (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ x') = ∑ α, aux_sym_6129 (x α) (x' α) ∧
      aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ x' = aux_sym_4518 Finset.univ fun α => x α ⊞₂ x' α := by
  haveI : h.W.IsDense := h.aux_lem_6289
  have hcone : ∀ α, AuxNs5943 {y : h.W.M.F | aux_sym_34 (aux_sym_924 α) y ∧ AuxNs3846 y} := by
    intro α
    refine ⟨⟨fun g _ => aux_sym_9332 g, fun p _ => by simp⟩, ?_, ?_⟩
    · rintro c y ⟨hy, hm⟩
      refine ⟨fun g hg => ?_, h.aux_lem_1820.2.2 c y hm⟩
      rw [smul_comm, hy g hg]
    · rintro y ⟨hy, hm⟩ z ⟨hz, hz'⟩
      refine ⟨fun g hg => ?_, h.aux_lem_1820.2.1 y z hm hz'⟩
      rw [aux_sym_5795, hy g hg, hz g hg]
  have hN : ∀ α, ∀ y ∈ {y : h.W.M.F | aux_sym_34 (aux_sym_924 α) y ∧ AuxNs3846 y}, AuxNs3846 y ∧ aux_sym_34 (aux_sym_924 α) y :=
    fun α y hy => ⟨hy.2, hy.1⟩
  have h0 : aux_sym_34 (fun _ : aux_sym_1797 => ()) (0 : h.W.M.F) := fun g _ => aux_sym_9332 g
  obtain ⟨-, hd, hip, aux_sym_903⟩ := dist_finset_eq_lem_9 (W := h.W) hI (AuxNs325.aux_lem_29309 (Loc.aux_decl_151 hI.1)) hcone hN hx hx' h0 h0
  simp only [aux_sym_4274, dist_self, aux_eq_zero_lem_235] at hd hip
  exact ⟨by simpa using hd, by simpa using hip, aux_sym_903⟩

end aux_sym_9833.Field.AuxNs305
