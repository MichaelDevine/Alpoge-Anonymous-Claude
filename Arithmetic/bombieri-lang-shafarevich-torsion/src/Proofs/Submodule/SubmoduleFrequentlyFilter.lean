import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly22
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
import Proofs.IntermediateField.IntermediateFieldSubmoduleLinIndepEq2
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly68
import Proofs.MvPolynomial.MvpolyLocalRingPrime2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs3217
open Filter Submodule Set aux_sym_852
open AuxNs5267.aux_sym_2504 (aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773 aux_sym_2528)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22)
open AuxNs5946 (aux_sym_7787)

theorem aux_lem_24147 {K : Type} [Field K] [Algebra aux_sym_7787 K] (h : AuxNs15 aux_sym_7787 K) : aux_sym_7723 aux_sym_7787 K :=
  have := aux_sym_7755 aux_sym_7787 K
  ⟨h, aux_decl_305⟩

theorem aux_lem_29585 : aux_sym_9017.auxDef_13494 := by
  intro pow aux_sym_4680 Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_24963 tb aux_sym_4243 aux_sym_3431 gt
  obtain ⟨W, hW⟩ := AuxNs5267.aux_sym_9203.aux_lem_87 (k := aux_sym_7787)
  obtain ⟨m, m1, c, l, b, E, V, F, aux_sym_3082, aux_sym_5432, aux_sym_6202, -, aux_sym_1573, hF, h⟩ := aux_sym_4680 Ω R τ κ t y D h_step_24963 tb aux_sym_4243 aux_sym_3431 gt W hW
  obtain ⟨r, ψ, li, rfl⟩ := aux_decl_33 aux_sym_3082
  refine ⟨m, by omega, c, l, r, b, ψ, fun i => aux_sym_1573 _ (subset_span ⟨i, rfl⟩), fun n L _ _ _ _ ι hι => ?_⟩
  obtain ⟨M, aux_sym_6060, hM, ev⟩ := h (Fin n) L ι hι
  have r1 := aux_lem_24147 h_step_24963
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R aux_sym_4243.fg aux_sym_3431 L (Fin n) ι hι
  have r2 : aux_sym_7723 aux_sym_7787 R := aux_lem_24147 (h_step_24963.trans aux_sym_4243.fg)
  have aux_sym_1252 : aux_sym_7723 aux_sym_7787 L := aux_lem_24147 (h_step_24963.trans fL)
  obtain ⟨e, aux_sym_801, e0⟩ := (Submodule.ne_bot_iff E).1 aux_sym_5432
  have mem : ∏ i, ι i e ∈ span Ω (M : Set L) := by
    obtain ⟨aux_sym_5336, -, aux_sym_3657, aux_sym_9236⟩ := AuxNs5267.aux_sym_9203.aux_sym_6199 W hW Ω L
    have fr : ∃ᶠ p in aux_sym_8188, p % m = 1 := aux_sym_5528 m1
    obtain ⟨p, p1, ⟨⟨o⟩, -⟩, aux_sym_838, aux_sym_2364, aux_sym_7726, aux_sym_8279⟩ := (fr.and_eventually (aux_sym_5336.and ((aux_sym_3657 _ (finite_singleton (∏ i, ι i e))).and
      ((aux_sym_9236 _ _ (fg_span (finite_singleton (∏ i, ι i e))) (aux_lem_3165 aux_sym_6060)).1.and ((hW.mem R e).and ev))))).exists
    refine aux_sym_2364.2.2 ?_ (mem_span_singleton_self _)
    rw [aux_sym_838.1, image_singleton, span_singleton_le_iff_mem]
    have := aux_sym_8279 p1 _ rfl (subset_span ⟨fun _ => e, fun _ => (hF p e).1 aux_sym_801 aux_sym_7726, rfl⟩)
    refine span_mono ?_ this
    rintro a ⟨-, g, aux_sym_3479, rfl⟩
    exact ⟨g, subset_span aux_sym_3479, rfl⟩
  obtain ⟨a, aux_sym_2996, a0⟩ := aux_sym_110 ψ ι (ind _ ψ li) (aux_sym_6202 aux_sym_801) e0 M (fun g hg => (hM g hg).2) mem
  exact ⟨a, (hM _ aux_sym_2996).1, a0⟩

end aux_sym_9017.AuxNs3217
