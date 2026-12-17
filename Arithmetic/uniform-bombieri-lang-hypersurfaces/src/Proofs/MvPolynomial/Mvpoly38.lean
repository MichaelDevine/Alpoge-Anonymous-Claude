import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly114
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly117

noncomputable section

namespace aux_sym_5167.AuxNs4873

open MvPolynomial aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5459

theorem aux_lem_20287 {N : ℕ} {S S' : Set (AuxStruct22 N)} (hS : S' ⊆ S) (h : NoEntireCurve2 S) :
    NoEntireCurve2 S' :=
  fun f hf aux_sym_3593 => h f hf fun z => hS (aux_sym_3593 z)

theorem aux_lem_29442 : auxDef_6906 := by
  intro h_step_2684 h_step_4500 k _ N S y b hS hb hy
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := b.pos; omega⟩
  obtain ⟨n, s, hs⟩ := AuxNs5782.AuxNs2676.aux_lem_33230 k y
  have hV : HasTrdeg2 k (AuxNs5782.AuxNs2676.aux_sym_645 k hb).auxDef_212 n :=
    ⟨_, (AuxNs5782.AuxNs2676.aux_decl_377 hb).symm.isTranscendenceBasis hs⟩
  have hG : 0 < n → algHomDef_167 k (AuxNs5782.AuxNs2676.aux_sym_645 k hb).auxDef_212 n :=
    fun aux_sym_1930 => h_step_2684 k (AuxNs5782.AuxNs2676.aux_sym_645 k hb) n aux_sym_1930 hV
      (aux_lem_20287 (fun x hx => hy x hx.1 fun _ f hf hfy =>
        hx.2 f (AuxNs5782.AuxNs2676.ring_hom_mem_of_mvpoly_aeval_lem k y hf hfy)) hS)
  exact h_step_4500.2 _ _ (AuxNs5782.AuxNs2676.aux_decl_377 hb).toRingEquiv (h_step_4500.1 k _ n hV hG)

end aux_sym_5167.AuxNs4873
