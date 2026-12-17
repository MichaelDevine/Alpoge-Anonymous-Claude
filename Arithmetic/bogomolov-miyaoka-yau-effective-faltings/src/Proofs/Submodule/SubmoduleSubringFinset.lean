import Proofs.Submodule.SubmoduleAlgHomSubringEq

namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V
open scoped Classical

theorem aux_lem_18789 (h : AuxStruct85) : AuxNs4949.System := by
  intro K L _ _ _ _ _ _ W hW f hf x u hu hD s hs
  obtain ⟨aux_sym_1303, hb⟩ := (h.basic K L W hW).2.2.2.2 x
  obtain ⟨l1, -, aux_sym_2187, aux_sym_3490, -⟩ := h.fld_2605 K L W hW f hf _ aux_sym_1303
  obtain ⟨φ, m, mU, tr⟩ : ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ aux_sym_4787 W x ∧ Transcendental K φ :=
    ((aux_sym_4787 W x).mem_or_inv_mem f).elim (fun a => ⟨f, .inl rfl, a, hf⟩) fun a =>
      ⟨f⁻¹, .inr rfl, a, fun b => hf (IsAlgebraic.inv_iff.1 b)⟩
  obtain ⟨G, g1, g2⟩ := h.finite K L W hW φ tr
  have l := l1 φ m mU
  have cl : aux_sym_2147 W.toSubring φ ≤ aux_decl_367 W f (aux_sym_4787 W x) := fun z hz =>
    (l z).2 ⟨1, Subring.one_mem _, map_one _, by rwa [one_mul]⟩
  have gc : gen W.toSubring {φ} ≤ aux_sym_2147 W.toSubring φ := fun z hz =>
    iff_of_subring_lem_4.2 (isIntegral_algebraMap (x := (⟨z, hz⟩ : gen W.toSubring {φ})))
  have cg : aux_sym_2147 W.toSubring φ ≤ gen W.toSubring ((insert φ G : Finset L) : Set L) := fun z hz => by
    have := g2 z hz
    clear hz
    induction this using Submodule.span_induction with
    | mem y hy => exact aux_sym_6336 (by simp [Finset.mem_coe.1 hy])
    | zero => exact Subring.zero_mem _
    | add y z _ _ a b => exact Subring.add_mem _ a b
    | smul a y _ b => exact Subring.mul_mem _ (aux_lem_3770 le_rfl (by simp) a.2) b
  refine SubmoduleAlgHomNs2.aux_sym_2690 (R := W.toSubring) hu (fun z hz => (hb z).2.1.1 (aux_sym_2187 hz)) hD (insert φ G)
    (le_trans (aux_lem_7105.2 ⟨fun a ha => gc (alg_hom_mem_of_subring_lem ha), fun z hz => ?_⟩) cl) (fun z hz => ?_) s hs
  · rcases Finset.mem_insert.1 hz with rfl | hz
    exacts [gc (aux_sym_6336 rfl), g1 hz]
  · obtain ⟨σ, a, b, c⟩ := (l z).1 hz
    exact ⟨σ, cg a, fun e => by simp [e] at b, aux_sym_3490 σ (cl a) b, cg c⟩

end aux_sym_5167.AuxNs99.AuxNs4949
