import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace75
import Proofs.Valuation.ValuationDerivationLocalRingDefs

namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V IsLocalRing AuxNs5329
open scoped Classical

theorem aux_lem_21174 (h : AuxStruct188) : AuxNs4949.auxDef_10927 := by
  intro K L _ _ _ _ _ _ W hW m x y d C hxy hg hd hC
  have g : AuxStruct190 := h.toAuxStruct190
  obtain ⟨Q, inj, rfl, rfl⟩ : ∃ Q : Fin (m + 1) → aux_sym_360 K L, Function.Injective Q ∧ Q 0 = x ∧ (fun j => Q j.succ) = y :=
    ⟨Fin.cons x y, Fin.cons_injective_iff.2 hxy, rfl, rfl⟩
  obtain ⟨f₀, h_step_20693, s₀⟩ := aux_lem_33086 g hW inj (by omega)
  obtain ⟨f, ν, st, ht⟩ := aux_exists_lem_253 g hW h_step_20693 s₀
  obtain ⟨⟨o, -⟩, -, p, -, r⟩ := h.fld_699 K L W hW f _ Q ν ht 0
  obtain ⟨e1, e2⟩ := h.fld_1796 K L (Q 0) (aux_sym_2999 (Q 0) f)
  obtain ⟨J, aux_sym_5952⟩ := e1.1 o
  choose! z aux_sym_7014 aux_sym_619 aux_sym_2634 using h.fld_1844 K L W hW f _ Q ν ht 0 J aux_sym_5952
  have ins := fun k hk => h.fld_2026 K L W hW f _ Q ν ht 0 J aux_sym_5952 k _ (aux_sym_7014 k hk) (aux_sym_2634 k hk)
  have e : aux_decl_367 W f (aux_sym_4787 W (Q 0)) = subringDef_44 ν 0 := (ν.centre 0).symm
  obtain ⟨n, w, q, aux_sym_3055, aux_sym_2416, aux_sym_1323, sys⟩ := h.fld_1940 K L W hW f ν.tr (Q 0) (aux_sym_2999 (Q 0) f)
    (fun c => by simp [c, aux_sym_360.aux_sym_61] at o) (fun a ha => by rw [e] at ha ⊢; exact (r a ha).2.1)
    ((Finset.Icc (2 * aux_sym_2928 K L) (4 * aux_sym_2928 K L + 1)).image fun k => z k * aux_sym_2999 (Q 0) f ^ k) fun a ha => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
      rw [e]; exact (ins k (Finset.mem_Icc.1 hk).1).1
  rw [e] at aux_sym_2416
  obtain ⟨η, h_step_17050, h_step_25330, aux_sym_5940, h_step_31012, aux_sym_2271⟩ := h.fld_1066 K L W hW f _ Q ν ht 0 st (by omega) d C hd hC
  have le := (h.fld_2605 K L W hW f ν.tr _ ((h.basic K L W hW).2.2.2.2 (Q 0)).1).2.2.1
  rw [e] at le
  refine ⟨⟨n, aux_sym_2999 (Q 0) f, w, q, z⟩, ⟨o, fun i => ((p _).1 (aux_sym_2416 i)).2 _ e, sys, fun k hk => ⟨aux_sym_7014 k hk.1,
    aux_sym_3055 (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 hk)), ?_⟩⟩,
    ⟨fun i => (r _ (aux_sym_2416 i)).1, aux_sym_1323, fun k hk j => (ins k hk.1).2 _⟩, η, ?_, ?_,
    h.fld_2859 K L W hW f _ Q ν ht st d C hd hC η (aux_le_lem_9854 ?_ h_step_17050) h_step_25330⟩
  · have := (e2 J aux_sym_5952 (z k)).2.1 k (by simpa using exp_iff_lem_10.1 (aux_sym_7014 k hk.1) (Q 0))
    rw [zpow_natCast, aux_sym_619 k hk.1] at this
    exact this.symm
  · rwa [Fin.sum_univ_succ, add_sub_assoc, add_sub_cancel_left] at h_step_17050
  · have : d (aux_sym_2999 (Q 0) f) = d f := by simp
    dsimp only
    rw [this]
    exact aux_lem_65 aux_sym_5940 (le h_step_31012) (le aux_sym_2271)
  · exact nsmul_le_nsmul_right (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) _

end aux_sym_5167.AuxNs99.AuxNs4949
