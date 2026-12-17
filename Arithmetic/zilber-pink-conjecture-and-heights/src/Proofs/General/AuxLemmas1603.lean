import Proofs.MvPolynomial.MvpolyPolyMatrix5
import Proofs.MvPolynomial.MvpolyRingHomSubfield

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.U.aux_sym_8992
open aux_sym_9078

theorem aux_lem_28218 (f : aux_sym_4831) : aux_decl_589 := fun aux_sym_7739 g j M W K l1 aux_sym_1247 _ _ hW => by
  have m1 := f.fld_1549 g M _ l1.1
  have aux_sym_1112 := f.fld_1549 _ M _ aux_sym_1247.1
  have n1 := (f.fld_1254 _ _ _ (f.fld_1818 _ _ _ _ _ m1).1).2.2.2.2
  have aux_sym_6544 := (f.fld_1254 _ _ _ (f.fld_1818 _ _ _ _ _ aux_sym_1112).1).2.2.2
  have H : aux_sym_10496 (aux_sym_5808 g) (aux_sym_9136 M) (aux_sym_5808 (j * g)) (aux_sym_9136 M) (F.auxDef_14139 (aux_sym_5808 g) (F.aux_sym_4243 (aux_sym_9136 M)))
      (F.dim (aux_sym_5808 g) (F.aux_sym_4243 (aux_sym_9136 M))) (F.auxDef_14139 (aux_sym_5808 (j * g)) (F.aux_sym_4243 (aux_sym_9136 M)))
      (F.dim (aux_sym_5808 (j * g)) (F.aux_sym_4243 (aux_sym_9136 M))) aux_sym_3452 fun c i => c ∘ Sum.map (aux_sym_120 i) (aux_sym_120 i) := by
    refine ⟨fun W K a b => ((f.fld_1557 _ _ _ _ _ m1).1 W K a b).imp fun p c => ⟨c.1, fun τ h => (c.2 h).2⟩,
      fun W a => ⟨a.2.1, a.1⟩, fun W d a b => ?_, m1.ne, (f.fld_710 _ _ _ _ _ aux_sym_1112).1, fun W W' a => (aux_sym_6544.2 W a).2 W',
      fun τ h => ⟨((aux_sym_7739 g j).1 τ h).1, ((aux_sym_7739 g j).1 τ h).2 M⟩, fun u => ⟨Sum.elim
        (fun a => u (finProdFinEquiv.symm a).1 (.inl (finProdFinEquiv.symm a).2))
        fun a => u (finProdFinEquiv.symm a).1 (.inr (finProdFinEquiv.symm a).2), ?_⟩⟩
    · have h := (n1 W a).1.1
      rw [b] at h
      obtain ⟨c, c1, c2⟩ := h
      exact ⟨c (Fin.last d).castSucc, (c2 _).1, lt_of_lt_of_le (c1 (Fin.castSucc_lt_last _)) (c2 _).2,
        (n1 _ (c2 _).1).1.2 ⟨c ∘ Fin.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
          ⟨(c2 _).1, c1.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))⟩⟩⟩
    · funext i o
      cases o <;> simp only [Function.comp, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, aux_sym_120,
        Equiv.symm_apply_apply]
  obtain ⟨p, h1, h2, Y, h3, h4⟩ := H.aux_decl_21 hW K
  exact ⟨p, h1, h2, h4.trans (aux_sym_6544.1 _ _ h3)⟩

end aux_sym_3620.U.aux_sym_8992
