import Proofs.Matrix.MatrixSubmoduleLinearMapEq66

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxStruct26
open Matrix Module aux_sym_6671.L aux_sym_6671.AuxStruct54

theorem aux_decl_212 (m0 : aux_sym_67) (aux_sym_1390 : auxDef_13884) (sp : auxDef_11408) (hx : auxDef_3783) (aux_sym_8744 : finrankDef_25) (comm : auxDef_4475) : aux_sym_7685 := by
  intro D D' T T' σ α y y' y'' u v pa h m m'
  obtain ⟨U, c, c', t⟩ := (sp D).1
  have hd : ∀ a ∈ D.aux_sym_5619 U, ∀ x ∈ D'.X, aux_sym_8701 D' x (α *ᵥ a) := fun a p x q => by
    obtain ⟨z, s, rfl⟩ := (matrix_subset_lem h).2 q
    exact aux_lem_23446 h.2.2.1 ((c' a).1 p z s)
  obtain ⟨β, aux_sym_2211, rk, li, -, z, r⟩ := aux_sym_216 m0 aux_sym_1390 hx aux_sym_8744 pa h.2.2 m m' c c' t fun a p => ⟨_, aux_lem_14039 m' (hd a p)⟩
  obtain ⟨-, a', -, aux_sym_1945, -⟩ := T.wf _ _ _ _ m
  obtain ⟨-, b', -, aux_sym_3836, -⟩ := T'.wf _ _ _ _ m'
  obtain ⟨β', i, -⟩ := aux_lem_26548 (rk.trans h.1) h.2.1
  have e : y'' = aux_sym_4062 β *ᵥ y' := sub_eq_zero.1 (aux_eq_zero_lem_300 D'.mem (aux_lem_10768 fun s x => by
    rw [show _ *ᵥ x = 0 from aux_sym_10238 (W := ⊥) (fun x _ => ?_) x aux_lem_29828, zero_mulVec]
    obtain ⟨a, p, b, q, f⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := β' *ᵥ x)))
    have g : α *ᵥ b = β *ᵥ b := aux_lem_30062 (by
      rw [← (aux_iff_lem_1864 aux_sym_3836).1 (aux_lem_14039 m' (hd b q)), ← aux_sym_587, mulVec_mulVec, (aux_iff_lem_888 aux_sym_1945 aux_sym_3836).1 li, ← mulVec_mulVec,
        (aux_iff_lem_1864 aux_sym_1945).1 (aux_lem_14039 m ((c' b).1 q)), aux_sym_587])
    rw [← one_mulVec x, ← i, ← mulVec_mulVec, ← f, mulVec_add, aux_eq_lem_16176, mulVec_add, show _ *ᵥ aux_sym_8218 _ = 0 from z a p, aux_sym_6328,
      sub_mulVec, show _ *ᵥ aux_sym_8218 _ = 0 from aux_lem_23446 aux_sym_2211 ((c' b).1 q y' a'), ← g, show _ *ᵥ aux_sym_8218 _ = 0 from hd b q y'' b', sub_zero,
      add_zero]
    exact zero_mem _))
  obtain ⟨hb, r⟩ := r e
  have iso : D.AuxNs199 D' β := ⟨rk.trans h.1, h.2.1, hb⟩
  refine ⟨β, iso, li, e, fun M p => ?_⟩
  obtain ⟨M', p', d, k⟩ := (comm D D' β iso).2 (3 * M) (by omega)
  have d3 : 3 ∣ M' := (Dvd.intro _ rfl).trans d
  refine ⟨M', p', fun x x' q => ?_⟩
  obtain ⟨x₁, aux_sym_1323, aux_sym_1492⟩ := r M' p' x (T.wf _ _ _ _ q.choose_spec.1).1
  obtain ⟨γ, g, _, rfl, rfl⟩ := (((m0 D T σ y y' u m).2.2.2 M' x x₁ p' d3 aux_sym_1323).2 x x' q).1 (aux_sym_122.subset_of_subgroup_lem_4 _ _ rfl)
  obtain ⟨γ', g', f⟩ := k γ g
  obtain ⟨w, n, s⟩ := ((m0 D' T' σ _ _ v m').2.2.2 M' _ _ p' d3 aux_sym_1492).1 M ((Dvd.intro_left _ rfl).trans d)
  obtain ⟨g1, g2⟩ := ((aux_lem_8125 D' _).1 γ').1 g'
  rw [← aux_sym_122.aux_eq_lem_9447, mulVec_mulVec, ← aux_eq_lem_15563, ← f, aux_eq_lem_15563, ← mulVec_mulVec, aux_sym_122.aux_eq_lem_9447]
  refine ⟨_, ((m0 D' T' σ _ _ w n).2.2.1 γ' (((aux_lem_8125 D' 3).1 γ').2 ⟨g1, aux_sym_9260 (Dvd.intro _ rfl) g2⟩)).1, ?_⟩
  rw [← one_mul (v M)]
  exact aux_sym_6724 (aux_sym_9260 (Dvd.intro_left _ rfl) g2) s

end aux_sym_6671.aux_sym_2902.AuxStruct26
