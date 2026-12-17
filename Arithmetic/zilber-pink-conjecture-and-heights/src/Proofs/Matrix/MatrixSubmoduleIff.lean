import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.L
open Matrix Module

theorem submodule_iff_lem_5 {n : ℕ} (L : MatrixSumStruct n) {R : Type} [Field R] (U : Submodule R (aux_sym_3583 n R)) :
    ∃ N : Submodule R (aux_sym_3583 n R), Lie.Sub L N ∧ ∀ z, z ∈ N ↔ ∀ x ∈ U, ad L R z *ᵥ x ∈ U :=
  ⟨⟨⟨⟨{z | ∀ x ∈ U, ad L R z *ᵥ x ∈ U}, fun a b x c => by
      rw [aux_sym_5935, add_mulVec]; exact add_mem (a x c) (b x c)⟩, fun x c => by
      rw [aux_eq_zero_lem_1359, zero_mulVec]; exact zero_mem _⟩, fun t z a x c => by
      rw [aux_sym_8511, smul_mulVec]; exact U.smul_mem t (a x c)⟩, fun z a w b x c =>
    (congrArg (· ∈ U) (eq_sub_of_add_eq (aux_sym_211 z w x).symm)).mpr (sub_mem (a _ (b x c)) (b _ (a x c))), fun _ => Iff.rfl⟩

theorem aux_lem_23536 (hc : Lie.aux_sym_8163) (co : Lie.AuxNs2224) (aux_sym_10256 : F.aux_sym_3740) : F.AuxNs5361 := by
  refine fun D U y => ⟨fun h => ⟨fun x a => ⟨a.1, h.2.1, sub_add_cancel x y ▸ add_mem a.2 h.2.2⟩, Nat.div_le_div_right
    (Submodule.finrank_mono (inf_le_inf_right _ (aux_sym_2070.2 (sInf_le h.2)))), fun x a _ => ⟨a.1, ?_⟩⟩, fun h => ?_⟩
  · obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_sym_271 hc co h.1 a.1
    obtain ⟨N, aux_sym_10678, N2⟩ := submodule_iff_lem_5 D.L (aux_sym_4713 U)
    have s := aux_lem_13239 h.2.1 y h.2.2
    have k := s _ ((N2 b).1 ((aux_sym_6691 N aux_sym_10678 (aux_sym_10678 y ((N2 y).2 s))).1 (sub_mem ((N2 x).2 (aux_sym_10238 a.2.2)) ((N2 y).2 s))) y h.2.2)
    rw [Lie.aux_sym_1028, aux_eq_lem_10312 b, mulVec_neg, aux_eq_lem_12914 h.1 aux_sym_8407, neg_neg] at k
    exact (aux_sym_6691 _ (aux_lem_13239 h.2.1) s).2 k
  obtain ⟨N, aux_sym_10678, N2⟩ := submodule_iff_lem_5 D.L U
  have M := aux_lem_32166 h.1
  have m : D.aux_decl_364 y ≤ N := sInf_le ⟨aux_sym_10678, aux_lem_33201.2 fun φ => (N2 _).2 fun x a => aux_eq_lem_3564 φ y x ▸ aux_lem_33201.1 (h.2.2 x a) φ⟩
  have A : D.aux_sym_7570 (U ⊔ D.aux_decl_364 y) y := ⟨h.1, fun x a z b => by
    obtain ⟨x, x1, x', aux_sym_9368, rfl⟩ := Submodule.mem_sup.1 a
    obtain ⟨z, aux_sym_7014, z', aux_sym_619, rfl⟩ := Submodule.mem_sup.1 b
    rw [aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, ← add_assoc, aux_eq_lem_10312 x z']
    exact Submodule.add_mem_sup (add_mem (add_mem (h.2.1 x x1 z aux_sym_7014) (neg_mem ((N2 _).1 (m aux_sym_619) x x1)))
      ((N2 _).1 (m aux_sym_9368) z aux_sym_7014)) (M.2.1 x' aux_sym_9368 z' aux_sym_619), aux_sym_2070.2 le_sup_right M.2.2⟩
  have I := aux_lem_24833 h (aux_lem_4423 M)
  have e := Submodule.finrank_sup_add_finrank_inf_eq (aux_sym_4713 U ⊓ D.pp y) (aux_sym_4713 (D.aux_decl_364 y) ⊓ D.pp y)
  rw [← inf_inf_distrib_right, ← aux_eq_lem_7561, le_antisymm (sup_le (inf_le_inf_right (D.pp y) (aux_sym_2070.2 (le_sup_left (b := D.aux_decl_364 y))))
    (inf_le_inf_right _ (aux_sym_2070.2 le_sup_right))) fun w a => ?_, finrank_eq_lem_40 (aux_lem_4423 A), finrank_eq_lem_40 I,
    finrank_eq_lem_40 h, finrank_eq_lem_40 (aux_lem_4423 M), ← (aux_sym_10256 D _ y I).2.2.2.2.2.2.1, AuxStruct54.slice, aux_eq_lem_4102, inf_inf_distrib_right] at e
  · exact ⟨A, by unfold AuxStruct54.sd AuxStruct54.slice; omega⟩
  obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 (aux_eq_lem_6613.le a.1)
  rw [← neg_mem_iff, ← aux_eq_lem_12914 h.1 a.2, mulVec_add, mulVec_add]
  exact Submodule.add_mem_sup ⟨aux_sym_10238 h.2.2 _ (aux_sym_10238 h.2.2 u u1), _, rfl⟩
    ⟨aux_sym_10238 (aux_lem_4423 M).2.2 _ (aux_sym_10238 (aux_lem_4423 M).2.2 v v1), _, rfl⟩

end aux_sym_6671.L
