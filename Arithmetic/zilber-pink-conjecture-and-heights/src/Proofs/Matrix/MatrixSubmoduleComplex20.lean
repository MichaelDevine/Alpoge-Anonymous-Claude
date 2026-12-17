import Proofs.Matrix.MatrixDetTraceDefs5
import Proofs.Matrix.MatrixSubmoduleLinearMapExists3

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_7725
open aux_sym_6671 aux_sym_6671.aux_sym_3199 aux_sym_6671.aux_sym_3199.W Matrix aux_sym_6671.L aux_sym_4729.K
open aux_sym_6671.Lie (aux_sym_1028)

section
variable {s : Sc} {i j n : ℕ} {α ι : Type} [AuxNs165 ℂ α] [Fintype ι] [aux_sym_2733 s n 0] {x : α → aux_sym_3583 n ℂ}
theorem aux_lem_12979 {S S' : complexDef_579.W → α → Prop} (h : aux_sym_7622 complexDef_579 s S i) (h' : aux_sym_7622 complexDef_579 s S' i) : aux_sym_7622 complexDef_579 s (fun w a => S w a ∧ S' w a) i :=
  (aux_sym_7622.aux_decl_400 (h := h) (h' := h')).up
variable [h : aux_sym_360 ℂ s x i]
instance h_step_33637 {r : α → Fin n → Matrix ι ι ℂ} [aux_sym_360 ℂ s r j] : aux_sym_360 ℂ s (fun a => Fintype.linearCombination ℂ (r a) (x a)) (max i j + 2) :=
  have : aux_sym_2733 s (aux_decl_368 ℂ α) i := ⟨h.c⟩
  (inferInstance : aux_sym_360 ℂ s (fun a => ∑ k, x a k • r a k) _).up
instance h_step_27918 {L : MatrixSumStruct n} [c : aux_sym_8737 ℂ s (fun k => (L.c k).map (Int.cast : ℤ → ℂ)) 1] : aux_sym_360 ℂ s (fun a => ad L ℂ (x a)) (i + 3) :=
  have : aux_sym_2733 s (aux_decl_368 ℂ α) i := ⟨h.c⟩
  have := aux_sym_360.const (α := α) (h := c)
  (h_step_33637 (r := fun _ k => (L.c k).map (Int.cast : ℤ → ℂ))).up
instance h_step_30022 {A : α → aux_sym_5046 n ℂ} [aux_sym_360 ℂ s A j] : aux_sym_7622 complexDef_579 s (fun _ a => x a ∈ aux_sym_6806 (A a)) (max i j + 4) :=
  have : aux_sym_2733 s (aux_decl_368 ℂ α) i := ⟨h.c⟩
  (inferInstance : aux_sym_7622 complexDef_579 s (fun _ a => A a *ᵥ x a = 0) _).up
end

set_option synthInstance.maxSize 99999 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 4000000 in
theorem of_card_lem_96 (s : Sc) [aux_sym_5171 complexDef_579 s] {n c₀ : ℕ} {L : MatrixSumStruct n} {ι : Type} [Fintype ι] [DecidableEq ι] (h1 : n ≤ s.R)
    (h2 : ∀ i j k, |L.c i j k| ≤ s.R) (h3 : Fintype.card ι ≤ s.R) (h4 : c₀ ≤ s.R) : aux_sym_5796 (s.aux_sym_326 99) (AuxNs5395 c₀ L ι) := by
  have : aux_sym_2733 s n 0 := ⟨h1⟩
  have : aux_sym_2733 s (Fintype.card ι) 0 := ⟨h3⟩
  have z : ∀ m : ℤ, |m| ≤ s.R → aux_sym_2733 s m.natAbs 0 := fun m h => ⟨Int.ofNat_le.1 ((Int.natCast_natAbs m).trans_le h)⟩
  have : aux_sym_8737 ℂ s (fun k => (L.c k).map (Int.cast : ℤ → ℂ)) 1 :=
    ⟨fun y => (aux_sym_8737.int (K := ℂ) (E := ℂ) (h := z _ (h2 y.1 y.2.1 y.2.2.1))).al y.2.2.2⟩
  have := fun m : Finset.Icc (-c₀ : ℤ) c₀ => z m.1 ((abs_le.2 (Finset.mem_Icc.1 m.2)).trans (Int.ofNat_le.2 h4))
  clear z
  suffices aux_sym_7622 complexDef_579 s (fun O a => AuxNs5395 c₀ L ι O.1 a) 99 from this.h
  simp only [AuxNs5395]
  iterate 8 refine aux_sym_7622.ex (h := ?_)
  simp only [aux_sym_995, aux_sym_10233, Lie.Sub, aux_sym_1028, AuxNs4985, AuxNs882, AuxStruct101, matrixDef_318, matrixDef_256, AuxStruct196, aux_sym_11009, aux_sym_899, Submodule.mem_sup, trace_eq_lem_82]
  repeat' refine aux_lem_12979 ?_ ?_
  all_goals exact aux_sym_7622.up inferInstance (by decide)

theorem aux_sym_3724 (aux_sym_3597 : auxDef_8317) {F : ℕ → ℕ} (g : AuxStruct114 F) : auxDef_11151 (aux_sym_8270 F) := fun _ _ _ _ _ _ _ b => have := aux_sym_3597.aux_sym_6872 g b; of_card_lem_96 (aux_sym_6872 g b)
theorem aux_lem_18332 (aux_sym_3597 : auxDef_8317) : auxDef_11151 (A 99) := fun _ _ _ _ _ _ _ b => have := aux_sym_3597.aux_sym_10768 b; of_card_lem_96 (aux_sym_10768 b)
theorem aux_sym_2049 (aux_sym_1372 : matrixSubmoduleSubgroupDef) (v2 : aux_sym_5670) (aux_sym_3597 : auxDef_8317) : AuxNs488 (A 100) :=
  (aux_lem_5802 aux_sym_1372 v2 (aux_sym_966 99) (aux_lem_18332 aux_sym_3597)).mono fun R => (Function.iterate_add_apply _ 1 99 R).ge
theorem aux_lem_30881 (aux_sym_1372 : matrixSubmoduleSubgroupDef) (v2 : aux_sym_5670) (aux_sym_3597 : auxDef_8317) {F : ℕ → ℕ} (g : AuxStruct114 F) : AuxNs488 (aux_sym_8270 (aux_sym_8270 F)) :=
  aux_sym_10752 aux_sym_1372 v2 ⟨g.mono.iterate 99, fun R => (g.le R).trans (Function.id_le_iterate_of_id_le (fun x =>
    (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) 9 x).trans (g.le x)) 98 _)⟩ (aux_sym_3724 aux_sym_3597 g)

end aux_sym_4729.aux_sym_7725
