import Proofs.IntermediateField.IntermediateFieldMvpolyPoly31
import Proofs.Finset.ExpLogFinset14

set_option autoImplicit false
namespace aux_sym_4729.N
variable {F : ℕ → ℕ} {α : Type} [aux_sym_7326 α] {c : α} {j R a : ℕ} {x : ℝ}
theorem aux_le_lem_1865 (g : AuxStruct114 F) (b : ℕ) : ack 6 b ≤ F b :=
  (Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) 8 _).trans (g.le b)
theorem aux_sym_43 (g : AuxStruct114 F) : Sc F := ⟨g.mono, fun b => (aux_sym_7269 b).trans (aux_le_lem_1865 g b)⟩
theorem aux_sym_2697 (g : AuxStruct114 F) : aux_sym_8303 F := ⟨aux_le_lem_1865 g⟩
set_option synthInstance.checkSynthOrder false in
instance [h : aux_sym_10005 F 99 R c] : AuxStruct196 (aux_sym_8270 F) R c := ⟨h.le⟩
instance [Sc F] : Sc (aux_sym_8270 F) := inferInstanceAs (Sc (aux_sym_333 F (98 + 1)))
theorem aux_le_lem_7285 [Sc F] (R : ℕ) : F R ≤ aux_sym_8270 F R := aux_le_lem_2368 98 _
instance [Sc F] [s : aux_sym_8303 F] : aux_sym_8303 (aux_sym_8270 F) := ⟨fun b => (s.le b).trans (aux_le_lem_7285 b)⟩
theorem aux_lem_10807 (g : AuxStruct114 F) : AuxStruct114 (aux_sym_8270 F) := have := aux_sym_43 g; ⟨g.mono.iterate 99, fun R => (g.le R).trans (aux_le_lem_7285 R)⟩
theorem aux_lem_20590 (g : AuxStruct114 F) : AuxStruct114 (aux_sym_17 F) := by
  have s := aux_sym_43 g
  have m : ∀ {a b}, a ≤ b → ∀ R, F^[a] R ≤ F^[b] R := fun h => Function.monotone_iterate_of_id_le (aux_le_lem_2368 (F := F) 1) h
  exact ⟨fun a b h => (aux_lem_29977 _ h).trans (m (g.mono h) b), fun R => (g.le R).trans (m (Nat.one_le_two_pow.trans (s.le R)) R)⟩
theorem aux_le_lem_6760 (a : ℕ) [h : AuxStruct196 (aux_sym_8270 F) R a] : a ≤ aux_sym_8270 F R := Nat.cast_le.1 h.le
def Le (F : ℕ → ℕ) (j R a : ℕ) : Prop := a ≤ F^[j] R
def AuxNs1116 (F : ℕ → ℕ) (j R : ℕ) (x : ℝ) : Prop := |x| ≤ (F^[j] R : ℕ)
theorem Le.aux_decl_157 [h : aux_sym_10005 F j R a] : Le F j R a := Nat.cast_le.1 h.le
theorem AuxNs1116.aux_decl_157 [h : aux_sym_10005 F j R x] : AuxNs1116 F j R x := h.le
theorem Le.aux_sym_225 (h : Le F j R a) : AuxStruct196 (aux_sym_333 F j) R a := aux_lem_18451 h
theorem AuxNs1116.aux_sym_225 (h : AuxNs1116 F j R x) : AuxStruct196 (aux_sym_333 F j) R x := ⟨h⟩
theorem aux_lem_6266 (R : ℕ) : aux_sym_6058 (R + 65536) := le_add_self

end aux_sym_4729.N
