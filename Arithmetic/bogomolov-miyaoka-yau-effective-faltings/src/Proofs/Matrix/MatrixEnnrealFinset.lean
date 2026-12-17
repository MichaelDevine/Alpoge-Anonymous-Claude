module

public import Proofs.Matrix.MatrixTendstoNhdsEq3

@[expose] public section

open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxStruct262.AuxNs199
open AuxStruct26 AuxStruct26.Sub AuxNs1472
universe u
variable {R : Type} [CommRing R] {N N' : AuxStruct262.{u} R} (e : N.AuxNs199 N') {ι κ : Type} [Fintype ι] [Fintype κ]

def AuxNs504 (A : N.toAuxStruct26.Sub ι) (A' : N'.toAuxStruct26.Sub ι) : Prop := ∃ h : A ∈ N.L ι, (e.e ι ⟨A, h⟩).1 = A'

theorem aux_lem_1494 (φ : ℝ) : e.AuxNs504 (N.auxDef_3261 φ ι) (N'.auxDef_3261 φ ι) :=
  ⟨aux_mem_lem_1920 φ, congrArg Subtype.val ((e.shift (-φ) ι ⟨_, N.aux_sym_2712 ι⟩).trans (by rw [e.o]))⟩

theorem aux_lem_8472 : e.AuxNs504 (N.o.pow ι) (N'.o.pow ι) := ⟨N.aux_sym_2712 ι, congrArg Subtype.val (e.o ι)⟩

namespace AuxNs504
variable {e} {A B : N.toAuxStruct26.Sub ι} {A' B' : N'.toAuxStruct26.Sub ι} {C : N.toAuxStruct26.Sub κ} {C' : N'.toAuxStruct26.Sub κ}

theorem aux_sym_208 (h : e.AuxNs504 A A') : A' ∈ N'.L ι := h.2 ▸ (e.e ι ⟨A, h.1⟩).2

theorem aux_lem_392 (h : e.AuxNs504 A A') (h' : e.AuxNs504 A B') : A' = B' := h.2.symm.trans h'.2

theorem rel (hA : e.AuxNs504 A A') (hB : e.AuxNs504 B B') : N'.rel A' B' = N.rel A B := by
  rw [← hA.2, ← hB.2, e.rel]

theorem aux_sym_10069 (hA : e.AuxNs504 A A') : N'.aux_sym_10069 A' = N.aux_sym_10069 A := by
  rw [AuxStruct262.aux_sym_10069, AuxStruct262.aux_sym_10069, hA.rel e.aux_lem_8472, e.aux_lem_8472.rel hA]

theorem mono (hA : e.AuxNs504 A A') (hB : e.AuxNs504 B B') (h : A ≤ B) : A' ≤ B' :=
  N'.strict ((hA.rel hB).trans (N.aux_sym_7315 h))

theorem aux_decl_213 (hA : e.AuxNs504 A A') (hB : e.AuxNs504 B B') : e.AuxNs504 (A ⊔ B) (A' ⊔ B') :=
  ⟨(N.L ι).supClosed hA.1 hB.1, by
    rw [← hA.2, ← hB.2]
    exact congrArg Subtype.val ((e.e ι).map_sup ⟨A, hA.1⟩ ⟨B, hB.1⟩)⟩

theorem aux_sym_1331 (t : Matrix κ ι R) (hA : e.AuxNs504 A A') (hC : e.AuxNs504 C C') :
    e.AuxNs504 (A ⊓ C.aux_sym_254 t) (A' ⊓ C'.aux_sym_254 t) :=
  ⟨N.aux_sym_10104 t _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.aux_sym_1331 t ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩

theorem aux_sym_6126 (hA : e.AuxNs504 A A') (hC : e.AuxNs504 C C') : e.AuxNs504 (A.aux_sym_6126 C) (A'.aux_sym_6126 C') :=
  ⟨N.fld_1620 _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.aux_sym_6126 ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩

theorem map {t : Matrix κ ι R} (ht : AuxNs3403 t) (hA : e.AuxNs504 A A') : e.AuxNs504 (A.map t) (A'.map t) := by
  classical
  obtain ⟨s, hs⟩ := aux_sym_6073.1 ht
  have h := (N.map_mem' t s hs).1 A hA.1
  exact ⟨h, by rw [← hA.2]; exact e.map t ⟨A, hA.1⟩ h ht⟩

theorem of_matrix_lem_4 (t : Matrix κ ι R) (hA : e.AuxNs504 A A') (hC : e.AuxNs504 C C') :
    e.AuxNs504 (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  simpa only [matrix_eq_lem_72, Sub.aux_lem_78] using (hA.aux_sym_6126 hC).map (matrix_lem_91 t)

theorem of_matrix_lem_353 (v : Matrix ι κ R) {U : κ → N.toAuxStruct26.Sub Unit} {U' : κ → N'.toAuxStruct26.Sub Unit}
    (hU : ∀ i, e.AuxNs504 (U i) (U' i)) (hA : e.AuxNs504 A A') : e.AuxNs504 (aux_decl_369 v U ⊔ A) (aux_decl_369 v U' ⊔ A') := by
  classical
  unfold aux_decl_369
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty, bot_sup_eq] using hA
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_assoc, sup_assoc]
    exact (hU i).of_matrix_lem_4 _ ih

theorem shift (s : ℝ) (hA : e.AuxNs504 A A') :
    e.AuxNs504 (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.aux_sym_208⟩).1 := by
  obtain ⟨h, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι _)⟩

theorem eval {T : Type} {U : T → N.toAuxStruct26.Sub Unit} {U' : T → N'.toAuxStruct26.Sub Unit} (hU : ∀ a, e.AuxNs504 (U a) (U' a))
    (x : aux_sym_8988 R T ι) : e.AuxNs504 (x.eval U) (x.eval U') := by
  induction x with
  | gen a => exact hU a
  | aux_sym_6126 _ _ h h' => exact h.aux_sym_6126 h'
  | map _ ht _ h => exact h.map ht
  | aux_sym_7234 t _ _ h h' => exact h.aux_sym_1331 t h'
end AuxNs504

theorem gen {T : Type} {U : T → N.toAuxStruct26.Sub Unit} {U' : T → N'.toAuxStruct26.Sub Unit} (hU : ∀ a, e.AuxNs504 (U a) (U' a))
    (h : N.AuxStruct27 U) : N'.AuxStruct27 U' := by
  refine ⟨fun a => (hU a).aux_sym_208, fun ι _ S' hS' ε hε => ?_⟩
  let S := (e.e ι).symm ⟨S', hS'⟩
  have hS : e.AuxNs504 S.1 S' := ⟨S.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S', hS'⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι S.1 S.2 ε hε
  exact ⟨x, by rwa [hS.rel (AuxNs504.eval hU x), (AuxNs504.eval hU x).rel hS]⟩

end aux_sym_4249.AuxStruct262.AuxNs199
