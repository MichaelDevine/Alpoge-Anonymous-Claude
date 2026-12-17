module
public import Proofs.Matrix.MatrixTendstoNhdsEq8

@[expose] public section

open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxStruct262.AuxNs199
open AuxStruct26 AuxStruct26.Sub AuxNs1472
universe u
variable {R : Type} [CommRing R] {N N' : AuxStruct262.{u} R} (e : N.AuxNs199 N') {ι κ : Type} [Fintype ι] [Fintype κ]

def AuxNs504 (A : N.toAuxStruct26.Sub ι) (A' : N'.toAuxStruct26.Sub ι) : Prop := ∃ h : A ∈ N.L ι, (e.e ι ⟨A, h⟩).1 = A'

theorem aux_lem_1494 (φ : ℝ) : e.AuxNs504 (N.auxDef_3261 φ ι) (N'.auxDef_3261 φ ι) :=
  ⟨aux_mem_lem_1920 φ, congrArg Subtype.val ((e.shift (-φ) ι _).trans (congrArg _ (e.o ι)))⟩

theorem aux_lem_8472 : e.AuxNs504 (N.o.pow ι) (N'.o.pow ι) := ⟨N.aux_sym_2712 ι, congrArg Subtype.val (e.o ι)⟩

namespace AuxNs504
variable {e} {A B : N.toAuxStruct26.Sub ι} {A' B' : N'.toAuxStruct26.Sub ι} {C : N.toAuxStruct26.Sub κ} {C' : N'.toAuxStruct26.Sub κ}

theorem aux_sym_208 (h : e.AuxNs504 A A') : A' ∈ N'.L ι := h.2 ▸ (e.e ι _).2
theorem aux_lem_392 (h : e.AuxNs504 A A') (h' : e.AuxNs504 A B') : A' = B' := h.2.symm.trans h'.2

theorem rel (hA : e.AuxNs504 A A') (hB : e.AuxNs504 B B') : N'.rel A' B' = N.rel A B := by
  obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ := And.intro hA hB
  exact e.rel ι _ _
theorem aux_sym_10069 (hA : e.AuxNs504 A A') : N'.aux_sym_10069 A' = N.aux_sym_10069 A := by
  simp only [AuxStruct262.aux_sym_10069, hA.rel (aux_lem_8472 e), (aux_lem_8472 e).rel hA]
theorem mono (hA : e.AuxNs504 A A') (hB : e.AuxNs504 B B') (h : A ≤ B) : A' ≤ B' := by
  obtain ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩⟩ := And.intro hA hB
  exact (e.e ι).monotone (show (⟨A, ha⟩ : N.L ι) ≤ ⟨B, hb⟩ from h)
theorem aux_decl_213 (hA : e.AuxNs504 A A') (hB : e.AuxNs504 B B') : e.AuxNs504 (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩⟩ := And.intro hA hB
  exact ⟨(N.L ι).sup_mem ha hb, congrArg Subtype.val ((e.e ι).map_sup ⟨A, ha⟩ ⟨B, hb⟩)⟩
theorem aux_sym_1331 (t : Matrix κ ι R) (hA : e.AuxNs504 A A') (hC : e.AuxNs504 C C') :
    e.AuxNs504 (A ⊓ C.aux_sym_254 t) (A' ⊓ C'.aux_sym_254 t) := by
  obtain ⟨⟨ha, rfl⟩, ⟨hc, rfl⟩⟩ := And.intro hA hC
  exact ⟨_, e.aux_sym_1331 t ⟨A, ha⟩ ⟨C, hc⟩⟩
theorem aux_sym_6126 (hA : e.AuxNs504 A A') (hC : e.AuxNs504 C C') : e.AuxNs504 (A.aux_sym_6126 C) (A'.aux_sym_6126 C') := by
  obtain ⟨⟨ha, rfl⟩, ⟨hc, rfl⟩⟩ := And.intro hA hC
  exact ⟨_, e.aux_sym_6126 ⟨A, ha⟩ ⟨C, hc⟩⟩
theorem map {t : Matrix κ ι R} (ht : AuxNs3403 t) (hA : e.AuxNs504 A A') : e.AuxNs504 (A.map t) (A'.map t) := by
  classical
  obtain ⟨⟨ha, rfl⟩, ⟨s, hs⟩⟩ := And.intro hA (aux_sym_6073.1 ht)
  exact ⟨_, e.map t ⟨A, ha⟩ ((N.map_mem' t s hs).1 A ha) ht⟩

theorem of_matrix_lem_4 (t : Matrix κ ι R) (hA : e.AuxNs504 A A') (hC : e.AuxNs504 C C') :
    e.AuxNs504 (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  have key : ∀ {M : AuxStruct26.{u} R} (X : M.Sub ι) (Y : M.Sub κ),
      (X.aux_sym_6126 Y).map (Matrix.fromCols t 1) = X.map t ⊔ Y := fun X Y => by
    rw [matrix_eq_lem_157, AuxStruct26.Sub.of_matrix_lem_4, AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.aux_eq_lem_195, Matrix.fromCols_mul_fromRows,
      Matrix.fromCols_mul_fromRows]
    simp
  simpa only [key] using map (matrix_lem_91 t) (aux_sym_6126 hA hC)

theorem of_matrix_lem_353 (v : Matrix ι κ R) {U : κ → N.toAuxStruct26.Sub Unit} {U' : κ → N'.toAuxStruct26.Sub Unit}
    (hU : ∀ i, e.AuxNs504 (U i) (U' i)) (hA : e.AuxNs504 A A') : e.AuxNs504 (aux_decl_369 v U ⊔ A) (aux_decl_369 v U' ⊔ A') := by
  classical
  have step : ∀ s : Finset κ, ∀ {B : N.toAuxStruct26.Sub ι} {B' : N'.toAuxStruct26.Sub ι}, e.AuxNs504 B B' →
      e.AuxNs504 (s.sup (fun i => aux_sym_139 (fun j => v j i) (U i)) ⊔ B)
        (s.sup (fun i => aux_sym_139 (fun j => v j i) (U' i)) ⊔ B') := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro B B' h; simpa using h
    | insert i s _ ih =>
      intro B B' h
      simp only [Finset.sup_insert, sup_assoc]
      exact of_matrix_lem_4 _ (hU i) (ih h)
  exact step Finset.univ hA

theorem shift (s : ℝ) (hA : e.AuxNs504 A A') :
    e.AuxNs504 (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.aux_sym_208⟩).1 := by
  obtain ⟨ha, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι ⟨A, ha⟩)⟩

theorem eval {T : Type} {U : T → N.toAuxStruct26.Sub Unit} {U' : T → N'.toAuxStruct26.Sub Unit}
    (hU : ∀ a, e.AuxNs504 (U a) (U' a)) (x : aux_sym_8988 R T ι) : e.AuxNs504 (x.eval U) (x.eval U') := by
  induction x with
  | gen a => exact hU a
  | aux_sym_6126 x x' ih ih' => exact ih.aux_sym_6126 ih'
  | map t ht x ih => exact ih.map ht
  | aux_sym_7234 t x x' ih ih' => exact ih.aux_sym_1331 t ih'
end AuxNs504

theorem gen {T : Type} {U : T → N.toAuxStruct26.Sub Unit} {U' : T → N'.toAuxStruct26.Sub Unit}
    (hU : ∀ a, e.AuxNs504 (U a) (U' a)) (h : N.AuxStruct27 U) : N'.AuxStruct27 U' := by
  refine ⟨fun a => (hU a).aux_sym_208, fun ι _ S hS ε hε => ?_⟩
  let A := (e.e ι).symm ⟨S, hS⟩
  have hA : e.AuxNs504 A.1 S := ⟨A.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S, hS⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι A.1 A.2 ε hε
  exact ⟨x, by rwa [hA.rel (AuxNs504.eval hU x), (AuxNs504.eval hU x).rel hA]⟩

end aux_sym_4249.AuxStruct262.AuxNs199
