import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28
import Proofs.Polynomial.PolyMatrixDetEq42

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021.AuxNs3076
open aux_sym_6671 aux_sym_6671.L Matrix AuxNs924 IntermediateField Module
open aux_sym_6671.Top.U hiding aux_sym_10453
open aux_sym_6671.W (aux_sym_816 auxDef_194)
variable {F G : Sc} {R n m : ℕ} {D H : AuxStruct54}

theorem aux_sym_192 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Matrix (Fin n) (Fin m) A) (x) : f ∘ (M *ᵥ x) = M.map f *ᵥ (f ∘ x) :=
  funext (f.map_mulVec M x)
theorem aux_sym_1952 (li : aux_sym_556 F) (b : aux_sym_6058 R) (l : m ≤ R) {M : Matrix (Fin n) (Fin m) ℚ} (i : Function.Injective M.mulVec) (s : aux_sym_10453 R M) {x}
    (t : aux_sym_8288 R (M *ᵥ x)) : aux_sym_8288 (F R) x := by
  obtain ⟨y, e, q⟩ := (li R _ _ _ _ ⊥ b ((Fintype.card_fin m).trans_le l) (s.map (Rat.castHom ℂ))
    fun j => aux_sym_2284 (Rat.castHom ℂ) (t j)).2 x (aux_sym_192 (Rat.castHom ℂ) M x).symm
  exact i ((Rat.castHom ℂ).injective.comp_left ((aux_sym_192 (Rat.castHom ℂ) M y).trans e)) ▸ q
theorem aux_lem_33204 (g : AuxStruct114 F) {L : MatrixSumStruct n} (s : aux_sym_9112 R L) : aux_sym_10453 (F (F R)) (aux_sym_9261 L ℚ) := fun i j => by
  have c := (Finset.card_fin n).trans_le s.2.1
  have := sum_mem_of_finset_lem_30 g (aux_sym_8675 g s.1) (c.trans (aux_sym_4613 g R)) fun x _ => sum_mem_of_finset_lem_21 (K := ℚ) g s.1 c (fun y => aux_lem_17504 (s.2.2 i x y) (aux_sym_6691 s.1))
    fun y => aux_lem_17504 (s.2.2 j y x) (aux_sym_6691 s.1)
  simpa [aux_sym_9261, trace, mul_apply] using this
theorem aux_sym_332 {ι : Matrix (Fin n) (Fin m) ℚ} (i : LinearMap.ker ι.mulVecLin = ⊥) : ι.rank = m := by
  have := ι.mulVecLin.finrank_range_add_finrank_ker
  rwa [i, finrank_bot, finrank_fin_fun] at this

end aux_sym_4729.aux_sym_5021.AuxNs3076
