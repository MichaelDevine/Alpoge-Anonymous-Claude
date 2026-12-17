import Proofs.NumberField.NumberFieldMatrixLog5

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs6070

theorem aux_eq_lem_4765 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    [Fintype κ] (x : ι ⊕ κ → W) : aux_sym_47 W (aux_sym_9362 R (aux_sym_2340 ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [aux_sym_9294, aux_sym_9362, aux_sym_2340]

theorem aux_eq_lem_14579 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype κ]
    (x : κ → W) : aux_sym_47 W (aux_sym_9362 R (aux_sym_8832 ι κ)) x = Sum.elim (0 : ι → W) x := by
  classical
  ext (i | k) <;> simp [aux_sym_9294, aux_sym_9362, aux_sym_8832]

theorem aux_lem_21925 (A : AuxStruct6) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)) :
    X ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (aux_sym_2340 ι κ)) (⊥ : A.M.Sub ι) =
      AuxStruct26.Sub.aux_sym_6126 (⊥ : A.M.Sub ι) (X.aux_sym_254 (aux_sym_9362 A.F (aux_sym_8832 ι κ))) := by
  ext x
  simp only [AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf, AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.aux_eq_lem_65,
    Submodule.mem_bot, aux_eq_lem_4765, aux_eq_lem_14579]
  have elim : ∀ h : (fun i => x (.inl i)) = 0, Sum.elim (0 : ι → A.M.W) (fun k => x (.inr k)) = x := fun h => by
    ext (i | k)
    · exact (congrFun h i).symm
    · rfl
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨h, by rwa [elim h]⟩
  · rintro ⟨h, hx⟩
    exact ⟨by rwa [elim h] at hx, h⟩

end AuxNs6070

open AuxNs6070 in
theorem aux_lem_22734 : ∀ (_ : AuxNs5133), AuxNs6070 := by
  intro zero A ι κ _ _ X hX
  have cut := A.dg.cut X hX
  have aux_sym_5181 := A.dg.aux_sym_6126 (⊥ : A.M.Sub ι) (X.aux_sym_254 (aux_sym_9362 A.F (aux_sym_8832 ι κ))) (AuxStruct26.AuxNs457.bot ι) (AuxStruct26.AuxNs457.comap _ hX)
  rw [(zero A).1] at aux_sym_5181
  rw [aux_sym_219, aux_lem_21925, aux_sym_5181]
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
