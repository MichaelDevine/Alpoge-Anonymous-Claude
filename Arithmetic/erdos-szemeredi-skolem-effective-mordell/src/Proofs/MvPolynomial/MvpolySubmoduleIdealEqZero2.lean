module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open MvPolynomial TensorProduct

variable {ι B : Type*} [IsEmpty ι] [CommRing B] {m : ℕ}

private lemma eq_zero_of_mvpoly_lem_4 (hm : 1 ≤ m) {p : MvPolynomial ι B}
    (hp : p ∈ homogeneousSubmodule ι B m) : p = 0 := by
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra h
  have hs := (mem_homogeneousSubmodule _ _).mp hp h
  rw [Subsingleton.elim s 0, map_zero] at hs
  omega

private lemma eq_zero_of_mvpoly_ideal_lem_14 {𝔞 : Ideal (MvPolynomial ι B)} {P : Type*}
    [AddCommGroup P] [Module B P] (hm : 1 ≤ m) {x : (MvPolynomial ι B ⧸ 𝔞) ⊗[B] P}
    (hx : x ∈ mvpolySubmoduleLinearMapDef 𝔞 P m) : x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  have : Subsingleton (homogeneousSubmodule ι B m) :=
    ⟨fun a b => Subtype.ext <| (eq_zero_of_mvpoly_lem_4 hm a.2).trans
      (eq_zero_of_mvpoly_lem_4 hm b.2).symm⟩
  rw [Subsingleton.elim y 0, map_zero]

theorem aux_lem_13141 : mvpolyIdealDef_48 := by
  intro ι B B' ν _ _ _ _ _ 𝔞 q m hm N c hc _
  refine ⟨0, 0, fun _ _ => Submodule.zero_mem _, fun I hI => ?_⟩
  obtain rfl := Finset.eq_empty_of_isEmpty I
  have h0 := eq_zero_of_mvpoly_ideal_lem_14 (hm.trans (Nat.le_add_right m (q * N))) (hc ∅ hI)
  simp [aux_sym_6721, h0]

end aux_sym_5167.aux_sym_6953.AuxNs41
