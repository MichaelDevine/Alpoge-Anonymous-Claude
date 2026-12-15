module
public import Proofs.PolynomialRings.MatrixLinearNs8PolynomialRingsStruct128

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MvPolynomial

private def IsSubmoduleSubmodulePropPred {R κ : Type*} [Semiring R] {φ : κ → Type*} [∀ l, AddCommMonoid (φ l)]
    [∀ l, Module R (φ l)] (p : ∀ l, Submodule R (φ l)) :
    Submodule.pi Set.univ p ≃ₗ[R] ∀ l, p l where
  toFun x l := ⟨x.1 l, x.2 l (Set.mem_univ l)⟩
  invFun y := ⟨fun l => y l, fun l _ => (y l).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private theorem submodule_prop_lem_2 (ι B : Type*) [CommRing B] (n : ℕ) :
    Module.Free B (homogeneousSubmodule ι B n) :=
  Module.Free.of_equiv ((AddMonoidAlgebra.supportedEquivFinsupp _).symm.trans
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported ι B n).symm))

private theorem submodule_finite_lem_6 (ι B : Type*) [Finite ι] [CommRing B] (P : Prop) [Decidable P]
    (n : ℕ) :
    Module.Free B (if P then homogeneousSubmodule ι B n else ⊥ : Submodule B _) ∧
      Module.Finite B (if P then homogeneousSubmodule ι B n else ⊥ : Submodule B _) := by
  by_cases hP : P
  · rw [ite_eq_left hP]
    exact ⟨submodule_prop_lem_2 ι B n,
      Module.Finite.iff_fg.2 (homogeneousSubmodule_fg ι B n)⟩
  · rw [ite_eq_right hP]
    exact ⟨inferInstance, inferInstance⟩

theorem matrix_linear_eq_lem_8824 : PolynomialRingsStruct20 := by
  intro ι B _ _ C j d
  have h l := submodule_finite_lem_6 ι B (0 ≤ d - C.twist j l) (d - C.twist j l).toNat
  have _ l := (h l).1
  have _ l := (h l).2
  exact ⟨Module.Free.of_equiv (IsSubmoduleSubmodulePropPred _).symm, Module.Finite.equiv (IsSubmoduleSubmodulePropPred _).symm⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs8
