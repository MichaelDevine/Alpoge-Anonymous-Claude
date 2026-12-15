module
public import Proofs.WittSubspace.CoreArithmeticNs138Matrix532

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138
open IntermediateField

theorem artin_galois_eq_lem_4854 : GaloisFinrankStruct6 := by
  intro F _ _ d hd
  have : Nonempty (F →ₐ[ℚ] AlgebraicClosure ℚ) := ⟨IsAlgClosed.lift⟩
  let K := normalClosure ℚ F (AlgebraicClosure ℚ)
  have : NumberField K := ⟨⟩
  have hc : Fintype.card (F →ₐ[ℚ] K) = d :=
    hd ▸ AlgHom.card_of_splits ℚ F K IsNormalClosure.splits
  exact ⟨K, inferInstance, inferInstance, inferInstance, ⟨(Fintype.equivFinOfCardEq hc).symm⟩⟩

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138
