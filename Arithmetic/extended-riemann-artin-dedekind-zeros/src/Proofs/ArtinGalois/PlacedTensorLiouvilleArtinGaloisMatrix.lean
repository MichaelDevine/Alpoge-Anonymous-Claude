module

public import Proofs.ArtinGalois.PlacedTensorLiouvilleBaseChangePart2
public import Proofs.MatrixLinear.CoreArithmeticBlocksNs2BlocksMatrixEq2208
public import Proofs.WittSubspace.PlacedTensorLiouvillePrimeZmodPrimePart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticBlocksNs2

universe u

theorem ConvexMeasureNs826.BaseChange.artin_galois_prop_of_matrix_prime_lem (P : Nat.Primes) [Fact P.1.Prime] {M : ConvexMeasureNs826.{u} (ZMod P.1)} {N : ConvexMeasureNs826.{u} (PrimeZmodPrimeStruct P)}
    (B : ConvexMeasureNs826.BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (PrimeZmodPrimeStruct P)) (A : M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := N) ((B.app ι A).map (t.map (· ^ P.1))) = ConvexMeasureNs826.matrixLinearDef_900 (M := N) ((B.app ι A).map t) := by
  classical
  let S : Set (PrimeZmodPrimeStruct P) := Set.range fun q : κ × ι => t q.1 q.2
  let F : IntermediateField (ZMod P.1) (PrimeZmodPrimeStruct P) := IntermediateField.adjoin (ZMod P.1) S
  have : FiniteDimensional (ZMod P.1) F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let b := Module.finBasis (ZMod P.1) F
  let artinGaloisDef_74 : Matrix κ ι F := fun k i => ⟨t k i, IntermediateField.subset_adjoin _ _ ⟨(k, i), rfl⟩⟩
  have : CharP (PrimeZmodPrimeStruct P) P.1 := charP_of_injective_algebraMap (algebraMap (ZMod P.1) (PrimeZmodPrimeStruct P)).injective P.1
  have : CharP F P.1 := charP_of_injective_algebraMap (algebraMap (ZMod P.1) F).injective P.1
  let σ : F →ₐ[ZMod P.1] F :=
    { frobenius F P.1 with
      commutes' := fun c => by
        change (algebraMap (ZMod P.1) F c) ^ P.1 = algebraMap (ZMod P.1) F c
        rw [← map_pow, ZMod.pow_card] }
  have h1 : artinGaloisDef_74.map F.val = t := by ext k i; rfl
  have h2 : (artinGaloisDef_74.map σ).map F.val = t.map (· ^ P.1) := by
    ext k i
    change ((σ (artinGaloisDef_74 k i) : F) : PrimeZmodPrimeStruct P) = t k i ^ P.1
    change (((artinGaloisDef_74 k i) ^ P.1 : F) : PrimeZmodPrimeStruct P) = t k i ^ P.1
    rfl
  have r1 := B.reg F b artinGaloisDef_74 A
  have r2 := B.reg F b (artinGaloisDef_74.map σ) A
  have absDef_436 := card_prop_of_matrix_lem_2 (M := M) σ b b artinGaloisDef_74 A
  rw [h1] at r1
  rw [h2] at r2
  change _ = ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ => A).map (matrixMatrixDef_180 b artinGaloisDef_74)) at r1
  change _ = ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ => A).map (matrixMatrixDef_180 b (artinGaloisDef_74.map σ))) at r2
  have pos : (0 : ℝ) < Fintype.card (Fin (Module.finrank (ZMod P.1) F)) := by
    rw [Fintype.card_fin]
    exact_mod_cast Module.finrank_pos
  refine mul_left_cancel₀ pos.ne' ?_
  rw [r1, r2]
  exact mul_left_cancel₀ pos.ne' absDef_436

end PlacedTensorLiouville
