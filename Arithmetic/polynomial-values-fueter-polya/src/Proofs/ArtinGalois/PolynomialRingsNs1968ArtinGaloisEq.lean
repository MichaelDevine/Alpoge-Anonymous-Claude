module
public import Proofs.PolynomialRings.PolynomialRingsNs1968MvpolyPoly318

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
open Arithmetic2.V Arithmetic2.V.MatrixLinearNs768

theorem artin_galois_eq_lem_1608 : IsPolynomialRingsEqPred1436 := by
  intro X g hX
  let F : IntermediateField ℚ X.K :=
    (Subfield.closure (X.z.A : Set X.K)).toIntermediateField fun q => by
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
  have hle : IntermediateField.adjoin ℚ (Set.range (Sum.elim X.c X.w)) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    apply Subfield.subset_closure
    rcases i with k | l
    · exact X.mem.1 k
    · exact X.mem.2.1 l
  have htop : IntermediateField.adjoin ℚ (Set.range (Sum.elim X.c X.w)) = ⊤ := Arithmetic2.V.EffectiveForm.Field.Sized2.top hX
  rw [htop] at hle
  rw [eq_top_iff]
  intro x _
  exact hle (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField ℚ X.K))

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
