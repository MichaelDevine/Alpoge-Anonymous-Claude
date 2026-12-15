module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLePart4
public import Proofs.CoreArithmetic.CurveReductionAbelianHeightsLe
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart11

@[expose] public section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm

theorem core_arithmetic_prop_lem_2414 {G : ℕ → ℕ} (h : IsMvpolyPolyInfPlaceLePred4 G) {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    FinrankStruct112 g d (jump^[15] G (g + d) : ℕ) := by
  rw [show 15 = 6 + 9 from rfl, Function.iterate_add_apply]
  exact core_arithmetic_prop_lem_3960 (h.1.abs_le_lem_2052 9) (artin_galois_prop_lem_3042 h core_arithmetic_eq_lem_8630) hg d

theorem computable_le_lem_12 {G : ℕ → ℕ} (hG : Computable G) (h : IsMvpolyPolyInfPlaceLePred4 G) :
    ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ g d, 2 ≤ g → FinrankStruct112 g d (A g d) :=
  ⟨fun g d => jump^[15] G (g + d), (computable_abs_eq_lem_2 hG 15).comp Primrec.nat_add.to_comp,
    fun _ d hg => core_arithmetic_prop_lem_2414 h hg d⟩

end Arithmetic2.CurveReduction
