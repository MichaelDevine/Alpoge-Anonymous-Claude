module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart77
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
import Proofs.CombinatoricsGraph.ConvexMeasureNs72ShiftZmodLe72Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace ArtinGaloisNs3180

theorem core_arithmetic_ne_lem_32 {a b l l' : ℕ} (h : l ≠ l') : val_iff_lem_8 a l ≠ val_iff_lem_8 b l' := by
  intro e
  have := congrArg Prod.snd e
  simp [val_iff_lem_8] at this
  exact h this

def det_eq_lem_342 (Y M : ℕ) : towerBound → ZMod Y × ZMod M × ZMod M := mvpoly_poly_eq_lem_28 (artinGaloisDef_50 Y 0) (mvpoly_poly_eq_lem_28 (artinGaloisDef_50 M 1) (artinGaloisDef_50 M 2))

theorem galois_le_lem_6 (Y M : ℕ) : Loc (det_eq_lem_342 Y M) :=
  Loc.mvpoly_poly_eq_lem_28 ⟨_, ConvexMeasureNs72.zmod_le_lem_72 Y 0⟩ (Loc.mvpoly_poly_eq_lem_28 ⟨_, ConvexMeasureNs72.zmod_le_lem_72 M 1⟩ ⟨_, ConvexMeasureNs72.zmod_le_lem_72 M 2⟩)

theorem card_exists_lem_74 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) {Y N' : ℕ}
    (hY : 2 ≤ Y) (hN : 2 ≤ N') : 2 ≤ w.cardDef_12 Y N' := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card w.D = k + 1 := ⟨Fintype.card w.D - 1, by have := w.card_lt_lem; omega⟩
  unfold CombinatoricsGraphNs232.cardDef_12
  rw [hk, pow_succ, mul_comm ((Y * N') ^ k) (Y * N'), mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < Y)]
  have : 1 ≤ (Y * N') ^ k := Nat.one_le_pow _ _ (by positivity)
  nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ}

theorem artin_galois_prop_lem_1272 (T : w.ArtinGaloisNs2816 ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    IsConvexMeasureEqPred184 (T.U β N') (det_eq_lem_342 Y (w.cardDef_12 Y N')) := by
  intro o o' h
  have h0 : artinGaloisDef_50 Y 0 o = artinGaloisDef_50 Y 0 o' := congrArg Prod.fst h
  have h1 : artinGaloisDef_50 (w.cardDef_12 Y N') 1 o = artinGaloisDef_50 (w.cardDef_12 Y N') 1 o' := congrArg (fun x => x.2.1) h
  simp only [CombinatoricsGraphNs232.ArtinGaloisNs2816.U, CombinatoricsGraphNs232.ArtinGaloisNs2816.artinGaloisDef_634, CombinatoricsGraphNs232.artinGaloisDef_1058, h0, h1]

theorem artin_galois_prop_lem_2026 (T : w.ArtinGaloisNs2816 ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    IsConvexMeasureEqPred184 (T.U' β N') (det_eq_lem_342 Y (w.cardDef_12 Y N')) := by
  intro o o' h
  have h0 : artinGaloisDef_50 Y 0 o = artinGaloisDef_50 Y 0 o' := congrArg Prod.fst h
  have h2 : artinGaloisDef_50 (w.cardDef_12 Y N') 2 o = artinGaloisDef_50 (w.cardDef_12 Y N') 2 o' := congrArg (fun x => x.2.2) h
  simp only [CombinatoricsGraphNs232.ArtinGaloisNs2816.U', CombinatoricsGraphNs232.ArtinGaloisNs2816.artinGaloisDef_460, CombinatoricsGraphNs232.artinGaloisDef_1058, h0, h2]

theorem artin_galois_prop_lem_1318 (T : w.ArtinGaloisNs2816 ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) :
    IsConvexMeasureEqPred184 (T.ConvexMeasureSitesNs β N' l) (det_eq_lem_342 Y (w.cardDef_12 Y N')) := by
  intro o o' h
  have hU := artin_galois_prop_lem_1272 T β N' o o' h
  have hU' := artin_galois_prop_lem_2026 T β N' o o' h
  have h_step_hyp_5208 : T.IsArtinGaloisLtPred22 β N' o = T.IsArtinGaloisLtPred22 β N' o' := by
    unfold CombinatoricsGraphNs232.ArtinGaloisNs2816.IsArtinGaloisLtPred22
    rw [hU, hU']
  simp only [CombinatoricsGraphNs232.ArtinGaloisNs2816.ConvexMeasureSitesNs, CombinatoricsGraphNs232.ArtinGaloisNs2816.IsFinrankExistsPred28, hU, hU', h_step_hyp_5208]

end ArtinGaloisNs3180

end AnalyticZeroFree.Field.Quantitative
