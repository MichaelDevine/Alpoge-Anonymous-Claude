module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1760
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart45

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs478
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ}

theorem artin_galois_mem_lem_158 (T : w.ArtinGaloisNs2816 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : towerBound) :
    T.U' β N' o - T.U β N' o ∈ T.𝔞 :=
  ((T.mvpoly_poly_prop_of_scheme_lem_2 β N').choose_spec (artinGaloisDef_50 Y 0 o) (artinGaloisDef_50 Y 0 o) (artinGaloisDef_50 (w.cardDef_12 Y N') 2 o)
    (artinGaloisDef_50 (w.cardDef_12 Y N') 1 o)).mpr rfl

theorem artin_galois_eq_lem_8416 (T : w.ArtinGaloisNs2816 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : towerBound) :
    T.H * T.IsArtinGaloisLtPred22 β N' o = (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) := by
  have hd := T.dvd _ (artin_galois_mem_lem_158 T β (N' := N') o)
  rw [show T.IsArtinGaloisLtPred22 β N' o = hd.choose from dif_pos hd]
  exact hd.choose_spec.symm

theorem artin_galois_eq_of_prime_lem_100 (T : w.ArtinGaloisNs2816 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') {P : Nat.Primes} (hP : P ∈ ω.S) (u : 𝓞 L) {o o' : towerBound}
    (h₁ : T.IsFinrankExistsPred28 β N' (false, u) o = T.IsFinrankExistsPred28 β N' (false, u) o')
    (h₂ : T.IsFinrankExistsPred28 β N' (true, u + T.u P) o = T.IsFinrankExistsPred28 β N' (true, u + T.u P) o') :
    IsPrimeLePred116 (w.artinGaloisDef_768 Y N') o = IsPrimeLePred116 (w.artinGaloisDef_768 Y N') o' := by
  change T.U β N' o + u * T.IsArtinGaloisLtPred22 β N' o = T.U β N' o' + u * T.IsArtinGaloisLtPred22 β N' o' at h₁
  change T.U' β N' o + (u + T.u P) * T.IsArtinGaloisLtPred22 β N' o = T.U' β N' o' + (u + T.u P) * T.IsArtinGaloisLtPred22 β N' o' at h₂
  have hH : T.H ≠ 0 := fun h => T.unit P hP (by rw [h, map_zero])
  have hπ : T.H + (T.m₀ : 𝓞 L) * T.u P ≠ 0 := fun h => T.matrix_linear_eq_zero_of_deriv_deg_lem P hP (by rw [h, map_zero])
  have e₁ := artin_galois_eq_lem_8416 T β (N' := N') o
  have e₂ := artin_galois_eq_lem_8416 T β (N' := N') o'
  have key : (T.H + (T.m₀ : 𝓞 L) * T.u P) *
      ((T.U' β N' o - T.U β N' o) - (T.U' β N' o' - T.U β N' o')) = 0 := by
    linear_combination T.H * (h₂ - h₁) - T.u P * e₁ + T.u P * e₂
  have hD : T.U' β N' o - T.U β N' o = T.U' β N' o' - T.U β N' o' :=
    sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hπ)
  have hy : T.IsArtinGaloisLtPred22 β N' o = T.IsArtinGaloisLtPred22 β N' o' := mul_left_cancel₀ hH (by rw [e₁, e₂, hD])
  have ha : T.U β N' o = T.U β N' o' := by
    rw [hy] at h₁
    exact add_right_cancel h₁
  have hb : T.U' β N' o = T.U' β N' o' := by linear_combination hD + ha
  have hU : T.artinGaloisDef_634 β N' o = T.artinGaloisDef_634 β N' o' := w.inj_eq_lem_170 β ha
  have hU' : T.artinGaloisDef_460 β N' o = T.artinGaloisDef_460 β N' o' := w.inj_eq_lem_170 β hb
  exact T.combinatorics_graph_eq_lem_6060 β hY hN o o' (by rw [mvpoly_poly_eq_lem_28, hU, hU'])

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs478
