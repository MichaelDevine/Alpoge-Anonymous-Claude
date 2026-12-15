module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumEq804

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

def primeDef_242 {P : Nat.Primes} (ι : 𝓞 L →+* PrimeZmodPrimeStruct P) (S : h.W.M.Sub κ) : (h.A.res P).M.Sub κ :=
  (h.A.red P (h.e κ S)).map (matrixDef_320 h.ω ι κ)

variable {P : Nat.Primes} (ι : 𝓞 L →+* PrimeZmodPrimeStruct P)

theorem artin_galois_eq_lem_3602 (hP : CoreArithmeticNs3170 L P) (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.primeDef_242 ι (S.convex_measure_eq_lem_4092 S') = (h.primeDef_242 ι S).convex_measure_eq_lem_4092 (h.primeDef_242 ι S') :=
  h.matrix_linear_eq_of_finrank_lem_2 P hP ι S S'

theorem artin_galois_le_of_matrix_lem_10 (hP : CoreArithmeticNs3170 L P) (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.primeDef_242 ι S).map (t.map ι) ≤ h.primeDef_242 ι (S.map (toF t)) :=
  h.convex_measure_le_of_matrix_lem_34 P hP ι t S

end Ext

end AnalyticZeroFree.Field
