import Proofs.AbelianHeights.CoreArithmeticNs2522BoundsLogHeightFinrank

namespace CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs3638

open CoreArithmeticNs1168.K PolynomialRingsNs410 SchemesCurvesGaloisNs4

abbrev CoreArithmeticStruct238 (g m : ℕ) : Type := ((Fin 4 → Fin m) × (Fin 4 → Fin m)) ⊕ MatrixLinearNs1568 (Fin g) 4

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {m g k : ℕ} {c : WittSubspaceNs1084 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))}

noncomputable def coreArithmeticDef_2378 (Z : AbelianHeightsBoundsNs2 c u k) (a : V (Fin g)) : CoreArithmeticStruct238 g m → ℂ :=
  Sum.elim (fun p => Z.artin_galois_prop_lem_18 p.1 a * Z.artin_galois_prop_lem_18 p.2 a ^ 63) (suppCoeffDef 4 Z.Ω (4 • a))

end CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs3638
