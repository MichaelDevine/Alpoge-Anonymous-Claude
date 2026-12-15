module
public import Proofs.ArtinGalois.ExplicitInequalitiesArtinGaloisLe
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic1570
public import Proofs.WittSubspace.PolynomialRingsNs518WittSubspaceNs1066
public import Proofs.PolynomialRings.PolynomialRingsNs518AbelianHeightsNs48
public import Proofs.ArtinGalois.PolynomialRingsNs518FinrankCardStruct8

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518.ExplicitInequalities

open Arithmetic2.PolynomialRingsNs518

def ArtinGaloisNs2184 : Prop :=
  PolynomialRingsStruct302 → PolynomialRingsStruct328 → CoeffStruct4 → ArtinGaloisNs1874 → WittSubspaceStruct100 → AbsStruct54 →
    IsFinrankLePred36

def CoreArithmeticNs3276 : Prop := PolynomialRingsStruct302 → PolynomialRingsStruct328 → ArtinGaloisStruct282

def AbelianHeightsNs74 : Prop :=
  FinrankCardStruct8 → CombinatoricsGraphNs1090 → DiscrFinrankAbsStruct8 → WittSubspaceNs688 → LogHeightDiscrFinrankStruct4 coreArithmeticDef_1570

def CoreArithmeticNs534 : Prop := Primrec coreArithmeticDef_1570

def CoreArithmeticNs1284 : Prop := ∀ B : ℕ → ℕ → ℕ, Primrec₂ B → Primrec₂ (sumDef_624 B)

end Arithmetic2.PolynomialRingsNs518.ExplicitInequalities
