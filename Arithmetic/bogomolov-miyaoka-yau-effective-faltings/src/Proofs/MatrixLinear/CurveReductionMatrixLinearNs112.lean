module
public import Proofs.ArtinGalois.ArtinGaloisNs2170DerivCoeffExists

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module

structure MatrixLinearNs112 (k L coreArithmeticDef_352 MatrixLinearNs380 : Type) [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380]
    [Algebra coreArithmeticDef_352 MatrixLinearNs380] where
  W : ValuationSubring L
  zmodDef_186 : W →+* MatrixLinearNs380
  polynomialRingsDef_1218 : W.comap (algebraMap k L) →+* coreArithmeticDef_352
  surj_prop_lem_10 : Function.Surjective zmodDef_186
  prop_fld_240 : ∀ f : W, zmodDef_186 f = 0 ↔ W.valuation (f : L) < 1
  surj_fld_6 : Function.Surjective polynomialRingsDef_1218
  prop_fld_214 : ∀ a : W.comap (algebraMap k L),
    zmodDef_186 ⟨algebraMap k L a, a.2⟩ = algebraMap coreArithmeticDef_352 MatrixLinearNs380 (polynomialRingsDef_1218 a)

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  (R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380)

abbrev matrixLinearDef_1540 : ValuationSubring k := R.W.comap (algebraMap k L)

abbrev artinGaloisDef_2 : Valuation L R.W.ValueGroup := R.W.valuation

open Classical in
def combinatoricsGraphDef_30 (f : L) : MatrixLinearNs380 := if h : f ∈ R.W then R.zmodDef_186 ⟨f, h⟩ else 0

open Classical in
def submoduleDef_212 (a : k) : coreArithmeticDef_352 := if h : a ∈ R.matrixLinearDef_1540 then R.polynomialRingsDef_1218 ⟨a, h⟩ else 0

def submoduleSubmoduleDef_6 (E : Submodule k L) : Submodule coreArithmeticDef_352 MatrixLinearNs380 := Submodule.span coreArithmeticDef_352 (R.combinatoricsGraphDef_30 '' (E : Set L))

structure ArtinGaloisNs1984 (x : L) : Prop where
  mem : x ∈ R.W
  transcendental : Transcendental coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)
  finrank_eq : finrank coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ MatrixLinearNs380 = finrank k⟮x⟯ L

structure ArtinGaloisNs20 : Prop where
  prop_fld_1206 : ∃ x, R.ArtinGaloisNs1984 x
  finrank_mem_lem_8 : genus k L = genus coreArithmeticDef_352 MatrixLinearNs380

structure ArtinGaloisNs2934 (K : Type) [Field K] [Algebra K L] : Prop where
  prop_fld_1206 : ∃ x : K, R.ArtinGaloisNs1984 (algebraMap K L x)
  finrank_mem_lem_8 : genus k L = genus coreArithmeticDef_352 MatrixLinearNs380
  artin_galois_eq_lem_5068 : adjoin coreArithmeticDef_352 (Set.range fun f : K => R.combinatoricsGraphDef_30 (algebraMap K L f)) = ⊤

def LiesOver2 {F : Type} [Field F] [NumberField F] [Algebra F L]
    (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) : Prop :=
  ∀ a : F, algebraMap F L a ∈ R.W ↔ l.valuation F a ≤ 1

structure MatrixLinearNs2368 {ι : Type} (u : ι → L) : Prop where
  mem : ∀ i, u i ∈ R.W
  linearIndependent : LinearIndependent coreArithmeticDef_352 fun i => R.combinatoricsGraphDef_30 (u i)

structure IsFrame {ι : Type} (x : L) (y : ι → L) : Prop where
  val_fld_4866 : R.ArtinGaloisNs1984 x
  mem : ∀ j, y j ∈ R.W
  linearIndependent : LinearIndependent coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ fun j => R.combinatoricsGraphDef_30 (y j)
  span_eq_top : Submodule.span coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ (Set.range fun j => R.combinatoricsGraphDef_30 (y j)) = ⊤

structure ArtinGaloisNs92 (z : L) : Prop where
  mem : z ∈ R.W
  isSeparating : IsDerivCoeffExistsPred2 k z
  val_fld_4008 : IsDerivCoeffExistsPred2 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 z)
  prop_fld_50 : ∀ f ∈ R.W, matrixLinearDef_196 k z f ∈ R.W
  prop_fld_2248 : ∀ f ∈ R.W, R.combinatoricsGraphDef_30 (matrixLinearDef_196 k z f) = matrixLinearDef_196 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 z) (R.combinatoricsGraphDef_30 f)

def ArtinGaloisNs1092 (sp : CoreArithmeticNs226 k L → CoreArithmeticNs226 coreArithmeticDef_352 MatrixLinearNs380) : Prop :=
  ∀ D : CoreArithmeticNs1746 k L, ∀ f ∈ matrixDef_200 D, R.combinatoricsGraphDef_30 f ∈ matrixDef_200 (D.mapDomain sp)

end MatrixLinearNs112

def IsMvpolyPolyPropPred52 {F : Type} [Field F] [NumberField F] (K k L : Type) [Field K] [Field k] [Field L] [Algebra F L]
    [Algebra K L] [Algebra k L] (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) : Prop :=
  ∃ (coreArithmeticDef_352 MatrixLinearNs380 : Type) (_ : Field coreArithmeticDef_352) (_ : Field MatrixLinearNs380) (_ : Algebra coreArithmeticDef_352 MatrixLinearNs380) (_ : IsAlgClosed coreArithmeticDef_352) (_ : CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380)
    (R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380), R.LiesOver2 l ∧ R.ArtinGaloisNs2934 K

end Arithmetic2.CurveReduction
