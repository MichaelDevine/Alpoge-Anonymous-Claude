module
public import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule9

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module

structure AuxNs353 (k L aux_sym_1352 aux_sym_1288 : Type) [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288]
    [Algebra aux_sym_1352 aux_sym_1288] where
  W : ValuationSubring L
  aux_sym_5004 : W →+* aux_sym_1288
  aux_sym_10811 : W.comap (algebraMap k L) →+* aux_sym_1352
  aux_sym_1472 : Function.Surjective aux_sym_5004
  fld_311 : ∀ f : W, aux_sym_5004 f = 0 ↔ W.valuation (f : L) < 1
  fld_1440 : Function.Surjective aux_sym_10811
  alg_hom_comap_fld : ∀ a : W.comap (algebraMap k L),
    aux_sym_5004 ⟨algebraMap k L a, a.2⟩ = algebraMap aux_sym_1352 aux_sym_1288 (aux_sym_10811 a)

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  (R : AuxNs353 k L aux_sym_1352 aux_sym_1288)

abbrev algHomComapDef_15 : ValuationSubring k := R.W.comap (algebraMap k L)

abbrev valuationDef : Valuation L R.W.ValueGroup := R.W.valuation

open Classical in
def aux_sym_269 (f : L) : aux_sym_1288 := if h : f ∈ R.W then R.aux_sym_5004 ⟨f, h⟩ else 0

open Classical in
def auxDef_8635 (a : k) : aux_sym_1352 := if h : a ∈ R.algHomComapDef_15 then R.aux_sym_10811 ⟨a, h⟩ else 0

def submoduleDef_56 (E : Submodule k L) : Submodule aux_sym_1352 aux_sym_1288 := Submodule.span aux_sym_1352 (R.aux_sym_269 '' (E : Set L))

structure AuxNs4300 (x : L) : Prop where
  mem : x ∈ R.W
  transcendental : Transcendental aux_sym_1352 (R.aux_sym_269 x)
  finrank_eq : finrank aux_sym_1352⟮R.aux_sym_269 x⟯ aux_sym_1288 = finrank k⟮x⟯ L

structure AuxNs168 : Prop where
  fld_1539 : ∃ x, R.AuxNs4300 x
  aux_sym_9579 : aux_sym_2928 k L = aux_sym_2928 aux_sym_1352 aux_sym_1288

structure AuxNs6404 (K : Type) [Field K] [Algebra K L] : Prop where
  fld_1539 : ∃ x : K, R.AuxNs4300 (algebraMap K L x)
  aux_sym_9579 : aux_sym_2928 k L = aux_sym_2928 aux_sym_1352 aux_sym_1288
  aux_sym_5582 : adjoin aux_sym_1352 (Set.range fun f : K => R.aux_sym_269 (algebraMap K L f)) = ⊤

def auxDef_100 {F : Type} [Field F] [NumberField F] [Algebra F L]
    (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) : Prop :=
  ∀ a : F, algebraMap F L a ∈ R.W ↔ l.valuation F a ≤ 1

structure AuxNs5679 {ι : Type} (u : ι → L) : Prop where
  mem : ∀ i, u i ∈ R.W
  linearIndependent : LinearIndependent aux_sym_1352 fun i => R.aux_sym_269 (u i)

structure AuxNs564 {ι : Type} (x : L) (y : ι → L) : Prop where
  fld_2138 : R.AuxNs4300 x
  mem : ∀ j, y j ∈ R.W
  linearIndependent : LinearIndependent aux_sym_1352⟮R.aux_sym_269 x⟯ fun j => R.aux_sym_269 (y j)
  span_eq_top : Submodule.span aux_sym_1352⟮R.aux_sym_269 x⟯ (Set.range fun j => R.aux_sym_269 (y j)) = ⊤

structure AuxNs456 (z : L) : Prop where
  mem : z ∈ R.W
  isSeparating : auxDef_12956 k z
  fld_1760 : auxDef_12956 aux_sym_1352 (R.aux_sym_269 z)
  fld_69 : ∀ f ∈ R.W, aux_sym_1376 k z f ∈ R.W
  fld_2805 : ∀ f ∈ R.W, R.aux_sym_269 (aux_sym_1376 k z f) = aux_sym_1376 aux_sym_1352 (R.aux_sym_269 z) (R.aux_sym_269 f)

def AuxNs2483 (sp : aux_sym_360 k L → aux_sym_360 aux_sym_1352 aux_sym_1288) : Prop :=
  ∀ D : aux_sym_4569 k L, ∀ f ∈ aux_sym_2217 D, R.aux_sym_269 f ∈ aux_sym_2217 (D.mapDomain sp)

end AuxNs353

def auxDef_2097 {F : Type} [Field F] [NumberField F] (K k L : Type) [Field K] [Field k] [Field L] [Algebra F L]
    [Algebra K L] [Algebra k L] (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) : Prop :=
  ∃ (aux_sym_1352 aux_sym_1288 : Type) (_ : Field aux_sym_1352) (_ : Field aux_sym_1288) (_ : Algebra aux_sym_1352 aux_sym_1288) (_ : IsAlgClosed aux_sym_1352) (_ : aux_sym_6047 aux_sym_1352 aux_sym_1288)
    (R : AuxNs353 k L aux_sym_1352 aux_sym_1288), R.auxDef_100 l ∧ R.AuxNs6404 K

end aux_sym_5167.aux_sym_3096
