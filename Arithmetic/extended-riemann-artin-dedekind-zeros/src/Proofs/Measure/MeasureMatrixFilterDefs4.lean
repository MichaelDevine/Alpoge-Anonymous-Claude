module

public import Proofs.Measure.MeasureMatrixPrimeEq3
public import Proofs.Measure.MeasureMatrixZmod14

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

structure AuxNs353 (A : AuxStruct53 ℚ) {T : aux_sym_223} (b : AuxNs3899 A.M T) (K : Type) [Field K] where
  res : AuxStruct53 K
  red : ∀ {ι : Type} [Fintype ι], A.M.Sub ι →o res.M.Sub ι
  aux_sym_9838 : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), aux_sym_3844.aux_sym_6360 (M := res.M) (red S) = aux_sym_3844.aux_sym_6360 S
  aux_sym_4630 : ∀ (x : aux_sym_1917 aux_sym_247) a, x.AuxNs392 → red ((A.F x).step a) = (res.F x).step a
  aux_sym_510 : ∀ g ι [Fintype ι] (S : A.M.Sub ι), red ((A.act.hom g).app ι S) = (res.act.hom g).app ι (red S)
  aux_sym_1430 : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
    red (S.aux_sym_6126 S' : A.M.Sub (ι ⊕ κ)) = (red S).aux_sym_6126 (red S')
  aux_sym_8319 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    (red S).map (aux_sym_9362 _ t) ≤ red (S.map (aux_sym_9362 ℚ t)) ∧
    res.M.rel (red (S.map (aux_sym_9362 ℚ t))) ((red S).map (aux_sym_9362 _ t)) ≤
      T.rel (b.aux_sym_2528 (S.map (aux_sym_9362 ℚ t))) ((b.aux_sym_2528 S).map t)

end aux_sym_4249
