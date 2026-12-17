module

public import Proofs.Measure.MeasureFilterDistLe16

@[expose] public section


open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_10020
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {n n' m m' x y : X}

private theorem aux_eq_lem_12371 (hn : n ⊞₂ n' = 0) (aux_sym_8270 : aux_sym_5591 n n' x) (ny : aux_sym_5591 n n' y) :
    x ⊞₂ n ⊞₂ y = x ⊞₂ y ⊞₂ n := by
  rw [aux_sym_7494 (x ⊞₂ n) y, ← aux_sym_5591.aux_lem_58 hn ny aux_sym_8270, aux_sym_7494 y x]

theorem aux_sym_5591.aux_eq_lem_10110 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (aux_sym_8270 : aux_sym_5591 n n' x) (ny : aux_sym_5591 n n' y)
    (aux_sym_4537 : aux_sym_5591 m m' x) (my : aux_sym_5591 m m' y) (aux_sym_6281 : aux_sym_5591 m m' n) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← aux_sym_5591.aux_lem_58 hm (aux_sym_5591.box hm aux_sym_4537 aux_sym_6281) my, aux_eq_lem_12371 hn aux_sym_8270 ny,
    aux_sym_5591.aux_lem_58 hm (aux_sym_5591.box hm aux_sym_4537 my) aux_sym_6281]

theorem aux_sym_5591.aux_eq_lem_14498 (hn : n ⊞₂ n' = 0) (aux_sym_8270 : aux_sym_5591 n n' x) (ny : aux_sym_5591 n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := by rwa [aux_sym_7494]
  have aux_sym_2030 : aux_sym_5591 n' n n := (aux_lem_7677 hn).symm
  rw [← aux_sym_5591.aux_lem_58 hn' (aux_sym_5591.box hn' aux_sym_8270.symm aux_sym_2030) ny.symm, aux_eq_lem_12371 hn aux_sym_8270 ny,
    aux_sym_5591.aux_lem_114 hn (aux_sym_5591.box hn aux_sym_8270 ny)]

theorem aux_sym_5591.aux_lem_29122 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (aux_sym_8270 : aux_sym_5591 n n' x) (ny : aux_sym_5591 n n' y)
    (nm : aux_sym_5591 n n' m) (aux_sym_4537 : aux_sym_5591 m m' x) (my : aux_sym_5591 m m' y) (aux_sym_6281 : aux_sym_5591 m m' n) :
    aux_sym_6129 (x ⊞₂ n) (y ⊞₂ m) = aux_sym_6129 x y + aux_sym_6129 n y + (aux_sym_6129 x m + aux_sym_6129 n m) := by
  rw [aux_sym_5591.aux_lem_27896 hm my (aux_sym_5591.box hm aux_sym_4537 aux_sym_6281), aux_sym_876 (x ⊞₂ n) y, aux_sym_876 (x ⊞₂ n) m,
    aux_sym_5591.aux_lem_27896 hn aux_sym_8270 ny, aux_sym_5591.aux_lem_27896 hn aux_sym_8270 nm, aux_sym_876 y x, aux_sym_876 y n, aux_sym_876 m x, aux_sym_876 m n]

end aux_sym_4249.aux_sym_10020
