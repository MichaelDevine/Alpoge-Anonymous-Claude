module

public import Proofs.Measure.MeasureAlgHomZmod5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.MeasureZmodNs104
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K}

section Hom
variable {Γ : Type} [Group Γ] {a : AuxStruct247 Γ M} {b : AuxStruct247 Γ N} (i : AuxNs651 a b)
theorem aux_lem_21014 : Isometry i.aux_sym_4638 := aux_lem_22905 _ _
theorem dist_eq_lem_108 (x y : M.F) : dist (i.aux_sym_4638 x) (i.aux_sym_4638 y) = dist x y := (aux_lem_21014 i).dist_eq x y
theorem aux_eq_lem_3308 (x y : M.F) : aux_sym_6129 (i.aux_sym_4638 x) (i.aux_sym_4638 y) = aux_sym_6129 x y := aux_eq_lem_5471 _ _ x y
theorem aux_eq_lem_3315 (x : M.F) : aux_sym_2804 (i.aux_sym_4638 x) = aux_sym_2804 x := aux_eq_lem_7493 _ _ x
theorem aux_eq_lem_2898 (x y : M.F) : i.aux_sym_4638 (x ⊞₂ y) = i.aux_sym_4638 x ⊞₂ i.aux_sym_4638 y := aux_sym_1736 _ _ x y
theorem aux_lem_5346 (t : ℝ≥0) (x : M.F) : i.aux_sym_4638 (t • x) = t • i.aux_sym_4638 x := aux_sym_10195 _ _ t x
theorem aux_eq_lem_8660 (x : M.F) : (i.aux_sym_4638 x).aux_sym_181 = x.aux_sym_181 := aux_eq_lem_761 _ _ x
theorem eq_of_nnreal_lem_193 (A : ℝ≥0) (x : M.F) : i.aux_sym_4638 (x.aux_decl_133 A) = (i.aux_sym_4638 x).aux_decl_133 A := aux_eq_lem_10418 _ _ A x
theorem aux_iff_lem_1418 {x y z : M.F} : aux_sym_6440.AuxNs5301 (i.aux_sym_4638 x) (i.aux_sym_4638 y) (i.aux_sym_4638 z) ↔ aux_sym_6440.AuxNs5301 x y z :=
  aux_lem_13510 _ _
theorem dist_eq_of_nnreal_lem_4 (A : ℝ≥0) (x : M.F) : dist (i.aux_sym_4638 x) ((i.aux_sym_4638 x).aux_decl_133 A) = dist x (x.aux_decl_133 A) := by
  rw [← eq_of_nnreal_lem_193, dist_eq_lem_108]
end Hom

variable {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
theorem aux_eq_lem_5936 (i : AuxNs651 a b) (z : OnePoint (ZMod p) → M.F) : aux_sym_10836 (fun s => i.aux_sym_4638 (z s)) = aux_sym_10836 z :=
  eq_of_zmod_lem_2 _ _ z
theorem aux_eq_lem_6171 (i : AuxNs651 a b) (X : AuxNs112 a) : (X.aux_decl_668 i).auxDef_10489 = i.aux_sym_4638 X.auxDef_10489 := by
  simp [AuxNs112.auxDef_10489, aux_sym_6767, AuxNs651.aux_sym_4638, aux_eq_lem_12801]
theorem aux_eq_lem_10104 (i : AuxNs651 a b) (X : AuxNs112 a) : (X.aux_decl_668 i).aux_sym_153 = X.aux_sym_153 := by
  simp [AuxNs112.aux_sym_153, aux_eq_lem_6171, aux_eq_lem_3315]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_eq_lem_1391 (i : AuxNs651 a b) (X : AuxNs112 a) : (X.aux_decl_668 i).V' = i.aux_sym_4638 X.V' :=
  (aux_eq_lem_2898 i _ _).symm
end aux_sym_4249.aux_sym_1256.MeasureZmodNs104
