module

public import Proofs.Measure.MeasureMatrixFilterDefs4
import Proofs.Measure.MeasureMatrixFilter

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem alg_hom_eq_of_matrix_lem_15 {ι κ : Type} (t : Matrix κ ι ℤ) : (aux_sym_9362 K t).map (algebraMap K K') = aux_sym_9362 K' t := by
  ext k i
  simp

namespace aux_sym_3844.BaseChange
variable {M : aux_sym_3844.{0} K} {N : aux_sym_3844.{0} K'} (B : aux_sym_3844.BaseChange M N) {ι : Type} [Fintype ι]

private def aux_sym_61 (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι := ⟨B.app ι, OrderHomClass.mono _⟩

private theorem aux_eq_lem_16469 (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [ennreal_eq_lem_27, AuxStruct315.rel, aux_eq_lem_4150, ← InfHomClass.map_inf, B.fld_2093]
end aux_sym_3844.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem AuxStruct53.aux_lem_28839 (A : AuxStruct53 K) {N : aux_sym_3844.{0} K'} (B : aux_sym_3844.BaseChange A.M N)
    {b : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.AuxNs293 N (B.aux_sym_61 Unit) b where
  aux_sym_6360 := B.fld_2093 Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.fld_2093 Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (aux_sym_1917.listDef_84 (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem AuxNs353.aux_lem_131 {A : AuxStruct53 ℚ} {T : aux_sym_223} {b : AuxNs3899 A.M T} (r : AuxNs353 A b K) :
    Nonempty (AuxNs353 A b K') := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.aux_exists_lem_199 (K' := K')
  obtain ⟨a, ha⟩ := B.aux_lem_23046 ⟨r.res.act, r.res.fld_1840⟩
  refine ⟨{ res := (r.res.aux_lem_28839 B fun g => ha g Unit).aux_decl_200
            red := (B.aux_sym_61 _).comp r.red
            aux_sym_9838 S := (B.fld_2093 _ _).trans (r.aux_sym_9838 S)
            aux_sym_4630 x c hx := congrArg (B.app Unit) (r.aux_sym_4630 x c hx)
            aux_sym_510 g ι _ S := (congrArg (B.app ι) (r.aux_sym_510 g ι S)).trans (ha g ι _).symm
            aux_sym_1430 S S' := (congrArg (B.app _) (r.aux_sym_1430 S S')).trans (B.aux_eq_lem_1614 _ _)
            aux_sym_8319 t S := ?_ }⟩
  obtain ⟨le, rel⟩ := r.aux_sym_8319 t S
  have e := B.aux_sym_2216 (aux_sym_9362 K t) (r.red S)
  rw [alg_hom_eq_of_matrix_lem_15] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((B.aux_eq_lem_16469 _ _).trans_le rel)⟩

end aux_sym_4249
