module
public import Proofs.Measure.MeasureMatrixPrime
public import Proofs.Measure.MeasureMatrixFilterDefs8
import Proofs.Measure.MeasureIntegralEq2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

namespace aux_sym_142
variable (Z : aux_sym_142)

theorem aux_decl_49 : AuxNs1559 aux_sym_1917.AuxNs392 Z.F := by
  intro I x x' hx hx' hc p q r hp hpq hq a b
  obtain ⟨p', q', r', h⟩ := Z.normal x x' hx hx'
  obtain ⟨h₁, h₂, h₃⟩ := aux_sym_6440.aux_eq_lem_530 (x := Z.F x) (y := Z.F x') h
  have e := dist_lem (Z.F x) (Z.F x')
  rw [Z.rep.dist_eq_of_finset_lem aux_sym_10855 Z.model hx hx' hc, aux_sym_1917.aux_eq_lem_11929 hc.1 hc.2.1] at e
  rw [(Z.rep.aux_sym_5814 aux_sym_10855 Z.model hx).2, hc.1.norm_eq_lem_3] at h₁ e
  rw [(Z.rep.aux_sym_5814 aux_sym_10855 Z.model hx').2, hc.2.1.norm_eq_lem_3] at h₃ e
  exact (h a b).trans (aux_eq_lem_15590 (by linarith) (by linarith) (by linarith) a b)
theorem aux_decl_196 {m : ℕ} (c : AuxNs6246 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ)
    (x : κ → Fin m → aux_sym_1917 aux_sym_247) (a : κ → ℝ) (h : ∀ i j, (x i j).AuxNs6217 (c.I j)) :
    aux_sym_3844.aux_sym_6360 (M := Z.M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i) ((Z.F (c.pow (x i))).step (a i))) =
      aux_sym_3844.aux_sym_6360 (M := Z.M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i)
        ((Z.F (aux_sym_1917.listDef_84 (List.ofFn (x i)))).step (a i))) := by
  classical
  let y : Option κ → Fin m → aux_sym_1917 aux_sym_247 := fun o => o.elim (fun _ => aux_sym_1917.aux_sym_256) x
  have hy : ∀ o j, (y o j).AuxNs6217 (c.I j) := fun o j =>
    match o with | none => aux_sym_1917.aux_lem_14245 | some i => h i j
  have key := Z.rep.of_matrix_lem_166 aux_sym_10855 Z.model (fun o => aux_sym_1917.listDef_84 (List.ofFn (y o)))
    (fun o => c.pow (y o)) (fun o => (c.list_lem_20 (hy o)).2) (fun o => (c.list_lem_20 (hy o)).1)
    ⟨none, c.list_eq_lem.2, c.list_eq_lem.1⟩ (fun o => by
      rw [← (c.list_lem_20 (hy o)).2.norm_iff_lem, ← (c.list_lem_20 (hy o)).1.norm_iff_lem, c.norm_eq_lem_5 (hy o)])
    (fun v' o β aux_sym_6589 => Z.aux_sym_10013 c v' (fun i => y (o i)) β aux_sym_6589 fun i j => hy _ _) v some a
  simp only [AuxStruct26.Sub.aux_decl_369, Finset.sup_univ_eq_iSup] at key
  exact key

def auxDef_8100 : AuxStruct53 ℚ where
  M := Z.M
  mass := Z.rep.mass
  F := Z.F
  act := (Z.rep.aux_lem_23046 aux_sym_10855 Z.model Z.gen).choose
  fld_1840 := (Z.rep.aux_lem_23046 aux_sym_10855 Z.model Z.gen).choose_spec.1
  aux_sym_9433 g x a h := (Z.rep.aux_lem_23046 aux_sym_10855 Z.model Z.gen).choose_spec.2 g x a h
  chain := Z.aux_decl_49
  normal := Z.normal
  scale _ _ hξ hx := Z.rep.aux_sym_4900 aux_sym_10855 Z.model hx hξ
  add := Z.add
  lift := Z.lift
  aux_sym_5311 := Z.aux_sym_5311
  power := Z.aux_decl_196

end aux_sym_142

end aux_sym_4249
