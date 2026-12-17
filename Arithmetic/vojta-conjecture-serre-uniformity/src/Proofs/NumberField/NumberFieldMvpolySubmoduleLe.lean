import Proofs.NumberField.NumberFieldMvpolyFinrank29
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLe5

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_10514
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

namespace AuxNs5497
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → AuxNs265 p}

omit [Fintype ι] in
theorem eval_le_lem_11 (x : aux_sym_7815 (AuxNs4792 ι V)) :
    x.eval (submoduleDef_4 p dep N y) ≤ (submoduleDef_144 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (submoduleDef_4 p dep N y) ⊔ x'.eval (submoduleDef_4 p dep N y) ≤
      (submoduleDef_144 p dep N y x ⊓ submoduleDef_144 p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (submoduleDef_4 p dep N y) ⊓ x'.eval (submoduleDef_4 p dep N y) ≤
      (submoduleDef_144 p dep N y x ⊔ submoduleDef_144 p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem eval_le_lem_9 (x : aux_sym_7815 (AuxNs4792 ι V)) :
    (submoduleDef_144 p dep N y x).map (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype ≤
      aux_sym_8427 p dep (aux_sym_1256.aux_sym_7932 p) N (x.eval (submoduleDef_4 p dep N y)) := by
  have h := iff_of_submodule_lem_16.1 (eval_le_lem_11 (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (submoduleDef_144 p dep N y x).dualAnnihilator =
      aux_decl_558 p dep (aux_sym_1256.aux_sym_7932 p) N ((submoduleDef_144 p dep N y x).map (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype) := by
    rw [aux_decl_558, Submodule.comap_map_eq_of_injective (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).injective_subtype]
  rw [e, eq_of_submodule_lem_11]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)

theorem finset_eval_lem (v : V) (θ : ℝ) :
    (aux_sym_7815.atom (AuxNs4792.t v Finset.univ θ) : aux_sym_7815 (AuxNs4792 ι V)).eval (submoduleDef_4 p dep N y) =
      aux_decl_558 p dep (aux_sym_1256.aux_sym_7932 p) N (submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p) (y v) (aux_sym_5845 Finset.univ) (θ * N)) :=
  rfl

end AuxNs5497

open AuxNs5497 in
theorem aux_lem_9314 : AuxNs5497 := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ submoduleDef_41 p dep (aux_sym_1256.aux_sym_7932 p) 1 (θ * N),
      F * Q ∈ aux_sym_8427 p dep (aux_sym_1256.aux_sym_7932 p) N (x'.eval (submoduleDef_4 p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype) hA
    exact eval_le_lem_9 x' hm
  have key := finrank_finset_le_of_submodule_lem_3 (N := N) (b := x'.eval (submoduleDef_4 p dep N y)) (θ := θ * N) hF hb
  rw [← finset_eval_lem (N := N) (y := y) v θ] at key
  rw [auxDef_13695]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end aux_sym_5167.aux_sym_10058.AuxStruct12
