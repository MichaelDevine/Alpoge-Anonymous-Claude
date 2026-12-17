import Proofs.Metric.ZmodPrimeDist9

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

namespace AuxNs1999

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {j : ℕ}

omit [W.IsDense] in
theorem of_zmod_lem_190 {y : aux_sym_6687 W (j + 1)} {y' : aux_sym_6687 W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 E E₂)) (v : Fin 3) :
    aux_sym_34 (aux_sym_352 E E₂) (y (aux_decl_292 E E₂ ((aux_sym_1186 v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  aux_sym_459 ((hy.aux_sym_35 (aux_sym_3104.1 (aux_lem_31063 hE _)).1).mono (aux_lem_12929 (aux_sym_1069.aux_sym_10186 _ _) (aux_sym_1069.aux_sym_2975 _ _) _))
    (((hy'.comp (zmod_lem_146 (Nat.le_succ j))).aux_sym_35 (aux_sym_3104.1 hE).2.1).mono
      (aux_sym_1069.aux_sym_2975 _ _))

theorem eq_of_zmod_nnreal_lem_6 (hp : 7 ≤ p) (θ : ℝ≥0) {y : aux_sym_6687 W (j + 1)} {y' : aux_sym_6687 W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 E E₂)) (g : auxDef_4947) :
    g • zmodNnrealDef_17 θ y y' E E₂ = zmodNnrealDef_17 θ y y' (aux_decl_574 g E) (aux_decl_574 g E₂) := by
  unfold zmodNnrealDef_17
  rw [eq_of_nnreal_lem_342 hp hE.1 (of_zmod_lem_190 hy hy' hE) θ g]
  congr 1
  funext v
  rw [aux_sym_5795, hy g _ (aux_sym_3104.1 (aux_lem_31063 hE _)).1, aux_eq_lem_11925,
    (hy'.comp (zmod_lem_146 (Nat.le_succ j))) g _ (aux_sym_3104.1 hE).2.1]

end AuxNs1999

open AuxNs1999 in
theorem aux_lem_9722 : AuxNs1999 := by
  intro p _ _ W _ j θ y y' hp hy hy'
  obtain ⟨A, hA, -⟩ := aux_lem_9289 (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
    (Z := fun _ : aux_sym_1797 => (0 : ZMod 1)) ⟨∅, fun _ _ _ => rfl⟩
  set A₁ : aux_sym_1797 → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : aux_sym_1797 → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : AuxNs2909 (aux_sym_352 A₁ A₂) := hA
  have u₁ := (aux_sym_3104.1 hA).1
  obtain ⟨eqv, -⟩ := aux_eq_lem_10563 u₁ (aux_lem_12094 A₁ (zmodNnrealDef_17 θ y y' A₁ A₂))
  refine ⟨_, eqv, fun E E₂ hE => ?_⟩
  obtain ⟨g, hg⟩ := conj' hA.1 hE.1 fun c => (hA.2 c).trans (hE.2 c).symm
  have g₁ : aux_decl_574 g A₁ = E := congrArg (fun Z ω => (Z ω).1) hg
  have g₂ : aux_decl_574 g A₂ = E₂ := congrArg (fun Z ω => (Z ω).2) hg
  rw [← g₁, aux_eq_lem_8032 (aux_lem_12094 _ _), aux_eq_lem_10587, eq_of_zmod_nnreal_lem_6 hp θ hy hy' hA, g₂]

end aux_sym_5167.E.AuxNs6906
