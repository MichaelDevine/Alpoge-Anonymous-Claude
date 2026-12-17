module

public import Proofs.Measure.MeasureSubmoduleLinearMap17

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs6353
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} (a b c : M.F)

theorem aux_eq_lem_5371 : aux_sym_8347 a b c (0 : aux_sym_7932 p) = a := by
  simp [aux_sym_8347]
theorem aux_eq_lem_7447 : aux_sym_8347 a b c (1 : aux_sym_7932 p) = b := by
  simp [aux_sym_8347]
theorem aux_eq_lem_1041 : aux_sym_8347 a b c ∞ = c := by
  simp [aux_sym_8347]
theorem aux_iff_lem_2075 {P : OnePoint (aux_sym_7932 p) → Prop} : (∀ v ∈ auxDef_8627 p, P v) ↔
    P (0 : aux_sym_7932 p) ∧ P (1 : aux_sym_7932 p) ∧ P ∞ := by
  simp [auxDef_8627]

abbrev aux_decl_602 (s : OnePoint (aux_sym_7932 p)) : M.F := aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 a b c) s

theorem aux_eq_lem_7296 (s : aux_sym_7932 p) : aux_decl_602 b a c (1 - s : aux_sym_7932 p) = aux_decl_602 a b c s := by
  classical
  let γ : GL (Fin 2) (aux_sym_7932 p) := .mkOfDetNeZero !![-1, 1; 0, 1] (by simp [Matrix.det_fin_two])
  have hγ : ∀ t : aux_sym_7932 p, γ • (t : OnePoint (aux_sym_7932 p)) = ((1 - t : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) :=
      fun t => by
    simp [γ, OnePoint.smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    ring_nf
  have hi : γ • (∞ : OnePoint (aux_sym_7932 p)) = ∞ := by
    simp [γ, OnePoint.smul_infty_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hN : (auxDef_8627 p).image (γ • ·) = auxDef_8627 p := by
    simp [auxDef_8627, hγ, hi, Finset.image_insert, Finset.insert_comm]
  unfold aux_decl_602
  rw [← aux_eq_lem_11481 p (auxDef_8627 p) (aux_sym_8347 a b c) s γ, hN, hγ]
  refine aux_eq_lem_12947 _ _ _ _ _ (aux_iff_lem_2075.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 (by rw [hγ, sub_self]), aux_eq_lem_5371, aux_eq_lem_7447]
  · rw [inv_smul_eq_iff.2 (by rw [hγ, sub_zero]), aux_eq_lem_5371, aux_eq_lem_7447]
  · rw [inv_smul_eq_iff.2 hi.symm, aux_eq_lem_1041, aux_eq_lem_1041]

section AuxNs5398
variable {a b c} {N : AuxNs5727 M} (ha : N.AuxNs5301 a) (hb : N.AuxNs5301 b) (hc : N.AuxNs5301 c)
  (s : OnePoint (aux_sym_7932 p))
include ha hb hc
private theorem aux_mem_lem_211 : ∀ v ∈ auxDef_8627 p, N.AuxNs5301 (aux_sym_8347 a b c v) := by
  exact aux_iff_lem_2075.2 ⟨by rwa [aux_eq_lem_5371], by rwa [aux_eq_lem_7447], by rwa [aux_eq_lem_1041]⟩
theorem aux_lem_26530 : N.AuxNs5301 (aux_decl_602 a b c s) := by
  exact aux_lem_9654 p _ _ s N.aux_sym_2786 (aux_mem_lem_211 ha hb hc)
theorem aux_eq_lem_1361 : aux_decl_602 a b (c ⊞₂ N.up) s = aux_decl_602 a b c s ⊞₂ N.up := by
  classical
  have key := sum_eq_of_nnreal_lem_13 p (auxDef_8627 p) (aux_sym_8347 a b c) s N.aux_sym_2786 (aux_mem_lem_211 ha hb hc)
    fun v => if v = ∞ then 1 else 0
  rw [show ∑ v ∈ auxDef_8627 p, (if v = ∞ then 1 else 0 : ℝ≥0) = 1 by simp [auxDef_8627], one_smul] at key
  rw [← key]
  exact aux_eq_lem_12947 _ _ _ _ _ (aux_iff_lem_2075.2 ⟨by simp [aux_eq_lem_5371, aux_sym_10020.nnreal_eq_zero_lem_2],
    by simp [aux_eq_lem_7447, aux_sym_10020.nnreal_eq_zero_lem_2], by simp [aux_eq_lem_1041]⟩)
end AuxNs5398

theorem aux_eq_lem_2356 {m : ℕ} {κ : ℝ} (X : AuxNs2134 m M κ) (g : aux_sym_2902 p m) (s : OnePoint (aux_sym_7932 p)) :
    X.a g • aux_decl_602 a b c s = aux_decl_602 (X.a g • a) (X.a g • b) (X.a g • c) s := by
  refine (aux_eq_lem_12801 p _ _ s (X.act.hom g) (X.act.aux_sym_6360 g Unit)).symm.trans
    (aux_eq_lem_12947 _ _ _ _ _ fun v _ => ?_)
  unfold aux_sym_8347
  split_ifs <;> rfl

end aux_sym_4249.AuxNs4096.AuxNs6353
