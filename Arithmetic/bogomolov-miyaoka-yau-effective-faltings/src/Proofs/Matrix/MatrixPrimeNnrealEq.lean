module

public import Proofs.Measure.MeasureSubmoduleLinearMap8

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs6353
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} (a b c : M.F)

theorem aux_eq_lem_5371 : aux_sym_8347 a b c (0 : aux_sym_7932 p) = a := ite_eq_left rfl
theorem aux_eq_lem_7447 : aux_sym_8347 a b c (1 : aux_sym_7932 p) = b := by simp [aux_sym_8347]
theorem aux_eq_lem_1041 : aux_sym_8347 a b c ∞ = c := by simp [aux_sym_8347]
theorem aux_iff_lem_2075 {P : OnePoint (aux_sym_7932 p) → Prop} : (∀ v ∈ auxDef_8627 p, P v) ↔ P (0 : aux_sym_7932 p) ∧ P (1 : aux_sym_7932 p) ∧ P ∞ := by
  simp only [auxDef_8627, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]

abbrev aux_decl_602 (s : OnePoint (aux_sym_7932 p)) : M.F := aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 a b c) s

theorem aux_eq_lem_7296 (s : aux_sym_7932 p) : aux_decl_602 b a c (1 - s : aux_sym_7932 p) = aux_decl_602 a b c s := by
  classical
  let γ : GL (Fin 2) (aux_sym_7932 p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have fin : ∀ t : aux_sym_7932 p, γ • (t : OnePoint (aux_sym_7932 p)) = (1 - t : aux_sym_7932 p) := fun t => by
    simp [γ, OnePoint.smul_some_eq_ite, neg_add_eq_sub]
  have e₀ : γ • ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = (1 : aux_sym_7932 p) := by rw [fin, sub_zero]
  have e₁ : γ • ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = (0 : aux_sym_7932 p) := by rw [fin, sub_self]
  have e : γ • (∞ : OnePoint (aux_sym_7932 p)) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (auxDef_8627 p).image (γ • ·) = auxDef_8627 p := by
    simp only [auxDef_8627, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  rw [aux_decl_602, aux_decl_602, ← aux_eq_lem_11481 p _ (aux_sym_8347 a b c) s γ, nodes, fin]
  refine aux_eq_lem_12947 p _ _ _ _ (aux_iff_lem_2075.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e₁.symm, aux_eq_lem_5371, aux_eq_lem_7447]
  · rw [inv_smul_eq_iff.2 e₀.symm, aux_eq_lem_5371, aux_eq_lem_7447]
  · rw [inv_smul_eq_iff.2 e.symm, aux_eq_lem_1041, aux_eq_lem_1041]

section AuxNs5398
variable {a b c} {N : AuxNs5727 M} (ha : N.AuxNs5301 a) (hb : N.AuxNs5301 b) (hc : N.AuxNs5301 c) (s : OnePoint (aux_sym_7932 p))
include ha hb hc
private theorem aux_mem_lem_211 : ∀ v ∈ auxDef_8627 p, N.AuxNs5301 (aux_sym_8347 a b c v) :=
  aux_iff_lem_2075.2 ⟨by rwa [aux_eq_lem_5371], by rwa [aux_eq_lem_7447], by rwa [aux_eq_lem_1041]⟩
theorem aux_lem_26530 : N.AuxNs5301 (aux_decl_602 a b c s) := aux_lem_9654 p _ _ s N.aux_sym_2786 (aux_mem_lem_211 ha hb hc)
theorem aux_eq_lem_1361 : aux_decl_602 a b (c ⊞₂ N.up) s = aux_decl_602 a b c s ⊞₂ N.up := by
  classical
  have keep := sum_eq_of_nnreal_lem_13 p _ _ s N.aux_sym_2786 (aux_mem_lem_211 ha hb hc) fun v => if v = ∞ then 1 else 0
  rw [Finset.sum_ite_eq', ite_eq_left (by simp [auxDef_8627]), one_smul] at keep
  refine (aux_eq_lem_12947 p _ _ _ _ (aux_iff_lem_2075.2 ⟨?_, ?_, ?_⟩)).trans keep
  · rw [aux_eq_lem_5371, aux_eq_lem_5371, ite_eq_right (OnePoint.coe_ne_infty _), aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274]
  · rw [aux_eq_lem_7447, aux_eq_lem_7447, ite_eq_right (OnePoint.coe_ne_infty _), aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274]
  · rw [aux_eq_lem_1041, aux_eq_lem_1041, ite_eq_left rfl, one_smul]
end AuxNs5398

theorem aux_eq_lem_2356 {m : ℕ} {κ : ℝ} (X : AuxNs2134 m M κ) (g : aux_sym_2902 p m) (s : OnePoint (aux_sym_7932 p)) :
    X.a g • aux_decl_602 a b c s = aux_decl_602 (X.a g • a) (X.a g • b) (X.a g • c) s := by
  refine (aux_eq_lem_12801 p _ _ s (X.act.hom g) (X.act.aux_sym_6360 g Unit)).symm.trans
    (aux_eq_lem_12947 p _ _ _ _ (aux_iff_lem_2075.2 ⟨?_, ?_, ?_⟩))
  · rw [aux_eq_lem_5371, aux_eq_lem_5371]; rfl
  · rw [aux_eq_lem_7447, aux_eq_lem_7447]; rfl
  · rw [aux_eq_lem_1041, aux_eq_lem_1041]; rfl

end aux_sym_4249.AuxNs4096.AuxNs6353
