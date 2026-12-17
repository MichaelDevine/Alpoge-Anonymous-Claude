module
public import Proofs.Matrix.MatrixSubmoduleFilterEq2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace AuxNs1813
variable {T : aux_sym_223} {ω : Module.Basis D ℤ O} {f : ℕ} {h_step_21536 : AuxNs5775 T ω f} {B : AuxNs3670 T ω f}
  {κ : Type} [Fintype κ]

theorem aux_eq_lem_5804 (s t : ℝ) {A : h_step_21536.Q.toAuxStruct26.Sub κ} (hA : A ∈ aux_sym_2308 h_step_21536 B κ) :
    aux_sym_1940 h_step_21536 (s + t) A = aux_sym_1940 h_step_21536 s (aux_sym_1940 h_step_21536 t A) := by
  apply (h_step_21536.J κ).injective
  rw [aux_eq_lem_10163 hA, aux_eq_lem_10163 (aux_mem_lem_2279 hA t), aux_eq_lem_10163 hA, aux_sym_223.aux_lem_19528 _ _ hA.1]

theorem aux_eq_lem_3157 {A : h_step_21536.Q.toAuxStruct26.Sub κ} (hA : A ∈ aux_sym_2308 h_step_21536 B κ) : aux_sym_1940 h_step_21536 0 A = A := by
  apply (h_step_21536.J κ).injective
  rw [aux_eq_lem_10163 hA, aux_sym_223.aux_eq_lem_845 hA.1]

theorem aux_iff_lem_617 (r : ℝ) {A A' : h_step_21536.Q.toAuxStruct26.Sub κ} (hA : A ∈ aux_sym_2308 h_step_21536 B κ) (hA' : A' ∈ aux_sym_2308 h_step_21536 B κ) :
    aux_sym_1940 h_step_21536 r A ≤ aux_sym_1940 h_step_21536 r A' ↔ A ≤ A' := by
  rw [← (h_step_21536.J κ).le_iff_le, aux_eq_lem_10163 hA, aux_eq_lem_10163 hA', aux_sym_223.aux_sym_4375 _ hA.1 hA'.1, (h_step_21536.J κ).le_iff_le]

theorem aux_ne_lem_228 (r : ℝ) : T.rel (B.u κ) (T.aux_sym_9569 r (B.u κ)) ≠ ∞ := by
  rcases le_or_gt 0 r with hr | hr
  · rw [(B.pure κ).aux_eq_lem_9031 hr]
    exact ENNReal.ofReal_ne_top
  · have hle : B.u κ ≤ T.aux_sym_9569 r (B.u κ) := by
      have e : B.u κ = T.aux_sym_9569 (-r) (T.aux_sym_9569 r (B.u κ)) := by
        rw [← aux_sym_223.aux_lem_19528 _ _ B.aux_lem_7351, neg_add_cancel, aux_sym_223.aux_eq_lem_845 B.aux_lem_7351]
      calc B.u κ = T.aux_sym_9569 (-r) (T.aux_sym_9569 r (B.u κ)) := e
        _ ≤ T.aux_sym_9569 r (B.u κ) := T.aux_sym_2354 (-r) (by linarith) _ (T.aux_sym_7336 r _ B.aux_lem_7351)
    rw [T.aux_sym_7315 hle]
    exact ENNReal.zero_ne_top

theorem aux_mem_lem_1168 {A : h_step_21536.Q.toAuxStruct26.Sub κ} (hA : A ∈ aux_sym_2153 h_step_21536 B κ) (r : ℝ) : aux_sym_1940 h_step_21536 r A ∈ aux_sym_2153 h_step_21536 B κ := by
  refine ⟨aux_mem_lem_2279 hA.1 r, ?_⟩
  rw [aux_eq_lem_10163 hA.1]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨aux_ne_lem_228 r, ?_⟩)
    (T.aux_le_lem_7259 _ (T.aux_sym_9569 r (B.u κ)) _)
  rw [aux_sym_223.aux_eq_lem_9031 r B.aux_lem_7351 hA.1.1]
  exact hA.2

variable (h_step_21536 B) in
def auxDef_3332 (s : ℝ) (κ : Type) [Fintype κ] : aux_sym_2153 h_step_21536 B κ ≃o aux_sym_2153 h_step_21536 B κ where
  toFun A := ⟨aux_sym_1940 h_step_21536 (-s) A.1, aux_mem_lem_1168 A.2 _⟩
  invFun A := ⟨aux_sym_1940 h_step_21536 s A.1, aux_mem_lem_1168 A.2 _⟩
  left_inv A := Subtype.ext (by
    change aux_sym_1940 h_step_21536 s (aux_sym_1940 h_step_21536 (-s) A.1) = A.1
    rw [← aux_eq_lem_5804 _ _ A.2.1, add_neg_cancel, aux_eq_lem_3157 A.2.1])
  right_inv A := Subtype.ext (by
    change aux_sym_1940 h_step_21536 (-s) (aux_sym_1940 h_step_21536 s A.1) = A.1
    rw [← aux_eq_lem_5804 _ _ A.2.1, neg_add_cancel, aux_eq_lem_3157 A.2.1])
  map_rel_iff' {A A'} := by
    change aux_sym_1940 h_step_21536 (-s) A.1 ≤ aux_sym_1940 h_step_21536 (-s) A'.1 ↔ A.1 ≤ A'.1
    exact aux_iff_lem_617 _ A.2.1 A'.2.1

theorem aux_eq_lem_6839 (s : ℝ) (A : aux_sym_2153 h_step_21536 B κ) : (auxDef_3332 h_step_21536 B s κ A).1 = aux_sym_1940 h_step_21536 (-s) A.1 := rfl

end AuxNs1813

end aux_sym_9833.Field
