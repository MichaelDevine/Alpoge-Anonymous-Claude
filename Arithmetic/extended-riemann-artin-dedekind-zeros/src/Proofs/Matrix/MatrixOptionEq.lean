module

public import Proofs.Polynomial.PolyMatrixTendstoDefs2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs65.MatrixNs2

variable {C R A B : Type}

theorem aux_eq_lem_11846 (a : Tag C) : a.aux_sym_191.aux_sym_191 = a := Tag.ext rfl (neg_neg a.h)

theorem eq_of_matrix_lem_71 (r : aux_sym_9784 C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R)
    (a : ι → Tag C) (m : Matrix κ ι ℚ) : r.aux_sym_159.aux_sym_159.N b a m = r.N b a m := by
  simp only [AuxNs1445.matrix_eq_lem_252, Function.comp_def, aux_eq_lem_11846, Matrix.transpose_transpose]

theorem aux_lem_11526 {r : aux_sym_9784 C R} {τ t₀ : R} (h : r.AuxNs1667 τ t₀) : r.aux_sym_159.matrixOptionDef_3 τ t₀ := by
  intro ι κ _ _ b a m x
  have e (u : R) : Tag.aux_sym_191 ∘ (fun o : Option ι => o.elim ⟨u, x⟩ a) =
      fun o => o.elim ⟨u, -x⟩ (Tag.aux_sym_191 ∘ a) := by
    funext o; cases o <;> rfl
  rw [AuxNs1445.matrix_eq_lem_252, AuxNs1445.matrix_eq_lem_252, e, e]
  exact h _ _ _ _

theorem aux_eq_lem_14048 (e : aux_sym_340 A) (c : ℝ) : (e.up c).aux_sym_159 = e.aux_sym_159.up c := rfl

theorem aux_eq_lem_8985 (e : aux_sym_340 A) (c t : ℝ) : (e.up c).aux_sym_226 t = (e.aux_sym_226 t).up (t * c) := by
  simp only [aux_sym_340.up, aux_sym_340.aux_sym_226, mul_add]; rfl

theorem aux_eq_lem_7332 (e : aux_sym_340 A) (s t : ℝ) : (e.aux_sym_226 s).aux_sym_226 t = e.aux_sym_226 (t * s) := by
  simp only [aux_sym_340.aux_sym_226, smul_smul, mul_assoc]

theorem aux_eq_lem_6447 (e : aux_sym_340 A) (f : aux_sym_340 B) (t : ℝ) :
    (e.mul f).aux_sym_226 t = (e.aux_sym_226 t).mul (f.aux_sym_226 t) := by
  simp only [aux_sym_340.aux_sym_226, aux_sym_340.mul, mul_add]
  congr 1 <;> funext l <;> cases l <;> rfl

theorem aux_eq_lem_9218 (e : aux_sym_340 A) (f : aux_sym_340 B) (c d : ℝ) :
    (e.up c).mul (f.up d) = (e.mul f).up (c + d) := by
  simp only [aux_sym_340.up, aux_sym_340.mul, add_add_add_comm]; rfl

end aux_sym_4249.AuxNs65.MatrixNs2
