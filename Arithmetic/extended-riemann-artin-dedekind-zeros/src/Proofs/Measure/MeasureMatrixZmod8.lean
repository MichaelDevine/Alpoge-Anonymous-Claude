module
public import Proofs.Padic.PadicMatrixLocalRing
public import Proofs.Measure.MeasureZmodPrimeMem4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682.AuxNs802

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def zmodDef_132 {N : ℕ} (x : (σ → ZMod N) × (σ → ZMod N)) : σ × Fin 2 → ZMod N :=
  fun q => if q.2 = 0 then x.1 q.1 else x.2 q.1

def zmodDef_39 (N : ℕ) : ((σ → ZMod N) × (σ → ZMod N)) ≃ (σ × Fin 2 → ZMod N) where
  toFun := zmodDef_132
  invFun f := (fun a => f (a, 0), fun a => f (a, 1))
  left_inv x := by
    obtain ⟨x, y⟩ := x
    simp [zmodDef_132]
  right_inv f := by
    funext q
    obtain ⟨a, i⟩ := q
    fin_cases i <;> simp [zmodDef_132]

theorem of_zmod_lem_139 {N : ℕ} [NeZero N] {F₁ F₂ : aux_sym_1797 → σ → ZMod N} (h : AuxNs2909 fun o => (F₁ o, F₂ o)) :
    AuxNs2909 fun o => zmodDef_132 (F₁ o, F₂ o) :=
  aux_sym_1069.aux_lem_17925 h (zmodDef_39 N)

theorem of_zmod_nnreal_lem_13 (S : aux_sym_10109 D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AuxNs5949 n (A α))
    {F₁ F₂ : aux_sym_1797 → σ → ZMod (p ^ n)} (h : AuxNs2909 fun o => (F₁ o, F₂ o)) :
    Cone.aux_decl_413 S n (fun x : σ × Fin 2 => A x.1) (fun o => zmodDef_132 (F₁ o, F₂ o)) =
      Cone.aux_decl_413 S n A F₁ ⊞₂ Cone.aux_decl_413 S n A F₂ := by
  have hG := of_zmod_lem_139 h
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := S.eq_zero_of_zmod_lem_25 (E := fun x o => zmodDef_132 (F₁ o, F₂ o) x) hG
  have hu : ∀ x : σ × Fin 2, zmodPrimeNnrealDef_6 S n (A x.1) (fun o => zmodDef_132 (F₁ o, F₂ o) x) ∈ ℒ :=
    fun x => hmem x _ (aux_sym_9833.Cone.aux_sym_6999 S (hA x.1))
  rw [Cone.aux_decl_413, h_step_50765.finset_eq_lem_2 hu, aux_sym_9833.Cone.Order.eq_of_finset_lem_368 h_step_50765 _ _ fun a _ i _ => hu (a, i), AuxNs2796.finset_eq_lem_94]
  simp [Cone.aux_decl_413, zmodDef_132]

def matrixDef_93 (R : Type) [CommRing R] : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, 0; 1, 1]
  inv := !![1, 0; -1, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem eq_of_zmod_nnreal_lem_59 (S : aux_sym_10109 D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AuxNs5949 n (A α))
    {F₁ F₂ : aux_sym_1797 → σ → ZMod (p ^ n)} (h : AuxNs2909 fun o => (F₁ o, F₂ o)) :
    Cone.aux_decl_413 S n A F₁ ⊞₂ Cone.aux_decl_413 S n A F₂ = Cone.aux_decl_413 S n A F₁ ⊞₂ Cone.aux_decl_413 S n A (fun o => F₁ o + F₂ o) := by
  have h' : AuxNs2909 fun o => (F₁ o, F₁ o + F₂ o) :=
    aux_sym_1069.aux_lem_17925 h
      { toFun := fun x => (x.1, x.1 + x.2)
        invFun := fun x => (x.1, x.2 - x.1)
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
  rw [← of_zmod_nnreal_lem_13 S hA h, ← of_zmod_nnreal_lem_13 S hA h',
    ← AuxNs214.matrix_zmod_of_nnreal_lem S hA (matrixDef_93 (ZMod (p ^ n))) (of_zmod_lem_139 h)]
  congr 1
  funext o x
  obtain ⟨a, i⟩ := x
  fin_cases i <;> simp [matrixDef_93, zmodDef_132, Fin.sum_univ_two]

end aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682.AuxNs802
