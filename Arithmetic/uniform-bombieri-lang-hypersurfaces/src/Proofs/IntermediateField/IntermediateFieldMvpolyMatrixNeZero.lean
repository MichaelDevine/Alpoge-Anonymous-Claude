import Proofs.General.Log8

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938.AuxNs6477
open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

variable {d : ℕ} (X : AuxNs6477 d)

theorem aux_ne_zero_lem_694 (i : Fin X.n) : X.T i ≠ 0 := fun h => X.basis.1.ne_zero i (by simp [h, X.zero])

theorem aux_ne_zero_lem_22 (b : Fin (d + 1)) : X.y b.succ ≠ 0 := fun h => Fin.succ_ne_zero b (X.injective (h.trans X.zero.symm))

abbrev aux_sym_163 {g : MvPolynomial (Fin (d + 1)) ℤ} {e : ℕ} (hg : g.IsHomogeneous e)
    (h₀ : aeval (X.y ∘ Fin.succ) g ≠ 0) : Pair where
  K := X.K
  M := d
  x := X.y ∘ Fin.succ
  x_zero := X.one
  x_ne := X.aux_ne_zero_lem_22
  intermediate_field_fld_3 := by
    refine top_unique (X.top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
    rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun b => IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩) a
    rw [X.zero]
    exact zero_mem _
  n := X.n
  aux_sym_1508 := X.D
  r := 1
  g _ := g
  deg _ := e
  homogeneous _ := hg
  proper := ⟨0, h₀⟩

def index (i : Fin X.n) : Fin (d + 1) := (X.T i).pred (X.aux_ne_zero_lem_694 i)

theorem aux_eq_lem_1793 {F : Type} (y : Fin (d + 2) → F) : (y ∘ Fin.succ) ∘ X.index = y ∘ X.T := by
  ext i
  simp [index]

variable {g : MvPolynomial (Fin (d + 1)) ℤ} {e : ℕ} (hg : g.IsHomogeneous e) (h₀ : aeval (X.y ∘ Fin.succ) g ≠ 0)

theorem aux_lem_25910 {s : ℕ} (h : X.AuxStruct302 s X.y) (hs : aux_sym_388 s g) : auxDef_4018 s (X.aux_sym_163 hg h₀) X.index := by
  refine ⟨(Nat.le_succ _).trans h.1, ?_, fun b => ?_, fun _ => hs⟩ <;> simp only [X.aux_eq_lem_1793]
  exacts [X.basis.1, h.2 _]

theorem aux_decl_625 : aux_sym_8946.auxDef_5423 (X.aux_sym_163 hg h₀) X.index := fun i j => by
  simpa [index, @eq_comm _ i j] using X.dual j i

theorem aux_lem_19218 (u : Fin X.n → X.K) : (X.aux_sym_163 hg h₀).aux_sym_10671 u = auxDef_13294 X.D u :=
  (Matrix.det_transpose _).symm

end aux_sym_5167.aux_sym_7962.AuxNs2938.AuxNs6477
