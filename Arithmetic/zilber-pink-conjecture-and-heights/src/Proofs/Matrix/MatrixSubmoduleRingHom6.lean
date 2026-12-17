module

public import Proofs.Matrix.MatrixSubmoduleFinsetEq4

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
universe u

open Classical in
def matrixDef_26 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R :=
  fun k i => if i = f k then 1 else 0
theorem eq_of_ring_hom_lem_13 {R S : Type} [CommRing R] [CommRing S] {ι κ : Type} (φ : R →+* S) (f : κ → ι) :
    (matrixDef_26 R f).map φ = matrixDef_26 S f := aux_sym_10754 φ f
theorem eq_of_matrix_lem_103 {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] (f : κ → ι)
    (t : Matrix ι μ R) :
    matrixDef_26 R f * t = t.submatrix f id := by
  classical
  ext k m
  simp [matrixDef_26, Matrix.mul_apply]
theorem matrix_eq_lem_219 {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {f : κ → ι}
    (hf : Function.Injective f) : matrixDef_26 R f * (matrixDef_26 R f).transpose = 1 := by
  ext k k'
  simp [eq_of_matrix_lem_103, matrixDef_26, Matrix.one_apply, hf.eq_iff]
theorem matrix_sum_eq_lem_5 (R : Type) [CommRing R] (ι J : Type) [Fintype ι] [Fintype J]
    [DecidableEq (ι × J)] :
    ∑ j : J, (matrixDef_26 R fun i : ι => (i, j)).transpose * matrixDef_26 R (fun i : ι => (i, j)) = 1 := by
  classical
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, matrixDef_26, Matrix.one_apply, ite_and]
theorem matrix_sum_eq_lem (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ j : ι, (matrixDef_26 R fun _ : Unit => j).transpose * matrixDef_26 R (fun _ : Unit => j) = 1 := by
  ext a c
  simp [Matrix.sum_apply, Matrix.mul_apply, matrixDef_26, Matrix.one_apply]

section AuxStruct247
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
  {ι κ μ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem aux_eq_lem_2384 (f : κ → ι) (x : ι → W) : aux_sym_47 W (matrixDef_26 R f) x = fun k => x (f k) :=
  aux_eq_lem_8387 f x
end AuxStruct247

namespace AuxStruct26.Sub
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem iff_of_finset_lem_65 {J : Type} {s : Finset J} {A : J → M.Sub ι} {x} :
    x ∈ (s.inf A).1 ↔ ∀ j ∈ s, x ∈ (A j).1 := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.inf_empty]; exact iff_of_true (aux_lem_554 _) (by simp)
  | cons a s ha ih => rw [Finset.inf_cons, aux_iff_lem_49, ih]; simp

theorem le_of_matrix_lem_3 (t : Matrix κ ι R) (B : M.Sub κ) : (B.aux_sym_254 t).map t ≤ B :=
  (of_matrix_lem t).l_u_le B
theorem le_of_matrix_lem_7 (t : Matrix κ ι R) (A : M.Sub ι) : A ≤ (A.map t).aux_sym_254 t :=
  (of_matrix_lem t).le_u_l A
theorem le_of_matrix_lem_2 (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (aux_lem_91 t inf_le_left) (aux_lem_91 t inf_le_right)
theorem aux_le_lem_6595 (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t := by
  rw [aux_iff_lem_969]; rintro _ ⟨x, hx, rfl⟩
  exact aux_sym_206.2 ⟨c • x, A.1.smul_mem c hx, by rw [aux_eq_lem_12521, map_smul]⟩
theorem eq_of_matrix_lem_11 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) :
    aux_sym_254 t (⊥ : M.Sub κ) = ⊥ := by
  refine le_antisymm (aux_iff_lem_969.2 fun x hx => ?_) bot_le
  rw [iff_of_matrix_lem, aux_sym_334] at hx
  rw [aux_sym_334, ← aux_sym_324 (R := R) (W := M.W) x, ← h, aux_sym_10662, hx, map_zero]
theorem eq_of_matrix_lem_8 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ := by
  refine le_antisymm le_top (aux_iff_lem_969.2 fun y _ => ?_)
  exact aux_sym_206.2 ⟨aux_sym_47 M.W s y, aux_lem_554 _, by rw [aux_sym_2966, h, aux_sym_324]⟩
theorem aux_eq_lem_11470 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : s * t = 1)
    (A : M.Sub ι) : A.map t = aux_sym_254 (1 - t * s) ⊥ ⊓ A.aux_sym_254 s := by
  apply aux_eq_lem_16641; intro y
  rw [aux_iff_lem_49, iff_of_matrix_lem, iff_of_matrix_lem, aux_sym_334, aux_sym_206, eq_of_matrix_lem_242, aux_sym_324, aux_sym_10662, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have e : aux_sym_47 M.W s (aux_sym_47 M.W t x) = x := by rw [aux_sym_2966, h, aux_sym_324]
    exact ⟨by rw [e], by rw [e]; exact hx⟩
  · rintro ⟨e, hs⟩
    exact ⟨_, hs, e.symm⟩

theorem aux_iff_lem_77 {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.aux_sym_254 (matrixDef_26 R f)).1 ↔ (fun k => x (f k)) ∈ B.1 :=
  aux_iff_lem_777

theorem le_of_matrix_lem_94 (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  rw [aux_iff_lem_969]; intro y hy
  obtain ⟨x, hx, rfl⟩ := aux_sym_206.1 hy
  rw [aux_lem_614] at hx ⊢; intro k
  have e : (fun _ : Unit => aux_sym_47 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext u; simp [aux_sym_9294, Finset.sum_apply]
  rw [e]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)
theorem aux_eq_lem_240 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  refine le_antisymm (le_of_matrix_lem_94 t U) ?_
  calc pow κ U = ((pow κ U).map s).map t := by rw [aux_eq_lem_195, h, aux_lem_78]
    _ ≤ (pow ι U).map t := aux_lem_91 t (le_of_matrix_lem_94   s U)
theorem aux_eq_lem_16223 (U : M.Sub Unit) : pow Unit U = U :=
  aux_eq_lem_16641 fun x => by rw [aux_lem_614]; exact ⟨fun h => h (), fun h _ => h⟩
theorem matrix_eq_lem_95 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R)
    (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.aux_sym_6126 A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).aux_sym_6126 (A'.map t') := by
  apply aux_eq_lem_16641; intro y
  simp only [aux_sym_206, aux_iff_lem_1132, aux_sym_5362, aux_sym_2933, add_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    exact ⟨⟨_, hl, rfl⟩, ⟨_, hr, rfl⟩⟩
  · rintro ⟨⟨a, ha, aux_sym_10896⟩, ⟨b, hb, aux_sym_8738⟩⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, by ext (i | i); exacts [congrFun aux_sym_10896 i, congrFun aux_sym_8738 i]⟩
theorem matrix_eq_lem_72 {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.aux_sym_6126 A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := by
  apply aux_eq_lem_16641; intro w
  simp only [aux_sym_206, aux_iff_lem_1132, aux_iff_lem_4, aux_sym_573]
  constructor
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    exact ⟨_, ⟨_, hl, rfl⟩, _, ⟨_, hr, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
theorem finset_eq_lem_34 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    aux_decl_151 A = Finset.univ.inf fun j => (A j).aux_sym_254 (matrixDef_26 R fun i => (i, j)) :=
  aux_eq_lem_78 A
theorem finset_le_of_matrix_sum_lem [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R)
    (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).aux_sym_254 (P j)) ≤ B := by
  rw [aux_iff_lem_969]; intro x hx
  rw [iff_of_finset_lem_65] at hx
  have key : aux_sym_47 M.W (∑ j, I j * P j) x = ∑ j, aux_sym_47 M.W (I j * P j) x :=
    map_sum (AddMonoidHom.mk' (fun t : Matrix κ κ R => aux_sym_47 M.W t x) (aux_eq_lem_4112 · · x)) _ _
  rw [← aux_sym_324 (R := R) (W := M.W) x, ← h, key]
  exact B.1.sum_mem fun j _ => aux_iff_lem_969.1 (hA j) _
    (aux_sym_206.2 ⟨_, iff_of_matrix_lem.1 (hx j (Finset.mem_univ j)), (aux_sym_10662 _ _ _).symm⟩)
theorem matrix_le_lem_55 {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (matrixDef_26 R fun i => (i, j)).transpose ≤ aux_decl_151 A := by
  rw [aux_iff_lem_969]; intro y hy
  obtain ⟨x, hx, rfl⟩ := aux_sym_206.1 hy
  rw [aux_sym_46]; intro j'
  by_cases hj : j' = j
  · subst hj; convert hx using 1; funext i; classical simp [aux_sym_9294, matrixDef_26]
  · convert (A j').1.zero_mem using 1; funext i; simp [aux_sym_9294, matrixDef_26, hj]
theorem matrix_finset_le_lem (U : ι → M.Sub Unit) (j : ι) : (U j).map (matrixDef_26 R fun _ => j).transpose ≤
    Finset.univ.inf fun j' => (U j').aux_sym_254 (matrixDef_26 R fun _ => j') := by
  rw [aux_iff_lem_969]; intro y hy
  obtain ⟨x, hx, rfl⟩ := aux_sym_206.1 hy
  rw [iff_of_finset_lem_65]; intro j' _
  rw [aux_iff_lem_77]
  by_cases hj : j' = j
  · subst hj; convert hx using 1; funext u; simp [aux_sym_9294, matrixDef_26]
  · convert (U j').1.zero_mem using 1; funext u; simp [aux_sym_9294, matrixDef_26, hj]
end AuxStruct26.Sub

end aux_sym_4249
