module

public import Proofs.Measure.MeasurePolyMatrix5
public import Proofs.Matrix.MatrixLinearMapRingHom11
public import Proofs.General.AuxModule21

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs777
open AuxStruct26.Sub aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem i_inf_iff_lem {J : Type} [Fintype J] {A : J → M.Sub ι} {x} : x ∈ (⨅ j, A j).1 ↔ ∀ j, x ∈ (A j).1 := by
  rw [← Finset.inf_univ_eq_iInf]
  exact iff_of_finset_lem_65.trans (by simp)

theorem i_sup_eq_of_matrix_lem {J : Type} (t : Matrix κ ι K) (A : J → M.Sub ι) :
    AuxStruct26.Sub.map t (⨆ j, A j : M.Sub ι) = (⨆ j, (A j).map t : M.Sub κ) :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub κ) (of_matrix_lem t)

theorem aux_eq_lem_4652 {A B : M.Sub ι} (h : A ≤ B) (h' : aux_sym_6360 B ≤ aux_sym_6360 A) : A = B :=
  AuxStruct315.aux_eq_lem_1841 (L := M.Sub ι) h h'

theorem le_of_matrix_lem (s t : Matrix κ ι K) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact aux_iff_lem_4.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (aux_eq_lem_4112 s t x).symm⟩

theorem sum_le_of_matrix_finset_lem {J : Type} (s : Finset J) (t : J → Matrix κ ι K) {A : M.Sub ι} {B : M.Sub κ}
    (h : ∀ j ∈ s, A.map (t j) ≤ B) : A.map (∑ j ∈ s, t j) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (le_of_matrix_lem _ _ A).trans (sup_le (h j (Finset.mem_insert_self j s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem eq_of_matrix_lem_640 {t : Matrix κ ι K} (ht : aux_sym_254 t (⊥ : M.Sub κ) = ⊥) (A : M.Sub ι) :
    aux_sym_6360 (M := M) (A.map t) = aux_sym_6360 A := by
  rw [eq_of_matrix_lem_354 t A, ht, inf_bot_eq, aux_eq_zero_lem_1398, add_zero]

theorem eq_of_matrix_det_lem_51 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) : aux_sym_254 t (⊥ : M.Sub ι) = ⊥ :=
  eq_of_matrix_lem_11 (Matrix.nonsing_inv_mul t ht.isUnit)

theorem eq_of_matrix_det_lem_26 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.map t).aux_sym_254 t = A := by
  rw [aux_eq_lem_126, eq_of_matrix_det_lem_51 ht, sup_bot_eq]

theorem eq_of_matrix_det_lem_10 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    A.aux_sym_254 t = A.map t⁻¹ :=
  (eq_of_matrix_lem_882 (Matrix.nonsing_inv_mul t ht.isUnit) (Matrix.mul_nonsing_inv t ht.isUnit) A).symm

theorem eq_of_matrix_det_lem_43 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.aux_sym_254 t).map t = A := by
  rw [eq_of_matrix_det_lem_10 ht, aux_eq_lem_195, Matrix.mul_nonsing_inv t ht.isUnit, AuxStruct26.Sub.aux_lem_78]

theorem eq_of_matrix_lem_145 {μ : Type} [Fintype μ] {J : Matrix μ κ K} {t : Matrix κ ι K}
    (ht : aux_sym_254 t (⊥ : M.Sub κ) = ⊥) (aux_sym_5952 : aux_sym_254 J (⊥ : M.Sub μ) = (⊤ : M.Sub ι).map t) (B : M.Sub κ) :
    aux_sym_6360 B = aux_sym_6360 (M := M) (B.map J) + aux_sym_6360 (M := M) (B.aux_sym_254 t) := by
  rw [eq_of_matrix_lem_354 J B, aux_sym_5952, inf_comm, ← aux_eq_lem_36, eq_of_matrix_lem_640 ht]

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] (f : ∀ j, τ j → ι)

def iInfDef_4 (A : ∀ j, M.Sub (τ j)) : M.Sub ι := ⨅ j, (A j).aux_sym_254 (aux_sym_10991 K (f j))

theorem aux_iff_lem_922 {A : ∀ j, M.Sub (τ j)} {x} : x ∈ (iInfDef_4 f A).1 ↔ ∀ j, x ∘ f j ∈ (A j).1 := by
  simp only [iInfDef_4, i_inf_iff_lem, aux_iff_lem_777]

theorem aux_eq_lem_5632 (A B : ∀ j, M.Sub (τ j)) :
    iInfDef_4 f A ⊓ iInfDef_4 f B = iInfDef_4 f fun j => A j ⊓ B j :=
  aux_eq_lem_16641 fun x => by simp only [aux_iff_lem_49, aux_iff_lem_922, forall_and]

theorem le_of_matrix_lem_88 {t : Matrix ι κ K} {B : M.Sub κ} {A : ∀ j, M.Sub (τ j)}
    (h : ∀ j, B.map (t.submatrix (f j) id) ≤ A j) : B.map t ≤ iInfDef_4 f A := by
  rintro _ ⟨x, hx, rfl⟩
  exact (aux_iff_lem_922 f).2 fun j => h j ⟨x, hx, rfl⟩

variable {f} (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2)
include hf

omit [Fintype κ] in
theorem sum_eq_of_matrix_lem_18 (t : Matrix κ ι K) (x : ι → M.W) :
    aux_sym_47 M.W t x = ∑ j, aux_sym_47 M.W (t.submatrix id (f j)) (x ∘ f j) := by
  funext k
  rw [Finset.sum_apply, aux_sym_9294, ← hf.sum_comp, Fintype.sum_sigma]
  rfl

theorem le_of_matrix_lem_168 {t : Matrix κ ι K} {A : ∀ j, M.Sub (τ j)} {B : M.Sub κ}
    (h : ∀ j, (A j).map (t.submatrix id (f j)) ≤ B) : (iInfDef_4 f A).map t ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [sum_eq_of_matrix_lem_18 hf]
  exact B.1.sum_mem fun j _ => h j ⟨_, (aux_iff_lem_922 f).1 hx j, rfl⟩

open Classical in
private theorem mem_of_finset_lem_78 (A : ∀ j, M.Sub (τ j)) (s : Finset J) {j : J} (hj : j ∉ s) :
    aux_sym_6360 (iInfDef_4 f fun i => if i ∈ insert j s then A i else ⊥) =
      aux_sym_6360 (A j) + aux_sym_6360 (iInfDef_4 f fun i => if i ∈ s then A i else ⊥) := by
  rw [eq_of_matrix_lem_354 (aux_sym_10991 K (f j))]
  congr 2
  · refine le_antisymm (iff_of_matrix_lem_7.2 fun x hx => aux_iff_lem_777.2 ?_) fun y hy => ?_
    · simpa using (aux_iff_lem_922 f).1 hx j
    · let e := Equiv.ofBijective _ hf
      let x : ι → M.W := fun i => Pi.single (M := fun i => τ i → M.W) j y (e.symm i).1 (e.symm i).2
      have hx : ∀ i, x ∘ f i = Pi.single (M := fun i => τ i → M.W) j y i := fun i => funext fun a => by
        have : e.symm (f i a) = ⟨i, a⟩ := e.symm_apply_apply ⟨i, a⟩
        simp only [x, Function.comp_apply]
        rw [this]
      refine aux_iff_lem_1537.2 ⟨x, (aux_iff_lem_922 f).2 fun i => ?_, by rw [hx, Pi.single_eq_same]⟩
      rw [hx]
      by_cases hi : i = j
      · subst hi
        simpa using hy
      · rw [Pi.single_eq_of_ne hi]
        exact Submodule.zero_mem _
  · refine aux_eq_lem_16641 fun x => ?_
    simp only [aux_iff_lem_49, aux_iff_lem_922, aux_iff_lem_777]
    constructor
    · rintro ⟨h, h'⟩ i
      by_cases hi : i = j
      · subst hi
        simpa [hj] using h'
      · simpa [hi] using h i
    · intro h
      refine ⟨fun i => ?_, by simpa [hj] using h j⟩
      by_cases hi : i = j
      · subst hi
        rw [show x ∘ f i = 0 by simpa [hj] using h i]
        exact Submodule.zero_mem _
      · simpa [hi] using h i

theorem sum_eq_lem_615 (A : ∀ j, M.Sub (τ j)) : aux_sym_6360 (iInfDef_4 f A) = ∑ j, aux_sym_6360 (A j) := by
  classical
  have h : ∀ s : Finset J, aux_sym_6360 (iInfDef_4 f fun i => if i ∈ s then A i else ⊥) = ∑ j ∈ s, aux_sym_6360 (A j) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      have : (iInfDef_4 f fun i => (⊥ : M.Sub (τ i))) = ⊥ := le_bot_iff.1 fun x hx => aux_sym_334.2 <| funext fun i => by
        obtain ⟨p, rfl⟩ := hf.2 i
        exact congrFun (aux_sym_334.1 ((aux_iff_lem_922 f).1 hx p.1)) p.2
      simp [this, aux_eq_zero_lem_1398]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih]
      convert mem_of_finset_lem_78 hf A s hj
  simpa using h Finset.univ
end Blocks

section Hom
variable {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
  (hφ : ∀ A : M.Sub Unit, aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_6360 A)
include hφ

theorem aux_eq_lem_8930 (A : M.Sub ι) : aux_sym_6360 (M := N) (φ.app ι A) = aux_sym_6360 A := by
  classical
  have h : ∀ (s : Finset ι) (A : M.Sub ι), (∀ x ∈ A.1, ∀ i ∉ s, x i = 0) → aux_sym_6360 (M := N) (φ.app ι A) = aux_sym_6360 A := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro A hA
      have : A = ⊥ := le_bot_iff.1 fun x hx => aux_sym_334.2 (funext fun i => hA x hx i (by simp))
      rw [this, φ.aux_sym_7875, aux_eq_zero_lem_1398, aux_eq_zero_lem_1398]
    | insert j s _ ih =>
      intro A hA
      rw [eq_of_matrix_lem_354 (aux_sym_10991 K fun _ : Unit => j) A, eq_of_matrix_lem_354 (aux_sym_10991 K fun _ : Unit => j) (φ.app ι A), ← φ.aux_sym_2216, hφ,
        ← ih (A ⊓ _), φ.aux_eq_lem_2067, φ.matrix_fld_24, φ.aux_sym_7875]
      intro x hx i hi
      by_cases hij : i = j
      · exact hij ▸ congrFun (aux_sym_334.1 (aux_iff_lem_777.1 hx.2)) ()
      · exact hA x hx.1 i (by simp [hi, hij])
  exact h Finset.univ A fun _ _ i hi => absurd (Finset.mem_univ i) hi

theorem i_sup_eq_lem_71 {J : Type} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j : M.Sub ι) = (⨆ j, φ.app ι (A j) : N.Sub ι) := by
  classical
  have hdir : Directed (· ≤ ·) fun s : Finset J => (s.sup A : M.Sub ι) :=
    Monotone.directed_le fun _ _ h => Finset.sup_mono h
  have h := aux_sym_7861.i_sup_eq_lem_24 (L := M.Sub ι) (L' := N.Sub ι) (f := φ.app ι) (fun _ _ h => φ.mono h)
    (C := 1) (fun x y _ => by simp only [aux_eq_lem_4150, aux_eq_lem_8930 φ hφ, one_mul, le_refl]) hdir
  have e : ∀ {L : Type} [CompleteLattice L] (B : J → L), ⨆ j, B j = ⨆ s : Finset J, s.sup B := fun B => by
    simp only [Finset.sup_eq_iSup]
    exact iSup_eq_iSup_finset B
  rw [e A, h, e fun j => φ.app ι (A j)]
  exact iSup_congr fun s => map_finset_sup (φ.app ι) s A
end Hom

end AuxNs777
end aux_sym_10033
end aux_sym_4249
