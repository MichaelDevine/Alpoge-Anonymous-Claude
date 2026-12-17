module
public import Proofs.Measure.MeasurePolyMatrix5
public import Proofs.Matrix.MatrixSubmoduleRingHom6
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
  rw [← Finset.inf_univ_eq_iInf, iff_of_finset_lem_65]; simp

theorem i_sup_eq_of_matrix_lem {J : Type} (t : Matrix κ ι K) (A : J → M.Sub ι) :
    AuxStruct26.Sub.map t (⨆ j, A j : M.Sub ι) = (⨆ j, (A j).map t : M.Sub κ) := aux_sym_3844.i_sup_eq_of_matrix_lem t A

theorem aux_eq_lem_4652 {A B : M.Sub ι} (h : A ≤ B) (h' : aux_sym_6360 B ≤ aux_sym_6360 A) : A = B := aux_eq_lem_8229 h h'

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
    exact (le_of_matrix_lem _ _ A).trans (sup_le (h j (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem eq_of_matrix_lem_640 {t : Matrix κ ι K} (ht : aux_sym_254 t (⊥ : M.Sub κ) = ⊥) (A : M.Sub ι) :
    aux_sym_6360 (M := M) (A.map t) = aux_sym_6360 A := by
  rw [eq_comm, eq_of_matrix_lem_354 t A, ht, inf_bot_eq, aux_eq_zero_lem_1398, add_zero]

theorem eq_of_matrix_det_lem_51 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) : aux_sym_254 t (⊥ : M.Sub ι) = ⊥ :=
  eq_of_matrix_lem_11 (Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht))

theorem eq_of_matrix_det_lem_26 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.map t).aux_sym_254 t = A := by
  rw [aux_eq_lem_126, eq_of_matrix_det_lem_51 ht, sup_bot_eq]

theorem eq_of_matrix_det_lem_10 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    A.aux_sym_254 t = A.map t⁻¹ :=
  (eq_of_matrix_lem_882 (Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht))
    (Matrix.mul_nonsing_inv t (isUnit_iff_ne_zero.2 ht)) A).symm

theorem eq_of_matrix_det_lem_43 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.aux_sym_254 t).map t = A := by
  rw [aux_eq_lem_36, eq_of_matrix_lem_8 (Matrix.mul_nonsing_inv t (isUnit_iff_ne_zero.2 ht)), top_inf_eq]

theorem eq_of_matrix_lem_145 {μ : Type} [Fintype μ] {J : Matrix μ κ K} {t : Matrix κ ι K}
    (ht : aux_sym_254 t (⊥ : M.Sub κ) = ⊥) (aux_sym_5952 : aux_sym_254 J (⊥ : M.Sub μ) = (⊤ : M.Sub ι).map t) (B : M.Sub κ) :
    aux_sym_6360 B = aux_sym_6360 (M := M) (B.map J) + aux_sym_6360 (M := M) (B.aux_sym_254 t) := by
  rw [eq_of_matrix_lem_354 J B, aux_sym_5952, inf_comm, ← aux_eq_lem_36, eq_of_matrix_lem_640 ht]

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] (f : ∀ j, τ j → ι)

def iInfDef_4 (A : ∀ j, M.Sub (τ j)) : M.Sub ι := ⨅ j, (A j).aux_sym_254 (aux_sym_10991 K (f j))

theorem aux_iff_lem_922 {A : ∀ j, M.Sub (τ j)} {x} : x ∈ (iInfDef_4 f A).1 ↔ ∀ j, x ∘ f j ∈ (A j).1 :=
  i_inf_iff_lem.trans (forall_congr' fun _ => aux_iff_lem_777)

theorem aux_eq_lem_5632 (A B : ∀ j, M.Sub (τ j)) :
    iInfDef_4 f A ⊓ iInfDef_4 f B = iInfDef_4 f fun j => A j ⊓ B j :=
  aux_eq_lem_16641 fun x => by simp only [aux_iff_lem_49, aux_iff_lem_922, forall_and]

theorem le_of_matrix_lem_88 {t : Matrix ι κ K} {B : M.Sub κ} {A : ∀ j, M.Sub (τ j)}
    (h : ∀ j, B.map (t.submatrix (f j) id) ≤ A j) : B.map t ≤ iInfDef_4 f A := by
  rintro _ ⟨x, hx, rfl⟩
  refine (aux_iff_lem_922 _).2 fun j => ?_
  convert h j ⟨x, hx, rfl⟩ using 1
  funext k; simp [aux_sym_9294]

variable {f} (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2)
include hf

omit [Fintype κ] in
theorem sum_eq_of_matrix_lem_18 (t : Matrix κ ι K) (x : ι → M.W) :
    aux_sym_47 M.W t x = ∑ j, aux_sym_47 M.W (t.submatrix id (f j)) (x ∘ f j) := by
  funext k; simp only [aux_sym_9294, Finset.sum_apply, Matrix.submatrix_apply, id, Function.comp_apply]
  rw [← (Equiv.ofBijective _ hf).sum_comp, Fintype.sum_sigma]
  rfl

theorem le_of_matrix_lem_168 {t : Matrix κ ι K} {A : ∀ j, M.Sub (τ j)} {B : M.Sub κ}
    (h : ∀ j, (A j).map (t.submatrix id (f j)) ≤ B) : (iInfDef_4 f A).map t ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [sum_eq_of_matrix_lem_18 hf]
  exact B.1.sum_mem fun j _ => h j ⟨x ∘ f j, (aux_iff_lem_922 _).1 hx j, rfl⟩

open Classical in
private theorem mem_of_finset_lem_78 (A : ∀ j, M.Sub (τ j)) (s : Finset J) {j : J} (hj : j ∉ s) :
    aux_sym_6360 (iInfDef_4 f fun i => if i ∈ insert j s then A i else ⊥) =
      aux_sym_6360 (A j) + aux_sym_6360 (iInfDef_4 f fun i => if i ∈ s then A i else ⊥) := by
  have inj : ∀ {a b : J} {k : τ a} {l : τ b}, f a k = f b l → a = b ∧ HEq k l := fun e =>
    Sigma.mk.inj_iff.1 (hf.1 e)
  have aux_sym_1626 : ∀ i, i ≠ j → (if i ∈ insert j s then A i else ⊥) = (if i ∈ s then A i else ⊥) :=
    fun i hij => by simp [Finset.mem_insert, hij]
  have aux_sym_6739 : (iInfDef_4 f fun i => if i ∈ insert j s then A i else ⊥).map (aux_sym_10991 K (f j)) = A j := by
    refine le_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [aux_eq_lem_8387]; simpa using (aux_iff_lem_922 _).1 hx j
    let x : ι → M.W := fun i => if h : ∃ k, f j k = i then y h.choose else 0
    have xj : x ∘ f j = y := funext fun k => by
      have h : ∃ k', f j k' = f j k := ⟨k, rfl⟩
      simpa [x, h] using congrArg y (eq_of_heq (inj h.choose_spec).2)
    have x0 : ∀ i, i ≠ j → x ∘ f i = 0 := fun i hij => funext fun k => by
      simp only [x, Function.comp_apply, Pi.zero_apply, dite_eq_right_iff]
      exact fun ⟨_, e⟩ => absurd (inj e).1.symm hij
    refine aux_iff_lem_1537.2 ⟨x, (aux_iff_lem_922 _).2 fun i => ?_, xj⟩
    rcases eq_or_ne i j with rfl | hij
    · simpa [xj] using hy
    · simp [x0 i hij]
  have aux_sym_5181 : (iInfDef_4 f fun i => if i ∈ insert j s then A i else ⊥) ⊓ aux_sym_254 (aux_sym_10991 K (f j)) ⊥ =
      iInfDef_4 f fun i => if i ∈ s then A i else ⊥ := by
    refine aux_eq_lem_16641 fun x => ?_
    simp only [aux_iff_lem_49, aux_iff_lem_922, aux_iff_lem_777, aux_sym_334]
    refine ⟨fun ⟨h, h0⟩ i => ?_, fun h => ⟨fun i => ?_, by simpa [hj] using h j⟩⟩ <;>
      rcases eq_or_ne i j with rfl | hij
    · simp [hj, h0]
    · exact aux_sym_1626 i hij ▸ h i
    · simp [show x ∘ f i = 0 by simpa [hj] using h i]
    · exact (aux_sym_1626 i hij).symm ▸ h i
  rw [eq_of_matrix_lem_354 (aux_sym_10991 K (f j)), aux_sym_6739, aux_sym_5181]

theorem sum_eq_lem_615 (A : ∀ j, M.Sub (τ j)) : aux_sym_6360 (iInfDef_4 f A) = ∑ j, aux_sym_6360 (A j) := by
  classical
  have key : ∀ s : Finset J, aux_sym_6360 (iInfDef_4 f fun i => if i ∈ s then A i else ⊥) = ∑ j ∈ s, aux_sym_6360 (A j) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      have h0 : (iInfDef_4 f fun i => if i ∈ (∅ : Finset J) then A i else ⊥) = ⊥ :=
        bot_unique fun x hx => aux_sym_334.2 <| funext fun i => by
          obtain ⟨⟨a, k⟩, rfl⟩ := hf.2 i
          simpa using congrFun ((aux_iff_lem_922 _).1 hx a) k
      rw [h0, aux_eq_zero_lem_1398, Finset.sum_empty]
    | insert j s hj ih => rw [mem_of_finset_lem_78 hf A s hj, ih, Finset.sum_insert hj]
  simpa using key Finset.univ
end Blocks

section Hom
variable {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
  (hφ : ∀ A : M.Sub Unit, aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_6360 A)
include hφ

theorem aux_eq_lem_8930 (A : M.Sub ι) : aux_sym_6360 (M := N) (φ.app ι A) = aux_sym_6360 A := by
  classical
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : Finset ι → M.Sub ι,
      ∀ s, Z s = (Finset.univ \ s).inf fun k => aux_sym_254 (aux_sym_10991 K fun _ : Unit => k) ⊥ := ⟨_, fun _ => rfl⟩
  have key : ∀ s, aux_sym_6360 (M := N) (φ.app ι (A ⊓ Z s)) = aux_sym_6360 (A ⊓ Z s) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      have h0 : Z ∅ = ⊥ := by
        rw [aux_sym_5944, Finset.sdiff_empty]
        exact bot_unique fun x hx => aux_sym_334.2 <| funext fun k =>
          congrFun (aux_sym_334.1 (aux_iff_lem_777.1 (iff_of_finset_lem_65.1 hx k (Finset.mem_univ k)))) ()
      rw [h0, inf_bot_eq, φ.aux_sym_7875, aux_eq_zero_lem_1398, aux_eq_zero_lem_1398]
    | insert i s hi ih =>
      have hs : Finset.univ \ s = insert i (Finset.univ \ insert i s) := by
        ext k; by_cases hk : k = i <;> simp [hk, hi]
      have hY : A ⊓ Z (insert i s) ⊓ aux_sym_254 (aux_sym_10991 K fun _ : Unit => i) ⊥ = A ⊓ Z s := by
        rw [aux_sym_5944 s, hs, Finset.inf_insert, ← aux_sym_5944, inf_comm (aux_sym_254 _ _) (Z _), inf_assoc]
      calc aux_sym_6360 (M := N) (φ.app ι (A ⊓ Z (insert i s)))
          = aux_sym_6360 (M := N) (φ.app Unit ((A ⊓ Z (insert i s)).map (aux_sym_10991 K fun _ : Unit => i))) +
              aux_sym_6360 (M := N) (φ.app ι (A ⊓ Z (insert i s) ⊓ aux_sym_254 (aux_sym_10991 K fun _ : Unit => i) ⊥)) := by
            rw [φ.aux_sym_2216, φ.aux_eq_lem_2067 (A ⊓ Z (insert i s)), φ.matrix_fld_24, φ.aux_sym_7875]; exact eq_of_matrix_lem_354 _ _
        _ = aux_sym_6360 (A ⊓ Z (insert i s)) := by rw [hφ, hY, ih, ← hY, ← eq_of_matrix_lem_354]
  simpa [aux_sym_5944] using key Finset.univ

theorem i_sup_eq_lem_71 {J : Type} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j : M.Sub ι) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  aux_sym_3844.AuxNs2400.i_sup_eq_lem_71 (fun _ _ B => aux_eq_lem_8930 φ hφ B) A
end Hom

end AuxNs777
end aux_sym_10033
end aux_sym_4249
