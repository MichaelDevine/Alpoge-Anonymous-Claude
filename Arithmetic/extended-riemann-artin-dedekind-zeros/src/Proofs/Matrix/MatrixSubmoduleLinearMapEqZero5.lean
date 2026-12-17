module

public import Proofs.Measure.MeasureMatrixTendstoDefs7
public import Proofs.Measure.MeasureMatrixFilterEq7
public import Proofs.Matrix.MatrixSubmoduleRingHom6

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs2399
universe u
open AuxStruct26 AuxStruct26.Sub

variable {R : Type} [CommRing R] (M : AuxStruct318.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_eq_zero_lem_1373 (A : M.toAuxStruct26.Sub ι) : M.rel A A = 0 := M.aux_sym_7315 le_rfl

theorem aux_eq_lem_15046 (A B : M.toAuxStruct26.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have h := M.rel_map (1 : Matrix ι ι R) A B
  rwa [Sub.aux_lem_78, Sub.aux_lem_27450] at h

theorem aux_eq_lem_146 {A B B' : M.toAuxStruct26.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.fld_2898 A B, h, M.fld_2898]

theorem aux_le_lem_5168 {A A' : M.toAuxStruct26.Sub ι} (h : A ≤ A') (B : M.toAuxStruct26.Sub ι) :
    M.rel A B ≤ M.rel A' B := by
  rw [← aux_eq_lem_15046 M A B, ← aux_eq_lem_15046 M A' B, M.rel_add le_sup_right (sup_le_sup_right h B)]
  exact le_add_self

theorem aux_le_lem_9646 (A : M.toAuxStruct26.Sub ι) {B B' : M.toAuxStruct26.Sub ι} (h : B ≤ B') :
    M.rel A B' ≤ M.rel A B := by
  rw [← M.fld_2898 A B, ← M.fld_2898 A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem aux_lem_178 {A A' B B' : M.toAuxStruct26.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) :
    M.rel A B ≤ M.rel A' B' :=
  (aux_le_lem_5168 M hA B).trans (aux_le_lem_9646 M A' hB)

theorem aux_le_lem_7259 (A B C : M.toAuxStruct26.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := by
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := aux_le_lem_9646 M A inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.fld_2898, M.fld_2898]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (aux_le_lem_5168 M inf_le_right C)

theorem aux_le_lem_8682 (A B C : M.toAuxStruct26.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := by
  rw [aux_eq_lem_146 M (by rw [← inf_inf_distrib_right, inf_right_comm] : A ⊓ C ⊓ (B ⊓ C) = A ⊓ C ⊓ B)]
  exact aux_le_lem_5168 M inf_le_left B

theorem aux_le_lem_7067 (A B C : M.toAuxStruct26.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := by
  calc _ ≤ M.rel (A ⊔ (B ⊔ C)) (B ⊔ C) := aux_le_lem_5168 M (sup_le_sup_left le_sup_right A) _
    _ = M.rel A (B ⊔ C) := aux_eq_lem_15046 M _ _
    _ ≤ M.rel A B := aux_le_lem_9646 M A le_sup_left

theorem aux_le_lem_1911 (A A' B B' : M.toAuxStruct26.Sub ι) :
    M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (aux_le_lem_7259 M _ (A' ⊔ B) _).trans (add_le_add (aux_le_lem_7067 M A A' B) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact aux_le_lem_7067 M B B' A'

theorem aux_le_lem_10618 (A A' B B' : M.toAuxStruct26.Sub ι) :
    M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (aux_le_lem_7259 M _ (A' ⊓ B) _).trans (add_le_add (aux_le_lem_8682 M A A' B) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact aux_le_lem_8682 M B B' A'

theorem eq_of_matrix_lem_12 (t : Matrix κ ι R) (A : M.toAuxStruct26.Sub ι) (B : M.toAuxStruct26.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.aux_sym_254 t) :=
  (aux_eq_lem_15046 M _ _).symm.trans (M.rel_map t A B)

theorem aux_le_lem_1306 (t : Matrix κ ι R) (A B : M.toAuxStruct26.Sub ι) :
    M.rel (A.map t) (B.map t) ≤ M.rel A B := by
  rw [eq_of_matrix_lem_12]
  exact aux_le_lem_9646 M A (Sub.le_of_matrix_lem_7 t B)

theorem le_of_matrix_lem_122 (t : Matrix κ ι R) (A B : M.toAuxStruct26.Sub κ) :
    M.rel (A.aux_sym_254 t) (B.aux_sym_254 t) ≤ M.rel A B := by
  rw [← eq_of_matrix_lem_12]
  exact aux_le_lem_5168 M (Sub.le_of_matrix_lem_3 t A) B

theorem aux_eq_lem_9294 (e : κ ≃ ι) (A B : M.toAuxStruct26.Sub κ) :
    M.rel (A.aux_sym_254 (aux_sym_10991 R e)) (B.aux_sym_254 (aux_sym_10991 R e)) = M.rel A B := by
  have key : ∀ C : M.toAuxStruct26.Sub κ, (C.aux_sym_254 (aux_sym_10991 R e)).aux_sym_254 (aux_sym_10991 R e.symm) = C := fun C => by
    ext x
    rw [Sub.aux_iff_lem_777, Sub.aux_iff_lem_777, Function.comp_assoc, e.symm_comp_self,
      Function.comp_id]
  refine le_antisymm (le_of_matrix_lem_122 M _ A B) ?_
  have h := le_of_matrix_lem_122 M (aux_sym_10991 R e.symm) (A.aux_sym_254 (aux_sym_10991 R e)) (B.aux_sym_254 (aux_sym_10991 R e))
  rwa [key, key] at h

theorem aux_eq_lem_8690 {J : Type} [Fintype J] {N : AuxStruct26.{u} R} (C : J → N.Sub ι) (j : J) :
    (Sub.aux_decl_151 C).map (aux_sym_10991 R fun i => (i, j)) = C j := by
  classical
  ext y
  rw [Sub.aux_iff_lem_1537]
  refine ⟨fun ⟨x, hx, e⟩ => e ▸ Sub.aux_sym_46.1 hx j, fun hy => ⟨fun p => if p.2 = j then y p.1 else 0,
    Sub.aux_sym_46.2 fun j' => ?_, by ext; simp⟩⟩
  by_cases h : j' = j
  · subst h
    simpa using hy
  · simp only [h, ↓reduceIte]
    exact (C j').1.zero_mem

theorem iff_of_finset_lem_44 {J : Type} [Fintype J] [DecidableEq J] {N : AuxStruct26.{u} R}
    {A B : J → N.Sub ι} {s : Finset J} {x} :
    x ∈ (Sub.aux_decl_151 fun j => if j ∈ s then A j ⊓ B j else A j).1 ↔
      x ∈ (Sub.aux_decl_151 A).1 ∧ ∀ j ∈ s, (fun i => x (i, j)) ∈ (B j).1 := by
  simp only [Sub.aux_sym_46, ← forall_and]
  refine forall_congr' fun j => ?_
  split_ifs with hs <;> simp [hs]

theorem sum_of_finset_lem_5 {J : Type} [Fintype J] [DecidableEq J] (A B : J → M.toAuxStruct26.Sub ι)
    (s : Finset J) :
    M.rel (Sub.aux_decl_151 A) (Sub.aux_decl_151 fun j => if j ∈ s then A j ⊓ B j else A j) =
      ∑ j ∈ s, M.rel (A j) (B j) := by
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_1373]
  | @insert a s ha ih =>
    set P : M.toAuxStruct26.Sub (ι × J) := Sub.aux_decl_151 fun j => if j ∈ s then A j ⊓ B j else A j with hP
    have h_step_26491 : (Sub.aux_decl_151 fun j => if j ∈ insert a s then A j ⊓ B j else A j) =
        P ⊓ (B a).aux_sym_254 (aux_sym_10991 R fun i => (i, a)) := by
      ext x
      rw [hP]
      simp only [Sub.aux_iff_lem_49, iff_of_finset_lem_44, Sub.aux_iff_lem_777, Finset.forall_mem_insert,
        Function.comp_def]
      tauto
    have h_step_13420 : P ≤ Sub.aux_decl_151 A := Sub.aux_le_lem_84 fun j => by split_ifs <;> simp
    have aux_sym_5060 : P.map (aux_sym_10991 R fun i => (i, a)) = A a := by
      rw [hP, aux_eq_lem_8690]
      simp [ha]
    rw [Finset.sum_insert ha, h_step_26491, M.rel_add inf_le_left h_step_13420, ih, M.fld_2898, ← eq_of_matrix_lem_12, aux_sym_5060,
      add_comm]

theorem sum_eq_lem_805 {J : Type} [Fintype J] (A B : J → M.toAuxStruct26.Sub ι) :
    M.rel (Sub.aux_decl_151 A) (Sub.aux_decl_151 B) = ∑ j, M.rel (A j) (B j) := by
  classical
  simpa [Sub.aux_eq_lem_2226, M.fld_2898] using sum_of_finset_lem_5 M A B Finset.univ

theorem card_eq_lem_75 (A B : M.toAuxStruct26.Sub κ) :
    M.rel (A.aux_sym_6674 ι) (B.aux_sym_6674 ι) = Fintype.card ι * M.rel A B := by
  refine (aux_eq_lem_9294 M (Equiv.prodComm κ ι) _ _).trans ((sum_eq_lem_805 M _ _).trans ?_)
  simp

theorem card_eq_lem_105 (ι : Type) [Fintype ι] (U V : M.toAuxStruct26.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have hp : ∀ X : M.toAuxStruct26.Sub Unit,
      X.pow ι = (Sub.aux_decl_151 fun _ : ι => X).aux_sym_254 (aux_sym_10991 R (Equiv.punitProd ι)) := fun X => by
    ext x
    simp [Sub.aux_sym_46, Sub.aux_lem_614]
  rw [hp, hp, aux_eq_lem_9294, sum_eq_lem_805]
  simp

private theorem aux_eq_lem_4932 {N : AuxStruct26.{u} R} (A : N.Sub ι) (B : N.Sub κ) :
    (A.aux_sym_6126 B).map (aux_sym_10991 R (Sum.inl : ι → ι ⊕ κ)) = A := by
  ext y
  rw [Sub.aux_iff_lem_1537]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ (Sub.aux_iff_lem_1132.1 hx).1,
    fun hy => ⟨Sum.elim y 0, Sub.aux_iff_lem_1132.2 ⟨hy, B.1.zero_mem⟩, rfl⟩⟩

private theorem aux_eq_lem_653 {N : AuxStruct26.{u} R} (A : N.Sub ι) (B : N.Sub κ) :
    (A.aux_sym_6126 B).map (aux_sym_10991 R (Sum.inr : κ → ι ⊕ κ)) = B := by
  ext y
  rw [Sub.aux_iff_lem_1537]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ (Sub.aux_iff_lem_1132.1 hx).2,
    fun hy => ⟨Sum.elim 0 y, Sub.aux_iff_lem_1132.2 ⟨A.1.zero_mem, hy⟩, rfl⟩⟩

private theorem aux_eq_lem_3845 {N : AuxStruct26.{u} R} :
    (⊥ : N.Sub ι).aux_sym_254 (aux_sym_10991 R (Sum.inl : ι → ι ⊕ κ)) = (⊥ : N.Sub ι).aux_sym_6126 (⊤ : N.Sub κ) := by
  rw [Sub.aux_eq_lem_12568, Sub.eq_of_matrix_lem_10, inf_top_eq]

private theorem aux_eq_lem_11548 {N : AuxStruct26.{u} R} :
    (⊥ : N.Sub κ).aux_sym_254 (aux_sym_10991 R (Sum.inr : κ → ι ⊕ κ)) = (⊤ : N.Sub ι).aux_sym_6126 (⊥ : N.Sub κ) := by
  rw [Sub.aux_eq_lem_12568, Sub.eq_of_matrix_lem_10, top_inf_eq]

theorem aux_eq_lem_10526 (A : M.toAuxStruct26.Sub ι) (B : M.toAuxStruct26.Sub κ) :
    M.rel (A.aux_sym_6126 B) ⊥ = M.rel A ⊥ + M.rel B ⊥ := by
  have h1 : M.rel (A.aux_sym_6126 B) ((⊥ : M.toAuxStruct26.Sub ι).aux_sym_6126 B) = M.rel A ⊥ := by
    rw [aux_eq_lem_146 M (B' := (⊥ : M.toAuxStruct26.Sub ι).aux_sym_254 (aux_sym_10991 R Sum.inl))
      (by rw [aux_eq_lem_3845, Sub.aux_eq_lem_6102, Sub.aux_eq_lem_6102]; simp), ← eq_of_matrix_lem_12, aux_eq_lem_4932]
  have h2 : M.rel ((⊥ : M.toAuxStruct26.Sub ι).aux_sym_6126 B) ⊥ = M.rel B ⊥ := by
    rw [aux_eq_lem_146 M (B' := (⊥ : M.toAuxStruct26.Sub κ).aux_sym_254 (aux_sym_10991 R Sum.inr))
      (by rw [aux_eq_lem_11548, Sub.aux_eq_lem_6102]; simp), ← eq_of_matrix_lem_12, aux_eq_lem_653]
  rw [M.rel_add bot_le (Sub.aux_le_lem_2000 bot_le le_rfl), h1, h2]

theorem eq_of_linear_map_comap_lem {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.toAuxStruct26.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i))
    {A B' : M.toAuxStruct26.Sub ι} {A' B : M.toAuxStruct26.Sub κ} (hA : A'.1 = A.1.map g)
    (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  obtain ⟨G, hG⟩ : ∃ G : M.toAuxStruct26.Sub (ι ⊕ κ),
      G = Γ ⊓ A.aux_sym_254 (aux_sym_10991 R (Sum.inl : ι → ι ⊕ κ)) := ⟨_, rfl⟩
  have h1 : A' = G.map (aux_sym_10991 R (Sum.inr : κ → ι ⊕ κ)) := by
    ext y
    rw [hA, Submodule.mem_map, Sub.aux_iff_lem_1537, hG]
    exact ⟨fun ⟨x, hx, e⟩ =>
        ⟨Sum.elim x (g x), Sub.aux_iff_lem_49.2 ⟨(hΓ _).2 rfl, Sub.aux_iff_lem_777.2 hx⟩, e⟩,
      fun ⟨z, hz, e⟩ => ⟨_, Sub.aux_iff_lem_777.1 (Sub.aux_iff_lem_49.1 hz).2,
        ((hΓ z).1 (Sub.aux_iff_lem_49.1 hz).1).symm.trans e⟩⟩
  have h2 : A = G.map (aux_sym_10991 R (Sum.inl : ι → ι ⊕ κ)) := by
    ext y
    rw [Sub.aux_iff_lem_1537, hG]
    exact ⟨fun hy => ⟨Sum.elim y (g y), Sub.aux_iff_lem_49.2 ⟨(hΓ _).2 rfl, Sub.aux_iff_lem_777.2 hy⟩, rfl⟩,
      fun ⟨z, hz, e⟩ => e ▸ Sub.aux_iff_lem_777.1 (Sub.aux_iff_lem_49.1 hz).2⟩
  have h3 : G ⊓ B'.aux_sym_254 (aux_sym_10991 R (Sum.inl : ι → ι ⊕ κ)) =
      G ⊓ B.aux_sym_254 (aux_sym_10991 R (Sum.inr : κ → ι ⊕ κ)) := by
    ext z
    rw [hG]
    simp only [Sub.aux_iff_lem_49, Sub.aux_iff_lem_777, hB, Submodule.mem_comap]
    exact and_congr_right fun h => by rw [show z ∘ Sum.inr = g (z ∘ Sum.inl) from (hΓ z).1 h.1]
  calc M.rel A' B = M.rel (G.map (aux_sym_10991 R (Sum.inr : κ → ι ⊕ κ))) B := by rw [h1]
    _ = M.rel G (B.aux_sym_254 (aux_sym_10991 R (Sum.inr : κ → ι ⊕ κ))) := eq_of_matrix_lem_12 M   _ _ _
    _ = M.rel G (B'.aux_sym_254 (aux_sym_10991 R (Sum.inl : ι → ι ⊕ κ))) := aux_eq_lem_146 M h3.symm
    _ = M.rel (G.map (aux_sym_10991 R (Sum.inl : ι → ι ⊕ κ))) B' := (eq_of_matrix_lem_12 M     _ _ _).symm
    _ = M.rel A B' := by rw [← h2]

theorem eq_of_matrix_lem_843 (t : Matrix κ ι M.toAuxStruct26.subalgebraDef_25) (A : M.toAuxStruct26.Sub ι) (B : M.toAuxStruct26.Sub κ) :
    M.rel (A.matrixDef_198 t) B = M.rel A (B.matrixComapDef t) := by
  obtain ⟨Γ, h_step_42656, hΓ⟩ := iff_of_matrix_lem_16 (M := M.toAuxStruct26) t
  exact eq_of_linear_map_comap_lem M (Γ := ⟨Γ, h_step_42656⟩) hΓ rfl rfl

private theorem matrix_linear_map_eq_lem_3 [DecidableEq ι] (f : M.toAuxStruct26.subalgebraDef_25) :
    matrixLinearMapSumDef_5 (Matrix.diagonal fun _ : ι => f) = LinearMap.compLeft f.1 ι := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [sum_eq_of_matrix_lem_36, Matrix.diagonal_apply, apply_ite, ite_apply]

theorem aux_eq_lem_9466 (f : M.toAuxStruct26.subalgebraDef_25) (A B : M.toAuxStruct26.Sub ι) :
    M.rel (A.linearMapDef_4 f) B = M.rel A (B.linearMapComapDef_2 f) := by
  classical
  obtain ⟨Γ, h_step_42656, hΓ⟩ := iff_of_matrix_lem_16 (M := M.toAuxStruct26) (Matrix.diagonal fun _ : ι => f)
  refine eq_of_linear_map_comap_lem M (Γ := ⟨Γ, h_step_42656⟩) (g := LinearMap.compLeft f.1 ι) (fun x => ?_) rfl rfl
  rw [← matrix_linear_map_eq_lem_3 M f]
  exact hΓ x

end aux_sym_4249.AuxNs2399
