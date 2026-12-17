module

public import Proofs.Measure.MeasureMatrixTendstoDefs
public import Proofs.Measure.MeasureMatrixFilterEq2
public import Proofs.Matrix.MatrixLinearMapRingHom11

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
  simpa only [Sub.aux_lem_78, aux_lem_27450] using M.rel_map 1 A B

theorem aux_eq_lem_146 {A B B' : M.toAuxStruct26.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.fld_2898, h, M.fld_2898]

theorem aux_le_lem_5168 {A A' : M.toAuxStruct26.Sub ι} (h : A ≤ A') (B : M.toAuxStruct26.Sub ι) : M.rel A B ≤ M.rel A' B :=
  calc M.rel A B = M.rel A (A' ⊓ B) := aux_eq_lem_146 M (by rw [← inf_assoc, inf_eq_left.2 h])
    _ = M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := (aux_eq_lem_15046 M _ _).symm
    _ ≤ M.rel A' (A ⊔ A' ⊓ B) + M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := le_add_self
    _ = M.rel A' (A' ⊓ B) := (M.rel_add le_sup_right (sup_le h inf_le_left)).symm
    _ = M.rel A' B := M.fld_2898 _ _

theorem aux_le_lem_9646 (A : M.toAuxStruct26.Sub ι) {B B' : M.toAuxStruct26.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  rw [← M.fld_2898 A B, ← M.fld_2898 A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem aux_lem_178 {A A' B B' : M.toAuxStruct26.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (aux_le_lem_5168 M hA B).trans (aux_le_lem_9646 M A' hB)

theorem aux_le_lem_7259 (A B C : M.toAuxStruct26.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C :=
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := aux_le_lem_9646 M A inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.fld_2898, M.fld_2898]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (aux_le_lem_5168 M inf_le_right C)

theorem aux_le_lem_8682 (A B C : M.toAuxStruct26.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B :=
  (aux_eq_lem_146 M (B' := B) (by rw [← inf_inf_distrib_right, inf_right_comm])).trans_le (aux_le_lem_5168 M inf_le_left B)

theorem aux_le_lem_7067 (A B C : M.toAuxStruct26.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B :=
  (aux_le_lem_5168 M (sup_le_sup_left le_sup_right A) _).trans
    ((aux_eq_lem_15046 M A (B ⊔ C)).trans_le (aux_le_lem_9646 M A le_sup_left))

theorem aux_le_lem_1911 (A A' B B' : M.toAuxStruct26.Sub ι) : M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (aux_le_lem_7259 M _ (A' ⊔ B) _).trans (add_le_add (aux_le_lem_7067 M _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact aux_le_lem_7067 M _ _ _

theorem aux_le_lem_10618 (A A' B B' : M.toAuxStruct26.Sub ι) : M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (aux_le_lem_7259 M _ (A' ⊓ B) _).trans (add_le_add (aux_le_lem_8682 M _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact aux_le_lem_8682 M _ _ _

theorem eq_of_matrix_lem_12 (t : Matrix κ ι R) (A : M.toAuxStruct26.Sub ι) (B : M.toAuxStruct26.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.aux_sym_254 t) := by rw [← M.rel_map, aux_eq_lem_15046]

theorem aux_le_lem_1306 (t : Matrix κ ι R) (A B : M.toAuxStruct26.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  (eq_of_matrix_lem_12 M t A _).trans_le (aux_le_lem_9646 M A (le_of_matrix_lem_7 t B))

theorem le_of_matrix_lem_122 (t : Matrix κ ι R) (A B : M.toAuxStruct26.Sub κ) : M.rel (A.aux_sym_254 t) (B.aux_sym_254 t) ≤ M.rel A B :=
  (eq_of_matrix_lem_12 M t _ B).ge.trans (aux_le_lem_5168 M (le_of_matrix_lem_3 t A) B)

theorem aux_eq_lem_9294 (e : κ ≃ ι) (A B : M.toAuxStruct26.Sub κ) :
    M.rel (A.aux_sym_254 (aux_sym_10991 R e)) (B.aux_sym_254 (aux_sym_10991 R e)) = M.rel A B := by
  have top : (⊤ : M.toAuxStruct26.Sub ι).map (aux_sym_10991 R e) = ⊤ :=
    top_unique fun y _ => aux_iff_lem_1537.2 ⟨y ∘ e.symm, trivial, funext fun k => by simp⟩
  rw [← eq_of_matrix_lem_12, aux_eq_lem_36, top, top_inf_eq]

theorem aux_eq_lem_8690 {J : Type} [Fintype J] {N : AuxStruct26.{u} R} (C : J → N.Sub ι) (j : J) :
    (Sub.aux_decl_151 C).map (aux_sym_10991 R fun i => (i, j)) = C j := by
  classical
  refine Sub.ext fun y => aux_iff_lem_1537.trans ⟨fun ⟨x, hx, e⟩ => e ▸ aux_sym_46.1 hx j, fun hy => ?_⟩
  refine ⟨fun p => if p.2 = j then y p.1 else 0, aux_sym_46.2 fun j' => ?_, funext fun i => by simp⟩
  by_cases h : j' = j
  · simpa [h] using hy
  · simp only [h, ite_false]
    exact (C j').1.zero_mem

theorem iff_of_finset_lem_44 {J : Type} [Fintype J] [DecidableEq J] {N : AuxStruct26.{u} R} {A B : J → N.Sub ι} {s : Finset J}
    {x} : x ∈ (Sub.aux_decl_151 fun j => if j ∈ s then A j ⊓ B j else A j).1 ↔
      x ∈ (Sub.aux_decl_151 A).1 ∧ ∀ j ∈ s, (fun i => x (i, j)) ∈ (B j).1 := by
  rw [aux_sym_46, aux_sym_46, ← forall_and]
  refine forall_congr' fun j => ?_
  by_cases h : j ∈ s <;> simp [h]

theorem sum_of_finset_lem_5 {J : Type} [Fintype J] [DecidableEq J] (A B : J → M.toAuxStruct26.Sub ι) (s : Finset J) :
    M.rel (Sub.aux_decl_151 A) (Sub.aux_decl_151 fun j => if j ∈ s then A j ⊓ B j else A j) = ∑ j ∈ s, M.rel (A j) (B j) := by
  induction s using Finset.induction_on with
  | empty => simpa using aux_eq_zero_lem_1373 M _
  | insert j s hj ih =>
    have cut : (Sub.aux_decl_151 fun k => if k ∈ insert j s then A k ⊓ B k else A k) =
        (Sub.aux_decl_151 fun k => if k ∈ s then A k ⊓ B k else A k) ⊓ (B j).aux_sym_254 (aux_sym_10991 R fun i => (i, j)) :=
      Sub.ext fun x => by
        rw [aux_iff_lem_49, iff_of_finset_lem_44, iff_of_finset_lem_44, Finset.forall_mem_insert, aux_iff_lem_777]
        exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    have le : (Sub.aux_decl_151 fun k => if k ∈ s then A k ⊓ B k else A k) ≤ Sub.aux_decl_151 A :=
      fun x hx => (iff_of_finset_lem_44.1 hx).1
    rw [cut, M.rel_add inf_le_left le, ih, M.fld_2898, ← eq_of_matrix_lem_12, aux_eq_lem_8690, Finset.sum_insert hj, add_comm]
    simp [hj]

theorem sum_eq_lem_805 {J : Type} [Fintype J] (A B : J → M.toAuxStruct26.Sub ι) :
    M.rel (Sub.aux_decl_151 A) (Sub.aux_decl_151 B) = ∑ j, M.rel (A j) (B j) := by
  classical
  rw [← sum_of_finset_lem_5, ← M.fld_2898, ← aux_eq_lem_2226]
  simp

theorem card_eq_lem_75 (A B : M.toAuxStruct26.Sub κ) : M.rel (A.aux_sym_6674 ι) (B.aux_sym_6674 ι) = Fintype.card ι * M.rel A B := by
  refine (aux_eq_lem_9294 M (Equiv.prodComm κ ι) _ _).trans ?_
  rw [sum_eq_lem_805, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem card_eq_lem_105 (ι : Type) [Fintype ι] (U V : M.toAuxStruct26.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have pow : ∀ X : M.toAuxStruct26.Sub Unit, X.pow ι = (Sub.aux_decl_151 fun _ : ι => X).aux_sym_254 (aux_sym_10991 R (Equiv.uniqueProd ι Unit)) :=
    fun X => Sub.ext fun x => by rw [aux_lem_614, aux_iff_lem_777, aux_sym_46]; rfl
  rw [pow, pow, aux_eq_lem_9294, sum_eq_lem_805, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem aux_eq_lem_10526 (A : M.toAuxStruct26.Sub ι) (B : M.toAuxStruct26.Sub κ) : M.rel (A.aux_sym_6126 B) ⊥ = M.rel A ⊥ + M.rel B ⊥ := by
  have left : (A.aux_sym_6126 B).map (aux_sym_10991 R Sum.inl) = A := Sub.ext fun y => aux_iff_lem_1537.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, B.1.zero_mem⟩, rfl⟩⟩
  have right : ((⊥ : M.toAuxStruct26.Sub ι).aux_sym_6126 B).map (aux_sym_10991 R Sum.inr) = B := Sub.ext fun y => aux_iff_lem_1537.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨(⊥ : M.toAuxStruct26.Sub ι).1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.aux_sym_6126 B) ((⊥ : M.toAuxStruct26.Sub ι).aux_sym_6126 B) = M.rel A ⊥ := by
    conv_rhs => rw [← left, eq_of_matrix_lem_12]
    refine aux_eq_lem_146 M ?_
    simp only [aux_eq_lem_12568]
    ac_rfl
  have h₂ : M.rel ((⊥ : M.toAuxStruct26.Sub ι).aux_sym_6126 B) ⊥ = M.rel B ⊥ := by
    conv_rhs => rw [← right, eq_of_matrix_lem_12]
    refine aux_eq_lem_146 M ?_
    rw [← aux_eq_lem_2298, aux_eq_lem_6102]
    simp only [aux_eq_lem_12568, inf_idem, eq_of_matrix_lem_9, inf_assoc]
  rw [M.rel_add bot_le (aux_le_lem_2000 bot_le le_rfl), h₁, h₂]

theorem eq_of_linear_map_comap_lem {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.toAuxStruct26.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i)) {A B' : M.toAuxStruct26.Sub ι}
    {A' B : M.toAuxStruct26.Sub κ} (hA : A'.1 = A.1.map g) (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  let G := Γ ⊓ A.aux_sym_254 (aux_sym_10991 R Sum.inl)
  have hG : ∀ x, x ∈ G.1 ↔ (x ∘ .inr = g (x ∘ .inl)) ∧ x ∘ .inl ∈ A.1 := fun x => and_congr (hΓ x) aux_iff_lem_777
  have left : G.map (aux_sym_10991 R Sum.inl) = A := Sub.ext fun y => aux_iff_lem_1537.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y (g y), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right : G.map (aux_sym_10991 R Sum.inr) = A' := Sub.ext fun y => by
    rw [aux_iff_lem_1537, hA]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, ((hG x).1 hx).1.symm.trans e⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨e.symm, hz⟩, rfl⟩⟩
  rw [← left, ← right, eq_of_matrix_lem_12, eq_of_matrix_lem_12]
  refine aux_eq_lem_146 M (Sub.ext fun x => and_congr_right fun hx => ?_)
  refine aux_iff_lem_777.trans (Iff.trans ?_ aux_iff_lem_777.symm)
  rw [hB, ((hG x).1 hx).1, Submodule.mem_comap]

theorem eq_of_matrix_lem_843 (t : Matrix κ ι M.toAuxStruct26.subalgebraDef_25) (A : M.toAuxStruct26.Sub ι) (B : M.toAuxStruct26.Sub κ) :
    M.rel (A.matrixDef_198 t) B = M.rel A (B.matrixComapDef t) := by
  obtain ⟨Γ, hΓ, mem⟩ := iff_of_matrix_lem_16 t
  exact eq_of_linear_map_comap_lem M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

theorem aux_eq_lem_9466 (f : M.toAuxStruct26.subalgebraDef_25) (A B : M.toAuxStruct26.Sub ι) :
    M.rel (A.linearMapDef_4 f) B = M.rel A (B.linearMapComapDef_2 f) := by
  classical
  obtain ⟨Γ, hΓ, mem⟩ := iff_of_matrix_lem_16 (Matrix.diagonal fun _ : ι => f)
  have diag : matrixLinearMapSumDef_5 (Matrix.diagonal fun _ : ι => f) = LinearMap.compLeft f.1 ι :=
    LinearMap.ext fun x => funext fun k => by
      rw [sum_eq_of_matrix_lem_36, Finset.sum_eq_single k (fun i _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp)]
      simp
  rw [diag] at mem
  exact eq_of_linear_map_comap_lem M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

end aux_sym_4249.AuxNs2399
