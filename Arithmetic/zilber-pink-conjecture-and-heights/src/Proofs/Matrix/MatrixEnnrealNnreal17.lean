module

public import Proofs.Measure.MeasureFilterEnnrealEq11
public import Proofs.Matrix.MatrixEnnrealEqZero2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs1697
universe u
open AuxStruct26 AuxStruct26.Sub
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι ι' κ J : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]

open Classical in
abbrev aux_sym_2441 (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)

omit [Fintype ι'] in
theorem eq_of_matrix_lem_499 (t : Matrix ι' ι R) (x : ι × κ → M.W) :
    aux_sym_47 M.W (aux_sym_2441 κ t) x = fun p => aux_sym_47 M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  funext p
  simp [aux_sym_9294, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_ite_eq]

theorem eq_of_matrix_lem_314 (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (Sub.aux_decl_151 Y).map (aux_sym_2441 J t) = Sub.aux_decl_151 fun j => (Y j).map t := by
  ext x
  simp only [aux_sym_206, aux_sym_46, eq_of_matrix_lem_499]
  refine ⟨fun ⟨y, hy, e⟩ j => ⟨_, hy j, e ▸ rfl⟩, fun h => ?_⟩
  choose y hy hyx using h
  exact ⟨fun p => y p.2 p.1, hy, funext fun p => congrFun (hyx p.2) p.1⟩

theorem eq_of_matrix_lem_93 (t : Matrix ι' ι R) (Y : J → M.Sub ι') :
    (Sub.aux_decl_151 Y).aux_sym_254 (aux_sym_2441 J t) = Sub.aux_decl_151 fun j => (Y j).aux_sym_254 t := by
  ext x
  simp only [iff_of_matrix_lem, aux_sym_46, eq_of_matrix_lem_499]

theorem aux_le_lem_9686 {A B : M.Sub κ} (h : B ≤ A) : B.aux_sym_6674 ι ≤ A.aux_sym_6674 ι :=
  Sub.aux_lem_427 _ (Sub.aux_le_lem_84 fun _ => h)

theorem aux_eq_lem_568 (U : M.Sub Unit) : U.pow (ι ⊕ κ) = (U.pow ι).aux_sym_6126 (U.pow κ) := by
  ext x
  simp only [aux_lem_614, aux_iff_lem_1132, Sum.forall]

omit [Fintype ι] in
theorem aux_eq_lem_3977 [DecidableEq ι] (e : ι ≃ κ) : aux_sym_10991 R e * aux_sym_10991 R e.symm = 1 := by
  rw [aux_eq_lem_16193, Equiv.symm_comp_self, aux_eq_lem_6557]

theorem aux_eq_lem_9688 (e : ι ≃ κ) (A : M.Sub ι) : A.aux_sym_254 (aux_sym_10991 R e) = A.map (aux_sym_10991 R e.symm) := by
  classical
  exact (Sub.eq_of_matrix_lem_882 (by simpa using aux_eq_lem_3977 (R := R) e.symm) (aux_eq_lem_3977 e) A).symm

theorem aux_eq_lem_3247 (e : ι ≃ κ) (A : M.Sub ι) :
    (A.aux_sym_254 (aux_sym_10991 R e)).aux_sym_254 (aux_sym_10991 R e.symm) = A := by
  classical
  simp [Sub.aux_eq_lem_255, aux_eq_lem_3977]

theorem aux_iff_lem_483 (e : ι ≃ κ) {A B : M.Sub ι} : A.aux_sym_254 (aux_sym_10991 R e) ≤ B.aux_sym_254 (aux_sym_10991 R e) ↔ A ≤ B :=
  ⟨fun h => by simpa [aux_eq_lem_3247] using Sub.aux_lem_427 (aux_sym_10991 R e.symm) h, Sub.aux_lem_427 _⟩

def aux_sym_9758 (e : ι ≃ κ) : M.Sub ι ≃o M.Sub κ where
  toFun A := A.aux_sym_254 (aux_sym_10991 R e)
  invFun B := B.aux_sym_254 (aux_sym_10991 R e.symm)
  left_inv := fun A => aux_eq_lem_3247 e A
  right_inv := fun B => by simpa using aux_eq_lem_3247 e.symm B
  map_rel_iff' := aux_iff_lem_483 e

theorem aux_iff_lem_1078 {e : ι ≃ κ} {A : M.Sub ι} {x} : x ∈ (aux_sym_9758 e A).1 ↔ (fun i => x (e i)) ∈ A.1 :=
  Sub.aux_iff_lem_777
theorem aux_iff_lem_1367 {e : ι ≃ κ} {A : M.Sub κ} {x} :
    x ∈ ((aux_sym_9758 e).symm A).1 ↔ (fun i => x (e.symm i)) ∈ A.1 :=
  Sub.aux_iff_lem_777

theorem aux_eq_lem_3599 (N : AuxStruct318.{u} R) (e : ι ≃ κ) (A B : N.toAuxStruct26.Sub ι) :
    N.rel (aux_sym_9758 e A) (aux_sym_9758 e B) = N.rel A B := by
  classical
  simpa [aux_sym_9758, aux_eq_lem_9688] using N.of_matrix_lem_44 (aux_eq_lem_3977 e) A B

def up (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub (ι × Unit) := aux_sym_9758 (Equiv.prodPUnit ι).symm
theorem aux_lem_25174 {A : M.Sub ι} {x} : x ∈ (up ι A).1 ↔ (fun i => x (i, ())) ∈ A.1 := aux_iff_lem_1078
theorem aux_eq_lem_9891 (A : M.Sub ι) : up ι A = Sub.aux_decl_151 fun _ : Unit => A := by
  ext x
  rw [aux_lem_25174, aux_sym_46]
  exact ⟨fun h _ => h, fun h => h ()⟩
theorem aux_lem_23716 (U : M.Sub Unit) : up ι (U.pow ι) = U.aux_sym_6674 ι := by
  ext x
  rw [aux_lem_25174, aux_lem_614, Sub.aux_iff_lem_1206]
theorem aux_eq_lem_6579 (t : Matrix ι' ι R) (A : M.Sub ι) :
    up ι' (A.map t) = (up ι A).map (aux_sym_2441 Unit t) := by
  rw [aux_eq_lem_9891, aux_eq_lem_9891, eq_of_matrix_lem_314]
theorem eq_of_matrix_lem_613 (t : Matrix ι' ι R) (A : M.Sub ι') :
    up ι (A.aux_sym_254 t) = (up ι' A).aux_sym_254 (aux_sym_2441 Unit t) := by
  rw [aux_eq_lem_9891, aux_eq_lem_9891, eq_of_matrix_lem_93]
theorem aux_eq_lem_4026 (N : AuxStruct318.{u} R) (A B : N.toAuxStruct26.Sub ι) : N.rel (up ι A) (up ι B) = N.rel A B :=
  aux_eq_lem_3599 N _ A B

def aux_sym_7739 (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  aux_sym_9758 ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) (Sub.aux_decl_151 Y)
theorem aux_iff_lem_1243 {Y : J → M.Sub ι} {x} : x ∈ (aux_sym_7739 Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  aux_iff_lem_1078.trans aux_sym_46
theorem aux_le_lem_9841 {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : aux_sym_7739 Y ≤ aux_sym_7739 Z :=
  (aux_sym_9758 _).monotone (Sub.aux_le_lem_84 h)
theorem aux_eq_lem_8703 (U : J → M.Sub Unit) : (aux_sym_7739 fun j => (U j).pow ι) = (Sub.aux_decl_151 U).aux_sym_6674 ι := by
  ext x
  simp only [aux_iff_lem_1243, Sub.aux_iff_lem_1206, aux_lem_614, aux_sym_46]
  exact forall_comm
theorem sum_eq_lem_598 (N : AuxStruct318.{u} R) (Y Z : J → N.toAuxStruct26.Sub ι) :
    N.rel (aux_sym_7739 Y) (aux_sym_7739 Z) = ∑ j, N.rel (Y j) (Z j) := by
  rw [aux_sym_7739, aux_sym_7739, aux_eq_lem_3599, AuxStruct318.sum_eq_lem_805]
theorem le_of_matrix_lem_136 (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (aux_sym_7739 Y).map (aux_sym_2441 (Unit × J) t) ≤ aux_sym_7739 fun j => (Y j).map t := by
  refine Sub.aux_iff_lem_16.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := aux_sym_206.1 hy
  exact aux_iff_lem_1243.2 fun j => aux_sym_206.2 ⟨_, aux_iff_lem_1243.1 hx j, by rw [eq_of_matrix_lem_499]⟩

private theorem le_of_matrix_lem_94 (t : Matrix ι' ι R) (U : M.Sub Unit) : (U.pow ι).map t ≤ U.pow ι' := by
  refine Sub.aux_iff_lem_16.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := aux_sym_206.1 hy
  refine aux_lem_614.2 fun k => ?_
  have e : (fun _ : Unit => aux_sym_47 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [aux_sym_9294, Finset.sum_apply]
  exact e ▸ U.1.sum_mem fun i _ => U.1.smul_mem _ (aux_lem_614.1 hx i)

theorem le_of_matrix_lem_177 (t : Matrix ι' ι R) (S : M.Sub ι) (a b : M.Sub Unit) :
    (S ⊓ a.pow ι ⊔ b.pow ι).map t ≤ S.map t ⊓ a.pow ι' ⊔ b.pow ι' := by
  rw [Sub.of_matrix_lem_4]
  exact sup_le_sup
    (le_inf (aux_lem_91 _ inf_le_left) ((aux_lem_91 _ inf_le_right).trans (le_of_matrix_lem_94 t a)))
    (le_of_matrix_lem_94 t b)

theorem aux_lem_9808 (S : M.Sub ι) (T : M.Sub κ) (a b : M.Sub Unit) : S.aux_sym_6126 T ⊓ a.pow _ ⊔ b.pow _ =
    (S ⊓ a.pow ι ⊔ b.pow ι).aux_sym_6126 (T ⊓ a.pow κ ⊔ b.pow κ) := by
  rw [aux_eq_lem_568, aux_eq_lem_568, aux_eq_lem_6102, ← aux_eq_lem_4716]

theorem aux_eq_lem_2351 {N : aux_sym_3844.{u} R} (S : N.Sub ι) {a b : N.Sub ι} (h : b ≤ a) :
    (N.rel (S ⊓ a ⊔ b) b).toReal = aux_sym_3844.aux_sym_6360 (S ⊓ a) - aux_sym_3844.aux_sym_6360 (S ⊓ b) := by
  have e : S ⊓ a ⊓ b = S ⊓ a ⊓ (S ⊓ b) := by rw [inf_inf_inf_comm, inf_idem, inf_assoc]
  rw [AuxStruct318.aux_eq_lem_15046, AuxStruct318.aux_eq_lem_146 _ e, aux_sym_3844.aux_eq_lem_7888 (inf_le_inf_left _ h)]

section AuxNs4330
variable {A B : M.Sub κ} {hBA : B ≤ A}
theorem aux_le_lem_1679 (S : (AuxStruct26.aux_sym_273 A B hBA).Sub ι) : auxDef_1217 S ≤ A.aux_sym_6674 ι :=
  (aux_iff_lem_116.2 le_top).trans_eq aux_eq_lem_6665
theorem aux_le_lem_266 (S : (AuxStruct26.aux_sym_273 A B hBA).Sub ι) : B.aux_sym_6674 ι ≤ auxDef_1217 S :=
  aux_eq_lem_10900.symm.trans_le (aux_iff_lem_116.2 bot_le)
theorem aux_eq_lem_6594 {X : M.Sub (ι × κ)} (h₁ : B.aux_sym_6674 ι ≤ X) (h₂ : X ≤ A.aux_sym_6674 ι) :
    auxDef_1217 (auxDef_9107 hBA X) = X := by
  rw [aux_eq_lem_13440, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem aux_iff_lem_83 {S : (AuxStruct26.aux_sym_273 A B hBA).Sub ι} {T : (AuxStruct26.aux_sym_273 A B hBA).Sub ι'} {x} :
    x ∈ (auxDef_1217 (S.aux_sym_6126 T)).1 ↔
      (fun p => x (.inl p.1, p.2)) ∈ (auxDef_1217 S).1 ∧
        (fun p => x (.inr p.1, p.2)) ∈ (auxDef_1217 T).1 := by
  refine ⟨fun ⟨h, hS⟩ => ?_, fun ⟨⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩⟩ =>
    ⟨Sum.forall.2 ⟨h₁, h₂⟩, Sub.aux_iff_lem_1132.2 ⟨h₁', h₂'⟩⟩⟩
  have hS' := Sub.aux_iff_lem_1132.1 hS
  exact ⟨⟨fun i => h (.inl i), hS'.1⟩, ⟨fun i => h (.inr i), hS'.2⟩⟩
end AuxNs4330

theorem aux_eq_lem_2710 {a b : M.Sub Unit} (h : b ≤ a) (S : M.Sub ι) :
    auxDef_1217 (auxDef_9107 h (up ι S)) = up ι (S ⊓ a.pow ι ⊔ b.pow ι) := by
  rw [aux_eq_lem_13440, OrderIso.map_sup, OrderIso.map_inf, aux_lem_23716, aux_lem_23716]

end aux_sym_4249.AuxNs1697
