module

public import Proofs.Measure.MeasureFilterEnnrealEq6
public import Proofs.Matrix.MatrixEnnrealEqZero

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs1697
universe u
open AuxStruct26 AuxStruct26.Sub
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]

open Classical in
abbrev aux_sym_2441 (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)

omit [Fintype ι'] in
theorem eq_of_matrix_lem_499 (t : Matrix ι' ι R) (x : ι × κ → M.W) :
    aux_sym_47 M.W (aux_sym_2441 κ t) x = fun p => aux_sym_47 M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  funext p
  simp [aux_sym_9294, Fintype.sum_prod_type, Matrix.one_apply]

theorem eq_of_matrix_lem_314 (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (Sub.aux_decl_151 Y).map (aux_sym_2441 J t) = Sub.aux_decl_151 fun j => (Y j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact aux_sym_46.2 fun j => ⟨_, aux_sym_46.1 hx j, by rw [eq_of_matrix_lem_499]⟩
  · choose x hx e using fun j => aux_sym_206.1 (aux_sym_46.1 hy j)
    refine ⟨fun p => x p.2 p.1, aux_sym_46.2 hx, ?_⟩
    rw [eq_of_matrix_lem_499]
    exact funext fun p => congrFun (e p.2) p.1

theorem eq_of_matrix_lem_93 (t : Matrix ι' ι R) (Y : J → M.Sub ι') :
    (Sub.aux_decl_151 Y).aux_sym_254 (aux_sym_2441 J t) = Sub.aux_decl_151 fun j => (Y j).aux_sym_254 t :=
  Sub.ext fun x => by simp only [iff_of_matrix_lem, aux_sym_46, eq_of_matrix_lem_499]

theorem aux_le_lem_9686 {A B : M.Sub κ} (h : B ≤ A) : B.aux_sym_6674 ι ≤ A.aux_sym_6674 ι :=
  fun _ hx => aux_iff_lem_1206.2 fun i => h (aux_iff_lem_1206.1 hx i)

theorem aux_eq_lem_568 (U : M.Sub Unit) : U.pow (ι ⊕ κ) = (U.pow ι).aux_sym_6126 (U.pow κ) :=
  Sub.ext fun x => by simp only [aux_lem_614, aux_iff_lem_1132, Sum.forall]

omit [Fintype ι] in
theorem aux_eq_lem_3977 [DecidableEq ι] (e : ι ≃ κ) : aux_sym_10991 R e * aux_sym_10991 R e.symm = 1 := by
  rw [aux_eq_lem_16193, e.symm_comp_self, aux_eq_lem_6557]

theorem aux_eq_lem_9688 (e : ι ≃ κ) (A : M.Sub ι) : A.aux_sym_254 (aux_sym_10991 R e) = A.map (aux_sym_10991 R e.symm) := by
  classical
  exact (eq_of_matrix_lem_882 (aux_eq_lem_3977 e.symm) (aux_eq_lem_3977 e) A).symm

theorem aux_eq_lem_3247 (e : ι ≃ κ) (A : M.Sub ι) : (A.aux_sym_254 (aux_sym_10991 R e)).aux_sym_254 (aux_sym_10991 R e.symm) = A := by
  classical rw [aux_eq_lem_255, aux_eq_lem_3977, aux_lem_27450]

theorem aux_iff_lem_483 (e : ι ≃ κ) {A B : M.Sub ι} : A.aux_sym_254 (aux_sym_10991 R e) ≤ B.aux_sym_254 (aux_sym_10991 R e) ↔ A ≤ B :=
  ⟨fun h => by simpa only [aux_eq_lem_3247] using aux_lem_427 (aux_sym_10991 R e.symm) h, aux_lem_427 _⟩

def aux_sym_9758 (e : ι ≃ κ) : M.Sub ι ≃o M.Sub κ where
  toFun A := A.aux_sym_254 (aux_sym_10991 R e)
  invFun B := B.aux_sym_254 (aux_sym_10991 R e.symm)
  left_inv := aux_eq_lem_3247 e
  right_inv := aux_eq_lem_3247 e.symm
  map_rel_iff' := aux_iff_lem_483 e

theorem aux_iff_lem_1078 {e : ι ≃ κ} {A : M.Sub ι} {x} : x ∈ (aux_sym_9758 e A).1 ↔ (fun i => x (e i)) ∈ A.1 := aux_iff_lem_777
theorem aux_iff_lem_1367 {e : ι ≃ κ} {A : M.Sub κ} {x} : x ∈ ((aux_sym_9758 e).symm A).1 ↔ (fun i => x (e.symm i)) ∈ A.1 :=
  aux_iff_lem_777

theorem aux_eq_lem_3599 (N : AuxStruct318.{u} R) (e : ι ≃ κ) (A B : N.toAuxStruct26.Sub ι) : N.rel (aux_sym_9758 e A) (aux_sym_9758 e B) = N.rel A B := by
  classical
  change N.rel (A.aux_sym_254 (aux_sym_10991 R e)) (B.aux_sym_254 (aux_sym_10991 R e)) = _
  rw [aux_eq_lem_9688, aux_eq_lem_9688, N.of_matrix_lem_44 (aux_eq_lem_3977 e)]

def up (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub (ι × Unit) := aux_sym_9758 (Equiv.prodPUnit ι).symm
theorem aux_lem_25174 {A : M.Sub ι} {x} : x ∈ (up ι A).1 ↔ (fun i => x (i, ())) ∈ A.1 := aux_iff_lem_1078
theorem aux_eq_lem_9891 (A : M.Sub ι) : up ι A = Sub.aux_decl_151 fun _ : Unit => A :=
  Sub.ext fun _ => aux_lem_25174.trans ⟨fun h => aux_sym_46.2 fun _ => h, fun h => aux_sym_46.1 h ()⟩
theorem aux_lem_23716 (U : M.Sub Unit) : up ι (U.pow ι) = U.aux_sym_6674 ι :=
  Sub.ext fun _ => aux_lem_25174.trans (aux_lem_614.trans aux_iff_lem_1206.symm)
theorem aux_eq_lem_6579 (t : Matrix ι' ι R) (A : M.Sub ι) : up ι' (A.map t) = (up ι A).map (aux_sym_2441 Unit t) := by
  rw [aux_eq_lem_9891, aux_eq_lem_9891, eq_of_matrix_lem_314]
theorem eq_of_matrix_lem_613 (t : Matrix ι' ι R) (A : M.Sub ι') : up ι (A.aux_sym_254 t) = (up ι' A).aux_sym_254 (aux_sym_2441 Unit t) := by
  rw [aux_eq_lem_9891, aux_eq_lem_9891, eq_of_matrix_lem_93]
theorem aux_eq_lem_4026 (N : AuxStruct318.{u} R) (A B : N.toAuxStruct26.Sub ι) : N.rel (up ι A) (up ι B) = N.rel A B := aux_eq_lem_3599 N _ A B

def aux_sym_7739 (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) := aux_sym_9758 ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) (Sub.aux_decl_151 Y)
theorem aux_iff_lem_1243 {Y : J → M.Sub ι} {x} : x ∈ (aux_sym_7739 Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 := aux_iff_lem_1078.trans aux_sym_46
theorem aux_le_lem_9841 {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : aux_sym_7739 Y ≤ aux_sym_7739 Z := (aux_sym_9758 _).monotone (aux_le_lem_84 h)
theorem aux_eq_lem_8703 (U : J → M.Sub Unit) : (aux_sym_7739 fun j => (U j).pow ι) = (Sub.aux_decl_151 U).aux_sym_6674 ι :=
  Sub.ext fun x => by
    simp only [aux_iff_lem_1243, aux_lem_614, aux_iff_lem_1206, aux_sym_46]
    exact forall_comm
theorem sum_eq_lem_598 (N : AuxStruct318.{u} R) (Y Z : J → N.toAuxStruct26.Sub ι) : N.rel (aux_sym_7739 Y) (aux_sym_7739 Z) = ∑ j, N.rel (Y j) (Z j) := by
  rw [aux_sym_7739, aux_sym_7739, aux_eq_lem_3599, N.sum_eq_lem_805]
theorem le_of_matrix_lem_136 (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (aux_sym_7739 Y).map (aux_sym_2441 (Unit × J) t) ≤ aux_sym_7739 fun j => (Y j).map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact aux_iff_lem_1243.2 fun j => ⟨_, aux_iff_lem_1243.1 hx j, by rw [eq_of_matrix_lem_499]⟩

theorem le_of_matrix_lem_177 (t : Matrix ι' ι R) (S : M.Sub ι) (a b : M.Sub Unit) :
    (S ⊓ a.pow ι ⊔ b.pow ι).map t ≤ S.map t ⊓ a.pow ι' ⊔ b.pow ι' := by
  rw [Sub.of_matrix_lem_4]
  exact sup_le_sup ((le_of_matrix_lem_2 t _ _).trans (inf_le_inf_left _ (le_of_matrix_lem_94 t a))) (le_of_matrix_lem_94 t b)

theorem aux_lem_9808 (S : M.Sub ι) (T : M.Sub κ) (a b : M.Sub Unit) : S.aux_sym_6126 T ⊓ a.pow _ ⊔ b.pow _ =
    (S ⊓ a.pow ι ⊔ b.pow ι).aux_sym_6126 (T ⊓ a.pow κ ⊔ b.pow κ) := by
  rw [aux_eq_lem_568, aux_eq_lem_568, aux_eq_lem_6102, aux_eq_lem_4716]

theorem aux_eq_lem_2351 {N : aux_sym_3844.{u} R} (S : N.Sub ι) {a b : N.Sub ι} (h : b ≤ a) :
    (N.rel (S ⊓ a ⊔ b) b).toReal = aux_sym_3844.aux_sym_6360 (S ⊓ a) - aux_sym_3844.aux_sym_6360 (S ⊓ b) := by
  rw [N.aux_eq_lem_15046, ← N.fld_2898, aux_sym_3844.aux_eq_lem_7888 inf_le_left, inf_assoc, inf_eq_right.2 h]

section AuxNs4330
variable {A B : M.Sub κ} {hBA : B ≤ A}
theorem aux_le_lem_1679 (S : (AuxStruct26.aux_sym_273 A B hBA).Sub ι) : auxDef_1217 S ≤ A.aux_sym_6674 ι := by
  rw [← aux_eq_lem_6665 (hBA := hBA)]; exact aux_iff_lem_116.2 le_top
theorem aux_le_lem_266 (S : (AuxStruct26.aux_sym_273 A B hBA).Sub ι) : B.aux_sym_6674 ι ≤ auxDef_1217 S := by
  rw [← aux_eq_lem_10900 (hBA := hBA)]; exact aux_iff_lem_116.2 bot_le
theorem aux_eq_lem_6594 {X : M.Sub (ι × κ)} (h₁ : B.aux_sym_6674 ι ≤ X) (h₂ : X ≤ A.aux_sym_6674 ι) :
    auxDef_1217 (auxDef_9107 hBA X) = X := by rw [aux_eq_lem_13440, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem aux_iff_lem_83 {S : (AuxStruct26.aux_sym_273 A B hBA).Sub ι} {T : (AuxStruct26.aux_sym_273 A B hBA).Sub ι'} {x} :
    x ∈ (auxDef_1217 (S.aux_sym_6126 T)).1 ↔
      (fun p => x (.inl p.1, p.2)) ∈ (auxDef_1217 S).1 ∧ (fun p => x (.inr p.1, p.2)) ∈ (auxDef_1217 T).1 :=
  ⟨fun ⟨h, l, r⟩ => ⟨⟨fun i => h (.inl i), l⟩, fun i => h (.inr i), r⟩,
    fun ⟨⟨h, l⟩, h', r⟩ => ⟨Sum.rec h h', l, r⟩⟩
end AuxNs4330

theorem aux_eq_lem_2710 {a b : M.Sub Unit} (h : b ≤ a) (S : M.Sub ι) :
    auxDef_1217 (auxDef_9107 h (up ι S)) = up ι (S ⊓ a.pow ι ⊔ b.pow ι) := by
  rw [aux_eq_lem_13440, OrderIso.map_sup, OrderIso.map_inf, aux_lem_23716, aux_lem_23716]

end aux_sym_4249.AuxNs1697
