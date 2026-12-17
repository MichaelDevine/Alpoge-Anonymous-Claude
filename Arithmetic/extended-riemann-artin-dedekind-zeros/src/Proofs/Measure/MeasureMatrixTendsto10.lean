module

public import Proofs.Measure.MeasureFilterEnnrealEq11
import Proofs.Matrix.MatrixTendstoFilter
import Proofs.Measure.MeasureIntegralFilterLe4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_3844
variable {R : Type} [CommRing R]
theorem of_nnreal_lem_51 (M : aux_sym_3844.{u} R) (c : ℝ≥0) : MatrixEnnrealNnrealStruct M.toAuxStruct26 fun A B => c * M.rel A B :=
  AuxNs1697.of_nnreal_lem_51 M.toAuxStruct318 c
theorem of_nnreal_lem_147 (M : aux_sym_3844.{u} R) (c : ℝ≥0) (hc : c ≠ 0) :
    AuxStruct279 (AuxStruct318.aux_decl_157 M.toAuxStruct26 (fun A B => c * M.rel A B) (of_nnreal_lem_51 M c)) :=
  AuxNs1697.of_nnreal_lem_147 M c hc _
def aux_decl_337 (M : aux_sym_3844.{u} R) (c : ℝ≥0) (hc : c ≠ 0) : aux_sym_3844.{u} R :=
  aux_sym_3844.aux_decl_157 (AuxStruct318.aux_decl_157 M.toAuxStruct26 (fun A B => c * M.rel A B) (of_nnreal_lem_51 M c))
    (of_nnreal_lem_147 M c hc)
theorem eq_of_nnreal_lem_407 (M : aux_sym_3844.{u} R) (c : ℝ≥0) (hc : c ≠ 0) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    aux_sym_6360 (M := M.aux_decl_337 c hc) S = c * aux_sym_6360 S :=
  ENNReal.toReal_mul.trans (congrArg (· * _) (ENNReal.coe_toReal c))
end aux_sym_3844

namespace AuxStruct328
variable {R : Type} [CommRing R] (M : AuxStruct328.{u} R) {κ : Type} [Fintype κ] (A B : M.toAuxStruct26.Sub κ)
  (hBA : B ≤ A)
theorem aux_lem_13928 : MatrixEnnrealNnrealStruct (AuxStruct26.aux_sym_273 A B hBA) fun S T =>
    M.rel (⟨AuxStruct26.submoduleComapDef_6 A B S.1, S.2⟩ : M.toAuxStruct26.Sub (_ × κ)) ⟨AuxStruct26.submoduleComapDef_6 A B T.1, T.2⟩ :=
  AuxNs1697.aux_lem_13928 M.toAuxStruct318 A B hBA
theorem aux_lem_29797 (h : M.rel A B ≠ ∞) : AuxStruct279 (AuxStruct318.aux_decl_157 (AuxStruct26.aux_sym_273 A B hBA) (fun S T =>
    M.rel (⟨AuxStruct26.submoduleComapDef_6 A B S.1, S.2⟩ : M.toAuxStruct26.Sub (_ × κ)) ⟨AuxStruct26.submoduleComapDef_6 A B T.1, T.2⟩)
    (aux_lem_13928 M A B hBA)) :=
  AuxNs1697.aux_lem_29797 M A B hBA h _
def aux_sym_273 (h : M.rel A B ≠ ∞) : aux_sym_3844.{u} R := aux_sym_3844.aux_decl_157 (AuxStruct318.aux_decl_157 (AuxStruct26.aux_sym_273 A B hBA) (fun S T =>
    M.rel (⟨AuxStruct26.submoduleComapDef_6 A B S.1, S.2⟩ : M.toAuxStruct26.Sub (_ × κ)) ⟨AuxStruct26.submoduleComapDef_6 A B T.1, T.2⟩)
    (aux_lem_13928 M A B hBA))
  (aux_lem_29797 M A B hBA h)
variable {M A B hBA} {h : M.rel A B ≠ ∞} {ι ι' : Type} [Fintype ι] [Fintype ι']
def lift (S : (M.aux_sym_273 A B hBA h).Sub ι) : M.toAuxStruct26.Sub (ι × κ) := AuxStruct26.auxDef_1217 (hBA := hBA) S
def aux_sym_81 (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (X : M.toAuxStruct26.Sub (ι × κ)) : (M.aux_sym_273 A B hBA h).Sub ι :=
  AuxStruct26.auxDef_9107 hBA X
theorem aux_eq_lem_7250 (S T : (M.aux_sym_273 A B hBA h).Sub ι) :
    (M.aux_sym_273 A B hBA h).rel S T = M.rel (lift S) (lift T) := rfl
theorem aux_lem_239 {S T : (M.aux_sym_273 A B hBA h).Sub ι} : lift S ≤ lift T ↔ S ≤ T := AuxStruct26.aux_iff_lem_116
theorem aux_injective_lem_7 : Function.Injective (lift : (M.aux_sym_273 A B hBA h).Sub ι → _) :=
  fun _ _ e => le_antisymm (aux_lem_239.1 e.le) (aux_lem_239.1 e.ge)
theorem aux_lem_275 (S T : (M.aux_sym_273 A B hBA h).Sub ι) : lift (S ⊓ T) = lift S ⊓ lift T :=
  AuxStruct26.aux_eq_lem_3938 S T
theorem aux_eq_lem_137 (S T : (M.aux_sym_273 A B hBA h).Sub ι) : lift (S ⊔ T) = lift S ⊔ lift T :=
  AuxStruct26.aux_eq_lem_7530 S T
theorem aux_lem_232 : lift (⊤ : (M.aux_sym_273 A B hBA h).Sub ι) = A.aux_sym_6674 ι := AuxStruct26.aux_eq_lem_6665
theorem aux_eq_lem_192 : lift (⊥ : (M.aux_sym_273 A B hBA h).Sub ι) = B.aux_sym_6674 ι := AuxStruct26.aux_eq_lem_10900
open Classical in
theorem aux_lem_116 (t : Matrix ι' ι R) (S : (M.aux_sym_273 A B hBA h).Sub ι) :
    lift (S.map t : (M.aux_sym_273 A B hBA h).Sub ι') =
    (lift S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.aux_sym_6674 ι' := AuxStruct26.matrix_lem_14 t S
open Classical in
theorem of_matrix_lem_263 (t : Matrix ι' ι R) (S : (M.aux_sym_273 A B hBA h).Sub ι') :
    lift (S.aux_sym_254 t : (M.aux_sym_273 A B hBA h).Sub ι) =
    (lift S).aux_sym_254 (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.aux_sym_6674 ι :=
  AuxStruct26.matrix_lem_146 t S
theorem aux_eq_lem_4415 (X : M.toAuxStruct26.Sub (ι × κ)) : lift (aux_sym_81 hBA h X) = X ⊓ A.aux_sym_6674 ι ⊔ B.aux_sym_6674 ι :=
  AuxStruct26.aux_eq_lem_13440 X
theorem aux_le_lem_9901 {X Y : M.toAuxStruct26.Sub (ι × κ)} (l : X ≤ Y) : aux_sym_81 hBA h X ≤ aux_sym_81 hBA h Y :=
  AuxStruct26.aux_le_lem_3995 l
theorem aux_eq_lem_4686 (S : (M.aux_sym_273 A B hBA h).Sub ι) : aux_sym_3844.aux_sym_6360 S = (M.rel (lift S) (B.aux_sym_6674 ι)).toReal :=
  congrArg (fun X => (M.rel (lift S) X).toReal) aux_eq_lem_192
end AuxStruct328

namespace aux_sym_3844
variable {R : Type} [CommRing R] (M : aux_sym_3844.{u} R)
structure AuxNs3039 where
  n : ℕ
  c : Fin (n + 1) → M.Sub Unit
  anti : Antitone c
  first : c 0 = ⊤
  last : c (Fin.last n) = ⊥
variable {M}
private theorem AuxNs3039.aux_le_lem_105 (C : M.AuxNs3039) (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc :=
  C.anti Fin.castSucc_lt_succ.le
theorem AuxNs3039.aux_le_lem_2759 (C : M.AuxNs3039) : (AuxStruct26.Sub.aux_decl_151 fun j : Fin C.n => C.c j.succ) ≤
    AuxStruct26.Sub.aux_decl_151 fun j : Fin C.n => C.c j.castSucc := AuxStruct26.Sub.aux_le_lem_84 C.aux_le_lem_105
def AuxNs3039.aux_sym_8744 (C : M.AuxNs3039) : aux_sym_3844.{u} R :=
  M.toAuxStruct328.aux_sym_273 (AuxStruct26.Sub.aux_decl_151 fun j : Fin C.n => C.c j.castSucc) (AuxStruct26.Sub.aux_decl_151 fun j : Fin C.n => C.c j.succ)
    C.aux_le_lem_2759 (aux_ne_lem_71 _ _)
private def AuxNs3039.aux_sym_5798 (C : M.AuxNs3039) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    M.Sub (ι × Unit × Fin C.n) :=
  AuxNs1697.aux_sym_7739 fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι
private theorem AuxNs3039.aux_le_lem_2512 (C : M.AuxNs3039) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    (AuxStruct26.Sub.aux_decl_151 fun j : Fin C.n => C.c j.succ).aux_sym_6674 ι ≤ C.aux_sym_5798 S := by
  rw [← AuxNs1697.aux_eq_lem_8703]
  exact AuxNs1697.aux_le_lem_9841 fun j => le_sup_right
private theorem AuxNs3039.aux_le_lem_329 (C : M.AuxNs3039) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    C.aux_sym_5798 S ≤ (AuxStruct26.Sub.aux_decl_151 fun j : Fin C.n => C.c j.castSucc).aux_sym_6674 ι := by
  rw [← AuxNs1697.aux_eq_lem_8703]
  exact AuxNs1697.aux_le_lem_9841 fun j => sup_le inf_le_right (AuxStruct26.Sub.aux_lem_22845 (C.aux_le_lem_105 j))
private theorem AuxNs3039.aux_eq_lem_2904 (C : M.AuxNs3039) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    AuxStruct328.lift (AuxStruct328.aux_sym_81 C.aux_le_lem_2759 (aux_ne_lem_71 _ _) (C.aux_sym_5798 S)) = C.aux_sym_5798 S :=
  AuxNs1697.aux_eq_lem_6594 (C.aux_le_lem_2512 S) (C.aux_le_lem_329 S)
private theorem AuxNs3039.aux_eq_lem_13534 (C : M.AuxNs3039) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    (M.rel (C.aux_sym_5798 S) ((AuxStruct26.Sub.aux_decl_151 fun j : Fin C.n => C.c j.succ).aux_sym_6674 ι)).toReal = aux_sym_6360 S := by
  rw [AuxNs3039.aux_sym_5798, ← AuxNs1697.aux_eq_lem_8703, AuxNs1697.sum_eq_lem_598,
    ENNReal.toReal_sum fun j _ => aux_ne_lem_71 _ _]
  rw [Finset.sum_congr rfl fun j _ =>
    AuxNs1697.aux_eq_lem_2351 S (AuxStruct26.Sub.aux_lem_22845 (C.aux_le_lem_105 j)), Finset.sum_sub_distrib]
  have := Fin.sum_univ_succ fun k => aux_sym_6360 (S ⊓ (C.c k).pow ι)
  have := Fin.sum_univ_castSucc fun k => aux_sym_6360 (S ⊓ (C.c k).pow ι)
  simp [C.first, C.last, aux_eq_zero_lem_1398] at *
  linarith
theorem AuxNs3039.aux_iff_lem_1051 (C : M.AuxNs3039) (ι : Type) [Fintype ι] : ∃ f : M.Sub ι →o C.aux_sym_8744.Sub ι,
    (∀ S, val (f S) = val S) ∧ f ⊤ = ⊤ ∧ ∀ S (x : ι × Unit × Fin C.n → M.W),
      x ∈ AuxStruct26.submoduleComapDef_6 _ _ (f S).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
        (S ⊓ AuxStruct26.Sub.pow ι (C.c j.castSucc) ⊔ AuxStruct26.Sub.pow ι (C.c j.succ)).1 := by
  refine ⟨⟨fun S => AuxStruct328.aux_sym_81 (M := M.toAuxStruct328) C.aux_le_lem_2759 (aux_ne_lem_71 _ _) (C.aux_sym_5798 S), fun S T l =>
    AuxStruct328.aux_le_lem_9901 (AuxNs1697.aux_le_lem_9841 fun j => sup_le_sup_right (inf_le_inf_right _ l) _)⟩,
    fun S => ?_, ?_, fun S x => ?_⟩
  · erw [aux_eq_lem_4150, aux_eq_lem_4150, AuxStruct328.aux_eq_lem_4686, C.aux_eq_lem_2904, C.aux_eq_lem_13534]
  · apply AuxStruct328.aux_injective_lem_7
    erw [C.aux_eq_lem_2904, AuxStruct328.aux_lem_232, AuxNs3039.aux_sym_5798, ← AuxNs1697.aux_eq_lem_8703]
    simp [AuxStruct26.Sub.aux_lem_22845, C.aux_le_lem_105]
  · exact (Iff.of_eq (congrArg (x ∈ ·.1) (C.aux_eq_lem_2904 S))).trans AuxNs1697.aux_iff_lem_1243
def AuxNs3039.auxDef_13070 (C : M.AuxNs3039) (ι : Type) [Fintype ι] : M.Sub ι →o C.aux_sym_8744.Sub ι :=
  (C.aux_iff_lem_1051 ι).choose
def AuxNs3039.aux_decl_612 (C : M.AuxNs3039) (x : M.F) : C.aux_sym_8744.F :=
  aux_sym_6440.aux_decl_211 (C.auxDef_13070 Unit) (C.aux_iff_lem_1051 Unit).choose_spec.1
    (C.aux_iff_lem_1051 Unit).choose_spec.2.1 x
theorem AuxNs3039.aux_iff_lem_1035 (C : M.AuxNs3039) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit × Fin C.n → M.W) :
    x ∈ (AuxStruct328.lift (C.auxDef_13070 ι S)).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
      (S ⊓ AuxStruct26.Sub.pow ι (C.c j.castSucc) ⊔ AuxStruct26.Sub.pow ι (C.c j.succ)).1 :=
  (C.aux_iff_lem_1051 ι).choose_spec.2.2 S x
private theorem AuxNs3039.aux_eq_lem_11906 (C : M.AuxNs3039) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    AuxStruct328.lift (C.auxDef_13070 ι S) = C.aux_sym_5798 S :=
  AuxStruct26.Sub.ext fun x => (C.aux_iff_lem_1035 S x).trans AuxNs1697.aux_iff_lem_1243.symm
theorem AuxNs3039.le_of_matrix_lem_87 (C : M.AuxNs3039) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R)
    (A : M.Sub ι) :
    (C.auxDef_13070 ι A).map t ≤ C.auxDef_13070 κ (A.map t) := by
  refine AuxStruct328.aux_lem_239.1 ?_
  erw [AuxStruct328.aux_lem_116, C.aux_eq_lem_11906, C.aux_eq_lem_11906]
  exact sup_le ((AuxNs1697.le_of_matrix_lem_136 t _).trans (AuxNs1697.aux_le_lem_9841 fun j =>
    AuxNs1697.le_of_matrix_lem_177 t A _ _)) (C.aux_le_lem_2512 _)
theorem AuxNs3039.le_of_matrix_lem_34 (C : M.AuxNs3039) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (B : M.Sub κ) :
    C.auxDef_13070 ι (B.aux_sym_254 t) ≤ (C.auxDef_13070 κ B).aux_sym_254 t := by
  refine AuxStruct328.aux_lem_239.1 ?_
  erw [AuxStruct328.of_matrix_lem_263, C.aux_eq_lem_11906, C.aux_eq_lem_11906]
  refine le_inf ((AuxStruct26.Sub.of_matrix_lem _).le_u ((AuxNs1697.le_of_matrix_lem_136 t _).trans
    (AuxNs1697.aux_le_lem_9841 fun j => (AuxNs1697.le_of_matrix_lem_177 t _ _ _).trans
      (sup_le_sup_right (inf_le_inf_right _ ((AuxStruct26.Sub.of_matrix_lem t).l_u_le B)) _))))
    (C.aux_le_lem_329 _)
theorem AuxNs3039.aux_eq_lem_765 (C : M.AuxNs3039) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι)
    (B : M.Sub κ) :
    C.auxDef_13070 (ι ⊕ κ) (A.aux_sym_6126 B) = (C.auxDef_13070 ι A).aux_sym_6126 (C.auxDef_13070 κ B) := by
  refine AuxStruct328.aux_injective_lem_7 (AuxStruct26.Sub.ext fun x => (C.aux_iff_lem_1035 _ x).trans ?_)
  erw [AuxNs1697.aux_iff_lem_83, C.aux_iff_lem_1035, C.aux_iff_lem_1035]
  simp only [AuxNs1697.aux_lem_9808, AuxStruct26.Sub.aux_iff_lem_1132, forall_and]
end aux_sym_3844

namespace aux_sym_3844
variable {R : Type} [CommRing R]
open aux_sym_10020
structure AuxStruct334 (M N : aux_sym_3844.{u} R) where
  aux_sym_8744 : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  aux_sym_6370 : ∀ ι [Fintype ι] (A : M.Sub ι), aux_sym_6360 (aux_sym_8744 ι A) = aux_sym_6360 A
  aux_sym_6579 : ∀ ι [Fintype ι], aux_sym_8744 ι ⊤ = ⊤
  map_le : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    (aux_sym_8744 ι A).map t ≤ aux_sym_8744 κ (A.map t)
  le_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ),
    aux_sym_8744 ι (B.aux_sym_254 t) ≤ (aux_sym_8744 κ B).aux_sym_254 t
  aux_sym_8088 : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ),
    aux_sym_8744 (ι ⊕ κ) (A.aux_sym_6126 B) = (aux_sym_8744 ι A).aux_sym_6126 (aux_sym_8744 κ B)
def AuxStruct334.aux_sym_4638 {M N : aux_sym_3844.{u} R} (d : AuxStruct334 M N) (x : M.F) : N.F :=
  aux_sym_6440.aux_decl_211 (d.aux_sym_8744 Unit) (d.aux_sym_6370 Unit) (d.aux_sym_6579 Unit) x
structure AuxNs2751 {M N : aux_sym_3844.{u} R} (d : AuxStruct334 M N) (V : M.F) (V' : N.F) : Prop where
  aux_sym_2786 : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 V) V'
  aux_sym_10934 : ∀ x, aux_sym_6440.AuxNs5301 (d.aux_sym_4638 V) V' (d.aux_sym_4638 x)
  aux_sym_4277 : ∀ x, aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 V) = aux_sym_6129 x V
  dist_eq : ∀ x y, Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y)) atTop
    (𝓝 (dist (d.aux_sym_4638 x) (d.aux_sym_4638 y)))
def AuxNs3039.aux_sym_10573 {M : aux_sym_3844.{u} R} (C : M.AuxNs3039) : AuxStruct334 M C.aux_sym_8744 where
  aux_sym_8744 ι _ := C.auxDef_13070 ι
  aux_sym_6370 ι _ := fun A =>
    (aux_eq_lem_4150 _).symm.trans (((C.aux_iff_lem_1051 ι).choose_spec.1 A).trans (aux_eq_lem_4150 A))
  aux_sym_6579 ι _ := (C.aux_iff_lem_1051 ι).choose_spec.2.1
  map_le := C.le_of_matrix_lem_87
  le_comap := C.le_of_matrix_lem_34
  aux_sym_8088 := C.aux_eq_lem_765
theorem AuxNs3039.aux_eq_lem_12887 {M : aux_sym_3844.{u} R} (C : M.AuxNs3039) (x : M.F) : 
    C.aux_sym_10573.aux_sym_4638 x = C.aux_decl_612 x := rfl
def AuxStruct334.comp {M N P : aux_sym_3844.{u} R} (e : AuxStruct334 N P) (d : AuxStruct334 M N) : AuxStruct334 M P where
  aux_sym_8744 ι _ := (e.aux_sym_8744 ι).comp (d.aux_sym_8744 ι)
  aux_sym_6370 ι _ A := (e.aux_sym_6370 ι _).trans (d.aux_sym_6370 ι A)
  aux_sym_6579 ι _ := (congrArg (e.aux_sym_8744 ι) (d.aux_sym_6579 ι)).trans (e.aux_sym_6579 ι)
  map_le t A := (e.map_le t _).trans ((e.aux_sym_8744 _).monotone (d.map_le t A))
  le_comap t B := ((e.aux_sym_8744 _).monotone (d.le_comap t B)).trans (e.le_comap t _)
  aux_sym_8088 A B := (congrArg (e.aux_sym_8744 _) (d.aux_sym_8088 A B)).trans (e.aux_sym_8088 _ _)
theorem AuxStruct334.aux_eq_lem_15653 {M N P : aux_sym_3844.{u} R} (e : AuxStruct334 N P) (d : AuxStruct334 M N) (x : M.F) :
    (e.comp d).aux_sym_4638 x = e.aux_sym_4638 (d.aux_sym_4638 x) := rfl
def AuxStruct334.auxDef_12249 {M N : aux_sym_3844.{u} R} (d : AuxStruct334 M N) {G : Type} [Group G] (a : AuxStruct247 G M)
    (b : AuxStruct247 G N) : Prop :=
  ∀ g ι [Fintype ι] (A : M.Sub ι), d.aux_sym_8744 ι ((a.hom g).app ι A) = (b.hom g).app ι (d.aux_sym_8744 ι A)

def auxDef_626 (M : aux_sym_3844.{u} R) (b a : M.Sub Unit) (h : b ≤ a) : aux_sym_3844.{u} R :=
  M.toAuxStruct328.aux_sym_273 a b h (aux_ne_lem_71 _ _)
theorem aux_lem_13277 {J : Type} [Fintype J] (M : J → aux_sym_3844.{u} R) :
    MatrixEnnrealNnrealStruct (AuxStruct26.aux_decl_151 fun j => (M j).toAuxStruct26)
    fun A B => ∑ j, (M j).rel (AuxStruct26.auxDef_8670 A j) (AuxStruct26.auxDef_8670 B j) := AuxNs1697.aux_lem_13277 M
theorem sum_lem_75 {J : Type} [Fintype J] (M : J → aux_sym_3844.{u} R) :
    AuxStruct279 (AuxStruct318.aux_decl_157 (AuxStruct26.aux_decl_151 fun j => (M j).toAuxStruct26)
    (fun A B => ∑ j, (M j).rel (AuxStruct26.auxDef_8670 A j) (AuxStruct26.auxDef_8670 B j)) (aux_lem_13277 M)) :=
  AuxNs1697.sum_lem_75 M _
def aux_decl_151 {J : Type} [Fintype J] (M : J → aux_sym_3844.{u} R) : aux_sym_3844.{u} R :=
  aux_sym_3844.aux_decl_157 (AuxStruct318.aux_decl_157 (AuxStruct26.aux_decl_151 fun j => (M j).toAuxStruct26)
    (fun A B => ∑ j, (M j).rel (AuxStruct26.auxDef_8670 A j) (AuxStruct26.auxDef_8670 B j)) (aux_lem_13277 M)) (sum_lem_75 M)
def auxDef_14174 {M : aux_sym_3844.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    M.Sub ι →o (M.auxDef_626 b a h).Sub ι where
  toFun S := AuxStruct328.aux_sym_81 h (aux_ne_lem_71 _ _) (S.aux_sym_254 (aux_sym_10991 R fun i => (i, ())))
  monotone' _ _ l := AuxStruct328.aux_le_lem_9901 ((AuxStruct26.Sub.of_matrix_lem _).monotone_u l)
private theorem aux_eq_lem_11581 {M : aux_sym_3844.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι]
    (S : M.Sub ι) : AuxStruct328.lift (auxDef_14174 h ι S) = AuxNs1697.up ι (S ⊓ a.pow ι ⊔ b.pow ι) :=
  AuxNs1697.aux_eq_lem_2710 h S
theorem aux_eq_lem_3470 {M : aux_sym_3844.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι]
    (S : M.Sub ι) :
    aux_sym_6360 (auxDef_14174 h ι S) = aux_sym_6360 (S ⊓ a.pow ι) - aux_sym_6360 (S ⊓ b.pow ι) := by
  erw [AuxStruct328.aux_eq_lem_4686, aux_eq_lem_11581, ← AuxNs1697.aux_lem_23716, AuxNs1697.aux_eq_lem_4026,
    AuxNs1697.aux_eq_lem_2351 S (AuxStruct26.Sub.aux_lem_22845 h)]
theorem aux_le_lem_10079 {M : aux_sym_3844.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (S T : M.Sub Unit) (l : T ≤ S) :
    val (auxDef_14174 h Unit S) - val (auxDef_14174 h Unit T) ≤ 1 * (val S - val T) := by
  simp only [aux_eq_lem_4150, aux_eq_lem_3470, one_mul]
  have h1 := aux_eq_lem_14465 T (S ⊓ a.pow Unit)
  rw [← inf_assoc, inf_eq_left.2 l] at h1
  linarith [aux_sym_4351.monotone (sup_le l inf_le_left : T ⊔ S ⊓ a.pow Unit ≤ S),
    aux_sym_4351.monotone (inf_le_inf_right (b.pow Unit) l)]
theorem aux_eq_lem_11935 {M : aux_sym_3844.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    auxDef_14174 h ι ⊤ = ⊤ :=
  AuxStruct328.aux_injective_lem_7 (by
    erw [aux_eq_lem_11581, AuxStruct328.aux_lem_232, top_inf_eq, sup_eq_left.2 (AuxStruct26.Sub.aux_lem_22845 h),
      AuxNs1697.aux_lem_23716])
theorem aux_eq_lem_7548 {M : aux_sym_3844.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    auxDef_14174 h ι ⊥ = ⊥ :=
  AuxStruct328.aux_injective_lem_7 (by
    erw [aux_eq_lem_11581, AuxStruct328.aux_eq_lem_192, bot_inf_eq, bot_sup_eq, AuxNs1697.aux_lem_23716])
def auxDef_7096 {M : aux_sym_3844.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (x : M.F) : (M.auxDef_626 b a h).F :=
  aux_sym_6440.auxDef_2180 (auxDef_14174 h Unit) 1 (aux_le_lem_10079 h) (aux_eq_lem_11935 h Unit) (aux_eq_lem_7548 h Unit) x
end aux_sym_3844

end aux_sym_4249
