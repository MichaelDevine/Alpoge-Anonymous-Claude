module

public import Proofs.Measure.MeasureMatrixTendstoLe8
public import Proofs.Measure.MeasureFilterDist26
import Proofs.Matrix.MatrixSubmoduleTendstoEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_3844
variable {R : Type} [CommRing R] (M : aux_sym_3844.{u} R)
abbrev Sub (ι : Type) := M.toAuxStruct26.Sub ι
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
def aux_sym_6360 (A : M.Sub ι) : ℝ := (M.rel A ⊥).toReal
theorem aux_exists_lem_167 (s : Set (M.Sub ι)) : ∃ b, IsLUB s b := AuxNs2399.aux_lem_298 s
theorem aux_exists_lem_333 (s : Set (M.Sub ι)) : ∃ b, IsGLB s b := AuxNs2399.aux_exists_lem_416 s
theorem aux_eq_lem_14465 (A B : M.Sub ι) : aux_sym_6360 (A ⊔ B) + aux_sym_6360 (A ⊓ B) = aux_sym_6360 A + aux_sym_6360 B :=
  AuxNs2399.aux_eq_lem_15985 A B
theorem aux_sym_4351 : StrictMono (aux_sym_6360 : M.Sub ι → ℝ) := AuxNs2399.aux_lem_1311
theorem tendsto_nhds_le_lem_26 (a : ℕ → M.Sub ι) (h : Monotone a) (_ : BddAbove (Set.range fun n => aux_sym_6360 (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => aux_sym_6360 (a n)) atTop (𝓝 (aux_sym_6360 b)) :=
  AuxNs2399.tendsto_nhds_le_lem_4 a h
theorem aux_lem_17050 (a : ℕ → M.Sub ι) (h : Antitone a) (_ : BddBelow (Set.range fun n => aux_sym_6360 (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => aux_sym_6360 (a n)) atTop (𝓝 (aux_sym_6360 b)) :=
  AuxNs2399.tendsto_nhds_le_lem_7 a h
theorem aux_eq_zero_lem_1398 : aux_sym_6360 (⊥ : M.Sub ι) = 0 := by simp [aux_sym_6360, M.aux_sym_7315 le_rfl]
instance : aux_sym_7861 (M.Sub ι) where
  __ := (inferInstance : Lattice (M.toAuxStruct26.Sub ι))
  __ := (inferInstance : BoundedOrder (M.toAuxStruct26.Sub ι))
  sSup s := (aux_exists_lem_167 s).choose
  sInf s := (aux_exists_lem_333 s).choose
  isLUB_sSup s := (aux_exists_lem_167 s).choose_spec
  isGLB_sInf s := (aux_exists_lem_333 s).choose_spec
  val := aux_sym_6360
  aux_sym_4634 := aux_eq_lem_14465
  strict := aux_sym_4351
  up := tendsto_nhds_le_lem_26
  down := aux_lem_17050
  val_bot := aux_eq_zero_lem_1398
theorem aux_eq_lem_4150 (A : M.Sub ι) : val A = aux_sym_6360 A := rfl
def aux_sym_127 (M : aux_sym_3844.{u} R) : ℝ := aux_sym_6360 (⊤ : M.Sub Unit)
theorem aux_eq_lem_930 : aux_sym_6360 (⊤ : M.Sub ι) = Fintype.card ι * M.aux_sym_127 := by
  rw [aux_sym_6360, AuxNs2399.card_eq_lem_56, ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
theorem eq_of_matrix_lem_354 (t : Matrix κ ι R) (A : M.Sub ι) :
    aux_sym_6360 A = aux_sym_6360 (A.map t) + aux_sym_6360 (A ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) :=
  AuxNs2399.aux_eq_lem_6746 (AuxNs2399.eq_of_matrix_lem_12 M.toAuxStruct318 t A ⊥)
theorem aux_eq_lem_431 (A : M.Sub ι) (B : M.Sub κ) : aux_sym_6360 (A.aux_sym_6126 B : M.Sub (ι ⊕ κ)) = aux_sym_6360 A + aux_sym_6360 B := by
  simp [aux_sym_6360, AuxNs2399.aux_eq_lem_10526, ENNReal.toReal_add, AuxNs2399.aux_ne_lem_71]
abbrev F (M : aux_sym_3844.{u} R) := aux_sym_6440 (M.Sub Unit)
theorem aux_ne_lem_71 (A B : M.Sub ι) : M.rel A B ≠ ∞ := AuxNs2399.aux_ne_lem_71 A B
theorem aux_eq_lem_6490 (A B : M.Sub ι) : (M.rel A B).toReal = AuxStruct315.rel A B :=
  eq_sub_of_add_eq (AuxNs2399.aux_eq_lem_7128 A B).symm
theorem ennreal_eq_lem_27 (A B : M.Sub ι) : M.rel A B = ENNReal.ofReal (AuxStruct315.rel A B) := by
  rw [← aux_eq_lem_6490, ENNReal.ofReal_toReal (aux_ne_lem_71 A B)]
theorem aux_sym_10508 : aux_sym_4249.aux_sym_127 (M.Sub Unit) = M.aux_sym_127 := rfl
theorem aux_eq_lem_7075 : aux_sym_4249.aux_sym_127 (M.Sub ι) = Fintype.card ι * M.aux_sym_127 := aux_eq_lem_930
theorem sum_eq_lem_443 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    aux_sym_6360 (AuxStruct26.Sub.aux_decl_151 A : M.Sub (ι × J)) = ∑ j, aux_sym_6360 (A j) := by
  rw [aux_sym_6360, ← AuxStruct26.Sub.aux_eq_lem_14133, AuxNs2399.sum_eq_lem_805, ENNReal.toReal_sum fun _ _ => aux_ne_lem_71 _ _]; rfl
theorem aux_lem_27474 (U : M.Sub Unit) : aux_sym_6360 (U.pow ι : M.Sub ι) = Fintype.card ι * aux_sym_6360 U := by
  rw [aux_sym_6360, ← AuxStruct26.Sub.aux_eq_lem_4696, AuxNs2399.card_eq_lem_105, ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
theorem le_of_matrix_lem_64 (t : Matrix κ ι R) (A : M.Sub ι) : aux_sym_6360 (A.map t : M.Sub κ) ≤ aux_sym_6360 A :=
  (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans_eq (eq_of_matrix_lem_354 t A).symm
theorem aux_eq_lem_3533 (f : M.toAuxStruct26.subalgebraDef_25) (A : M.Sub ι) :
    aux_sym_6360 A = aux_sym_6360 (A.linearMapDef_4 f : M.Sub ι) + aux_sym_6360 (A ⊓ AuxStruct26.Sub.linearMapComapDef_2 f ⊥) :=
  AuxNs2399.aux_eq_lem_6746 (AuxNs2399.aux_eq_lem_9466 M.toAuxStruct318 f A ⊥)
private theorem aux_le_lem_9037 {A B : M.Sub ι} {C D : M.Sub κ} (h : M.rel C D ≤ M.rel A B)
    (h' : M.rel D C ≤ M.rel B A) : AuxStruct315.aux_decl_247 C D ≤ AuxStruct315.aux_decl_247 A B := by
  simp only [AuxStruct315.aux_eq_lem_3486, ← aux_eq_lem_6490]
  gcongr <;> simp [aux_ne_lem_71, *]
theorem le_of_matrix_lem_186 (t : Matrix κ ι R) (A B : M.Sub ι) :
    AuxStruct315.aux_decl_247 (A.map t : M.Sub κ) (B.map t) ≤ AuxStruct315.aux_decl_247 A B :=
  aux_le_lem_9037 (AuxNs2399.aux_le_lem_1306 M.toAuxStruct318 t A B) (AuxNs2399.aux_le_lem_1306 M.toAuxStruct318 t B A)
theorem le_of_matrix_lem_78 (t : Matrix κ ι R) (A B : M.Sub κ) :
    AuxStruct315.aux_decl_247 (A.aux_sym_254 t : M.Sub ι) (B.aux_sym_254 t) ≤ AuxStruct315.aux_decl_247 A B :=
  aux_le_lem_9037 (AuxNs2399.le_of_matrix_lem_122 M.toAuxStruct318 t A B) (AuxNs2399.le_of_matrix_lem_122 M.toAuxStruct318 t B A)
theorem i_sup_eq_of_matrix_lem {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub ι) :
    ((⨆ j, A j).map t : M.Sub κ) = ⨆ j, ((A j).map t : M.Sub κ) :=
  (AuxStruct26.Sub.of_matrix_lem t).l_iSup
theorem i_inf_eq_lem {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub κ) :
    ((⨅ j, A j).aux_sym_254 t : M.Sub ι) = ⨅ j, ((A j).aux_sym_254 t : M.Sub ι) :=
  (AuxStruct26.Sub.of_matrix_lem t).u_iInf
theorem i_sup_eq_lem_2 {J : Type} [Finite J] (A : J → M.Sub ι) : (⨆ j, A j).1 = ⨆ j, (A j).1 := by
  cases nonempty_fintype J
  rw [← Finset.sup_univ_eq_iSup A, AuxStruct26.Sub.eq_of_finset_lem_355, Finset.sup_univ_eq_iSup]
theorem matrix_i_sup_lem (t : Matrix κ ι R) (U : ι → M.Sub Unit) :
    (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) (U i) : M.Sub κ) =
    (AuxStruct26.Sub.aux_decl_151 U).map (Matrix.of fun k (p : Unit × ι) => t k p.2) :=
  Subtype.ext (by rw [i_sup_eq_lem_2]; exact AuxNs2399.matrix_i_sup_lem t U)
theorem card_le_lem_340 (S T : M.Sub Unit) (_ : T ≤ S) :
    val (S.pow ι : M.Sub ι) - val (T.pow ι : M.Sub ι) ≤ Fintype.card ι * (val S - val T) :=
  by simp only [aux_eq_lem_4150, aux_lem_27474, mul_sub, le_refl]
def auxDef_12351 (ι : Type) [Fintype ι] (x : M.F) : aux_sym_6440 (M.Sub ι) :=
  aux_sym_6440.auxDef_2180 ⟨AuxStruct26.Sub.pow ι, fun _ _ => AuxStruct26.Sub.aux_lem_22845⟩ (Fintype.card ι) card_le_lem_340 AuxStruct26.Sub.aux_eq_lem_10144
    AuxStruct26.Sub.aux_eq_lem_4696 x
@[simp] theorem aux_eq_lem_8829 (x : M.F) (a : ℝ) : (auxDef_12351 ι x).step a = (x.step a).pow ι := rfl

def AuxNs2400 {M N : aux_sym_3844.{u} R} (φ : M.toAuxStruct26.Hom N.toAuxStruct26) : Prop :=
  ∀ ι [Fintype ι] (A : M.Sub ι), aux_sym_6360 (M := N) (φ.app ι A) = aux_sym_6360 A
namespace AuxNs2400
variable {M N P : aux_sym_3844.{u} R} {φ : M.toAuxStruct26.Hom N.toAuxStruct26} (h : AuxNs2400 φ)
theorem aux_decl_6 (M : aux_sym_3844.{u} R) : AuxNs2400 (AuxStruct26.Hom.aux_decl_6 M.toAuxStruct26) := fun _ _ _ => by simp
include h
theorem comp {ψ : N.toAuxStruct26.Hom P.toAuxStruct26} (h' : AuxNs2400 ψ) : AuxNs2400 (ψ.comp φ) :=
  fun ι _ A => by simp [h ι A, h' ι]
theorem aux_eq_lem_10572 (A B : M.Sub ι) :
    AuxStruct315.rel (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = AuxStruct315.rel A B := by
  simp only [AuxStruct315.rel, ← AuxStruct26.Hom.aux_eq_lem_2067, aux_eq_lem_4150, h ι]
theorem rel (A B : M.Sub ι) : N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  rw [ennreal_eq_lem_27, ennreal_eq_lem_27, h.aux_eq_lem_10572]
theorem aux_decl_247 (A B : M.Sub ι) : AuxStruct315.aux_decl_247 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = AuxStruct315.aux_decl_247 A B := by
  rw [AuxStruct315.aux_eq_lem_3486, AuxStruct315.aux_eq_lem_3486, h.aux_eq_lem_10572, h.aux_eq_lem_10572]
theorem aux_sym_85 {A B : M.Sub ι} : φ.app ι A ≤ φ.app ι B ↔ A ≤ B :=
  ⟨fun e => AuxStruct315.aux_le_lem_4638 ((h.aux_eq_lem_10572 A B).symm.trans (AuxStruct315.aux_sym_7315 e)).le, (φ.mono ·)⟩
theorem aux_injective_lem_2 : Function.Injective (φ.app ι) :=
  fun _ _ e => le_antisymm (h.aux_sym_85.1 e.le) (h.aux_sym_85.1 e.ge)
theorem aux_sym_127 : N.aux_sym_127 = M.aux_sym_127 := by simpa [aux_sym_3844.aux_sym_127] using h Unit ⊤
theorem i_sup_eq_lem_71 {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  AuxNs2399.i_sup_eq_lem_25 (φ.app ι) (fun A => h ι A) A
theorem i_inf_eq_lem_2 {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨅ j, A j) = (⨅ j, φ.app ι (A j) : N.Sub ι) :=
  AuxNs2399.i_inf_eq_lem_10 (φ.app ι) (fun A => h ι A) A
end AuxNs2400
theorem aux_lem_7596 {M N : aux_sym_3844.{u} R} {φ : M.toAuxStruct26.Hom N.toAuxStruct26}
    (h : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : AuxNs2400 φ :=
  fun ι _ A => by simpa [aux_sym_6360] using congrArg ENNReal.toReal (h ι A ⊥)
def aux_decl_926 {M N : aux_sym_3844.{u} R} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (h : ∀ A : M.Sub Unit, aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_6360 A) (x : M.F) : N.F :=
  aux_sym_6440.aux_decl_211 (⟨φ.app Unit, OrderHomClass.mono (φ.app Unit)⟩ : M.Sub Unit →o N.Sub Unit) h
    (φ.app Unit).map_top' x
end aux_sym_3844

end aux_sym_4249
