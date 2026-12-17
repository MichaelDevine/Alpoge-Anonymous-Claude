import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafIdealEq7
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafLinearMapMem
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafSubmodule5
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafFinset5
import Reductions.Scheme.SchemeSheafIdeal15
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Finset.FinsetCardListLe
import Reductions.Scheme.SchemeSheafRingHom15
import Reductions.Scheme.SchemeSheafSubmonoidEq
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafFinsetEq9
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList57
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

noncomputable abbrev comapDef_8 (T : AuxNs6492.{u}) : AuxNs6492.{u} :=
  @AuxNs6492.mk T.base T.instField
    (AuxNs4921 (sheafListDef_13 T.ideal T.mult T.boundary))
    (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary) ≫ T.aux_sym_535)
    (aux_decl_96 (T.ideal.comap (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary)))
      ((sheafListDef_13 T.ideal T.mult T.boundary).comap
        (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary))) T.mult)
    T.mult
    (schemeSheafListDef_23 (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary))
      (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)

private theorem sheaf_list_eq_of_scheme_lem_4 {Y : Scheme.{u}} :
    ∀ {n : ℕ} (F : Fin n → Y.IdealSheafData),
      List.foldr (· * ·) (⊤ : Y.IdealSheafData) (List.ofFn F) = ∏ i, F i := by
  intro n
  induction n with
  | zero =>
      intro F
      simp only [List.ofFn_zero, List.foldr_nil, Finset.univ_eq_empty, Finset.prod_empty]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ n ih =>
      intro F
      rw [List.ofFn_succ, List.foldr_cons, ih, Fin.prod_univ_succ]

private theorem sheaf_comap_eq_of_scheme_lem_6 {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ∀ {n : ℕ} (F : Fin n → Y.IdealSheafData),
      (∏ i, F i).comap f = ∏ i, (F i).comap f := by
  intro n
  induction n with
  | zero =>
      intro F
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      rw [Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.comap_top]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ n ih =>
      intro F
      rw [Fin.prod_univ_succ, Scheme.IdealSheafData.aux_sym_10190, ih, Fin.prod_univ_succ]

private theorem comap_prod_lt_of_scheme_lem {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (W : X'.Opens)
    (a : Fin L.length → ℕ) (d : ℕ) :
    (∏ i : Fin (schemeSheafListDef_23 π Z L).length,
        (((schemeSheafListDef_23 π Z L).get i).comap W.ι) ^
          (if hi : (i : ℕ) < L.length then a ⟨i, hi⟩ else d))
      = (∏ i : Fin L.length, ((schemeSheafDef_9 π Z (L.get i)).comap W.ι) ^ a i)
          * ((schemeSheafComapDef_21 π Z).comap W.ι) ^ d := by
  classical
  have hlen : (schemeSheafListDef_23 π Z L).length = L.length + 1 := eq_of_scheme_sheaf_lem_8 π Z L
  have hg1 : ∀ j : Fin L.length,
      (schemeSheafListDef_23 π Z L).get (Fin.cast hlen.symm (Fin.castSucc j))
        = schemeSheafDef_9 π Z (L.get j) := by
    intro j
    simp [schemeSheafListDef_23, List.get_eq_getElem, j.isLt]
  have hg2 : (schemeSheafListDef_23 π Z L).get (Fin.cast hlen.symm (Fin.last L.length))
      = schemeSheafComapDef_21 π Z := by
    simp [schemeSheafListDef_23, List.get_eq_getElem]
  rw [Fintype.prod_equiv (finCongr hlen)
      (fun i : Fin (schemeSheafListDef_23 π Z L).length =>
        (((schemeSheafListDef_23 π Z L).get i).comap W.ι) ^
          (if hi : (i : ℕ) < L.length then a ⟨i, hi⟩ else d))
      (fun j : Fin (L.length + 1) =>
        (((schemeSheafListDef_23 π Z L).get (Fin.cast hlen.symm j)).comap W.ι) ^
          (if hj : (j : ℕ) < L.length then a ⟨j, hj⟩ else d))
      (fun i => by simp)]
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl ?_
    intro j _
    rw [hg1 j]
    exact congrArg (fun t : ℕ => ((schemeSheafDef_9 π Z (L.get j)).comap W.ι) ^ t) (dif_pos j.isLt)
  · rw [hg2, dif_neg (by simp : ¬ ((Fin.last L.length : Fin (L.length + 1)) : ℕ) < L.length)]

private theorem of_scheme_sheaf_lem_123 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (aux_sym_3522 : AuxNs5124 π Z)
    (aux_sym_4595 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.aux_sym_535))
    (h_step_52795 : AuxNs3933 T.aux_sym_535 Z T.boundary)
    (h_step_24415 : (↑Z.support : Set ↥T.scheme) ⊆ aux_sym_2398 T.ideal T.mult)
    (h_step_19341 : (↑Z.support : Set ↥T.scheme) = ⋃₀ schemeSheafListDef_46 T.ideal T.mult T.boundary)
    (J : X'.IdealSheafData)
    (aux_sym_5952 : (Z.comap π) ^ T.mult * J = T.ideal.comap π)
    (x' : ↥X') (hx' : x' ∈ aux_sym_2398 J T.mult) :
    AuxNs982.AuxNs3222 (schemeSheafListDef_23 π Z T.boundary) J x' := by
  classical
  have h_step_25694 : ∀ y : ↥T.scheme, y ∈ (Z.support.compl : T.scheme.Opens) ↔ y ∉ Z.support :=
    fun y => Iff.rfl
  have aux_sym_1439 : π x' ∈ aux_sym_2398 T.ideal T.mult := by
    by_cases hxe : x' ∈ (Z.comap π).support
    · exact h_step_24415 (by exact Scheme.IdealSheafData.comap_of_sheaf_lem_21.1 hxe)
    · have h1 : (T.mult : ℕ∞) ≤ aux_sym_9990 J x' := (iff_of_sheaf_lem_16 _ _ _).1 hx'
      have h2 : aux_sym_9990 J x' ≤ aux_sym_9990 (T.ideal.comap π) x' := by
        have hmul := le_of_sheaf_lem_30 ((Z.comap π) ^ T.mult) J x'
        rw [aux_sym_5952] at hmul
        exact le_trans le_add_self hmul
      have h3 : aux_sym_9990 (T.ideal.comap π) x' = aux_sym_9990 T.ideal (π x') := by
        refine h_step_702.fld_2101 T hT.valid _ π Z aux_sym_3522 x' ?_ T.ideal
        rw [comap_eq_of_scheme_sheaf_lem_77]
        exact hxe
      exact (iff_of_sheaf_lem_16 _ _ _).2 (by rw [← h3]; exact le_trans h1 h2)
  obtain ⟨U, h_step_25586, a, h_step_16576⟩ := hT.fld_2710 (π x') aux_sym_1439
  have hbt : ∀ i : Fin T.boundary.length, ∃ (V : X'.Opens) (ε : ℕ),
      x' ∈ V ∧ (ε = 0 ∨ ε = 1) ∧
        (ε = 1 ↔ ∃ O : T.scheme.Opens, π x' ∈ O ∧
          (↑Z.support : Set ↥T.scheme) ∩ (↑O : Set ↥T.scheme) ⊆
            (↑(T.boundary.get i).support : Set ↥T.scheme)) ∧
        ((T.boundary.get i).comap π).comap V.ι =
          (schemeSheafDef_9 π Z (T.boundary.get i)).comap V.ι *
            (schemeSheafComapDef_21 π Z).comap V.ι ^ ε := by
    intro i
    exact h_step_702.fld_1704 T hT.valid Z aux_sym_4595 h_step_52795
      _ π aux_sym_3522 (T.boundary.get i) (List.getElem_mem i.isLt) x'
  choose aux_sym_4576 aux_sym_2110 hxV h_step_8538 h_step_408 h_step_42858 using hbt
  set e := ∑ i : Fin T.boundary.length, aux_sym_2110 i * a i with h_step_43349
  have h_step_2717 : T.mult ≤ e := by
    by_cases hxe : x' ∈ (Z.comap π).support
    · have h_step_1294 : π x' ∈ Z.support := Scheme.IdealSheafData.comap_of_sheaf_lem_21.1 hxe
      obtain ⟨C, hC, hzC⟩ : ∃ C ∈ schemeSheafListDef_46 T.ideal T.mult T.boundary, π x' ∈ C := by
        have hmem : π x' ∈ ⋃₀ schemeSheafListDef_46 T.ideal T.mult T.boundary := by
          rw [← h_step_19341]; exact h_step_1294
        exact hmem
      have h_step_10688 : C ∈ aux_decl_433 T.boundary (sheafFinsetListDef_2 T.ideal T.mult T.boundary) :=
        subset_of_scheme_sheaf_lem_2 _ _ _ hC
      have h_step_26621 : sheafDef_15 T.ideal C
          = ((∑ j ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
        sum_eq_of_finset_list_lem_2 h_step_702 hT h_step_10688 hzC U h_step_25586 a h_step_16576
      have h_step_20122 : sheafDef_15 T.ideal C = auxDef_4097 T.ideal T.mult T.boundary :=
        ((iff_of_scheme_sheaf_lem_9 T.ideal T.mult T.boundary C).1 hC).2
      have hmax : (T.mult : ℕ∞) ≤ auxDef_4097 T.ideal T.mult T.boundary := by
        have aux_sym_8036 : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0 := by
          intro h0
          have hemp : aux_sym_2398 T.ideal T.mult = (∅ : Set ↥T.scheme) :=
            aux_eq_lem_1664 h_step_702 hT h0
          have : π x' ∈ (∅ : Set ↥T.scheme) := by rw [← hemp]; exact aux_sym_1439
          exact this.elim
        exact (finset_le_lem_14 h_step_702 hT aux_sym_8036).2.2.1
      have hsum : T.mult ≤ ∑ j ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary, a j := by
        have hcast : (T.mult : ℕ∞)
            ≤ ((∑ j ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) := by
          rw [← h_step_26621, h_step_20122]; exact hmax
        exact_mod_cast hcast
      have h_step_8214 : ∀ j ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary, aux_sym_2110 j = 1 := by
        intro j hj
        refine (h_step_408 j).2 ⟨⊤, trivial, ?_⟩
        intro y hy
        have hy1 : y ∈ (↑Z.support : Set ↥T.scheme) := hy.1
        rw [h_step_19341] at hy1
        obtain ⟨C', hC', h_step_50458⟩ := hy1
        exact (iff_of_finset_lem_43 h_step_702 hT
          (subset_of_scheme_sheaf_lem_2 _ _ _ hC') j).2 hj h_step_50458
      calc T.mult ≤ ∑ j ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary, a j := hsum
        _ = ∑ j ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary, aux_sym_2110 j * a j := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [h_step_8214 j hj, one_mul]
        _ ≤ e := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · have h_step_1294 : π x' ∉ Z.support := fun hc => hxe (Scheme.IdealSheafData.comap_of_sheaf_lem_21.2 hc)
      have h_step_8214 : ∀ i : Fin T.boundary.length, aux_sym_2110 i = 1 := by
        intro i
        refine (h_step_408 i).2 ⟨Z.support.compl, (h_step_25694 (π x')).2 h_step_1294, ?_⟩
        intro y hy
        have hy2 : y ∉ Z.support := (h_step_25694 y).1 hy.2
        exact absurd hy.1 hy2
      have h_step_43279 : aux_sym_9990 T.ideal (π x')
          = ((∑ j ∈ aux_sym_7022 T.boundary (π x'), a j : ℕ) : ℕ∞) :=
        sum_eq_of_list_comap_lem h_step_702 hT (π x') U h_step_25586 a h_step_16576
      have h1 : (T.mult : ℕ∞) ≤ aux_sym_9990 T.ideal (π x') := (iff_of_sheaf_lem_16 _ _ _).1 aux_sym_1439
      have hsum : T.mult ≤ ∑ j ∈ aux_sym_7022 T.boundary (π x'), a j := by
        have hcast : (T.mult : ℕ∞)
            ≤ ((∑ j ∈ aux_sym_7022 T.boundary (π x'), a j : ℕ) : ℕ∞) := by
          rw [← h_step_43279]; exact h1
        exact_mod_cast hcast
      calc T.mult ≤ ∑ j ∈ aux_sym_7022 T.boundary (π x'), a j := hsum
        _ ≤ ∑ j : Fin T.boundary.length, a j :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = e := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [h_step_8214 j, one_mul]
  set W : X'.Opens :=
    ⟨(⋂ i : Fin T.boundary.length, ((aux_sym_4576 i : X'.Opens) : Set ↥X'))
        ∩ ((π ⁻¹ᵁ U : X'.Opens) : Set ↥X'),
      (isOpen_iInter_of_finite fun i => (aux_sym_4576 i).isOpen).inter (π ⁻¹ᵁ U).isOpen⟩ with h_step_33335
  have hxW : x' ∈ W := ⟨Set.mem_iInter.2 (fun i => hxV i), h_step_25586⟩
  have hWU : W ≤ π ⁻¹ᵁ U := fun y hy => hy.2
  have aux_sym_6026 : ∀ i : Fin T.boundary.length,
      ((T.boundary.get i).comap π).comap W.ι =
        (schemeSheafDef_9 π Z (T.boundary.get i)).comap W.ι
          * ((Z.comap π).comap W.ι) ^ aux_sym_2110 i := by
    intro i
    have hle : W ≤ aux_sym_4576 i := fun y hy => Set.mem_iInter.1 hy.1 i
    have h_step_54194 := congrArg (fun A => A.comap (X'.homOfLE hle)) (h_step_42858 i)
    simpa [Scheme.IdealSheafData.aux_sym_10190, Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2,
      ← comap_eq_of_scheme_sheaf_lem_30, comap_eq_of_scheme_sheaf_lem_77] using h_step_54194
  have hcomp : ((X'.homOfLE hWU) ≫ (π ∣_ U)) ≫ U.ι = W.ι ≫ π := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have hg : ∀ A : T.scheme.IdealSheafData,
      (A.comap U.ι).comap ((X'.homOfLE hWU) ≫ (π ∣_ U)) = (A.comap π).comap W.ι := by
    intro A
    simp only [← Scheme.IdealSheafData.comap_comp]
    rw [hcomp]
  rw [sheaf_list_eq_of_scheme_lem_4] at h_step_16576
  have h_step_27265 : (T.ideal.comap π).comap W.ι =
      ∏ i : Fin T.boundary.length, (((T.boundary.get i).comap π).comap W.ι) ^ a i := by
    calc (T.ideal.comap π).comap W.ι
        = (T.ideal.comap U.ι).comap ((X'.homOfLE hWU) ≫ (π ∣_ U)) := (hg _).symm
      _ = (∏ i : Fin T.boundary.length, ((T.boundary.get i).comap U.ι) ^ a i).comap
            ((X'.homOfLE hWU) ≫ (π ∣_ U)) := by rw [h_step_16576]
      _ = ∏ i : Fin T.boundary.length,
            (((T.boundary.get i).comap U.ι) ^ a i).comap
              ((X'.homOfLE hWU) ≫ (π ∣_ U)) := sheaf_comap_eq_of_scheme_lem_6 _ _
      _ = ∏ i : Fin T.boundary.length, (((T.boundary.get i).comap π).comap W.ι) ^ a i := by
            refine Finset.prod_congr rfl ?_
            intro i _
            rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2, hg]
  have aux_sym_8200 : (T.ideal.comap π).comap W.ι =
      (∏ i : Fin T.boundary.length,
          ((schemeSheafDef_9 π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ e := by
    rw [h_step_27265]
    have h_step_12338 : ∀ i : Fin T.boundary.length,
        (((T.boundary.get i).comap π).comap W.ι) ^ a i
          = ((schemeSheafDef_9 π Z (T.boundary.get i)).comap W.ι) ^ a i
              * (((Z.comap π).comap W.ι) ^ (aux_sym_2110 i * a i)) := by
      intro i
      rw [aux_sym_6026 i, mul_pow, ← pow_mul]
    rw [Finset.prod_congr rfl (fun i _ => h_step_12338 i), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  have h_step_47782 : AuxNs5008 ((Z.comap π).comap W.ι) := by
    have h0 : AuxNs5008 (Z.comap π) := by
      have hc := of_scheme_sheaf_lem_269 aux_sym_3522
      rwa [comap_eq_of_scheme_sheaf_lem_77] at hc
    exact h0.comap_of_scheme_sheaf_lem_82 W.ι
  have h_step_4664 : ((Z.comap π).comap W.ι) ^ T.mult * J.comap W.ι
      = (T.ideal.comap π).comap W.ι := by
    rw [← Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2, ← Scheme.IdealSheafData.aux_sym_10190, aux_sym_5952]
  have hrw : ((Z.comap π).comap W.ι) ^ T.mult *
      ((∏ i : Fin T.boundary.length,
          ((schemeSheafDef_9 π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ (e - T.mult))
      = (∏ i : Fin T.boundary.length,
          ((schemeSheafDef_9 π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ e := by
    rw [← mul_assoc, mul_comm (((Z.comap π).comap W.ι) ^ T.mult), mul_assoc, ← pow_add,
      Nat.add_sub_cancel' h_step_2717]
  have h_step_26588 : J.comap W.ι =
      (∏ i : Fin T.boundary.length,
          ((schemeSheafDef_9 π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ (e - T.mult) := by
    refine eq_of_scheme_sheaf_lem_365 h_step_47782 T.mult ?_
    rw [h_step_4664, hrw, aux_sym_8200]
  refine ⟨W, hxW, fun i => if hi : (i : ℕ) < T.boundary.length then a ⟨i, hi⟩ else e - T.mult, ?_⟩
  rw [sheaf_list_eq_of_scheme_lem_4,
    comap_prod_lt_of_scheme_lem π Z T.boundary W a (e - T.mult), comap_eq_of_scheme_sheaf_lem_77]
  exact h_step_26588

theorem aux_lem_26722 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0) :
    AuxNs982.AuxNs526 (comapDef_8 T) := by
  refine ⟨?_, ?_⟩
  · have key := h_step_702.fld_2573 T hT.valid
      (AuxNs3839.schemeSheafListDef_10 T.aux_sym_535 T.ideal T.mult T.boundary
        (sheafListDef_13 T.ideal T.mult T.boundary)
        (aux_lem_1751 h_step_702 hT h) (aux_lem_18370 h_step_702 hT h)
        (aux_subset_lem_113 h_step_702 hT h)
        (sheaf_comap_exists_lem h_step_702 hT h)).auxDef_2183 1
      (by rw [AuxNs3839.aux_eq_lem_10399]; exact Nat.le_refl 1)
    exact key
  · intro x' hx'
    refine of_scheme_sheaf_lem_123 h_step_702 hT
      (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary))
      (sheafListDef_13 T.ideal T.mult T.boundary)
      (AuxNs4921.of_scheme_sheaf_lem_57 _)
      (aux_lem_1751 h_step_702 hT h)
      (aux_lem_18370 h_step_702 hT h)
      (aux_subset_lem_113 h_step_702 hT h)
      (by
        rw [aux_lem_31092 h_step_702 hT h, i_union_eq_of_scheme_sheaf_lem])
      (aux_decl_96 (T.ideal.comap (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary)))
        ((sheafListDef_13 T.ideal T.mult T.boundary).comap
          (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary))) T.mult)
      (eq_of_scheme_sheaf_lem_369 _ _ _ (sheaf_comap_exists_lem h_step_702 hT h))
      x' hx'

private theorem aux_le_lem_9903 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T)
    (d : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hlen : 1 ≤ d.length) :
    schemeDef_59 (d.obj 1) ≤ T.dim := by
  have key := h_step_702.fld_87 T hT.valid d.auxDef_2183 1
    (by rw [AuxNs3839.aux_eq_lem_10399]; exact hlen)
  rwa [AuxNs3839.aux_eq_lem_16142] at key

theorem aux_le_lem_3413 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0) :
    schemeDef_59 (comapDef_8 T).scheme ≤ T.dim :=
  aux_le_lem_9903 h_step_702 hT
    (AuxNs3839.schemeSheafListDef_10 T.aux_sym_535 T.ideal T.mult T.boundary
      (sheafListDef_13 T.ideal T.mult T.boundary)
      (aux_lem_1751 h_step_702 hT h) (aux_lem_18370 h_step_702 hT h)
      (aux_subset_lem_113 h_step_702 hT h)
      (sheaf_comap_exists_lem h_step_702 hT h))
    (Nat.le_refl 1)

private theorem eq_of_scheme_sheaf_lem_245 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (Z : T.scheme.IdealSheafData) (hπ : AuxNs5124 π Z) (I' : X'.IdealSheafData)
    (hI' : (Z.comap π) ^ T.mult * I' = T.ideal.comap π) (x' : ↥X')
    (hx' : x' ∉ (Z.comap π).support) :
    aux_sym_9990 I' x' = aux_sym_9990 T.ideal (π x') := by
  have h1 : sheafIdealDef (Z.comap π) x' = 1 := by
    rw [Ideal.one_eq_top]
    by_contra hc
    exact hx' ((iff_of_sheaf_lem_13 _ _).2 hc)
  have h2 : sheafIdealDef (T.ideal.comap π) x' = sheafIdealDef I' x' := by
    rw [← hI', eq_of_sheaf_lem_50, eq_of_sheaf_lem_35, h1, one_pow, one_mul]
  have h3 : aux_sym_9990 I' x' = aux_sym_9990 (T.ideal.comap π) x' :=
    eq_of_sheaf_lem_41 h2.symm
  rw [h3]
  exact h_step_702.fld_2101 T hT.valid _ π Z hπ x'
    (by rw [comap_eq_of_scheme_sheaf_lem_77]; exact hx') T.ideal

private theorem eq_of_scheme_sheaf_lem_241 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (j : Fin L.length) :
    (schemeSheafListDef_23 π Z L).get (schemeSheafListDef_12 π Z L j) = schemeSheafDef_9 π Z (L.get j) := by
  simp [schemeSheafListDef_23, List.get_eq_getElem, eq_of_scheme_sheaf_lem_126, j.isLt]

private theorem comap_eq_of_scheme_sheaf_lem_213 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) :
    (schemeSheafListDef_23 π Z L).get (schemeSheafListDef_36 π Z L) = Z.comap π := by
  have hlen : (schemeSheafListDef_23 π Z L).length = L.length + 1 :=
    eq_of_scheme_sheaf_lem_8 π Z L
  have hg2 : (schemeSheafListDef_23 π Z L).get (Fin.cast hlen.symm (Fin.last L.length))
      = schemeSheafComapDef_21 π Z := by
    simp [schemeSheafListDef_23, List.get_eq_getElem]
  have hfin : schemeSheafListDef_36 π Z L = Fin.cast hlen.symm (Fin.last L.length) := by
    apply Fin.val_injective
    simp [eq_of_scheme_sheaf_lem_204]
  rw [hfin, hg2, comap_eq_of_scheme_sheaf_lem_77]

private theorem injective_of_scheme_sheaf_lem_2 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Function.Injective (schemeSheafListDef_12 π Z L) := by
  intro i j hij
  apply Fin.val_injective
  have h := congrArg (fun z : Fin (schemeSheafListDef_23 π Z L).length => (z : ℕ)) hij
  simpa [eq_of_scheme_sheaf_lem_126] using h

private theorem of_scheme_sheaf_lem_72 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : StrictMono (schemeSheafListDef_12 π Z L) := by
  intro i j hij
  rw [Fin.lt_def, eq_of_scheme_sheaf_lem_126, eq_of_scheme_sheaf_lem_126]
  exact hij

private theorem finset_eq_of_scheme_sheaf_lem_5 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (S : Finset (Fin L.length)) :
    AuxNs982.listDef_79 (Finset.image (schemeSheafListDef_12 π Z L) S)
      = AuxNs982.listDef_79 S := by
  rw [AuxNs982.le_of_finset_lem_62 (schemeSheafListDef_12 π Z L)
    (of_scheme_sheaf_lem_72 π Z L) S]
  simp only [eq_of_scheme_sheaf_lem_126]
  rfl

private theorem eq_of_scheme_sheaf_lem_220 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (schemeSheafListDef_23 π Z L).length)) :
    Finset.image (schemeSheafListDef_12 π Z L) (schemeSheafFinsetDef π Z L J') = J'.erase (schemeSheafListDef_36 π Z L) := by
  classical
  have hlen : (schemeSheafListDef_23 π Z L).length = L.length + 1 :=
    eq_of_scheme_sheaf_lem_8 π Z L
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    refine Finset.mem_erase.2 ⟨?_, (iff_of_scheme_sheaf_lem_6 π Z L J' j).1 hj⟩
    intro hc
    have h1 : ((schemeSheafListDef_12 π Z L j : Fin (schemeSheafListDef_23 π Z L).length) : ℕ) = L.length := by
      rw [hc, eq_of_scheme_sheaf_lem_204]
    rw [eq_of_scheme_sheaf_lem_126] at h1
    exact absurd h1 (Nat.ne_of_lt j.isLt)
  · intro hi
    obtain ⟨aux_sym_8036, hmem⟩ := Finset.mem_erase.1 hi
    have h1 : (i : ℕ) < (schemeSheafListDef_23 π Z L).length := i.isLt
    have h2 : (i : ℕ) ≠ L.length := by
      intro hc
      exact aux_sym_8036 (Fin.val_injective (by rw [hc, eq_of_scheme_sheaf_lem_204]))
    have hlt : (i : ℕ) < L.length := by omega
    have aux_sym_8526 : schemeSheafListDef_12 π Z L ⟨(i : ℕ), hlt⟩ = i := Fin.val_injective (by rw [eq_of_scheme_sheaf_lem_126])
    refine Finset.mem_image.2 ⟨⟨(i : ℕ), hlt⟩, ?_, aux_sym_8526⟩
    exact (iff_of_scheme_sheaf_lem_6 π Z L J' ⟨(i : ℕ), hlt⟩).2 (by rw [aux_sym_8526]; exact hmem)

private theorem sum_lt_of_finset_card_lem (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T) {x : ↥T.scheme} {U : T.scheme.Opens}
    (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (h_step_16576 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    (S : Finset (Fin T.boundary.length)) (hS : ∀ j ∈ S, x ∈ (T.boundary.get j).support)
    (hcard : S.card < sheafFinsetListDef_4 T.ideal T.mult T.boundary) :
    ∑ j ∈ S, a j < T.mult := by
  classical
  by_contra hc
  push Not at hc
  have h_step_24302 : x ∈ (↑(sheafFinsetListDef T.boundary S).support : Set ↥T.scheme) :=
    mem_of_scheme_sheaf_lem_33 T.boundary S x hS
  obtain ⟨C, hxC, hC⟩ := mem_of_scheme_sheaf_lem_2 T.boundary S x h_step_24302
  have h_step_26621 : sheafDef_15 T.ideal C = ((∑ j ∈ S, a j : ℕ) : ℕ∞) :=
    sum_eq_of_finset_list_lem_2 h_step_702 hT hC hxC U hxU a h_step_16576
  have h_step_30 : sheafFinsetCardDef_4 T.ideal T.mult T.boundary S.card S C :=
    ⟨rfl, hC, by rw [h_step_26621]; exact_mod_cast hc⟩
  have aux_sym_3753 : 1 ≤ S.card := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hp
    · exfalso
      have hS0 : S = ∅ := Finset.card_eq_zero.1 h0
      rw [hS0, Finset.sum_empty] at hc
      have hm1 : 1 ≤ T.mult := hT.valid.one_le_mult
      omega
    · exact hp
  have hle := (finset_le_of_scheme_sheaf_lem_2 T.ideal T.mult T.boundary ⟨S.card, aux_sym_3753, S, C, h_step_30⟩).2.2
    S.card aux_sym_3753 S C h_step_30
  omega

private theorem eq_of_scheme_sheaf_lem_49 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (aux_sym_5944 : Z = schemeSheafFinsetDef_4 T.boundary (sheafFinsetListDef_2 T.ideal T.mult T.boundary)
      (schemeSheafListDef_46 T.ideal T.mult T.boundary)
      (i_union_lem_6 h_step_702 hT))
    (hπ : AuxNs5124 π Z) (I' : X'.IdealSheafData)
    (hI' : (Z.comap π) ^ T.mult * I' = T.ideal.comap π)
    (J' : Finset (Fin (schemeSheafListDef_23 π Z T.boundary).length))
    (hnew : schemeSheafListDef_36 π Z T.boundary ∉ J') {C' : Set ↥X'}
    (hC' : C' ∈ aux_decl_433 (schemeSheafListDef_23 π Z T.boundary) J') :
    ∃ C : Set ↥T.scheme,
      C ∈ aux_decl_433 T.boundary (schemeSheafFinsetDef π Z T.boundary J') ∧
        C ∉ schemeSheafListDef_46 T.ideal T.mult T.boundary ∧
        sheafDef_15 I' C' = sheafDef_15 T.ideal C := by
  classical
  have h_step_5657 := (eq_of_scheme_sheaf_lem_220 π Z T.boundary J').trans
    (Finset.erase_eq_of_notMem hnew)
  subst aux_sym_5944
  obtain ⟨hoff, C, hC, h_step_16600, -, hgen⟩ :=
    h_step_702.fld_1489 T hT.valid (sheafFinsetListDef_2 T.ideal T.mult T.boundary)
      (schemeSheafListDef_46 T.ideal T.mult T.boundary)
      (subset_of_scheme_sheaf_lem_2 _ _ _)
      (i_union_lem_6 h_step_702 hT) X' π hπ
      (schemeSheafFinsetDef π _ T.boundary J') C' (by rw [h_step_5657]; exact hC')
      (of_scheme_sheaf_lem_231 hC').genericPoint
      (of_scheme_sheaf_lem_95 hC')
  refine ⟨C, hC, h_step_16600, ?_⟩
  have h_step_49427 : π (of_scheme_sheaf_lem_231 hC').genericPoint
      = (of_scheme_sheaf_lem_231 hC).genericPoint :=
    hgen _ (of_scheme_sheaf_lem_95 hC)
  rw [eq_of_scheme_sheaf_lem_327 I' hC', eq_of_scheme_sheaf_lem_327 T.ideal hC,
    ← h_step_49427]
  refine eq_of_scheme_sheaf_lem_245 h_step_702 hT π _ hπ I' hI' _ ?_
  rw [comap_eq_of_scheme_sheaf_lem_77] at hoff
  exact hoff

private theorem card_le_of_scheme_sheaf_lem (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T) (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : AuxNs5124 π (sheafListDef_13 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : ((sheafListDef_13 T.ideal T.mult T.boundary).comap π) ^ T.mult * I' = T.ideal.comap π)
    (hT' : AuxNs982.AuxNs526 (schemeSheafDef_82 T π q I'))
    (J' : Finset (Fin (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary)
      T.boundary).length))
    (hnew : schemeSheafListDef_36 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary ∈ J')
    {C' : Set ↥X'}
    (hC' : C' ∈ aux_decl_433 (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary)
      T.boundary) J')
    (h_step_26621 : (T.mult : ℕ∞) ≤ sheafDef_15 I' C') :
    sheafFinsetListDef_4 T.ideal T.mult T.boundary
        ≤ (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J').card + 1 ∧
      ((schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J').card
          < sheafFinsetListDef_4 T.ideal T.mult T.boundary →
        sheafDef_15 I' C' < auxDef_4097 T.ideal T.mult T.boundary) := by
  classical
  have h_step_22593 : IsGenericPoint (of_scheme_sheaf_lem_231 hC').genericPoint C' :=
    of_scheme_sheaf_lem_95 hC'
  have h_step_15498 : (of_scheme_sheaf_lem_231 hC').genericPoint ∈ C' := by
    have h0 : (of_scheme_sheaf_lem_231 hC').genericPoint ∈
        closure ({(of_scheme_sheaf_lem_231 hC').genericPoint} : Set ↥X') :=
      subset_closure rfl
    rwa [h_step_22593] at h0
  have aux_sym_2075 : ∀ i : Fin (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary)
      T.boundary).length, i ∈ J' →
      C' ⊆ (↑((schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary)
        T.boundary).get i).support : Set ↥X') := by
    intro i hi
    exact (h_step_702.aux_sym_3488 (schemeSheafDef_82 T π q I') hT'.valid J' C' hC' i).2 hi
  have h_step_45840 : (of_scheme_sheaf_lem_231 hC').genericPoint ∈
      ((sheafListDef_13 T.ideal T.mult T.boundary).comap π).support := by
    have h1 := aux_sym_2075 _ hnew
    rw [comap_eq_of_scheme_sheaf_lem_213] at h1
    exact h1 h_step_15498
  have h_step_18753 : π (of_scheme_sheaf_lem_231 hC').genericPoint ∈
      (sheafListDef_13 T.ideal T.mult T.boundary).support :=
    Scheme.IdealSheafData.comap_of_sheaf_lem_21.1 h_step_45840
  have h_step_52504 : π (of_scheme_sheaf_lem_231 hC').genericPoint ∈
      (↑(sheafListDef_13 T.ideal T.mult T.boundary).support : Set ↥T.scheme) := h_step_18753
  rw [aux_lem_31092 h_step_702 hT h, i_union_eq_of_scheme_sheaf_lem] at h_step_52504
  obtain ⟨C₀, h_step_6923, h_step_27533⟩ := h_step_52504
  have h_step_54659 : π (of_scheme_sheaf_lem_231 hC').genericPoint ∈ aux_sym_2398 T.ideal T.mult :=
    aux_subset_lem_113 h_step_702 hT h h_step_18753
  obtain ⟨U, hU, a, h_step_16576⟩ := hT.fld_2710 _ h_step_54659
  have h_step_2030 := sum_mem_of_scheme_sheaf_lem h_step_702 hT h π q hπ I' hI' hT' hnew hC'
    U hU a h_step_16576 h_step_6923 h_step_27533
  have h_step_13390 : C₀ ∈ aux_decl_433 T.boundary (sheafFinsetListDef_2 T.ideal T.mult T.boundary) :=
    subset_of_scheme_sheaf_lem_2 _ _ _ h_step_6923
  have h_step_25726 : sheafDef_15 T.ideal C₀
      = ((∑ j ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
    sum_eq_of_finset_list_lem_2 h_step_702 hT h_step_13390 h_step_27533 U hU a h_step_16576
  have h_step_23630 : sheafDef_15 T.ideal C₀ = auxDef_4097 T.ideal T.mult T.boundary :=
    ((iff_of_scheme_sheaf_lem_9 _ _ _ C₀).1 h_step_6923).2
  rw [h_step_25726] at h_step_2030
  obtain ⟨S1, hS1⟩ : ∃ s : ℕ, s = ∑ i ∈ schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary)
      T.boundary J', a i := ⟨_, rfl⟩
  obtain ⟨aux_sym_7370, hS2⟩ : ∃ s : ℕ, s = ∑ j ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary, a j :=
    ⟨_, rfl⟩
  rw [← hS1, ← hS2] at h_step_2030
  have h_step_44482 : sheafDef_15 I' C' < ⊤ := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_ne (le_top : ((S1 : ℕ∞) + (aux_sym_7370 : ℕ∞)) ≤ ⊤) ?_)
    · rw [← h_step_2030]
      exact le_self_add
    · intro hc
      have hcc : ((S1 + aux_sym_7370 : ℕ) : ℕ∞) = ⊤ := by rw [Nat.cast_add]; exact hc
      simp at hcc
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt h_step_44482)
  have hnm : n + T.mult = S1 + aux_sym_7370 := by
    have aux_sym_514 : ((n + T.mult : ℕ) : ℕ∞) = ((S1 + aux_sym_7370 : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_add, hn]
      exact h_step_2030
    exact_mod_cast aux_sym_514
  have hmn : T.mult ≤ n := by
    have hc3 : ((T.mult : ℕ) : ℕ∞) ≤ ((n : ℕ) : ℕ∞) := by rw [hn]; exact h_step_26621
    exact_mod_cast hc3
  by_cases hk : (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J').card
      < sheafFinsetListDef_4 T.ideal T.mult T.boundary
  · have h_step_11262 : ∀ j ∈ schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J',
        π (of_scheme_sheaf_lem_231 hC').genericPoint ∈ (T.boundary.get j).support := by
      intro j hj
      have h1 := aux_sym_2075 _ ((iff_of_scheme_sheaf_lem_6 _ _ _ _ j).1 hj)
      rw [eq_of_scheme_sheaf_lem_241] at h1
      have h2 : (of_scheme_sheaf_lem_231 hC').genericPoint ∈
          (schemeSheafDef_9 π (sheafListDef_13 T.ideal T.mult T.boundary)
            (T.boundary.get j)).support := h1 h_step_15498
      have h3 : (of_scheme_sheaf_lem_231 hC').genericPoint ∈
          ((T.boundary.get j).comap π).support :=
        Scheme.IdealSheafData.support_antitone (comap_le_of_scheme_sheaf_lem_15 π _ _) h2
      exact Scheme.IdealSheafData.comap_of_sheaf_lem_21.1 h3
    have hp : S1 < T.mult := by
      rw [hS1]
      exact sum_lt_of_finset_card_lem h_step_702 hT hU a h_step_16576 _ h_step_11262 hk
    have h_step_5907 : (sheafFinsetListDef_2 T.ideal T.mult T.boundary).card
        = sheafFinsetListDef_4 T.ideal T.mult T.boundary := card_eq_lem_95 h_step_702 hT h
    have h_step_20255 : ∀ j ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary,
        π (of_scheme_sheaf_lem_231 hC').genericPoint ∈ (T.boundary.get j).support := by
      intro j hj
      exact (iff_of_finset_lem_43 h_step_702 hT h_step_13390 j).2 hj h_step_27533
    obtain ⟨j₀, h_step_15814, h_step_47403⟩ : ∃ j₀ ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary,
        j₀ ∉ schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J' := by
      by_contra hc
      push Not at hc
      have hsub : sheafFinsetListDef_2 T.ideal T.mult T.boundary
          ⊆ schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J' :=
        fun j hj => hc j hj
      have hcc := Finset.card_le_card hsub
      omega
    have h_step_18821 : (∑ j ∈ (sheafFinsetListDef_2 T.ideal T.mult T.boundary).erase j₀, a j) < T.mult := by
      refine sum_lt_of_finset_card_lem h_step_702 hT hU a h_step_16576 _
        (fun j hj => h_step_20255 j (Finset.mem_of_mem_erase hj)) ?_
      have hce := Finset.card_erase_of_mem h_step_15814
      omega
    have hsplit : (∑ j ∈ (sheafFinsetListDef_2 T.ideal T.mult T.boundary).erase j₀, a j) + a j₀ = aux_sym_7370 := by
      rw [hS2]
      exact Finset.sum_erase_add _ _ h_step_15814
    have h_step_12788 : T.mult ≤ ∑ j ∈ insert j₀ (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary)
        T.boundary J'), a j := by
      rw [Finset.sum_insert h_step_47403, ← hS1]
      omega
    have h_step_7127 : π (of_scheme_sheaf_lem_231 hC').genericPoint ∈
        (↑(sheafFinsetListDef T.boundary (insert j₀ (schemeSheafFinsetDef π
          (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J'))).support : Set ↥T.scheme) := by
      refine mem_of_scheme_sheaf_lem_33 T.boundary _ _ ?_
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj2
      · exact h_step_20255 _ h_step_15814
      · exact h_step_11262 _ hj2
    obtain ⟨C, hxC, h_step_54506⟩ :=
      mem_of_scheme_sheaf_lem_2 T.boundary _ _ h_step_7127
    have h_step_27376 : sheafDef_15 T.ideal C
        = ((∑ j ∈ insert j₀ (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary)
            T.boundary J'), a j : ℕ) : ℕ∞) :=
      sum_eq_of_finset_list_lem_2 h_step_702 hT h_step_54506 hxC U hU a h_step_16576
    have h_step_30 : sheafFinsetCardDef_4 T.ideal T.mult T.boundary
        (insert j₀ (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J')).card
        (insert j₀ (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J')) C :=
      ⟨rfl, h_step_54506, by rw [h_step_27376]; exact_mod_cast h_step_12788⟩
    have aux_sym_3753 : 1 ≤ (insert j₀ (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary)
        T.boundary J')).card := Finset.card_pos.2 ⟨j₀, Finset.mem_insert_self _ _⟩
    have h_step_31461 := (finset_le_of_scheme_sheaf_lem_2 T.ideal T.mult T.boundary ⟨_, aux_sym_3753, _, _, h_step_30⟩).2.2
      _ aux_sym_3753 _ _ h_step_30
    have h_step_31628 : (insert j₀ (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary)
        T.boundary J')).card
        ≤ (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J').card + 1 :=
      Finset.card_insert_le _ _
    refine ⟨by omega, fun _ => ?_⟩
    rw [← hn, ← h_step_23630, h_step_25726, ← hS2]
    have hlt : n < aux_sym_7370 := by omega
    exact_mod_cast hlt
  · exact ⟨by omega, fun hc => absurd hc hk⟩

private theorem list_lt_of_scheme_sheaf_lem (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T) (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (h_step_14199 : sheafListDef_13 T.ideal T.mult T.boundary =
      schemeSheafFinsetDef_4 T.boundary (sheafFinsetListDef_2 T.ideal T.mult T.boundary)
        (schemeSheafListDef_46 T.ideal T.mult T.boundary)
        (i_union_lem_6 h_step_702 hT))
    (hπ : AuxNs5124 π (sheafListDef_13 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : ((sheafListDef_13 T.ideal T.mult T.boundary).comap π) ^ T.mult * I' = T.ideal.comap π)
    (hT' : AuxNs982.AuxNs526 (schemeSheafDef_82 T π q I'))
    (h' : sheafFinsetListDef_4 I' T.mult
      (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary) ≠ 0) :
    sheafFinsetListDef_4 T.ideal T.mult T.boundary
        < sheafFinsetListDef_4 I' T.mult
          (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary) ∨
      (sheafFinsetListDef_4 T.ideal T.mult T.boundary
          = sheafFinsetListDef_4 I' T.mult
            (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary) ∧
        (auxDef_4097 I' T.mult
              (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
            < auxDef_4097 T.ideal T.mult T.boundary ∨
          (auxDef_4097 T.ideal T.mult T.boundary
              = auxDef_4097 I' T.mult
                (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary) ∧
            List.Lex (· < ·)
              (AuxNs982.listDef_79 (sheafFinsetListDef_2 T.ideal T.mult T.boundary))
              (AuxNs982.listDef_79
                (sheafFinsetListDef_2 I' T.mult
                  (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary)
                    T.boundary)))))) := by
  classical
  have hA : ∀ (J' : Finset (Fin (schemeSheafListDef_23 π
        (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary).length)) (C' : Set ↥X'),
      C' ∈ aux_decl_433 (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary)
        T.boundary) J' →
      (T.mult : ℕ∞) ≤ sheafDef_15 I' C' → 1 ≤ J'.card →
      sheafFinsetListDef_4 T.ideal T.mult T.boundary ≤ J'.card := by
    intro J' C' hmem h_step_34989 aux_sym_3753
    by_cases hnew : schemeSheafListDef_36 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary ∈ J'
    · have hx := card_le_of_scheme_sheaf_lem h_step_702 hT h π q hπ I' hI' hT' J' hnew hmem
        h_step_34989
      have h_step_31916 := Finset.card_erase_of_mem hnew
      have h_step_5657 := eq_of_scheme_sheaf_lem_220 π (sheafListDef_13 T.ideal T.mult T.boundary)
        T.boundary J'
      have h_step_53942 : (Finset.image (schemeSheafListDef_12 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
            (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J')).card
          = (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J').card :=
        Finset.card_image_of_injective _
          (injective_of_scheme_sheaf_lem_2 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
      rw [h_step_5657] at h_step_53942
      have h1 := hx.1
      omega
    · obtain ⟨C, hC, -, h_step_1728⟩ :=
        eq_of_scheme_sheaf_lem_49 h_step_702 hT π (sheafListDef_13 T.ideal T.mult T.boundary)
          h_step_14199 hπ I' hI' J' hnew hmem
      have h_step_5657 := (eq_of_scheme_sheaf_lem_220 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary
        J').trans (Finset.erase_eq_of_notMem hnew)
      have h_step_53942 : (Finset.image (schemeSheafListDef_12 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
            (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J')).card
          = (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J').card :=
        Finset.card_image_of_injective _
          (injective_of_scheme_sheaf_lem_2 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
      rw [h_step_5657] at h_step_53942
      have h_step_30 : sheafFinsetCardDef_4 T.ideal T.mult T.boundary
          (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J').card
          (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J') C :=
        ⟨rfl, hC, by rw [← h_step_1728]; exact h_step_34989⟩
      have h_step_12345 : 1 ≤ (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary)
          T.boundary J').card := by omega
      have hle := (finset_le_of_scheme_sheaf_lem_2 T.ideal T.mult T.boundary ⟨_, h_step_12345, _, _, h_step_30⟩).2.2
        _ h_step_12345 _ _ h_step_30
      omega
  obtain ⟨J₁, C₁, h_step_32361⟩ := finset_exists_of_scheme_sheaf_lem I' T.mult
    (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary) h'
  have h_step_360 : J₁.card = sheafFinsetListDef_4 I' T.mult
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary) ∧
      C₁ ∈ aux_decl_433 (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary)
        T.boundary) J₁ ∧ (T.mult : ℕ∞) ≤ sheafDef_15 I' C₁ := h_step_32361
  obtain ⟨h_step_33525, h_step_54603, h_step_2524⟩ := h_step_360
  have h_step_7027 : 1 ≤ J₁.card := by
    rw [h_step_33525]
    exact Nat.pos_of_ne_zero h'
  have h_step_590 : sheafFinsetListDef_4 T.ideal T.mult T.boundary
      ≤ sheafFinsetListDef_4 I' T.mult
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary) := by
    rw [← h_step_33525]
    exact hA J₁ C₁ h_step_54603 h_step_2524 h_step_7027
  rcases lt_or_eq_of_le h_step_590 with hlt | heq
  · exact Or.inl hlt
  refine Or.inr ⟨heq, ?_⟩
  have h_step_41205 : ∃ C : Set ↥X',
      sheafFinsetCardDef_4 I' T.mult
          (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
          (sheafFinsetListDef_4 I' T.mult
            (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary))
          (sheafFinsetListDef_2 I' T.mult
            (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)) C ∧
        sheafDef_15 I' C = auxDef_4097 I' T.mult
          (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary) :=
    (finset_list_lt_lem h_step_702 hT' h').1
  obtain ⟨C', h_step_13403, h_step_53412⟩ := h_step_41205
  have h_step_19651 : (sheafFinsetListDef_2 I' T.mult
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)).card
        = sheafFinsetListDef_4 I' T.mult
          (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary) ∧
      C' ∈ aux_decl_433 (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
        (sheafFinsetListDef_2 I' T.mult
          (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)) ∧
      (T.mult : ℕ∞) ≤ sheafDef_15 I' C' := h_step_13403
  obtain ⟨h_step_4245, h_step_42104, h_step_49942⟩ := h_step_19651
  by_cases hnew : schemeSheafListDef_36 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary ∈
      sheafFinsetListDef_2 I' T.mult
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
  · left
    have hx := card_le_of_scheme_sheaf_lem h_step_702 hT h π q hπ I' hI' hT' _ hnew h_step_42104
      h_step_49942
    have h_step_31916 := Finset.card_erase_of_mem hnew
    have h_step_5657 := eq_of_scheme_sheaf_lem_220 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary
      (sheafFinsetListDef_2 I' T.mult
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary))
    have h_step_53942 : (Finset.image (schemeSheafListDef_12 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
          (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary
            (sheafFinsetListDef_2 I' T.mult
              (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary)
                T.boundary)))).card
        = (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary
            (sheafFinsetListDef_2 I' T.mult
              (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary)
                T.boundary))).card :=
      Finset.card_image_of_injective _
        (injective_of_scheme_sheaf_lem_2 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
    rw [h_step_5657] at h_step_53942
    have h_step_48220 : sheafFinsetListDef_4 I' T.mult
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary) ≠ 0 := h'
    have hpos : 1 ≤ (sheafFinsetListDef_2 I' T.mult
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)).card := by
      rw [h_step_4245]
      exact Nat.pos_of_ne_zero h_step_48220
    have h_step_28252 : (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary
        (sheafFinsetListDef_2 I' T.mult
          (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary))).card
        < sheafFinsetListDef_4 T.ideal T.mult T.boundary := by omega
    rw [← h_step_53412]
    exact hx.2 h_step_28252
  · obtain ⟨C, hC, h_step_16600, h_step_1728⟩ :=
      eq_of_scheme_sheaf_lem_49 h_step_702 hT π (sheafListDef_13 T.ideal T.mult T.boundary)
        h_step_14199 hπ I' hI' _ hnew h_step_42104
    have h_step_25599 := (eq_of_scheme_sheaf_lem_220 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary
      (sheafFinsetListDef_2 I' T.mult
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary))).trans
      (Finset.erase_eq_of_notMem hnew)
    have h_step_53942 : (Finset.image (schemeSheafListDef_12 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
          (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary
            (sheafFinsetListDef_2 I' T.mult
              (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary)
                T.boundary)))).card
        = (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary
            (sheafFinsetListDef_2 I' T.mult
              (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary)
                T.boundary))).card :=
      Finset.card_image_of_injective _
        (injective_of_scheme_sheaf_lem_2 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
    rw [h_step_25599] at h_step_53942
    have h_step_18668 : (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary
        (sheafFinsetListDef_2 I' T.mult
          (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary))).card
        = sheafFinsetListDef_4 T.ideal T.mult T.boundary := by
      rw [← h_step_53942, h_step_4245]
      exact heq.symm
    have h_step_34844 : (T.mult : ℕ∞) ≤ sheafDef_15 T.ideal C := by
      rw [← h_step_1728]
      exact h_step_49942
    have h_step_17629 : sheafFinsetCardDef_4 T.ideal T.mult T.boundary
        (sheafFinsetListDef_4 T.ideal T.mult T.boundary)
        (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary
          (sheafFinsetListDef_2 I' T.mult
            (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary))) C :=
      ⟨h_step_18668, hC, h_step_34844⟩
    have h_step_11949 : auxDef_4097 I' T.mult
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
        ≤ auxDef_4097 T.ideal T.mult T.boundary := by
      rw [← h_step_53412, h_step_1728]
      exact (finset_le_lem_14 h_step_702 hT h).2.1 _ _ h_step_17629
    rcases lt_or_eq_of_le h_step_11949 with aux_sym_6589 | aux_sym_6589
    · exact Or.inl aux_sym_6589
    refine Or.inr ⟨aux_sym_6589.symm, ?_⟩
    have h_step_38180 : sheafDef_15 T.ideal C = auxDef_4097 T.ideal T.mult T.boundary := by
      rw [← h_step_1728, h_step_53412, aux_sym_6589]
    have h_step_24893 : auxDef_13083 T.ideal T.mult T.boundary
        (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary
          (sheafFinsetListDef_2 I' T.mult
            (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary))) :=
      ⟨C, h_step_17629, h_step_38180⟩
    have h_step_1841 := (finset_list_lt_lem h_step_702 hT h).2 _ h_step_24893
    have aux_sym_2720 : AuxNs982.listDef_79 (sheafFinsetListDef_2 I' T.mult
          (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary))
        = AuxNs982.listDef_79
          (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary
            (sheafFinsetListDef_2 I' T.mult
              (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary))) := by
      conv_lhs => rw [← h_step_25599]
      exact finset_eq_of_scheme_sheaf_lem_5 π (sheafListDef_13 T.ideal T.mult T.boundary)
        T.boundary _
    rcases trichotomous_of (List.Lex (· < ·))
        (AuxNs982.listDef_79 (sheafFinsetListDef_2 T.ideal T.mult T.boundary))
        (AuxNs982.listDef_79
          (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary
            (sheafFinsetListDef_2 I' T.mult
              (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary))))
      with h_step_20954 | h_step_45151 | h_step_20954
    · rw [aux_sym_2720]
      exact h_step_20954
    · exfalso
      have h_step_33929 : schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary
            (sheafFinsetListDef_2 I' T.mult
              (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary))
          = sheafFinsetListDef_2 T.ideal T.mult T.boundary := by
        ext j
        constructor
        · intro hj
          have h1 : (j : ℕ) ∈ AuxNs982.listDef_79
              (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary
                (sheafFinsetListDef_2 I' T.mult
                  (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary)
                    T.boundary))) := (AuxNs982.iff_of_finset_lem_64 _ _).2 ⟨j, hj, rfl⟩
          rw [← h_step_45151] at h1
          obtain ⟨aux_sym_4350, hj2, h_step_51869⟩ := (AuxNs982.iff_of_finset_lem_64 _ _).1 h1
          have h_step_48618 : aux_sym_4350 = j := Fin.val_injective h_step_51869
          rwa [h_step_48618] at hj2
        · intro hj
          have h1 : (j : ℕ) ∈ AuxNs982.listDef_79
              (sheafFinsetListDef_2 T.ideal T.mult T.boundary) :=
            (AuxNs982.iff_of_finset_lem_64 _ _).2 ⟨j, hj, rfl⟩
          rw [h_step_45151] at h1
          obtain ⟨aux_sym_4350, hj2, h_step_51869⟩ := (AuxNs982.iff_of_finset_lem_64 _ _).1 h1
          have h_step_48618 : aux_sym_4350 = j := Fin.val_injective h_step_51869
          rwa [h_step_48618] at hj2
      apply h_step_16600
      refine (iff_of_scheme_sheaf_lem_9 _ _ _ C).2 ⟨⟨?_, ?_, ?_⟩, h_step_38180⟩
      · exact card_eq_lem_95 h_step_702 hT h
      · rw [← h_step_33929]
        exact hC
      · exact h_step_34844
    · exact absurd h_step_20954 h_step_1841

theorem aux_eq_zero_lem_677 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0) :
    sheafFinsetListDef_4 (comapDef_8 T).ideal (comapDef_8 T).mult
        (comapDef_8 T).boundary = 0 ∨
      AuxNs982.AuxNs411.AuxStruct24 (AuxNs982.aux_sym_110 T.ideal T.mult T.boundary)
        (AuxNs982.aux_sym_110 (comapDef_8 T).ideal (comapDef_8 T).mult
          (comapDef_8 T).boundary) := by
  classical
  by_cases h' : sheafFinsetListDef_4 (comapDef_8 T).ideal (comapDef_8 T).mult
      (comapDef_8 T).boundary = 0
  · exact Or.inl h'
  refine Or.inr ?_
  have hT' : AuxNs982.AuxNs526
      (schemeSheafDef_82 T (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary))
        (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary) ≫ T.aux_sym_535)
        (aux_decl_96 (T.ideal.comap (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary)))
          ((sheafListDef_13 T.ideal T.mult T.boundary).comap
            (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary))) T.mult)) :=
    aux_lem_26722 h_step_702 hT h
  have hI' : ((sheafListDef_13 T.ideal T.mult T.boundary).comap
        (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary))) ^ T.mult *
      aux_decl_96 (T.ideal.comap (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary)))
        ((sheafListDef_13 T.ideal T.mult T.boundary).comap
          (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary))) T.mult
      = T.ideal.comap (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary)) :=
    eq_of_scheme_sheaf_lem_369 _ _ _ (sheaf_comap_exists_lem h_step_702 hT h)
  exact list_lt_of_scheme_sheaf_lem h_step_702 hT h
    (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary))
    (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary) ≫ T.aux_sym_535)
    (aux_lem_17968 h_step_702 hT h) (AuxNs4921.of_scheme_sheaf_lem_57 _) _ hI' hT' h'

noncomputable def finsetDef_177 (T : AuxNs6492.{u}) : ℕ :=
  {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      sheafFinsetCardDef_4 T.ideal T.mult T.boundary (sheafFinsetListDef_4 T.ideal T.mult T.boundary) p.1 p.2 ∧
        sheafDef_15 T.ideal p.2 = auxDef_4097 T.ideal T.mult T.boundary}.ncard

noncomputable def auxDef_1563 (D : ℕ) (T : AuxNs6492.{u}) :
    Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (D - sheafFinsetListDef_4 T.ideal T.mult T.boundary,
    toLex ((auxDef_4097 T.ideal T.mult T.boundary).toNat, finsetDef_177 T))

private theorem aux_lt_lem_1266 {a b : ℕ∞} (hab : a < b) (hb : b ≠ ⊤) :
    a.toNat < b.toNat := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hb
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hab)
  subst hn
  subst hm
  have hmn : m < n := by exact_mod_cast hab
  simpa using hmn

private theorem aux_lt_lem_1299 {D : ℕ} {T1 aux_sym_1183 : AuxNs6492.{u}}
    (aux_sym_5024 :
      D - sheafFinsetListDef_4 T1.ideal T1.mult T1.boundary
          < D - sheafFinsetListDef_4 aux_sym_1183.ideal aux_sym_1183.mult aux_sym_1183.boundary ∨
        (D - sheafFinsetListDef_4 T1.ideal T1.mult T1.boundary
            = D - sheafFinsetListDef_4 aux_sym_1183.ideal aux_sym_1183.mult aux_sym_1183.boundary ∧
          ((auxDef_4097 T1.ideal T1.mult T1.boundary).toNat
              < (auxDef_4097 aux_sym_1183.ideal aux_sym_1183.mult aux_sym_1183.boundary).toNat ∨
            ((auxDef_4097 T1.ideal T1.mult T1.boundary).toNat
                = (auxDef_4097 aux_sym_1183.ideal aux_sym_1183.mult aux_sym_1183.boundary).toNat ∧
              finsetDef_177 T1 < finsetDef_177 aux_sym_1183)))) :
    auxDef_1563 D T1 < auxDef_1563 D aux_sym_1183 := by
  have hgen : ∀ {a b c a' b' c' : ℕ},
      (a < a' ∨ (a = a' ∧ (b < b' ∨ (b = b' ∧ c < c')))) →
      (toLex (a, toLex (b, c)) : Lex (ℕ × Lex (ℕ × ℕ)))
        < toLex (a', toLex (b', c')) := by
    intro a b c a' b' c' hh
    rcases hh with h1 | ⟨rfl, h1⟩
    · exact Prod.Lex.left _ _ h1
    · refine Prod.Lex.right _ ?_
      rcases h1 with h2 | ⟨rfl, h2⟩
      · exact Prod.Lex.left _ _ h2
      · exact Prod.Lex.right _ h2
  exact hgen aux_sym_5024

theorem aux_lt_lem_407 (h_step_702 : AuxNs4130.{u}) {D : ℕ} {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0)
    (hD : schemeDef_59 T.scheme ≤ D)
    (h' : sheafFinsetListDef_4 (comapDef_8 T).ideal (comapDef_8 T).mult
      (comapDef_8 T).boundary ≠ 0) :
    auxDef_1563 D (comapDef_8 T) < auxDef_1563 D T := by
  classical
  have h_step_36151 : AuxNs982.AuxNs526 (comapDef_8 T) :=
    aux_lem_26722 h_step_702 hT h
  have h_step_34638 := (aux_eq_zero_lem_677 h_step_702 hT h).resolve_left h'
  have h_step_42090 :
      sheafFinsetListDef_4 T.ideal T.mult T.boundary
          < sheafFinsetListDef_4 (comapDef_8 T).ideal (comapDef_8 T).mult
              (comapDef_8 T).boundary ∨
        (sheafFinsetListDef_4 T.ideal T.mult T.boundary
            = sheafFinsetListDef_4 (comapDef_8 T).ideal (comapDef_8 T).mult
                (comapDef_8 T).boundary ∧
          (auxDef_4097 (comapDef_8 T).ideal (comapDef_8 T).mult
                (comapDef_8 T).boundary
              < auxDef_4097 T.ideal T.mult T.boundary ∨
            (auxDef_4097 T.ideal T.mult T.boundary
                = auxDef_4097 (comapDef_8 T).ideal (comapDef_8 T).mult
                    (comapDef_8 T).boundary ∧
              List.Lex (· < ·)
                (AuxNs982.listDef_79 (sheafFinsetListDef_2 T.ideal T.mult T.boundary))
                (AuxNs982.listDef_79
                  (sheafFinsetListDef_2 (comapDef_8 T).ideal (comapDef_8 T).mult
                    (comapDef_8 T).boundary))))) := h_step_34638
  refine aux_lt_lem_1299 ?_
  rcases h_step_42090 with hrank | ⟨hrank, h_step_12352⟩
  · left
    obtain ⟨J, C, h_step_30⟩ :=
      finset_exists_of_scheme_sheaf_lem (comapDef_8 T).ideal (comapDef_8 T).mult
        (comapDef_8 T).boundary h'
    unfold sheafFinsetCardDef_4 at h_step_30
    obtain ⟨hcard, h_step_27299, -⟩ := h_step_30
    have hlt : J.card < schemeDef_59 (comapDef_8 T).scheme :=
      h_step_702.fld_1278 (comapDef_8 T) h_step_36151.valid J ⟨C, h_step_27299⟩
    have hdim : schemeDef_59 (comapDef_8 T).scheme ≤ D :=
      le_trans (aux_le_lem_3413 h_step_702 hT h) hD
    omega
  · right
    refine ⟨by rw [hrank], ?_⟩
    rcases h_step_12352 with aux_sym_1515 | ⟨aux_sym_1515, hpos⟩
    · left
      exact aux_lt_lem_1266 aux_sym_1515 (finset_le_lem_14 h_step_702 hT h).2.2.2.ne
    · right
      refine ⟨by rw [aux_sym_1515], ?_⟩
      exact lt_of_scheme_sheaf_lem_9 h_step_702 hT h
        (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary))
        (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary) ≫ T.aux_sym_535)
        (AuxNs4921.of_scheme_sheaf_lem_57 _)
        (aux_decl_96 (T.ideal.comap (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary)))
          ((sheafListDef_13 T.ideal T.mult T.boundary).comap
            (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary))) T.mult)
        (eq_of_scheme_sheaf_lem_369 _ _ _ (sheaf_comap_exists_lem h_step_702 hT h))
        h_step_36151 h' hrank.symm aux_sym_1515.symm

private theorem list_comap_eq_of_scheme_lem_6 {X Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian Y] (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (Z : X.IdealSheafData) (Z' : Y.IdealSheafData) (aux_sym_5944 : Z' = Z.comap g)
    (I : X.IdealSheafData) (m : ℕ) (L : List X.IdealSheafData) (L' : List Y.IdealSheafData)
    (hL : AuxNs6492.AuxNs1775 (List.map (fun D => D.comap g) L) L')
    (aux_sym_2075 : ∃ J : (AuxNs4921 Z).IdealSheafData,
      (Z.comap (AuxNs4921.proj Z)) ^ m * J = I.comap (AuxNs4921.proj Z))
    (h_step_37375 : ∃ J : (AuxNs4921 Z').IdealSheafData,
      (Z'.comap (AuxNs4921.proj Z')) ^ m * J = (I.comap g).comap (AuxNs4921.proj Z'))
    (hBC : AuxNs5124 (CategoryTheory.Limits.pullback.snd (AuxNs4921.proj Z) g) (Z.comap g)) :
    ∃ φ : AuxNs4921 Z' ⟶ AuxNs4921 Z, AlgebraicGeometry.Flat φ ∧
      φ ≫ AuxNs4921.proj Z = AuxNs4921.proj Z' ≫ g ∧
        aux_decl_96 ((I.comap g).comap (AuxNs4921.proj Z')) (Z'.comap (AuxNs4921.proj Z')) m =
            (aux_decl_96 (I.comap (AuxNs4921.proj Z)) (Z.comap (AuxNs4921.proj Z)) m).comap φ ∧
          AuxNs6492.AuxNs1775
            (List.map (fun D => D.comap φ) (schemeSheafListDef_23 (AuxNs4921.proj Z) Z L))
            (schemeSheafListDef_23 (AuxNs4921.proj Z') Z' L') := by
  classical
  have : AlgebraicGeometry.IsNoetherian (AuxNs4921 Z) :=
    of_scheme_sheaf_lem_34 (AuxNs4921.of_scheme_sheaf_lem_57 Z)
  have : AlgebraicGeometry.IsNoetherian (AuxNs4921 Z') :=
    of_scheme_sheaf_lem_34 (AuxNs4921.of_scheme_sheaf_lem_57 Z')
  have h_step_47180 : AuxNs5124 (AuxNs4921.proj Z') (Z.comap g) := by
    rw [← aux_sym_5944]
    exact AuxNs4921.of_scheme_sheaf_lem_57 Z'
  obtain ⟨e, hsnd⟩ := h_step_47180.aux_lem_11617 hBC
  obtain ⟨φ, hφ⟩ : ∃ φ : AuxNs4921 Z' ⟶ AuxNs4921 Z, φ = e.hom ≫
      CategoryTheory.Limits.pullback.fst (AuxNs4921.proj Z) g := ⟨_, rfl⟩
  have hcomm : φ ≫ AuxNs4921.proj Z = AuxNs4921.proj Z' ≫ g := by
    rw [hφ, Category.assoc, CategoryTheory.Limits.pullback.condition, ← Category.assoc, hsnd]
  have hsq : IsPullback φ (AuxNs4921.proj Z') (AuxNs4921.proj Z) g := by
    refine IsPullback.of_iso_pullback ⟨hcomm⟩ e ?_ hsnd
    exact hφ.symm
  have hF : (Z.comap (AuxNs4921.proj Z)).comap φ = Z'.comap (AuxNs4921.proj Z') := by
    have h1 : (Z.comap (AuxNs4921.proj Z)).comap φ = (Z.comap g).comap (AuxNs4921.proj Z') := by
      simp only [← Scheme.IdealSheafData.comap_comp]
      rw [hcomm]
    rw [h1, ← aux_sym_5944]
  have hI : (I.comap (AuxNs4921.proj Z)).comap φ = (I.comap g).comap (AuxNs4921.proj Z') := by
    simp only [← Scheme.IdealSheafData.comap_comp]
    rw [hcomm]
  refine ⟨φ, ?_, hcomm, ?_, ?_⟩
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Flat) hsq.flip ‹AlgebraicGeometry.Flat g›
  · have hc1 : (Z.comap (AuxNs4921.proj Z)) ^ m *
        aux_decl_96 (I.comap (AuxNs4921.proj Z)) (Z.comap (AuxNs4921.proj Z)) m = I.comap (AuxNs4921.proj Z) :=
      eq_of_scheme_sheaf_lem_369 _ _ _ aux_sym_2075
    have aux_sym_514 : (Z'.comap (AuxNs4921.proj Z')) ^ m *
        aux_decl_96 ((I.comap g).comap (AuxNs4921.proj Z')) (Z'.comap (AuxNs4921.proj Z')) m =
          (I.comap g).comap (AuxNs4921.proj Z') := eq_of_scheme_sheaf_lem_369 _ _ _ h_step_37375
    have hc3 : (Z'.comap (AuxNs4921.proj Z')) ^ m *
        (aux_decl_96 (I.comap (AuxNs4921.proj Z)) (Z.comap (AuxNs4921.proj Z)) m).comap φ =
          (I.comap g).comap (AuxNs4921.proj Z') := by
      have h4 := congrArg (fun J : (AuxNs4921 Z).IdealSheafData => J.comap φ) hc1
      simpa only [Scheme.IdealSheafData.aux_sym_10190, Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2, hF, hI]
        using h4
    exact (((AuxNs4921.of_scheme_sheaf_lem_57 Z').comap_of_scheme_sheaf_lem_105).pow m).aux_eq_lem_5972
      (aux_sym_514.trans hc3.symm)
  · have hst : ∀ D : X.IdealSheafData, (schemeSheafDef_9 (AuxNs4921.proj Z) Z D).comap φ =
        schemeSheafDef_9 (AuxNs4921.proj Z') Z' (D.comap g) := by
      intro D
      have hD := comap_eq_of_scheme_sheaf_lem_159 (AuxNs4921.proj Z) g
        (AuxNs4921.proj Z') φ hsq Z D (AuxNs4921.of_scheme_sheaf_lem_57 Z)
      rw [← aux_sym_5944] at hD
      exact hD
    have h_step_36500 : (schemeSheafComapDef_21 (AuxNs4921.proj Z) Z).comap φ =
        schemeSheafComapDef_21 (AuxNs4921.proj Z') Z' := by
      rw [comap_eq_of_scheme_sheaf_lem_77, comap_eq_of_scheme_sheaf_lem_77]
      exact hF
    have htop : schemeSheafDef_9 (AuxNs4921.proj Z') Z' (⊤ : Y.IdealSheafData) = ⊤ := by
      have h0 := comap_le_of_scheme_sheaf_lem_15 (AuxNs4921.proj Z') Z' (⊤ : Y.IdealSheafData)
      rw [Scheme.IdealSheafData.comap_top] at h0
      exact top_le_iff.mp h0
    have aux_sym_5060 : List.map (fun D => D.comap φ) (List.map (schemeSheafDef_9 (AuxNs4921.proj Z) Z) L) =
        List.map (schemeSheafDef_9 (AuxNs4921.proj Z') Z') (List.map (fun D => D.comap g) L) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left ?_
      intro D _
      simp only [Function.comp_apply]
      exact hst D
    simp only [schemeSheafListDef_23, List.map_append, List.map_cons, List.map_nil, aux_sym_5060, h_step_36500]
    exact AuxNs982.of_sheaf_list_lem_59
      (AuxNs6492.AuxNs1775.map (schemeSheafDef_9 (AuxNs4921.proj Z') Z') htop hL)
      (AuxNs982.of_sheaf_list_lem_57 _)

theorem comap_exists_of_scheme_sheaf_lem_2 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0)
    {Y : Scheme.{u}} {k' : Type u} [Field k']
    {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ T.scheme} [AlgebraicGeometry.Flat g]
    {E' : List (T.aux_sym_4451 Y k' q g).scheme.IdealSheafData}
    (h_step_42058 : AuxNs6492.AuxNs1775 (T.aux_sym_4451 Y k' q g).boundary E')
    (hT' : AuxNs982.AuxNs526 ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E'))
    (h' : sheafFinsetListDef_4 ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E').ideal
        ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E').mult
        ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E').boundary ≠ 0)
    (h_step_10591 : AuxNs982.AuxNs4614 T Y k' q g)
    (h_step_15121 : sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary = sheafFinsetListDef_4 T.ideal T.mult T.boundary)
    (h_step_41942 : auxDef_4097 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary = auxDef_4097 T.ideal T.mult T.boundary)
    (h_step_31050 : sheafFinsetListDef_2 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary =
      Finset.image (AuxNs982.schemeDef_133 T Y k' q g)
        (sheafFinsetListDef_2 T.ideal T.mult T.boundary)) :
    ∃ g' : (comapDef_8 ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E')).scheme ⟶
        (comapDef_8 T).scheme,
      AlgebraicGeometry.Flat g' ∧
        g' ≫ AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary) =
            AuxNs4921.proj (sheafListDef_13 ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E').ideal
              ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E').mult
              ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E').boundary) ≫ g ∧
          (comapDef_8 ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E')).ideal =
              (comapDef_8 T).ideal.comap g' ∧
            AuxNs6492.AuxNs1775
              ((comapDef_8 T).aux_sym_4451
                  (comapDef_8 ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E')).scheme k'
                  (comapDef_8 ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E')).aux_sym_535
                  g').boundary
              (comapDef_8 ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E')).boundary := by
  classical
  have : AlgebraicGeometry.IsNoetherian T.scheme := hT.valid.aux_lem_606
  have : AlgebraicGeometry.IsNoetherian Y := hT'.valid.aux_lem_606
  have h_step_18917 : AuxNs982.AuxNs526 (T.aux_sym_4451 Y k' q g) :=
    AuxNs982.of_sheaf_list_lem h_step_702
      ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E') hT' (T.aux_sym_4451 Y k' q g).boundary h_step_42058.symm
  have aux_sym_4296 : sheafListDef_13 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
      (T.aux_sym_4451 Y k' q g).boundary = (sheafListDef_13 T.ideal T.mult T.boundary).comap g :=
    AuxNs982.comap_of_scheme_finset_lem_4 h_step_702 T Y k' q g hT h_step_18917 h_step_10591 h_step_15121 h_step_41942
      h_step_31050
  have aux_sym_5944 : sheafListDef_13 ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E').ideal
      ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E').mult
      ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E').boundary =
      (sheafListDef_13 T.ideal T.mult T.boundary).comap g :=
    ((AuxNs982.eq_of_scheme_sheaf_lem_48 (T.aux_sym_4451 Y k' q g).ideal
      (T.aux_sym_4451 Y k' q g).mult h_step_42058).symm).trans aux_sym_4296
  have hL : AuxNs6492.AuxNs1775 (List.map (fun D => D.comap g) T.boundary) E' := h_step_42058
  have hBC : AuxNs5124 (CategoryTheory.Limits.pullback.snd
      (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary)) g)
      ((sheafListDef_13 T.ideal T.mult T.boundary).comap g) :=
    (AuxNs4921.of_scheme_sheaf_lem_57 (sheafListDef_13 T.ideal T.mult T.boundary)).comap_of_scheme_sheaf_lem_77 g
  obtain ⟨φ, aux_sym_10493, hcomm, h_step_30888, aux_sym_7917⟩ :=
    list_comap_eq_of_scheme_lem_6 g (sheafListDef_13 T.ideal T.mult T.boundary)
      (sheafListDef_13 ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E').ideal
        ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E').mult
        ((T.aux_sym_4451 Y k' q g).aux_sym_5079 E').boundary) aux_sym_5944 T.ideal T.mult T.boundary E' hL
      (sheaf_comap_exists_lem h_step_702 hT h)
      (sheaf_comap_exists_lem h_step_702 hT' h') hBC
  exact ⟨φ, aux_sym_10493, hcomm, h_step_30888, aux_sym_7917⟩

end AuxNs6572

end
