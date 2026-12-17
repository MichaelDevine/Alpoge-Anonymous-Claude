import Mathlib
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafList28
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationSubset
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafDerivationEq
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafMvpolyEq2
import Reductions.Scheme.SchemeSheafListMem3
import Reductions.Scheme.SchemeSheafFinsetLe
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

private theorem mem_of_scheme_lem_30 {X : Scheme.{u}} (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1.1 := by
  have hx : x ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by
    rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
    trivial
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨U, hU⟩

private theorem i_sup_le_of_scheme_sheaf_lem_7 {X : Scheme.{u}} {ι : Type}
    (F : ι → X.IdealSheafData) (x : X) (aux_sym_5860 : Ideal (X.presheaf.stalk x))
    (h : ∀ i, sheafIdealDef (F i) x ≤ aux_sym_5860) : sheafIdealDef (iSup F) x ≤ aux_sym_5860 := by
  obtain ⟨U, h_step_43544⟩ := mem_of_scheme_lem_30 x
  have hxU : x ∈ U.1 := h_step_43544
  have h_step_21540 : (iSup F).ideal U = ⨆ i, (F i).ideal U := by
    simp only [Scheme.IdealSheafData.ideal_iSup, iSup_apply]
  rw [ideal_eq_of_sheaf_lem_2 _ x U hxU, h_step_21540, (Ideal.gc_map_comap _).l_iSup]
  refine iSup_le fun i => ?_
  rw [← ideal_eq_of_sheaf_lem_2 (F i) x U hxU]
  exact h i

private theorem finset_list_eq_lem_7 (w : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map w).sum = ∑ j ∈ Finset.range n, w j := by
  induction n with
  | zero => simp
  | succ t ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

private theorem list_prod_eq_zero_of_scheme_lem {X : Scheme.{u}} (f : ℕ → X.IdealSheafData) (s n : ℕ) :
    ((List.range (n + 1)).map (fun j => f j ^ (if j = 0 then s else 0))).prod = f 0 ^ s := by
  induction n with
  | zero => simp
  | succ t ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      simp

private theorem sum_prod_mem_of_scheme_lem {X : Scheme.{u}} (x : X)
    (g : ℕ → X.IdealSheafData) (w : ℕ → ℕ) (h : ∀ j, x ∈ aux_sym_2398 (g j) (w j)) (l : List ℕ) :
    x ∈ aux_sym_2398 ((l.map g).prod) ((l.map w).sum) := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      rw [eq_of_sheaf_lem_53]
      exact Set.mem_univ x
  | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact subset_of_sheaf_lem_6 _ _ _ _ ⟨h a, ih⟩

theorem subset_of_scheme_sheaf_lem_17 (k : Type u) [Field k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (A : Y.IdealSheafData) (m n : ℕ) :
    aux_sym_2398 A m ⊆ aux_sym_2398 (schemeSheafFinsetDef_3 k p A m n) n := by
  intro x hx
  rw [local_ring_iff_of_sheaf_lem_3, finset_list_le_of_scheme_lem]
  refine i_sup_le_of_scheme_sheaf_lem_7 _ x _ ?_
  rintro ⟨c, hc⟩
  refine (local_ring_iff_of_sheaf_lem_3 _ n x).mp ?_
  have key := sum_prod_mem_of_scheme_lem x (fun j => schemeSheafDef_58 k p j A ^ c j)
      (fun j => c j * (m - j))
      (fun j => subset_of_sheaf_lem_4 _ _ _
        (subset_of_scheme_sheaf_lem_4 k p A j m hx)) (List.range m)
  have hn : n ≤ ((List.range m).map (fun j => c j * (m - j))).sum := by
    rw [finset_list_eq_lem_7]
    refine le_trans hc (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ => Nat.mul_comm _ _
  exact subset_of_sheaf_lem_2 _ hn key

theorem eq_of_scheme_sheaf_lem_183 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (A : X.IdealSheafData)
    (m : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    aux_sym_2398 (A ^ s) (m * s) = aux_sym_2398 A m := by
  rw [mul_comm]
  exact eq_of_scheme_sheaf_lem_197 k p A hs m

theorem eq_of_scheme_sheaf_lem_16 (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I J : X.IdealSheafData) (m : ℕ)
    {s : ℕ} (hs : 1 ≤ s) (h1 : I ^ s ≤ J) (h2 : J ≤ schemeSheafFinsetDef_3 k p I m (m * s)) :
    aux_sym_2398 J (m * s) = aux_sym_2398 I m := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← eq_of_scheme_sheaf_lem_183 k p I m hs]
    exact subset_of_sheaf_lem_3 h1 (m * s)
  · exact fun x hx => subset_of_sheaf_lem_3 h2 (m * s)
      (subset_of_scheme_sheaf_lem_17 k p I m (m * s) hx)

theorem le_of_scheme_sheaf_lem_13 (k : Type u) [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    I ^ s ≤ schemeSheafFinsetDef_3 k p I m (m * s) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hsum : (m' + 1) * s ≤
      ∑ j ∈ Finset.range (m' + 1), (m' + 1 - j) * (if j = 0 then s else 0) := by
    have h := Finset.sum_eq_single_of_mem (s := Finset.range (m' + 1))
      (f := fun j => (m' + 1 - j) * (if j = 0 then s else 0)) 0
      (Finset.mem_range.mpr (Nat.succ_pos m'))
      (fun b _ hb => by simp [hb])
    rw [h]
    simp
  have hle := le_iSup
    (fun c : {c : ℕ → ℕ // (m' + 1) * s ≤ ∑ j ∈ Finset.range (m' + 1), (m' + 1 - j) * c j} =>
      ((List.range (m' + 1)).map (fun j => schemeSheafDef_58 k p j I ^ (c.1 j))).prod)
    ⟨fun j => if j = 0 then s else 0, hsum⟩
  rw [finset_list_le_of_scheme_lem]
  refine le_trans (le_of_eq ?_) hle
  have := list_prod_eq_zero_of_scheme_lem (fun j => schemeSheafDef_58 k p j I) s m'
  rw [this]
  simp

theorem aux_le_lem_5756 {m : ℕ} (hm : 1 ≤ m) :
    ∃ r s : ℕ, m - 1 ≤ r ∧ auxDef_11915 m = r * listDef_53 m ∧ 1 ≤ s ∧ auxDef_11915 m = m * s := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have hm1 : m = 1 := by omega
    subst hm1
    refine ⟨1, 1, by omega, ?_, le_rfl, ?_⟩
    · rw [aux_eq_lem_10377, aux_eq_lem_9654]
    · rw [aux_eq_lem_10377]
  · obtain ⟨t, ht⟩ := aux_lem_4816 m m (by omega) le_rfl
    have h_step_12154 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0, Nat.mul_zero] at ht
        have hpos := aux_lt_lem_1152 m
        omega
      · exact h0
    refine ⟨m - 1, (m - 1) * t, le_rfl, aux_eq_lem_12268 h, ?_, ?_⟩
    · have : 0 < (m - 1) * t := Nat.mul_pos (by omega) h_step_12154
      omega
    · rw [aux_eq_lem_12268 h, ht]
      ring

private theorem le_of_scheme_sheaf_lem_77 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (E : List X.IdealSheafData) (d : AuxStruct155 X)
    (hiso : AlgebraicGeometry.Smooth d.isoZero.hom)
    (h_step_52795 : ∀ i, i < d.length → AuxNs3933 (d.proj i ≫ p) (d.center i) (d.aux_sym_5934 E i)) :
    ∀ i, i ≤ d.length → AlgebraicGeometry.Smooth (d.proj i ≫ p) := by
  intro i
  induction i with
  | zero =>
      intro _
      have := hiso
      rw [AuxStruct155.aux_eq_lem_45]
      infer_instance
  | succ j ih =>
      intro hj
      have := ih (Nat.le_of_succ_le hj)
      have hb := aux_lem_11688 (h_step_52795 j hj) (d.fld_1324 j hj)
      rw [AuxStruct155.aux_sym_4439, Category.assoc]
      exact hb

private theorem le_of_scheme_sheaf_lem_45 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (E : List X.IdealSheafData) (d : AuxStruct155 X)
    (hiso : AlgebraicGeometry.Smooth d.isoZero.hom)
    (h_step_52795 : ∀ i, i < d.length → AuxNs3933 (d.proj i ≫ p) (d.center i) (d.aux_sym_5934 E i)) :
    ∀ i, i ≤ d.length → LocallyOfFiniteType (d.proj i ≫ p) := by
  intro i hi
  have := le_of_scheme_sheaf_lem_77 k p E d hiso h_step_52795 i hi
  infer_instance

private theorem le_of_scheme_sheaf_lem_49 (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (π : P₁ ⟶ P)
    (p₁ : P₁ ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p₁] (hp₁ : p₁ = π ≫ p)
    (Z : P.IdealSheafData) (E : List P.IdealSheafData) (aux_sym_5944 : AuxNs3933 p Z E)
    (hπ : AuxNs5124 π Z) (m s : ℕ) (A B : P.IdealSheafData) (A' B' : P₁.IdealSheafData)
    (hA : A ≤ Z ^ m)
    (hA' : schemeSheafComapDef_21 π Z ^ m * A' = A.comap π)
    (hB' : schemeSheafComapDef_21 π Z ^ (m * s) * B' = B.comap π)
    (h1 : A ^ s ≤ B) (h2 : B ≤ schemeSheafFinsetDef_3 k p A m (m * s)) :
    A' ^ s ≤ B' ∧ B' ≤ schemeSheafFinsetDef_3 k p₁ A' m (m * s) := by
  have : IsLocallyNoetherian P₁ := LocallyOfFiniteType.isLocallyNoetherian p₁
  have : LocallyOfFiniteType (π ≫ p) := by
    rw [← hp₁]
    infer_instance
  have hF : AuxNs5008 (schemeSheafComapDef_21 π Z) := of_scheme_sheaf_lem_269 hπ
  constructor
  · refine hF.le_of_scheme_sheaf_lem_26 (m * s) ?_
    have aux_sym_7610 : (A.comap π) ^ s ≤ B.comap π := by
      rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2]
      exact Scheme.IdealSheafData.comap_mono π h1
    calc schemeSheafComapDef_21 π Z ^ (m * s) * A' ^ s
        = (schemeSheafComapDef_21 π Z ^ m * A') ^ s := by rw [mul_pow, ← pow_mul]
      _ = (A.comap π) ^ s := by rw [hA']
      _ ≤ B.comap π := aux_sym_7610
      _ = schemeSheafComapDef_21 π Z ^ (m * s) * B' := hB'.symm
  · refine hF.le_of_scheme_sheaf_lem_26 (m * s) ?_
    have hct : A' = sheafComapDef_6 π Z A m hπ hA :=
      eq_of_sheaf_comap_lem π Z A m hπ hA A' hA'
    calc schemeSheafComapDef_21 π Z ^ (m * s) * B' = B.comap π := hB'
      _ ≤ (schemeSheafFinsetDef_3 k p A m (m * s)).comap π := Scheme.IdealSheafData.comap_mono π h2
      _ ≤ schemeSheafComapDef_21 π Z ^ (m * s) *
            schemeSheafFinsetDef_3 k p₁ (sheafComapDef_6 π Z A m hπ hA) m (m * s) :=
          comap_le_of_scheme_sheaf_lem_11 k p π p₁ hp₁ Z E aux_sym_5944 hπ A m hA (m * s)
      _ = schemeSheafComapDef_21 π Z ^ (m * s) * schemeSheafFinsetDef_3 k p₁ A' m (m * s) := by rw [hct]

private theorem sheaf_comap_le_of_scheme_lem_2 (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I J : X.IdealSheafData) (m s : ℕ)
    (hs : 1 ≤ s) (h1 : I ^ s ≤ J) (h2 : J ≤ schemeSheafFinsetDef_3 k p I m (m * s))
    (E : List X.IdealSheafData) (d : AuxStruct155 X)
    (hiso : AlgebraicGeometry.Smooth d.isoZero.hom)
    (hft : ∀ i, i ≤ d.length → LocallyOfFiniteType (d.proj i ≫ p))
    (h_step_52795 : ∀ i, i < d.length → AuxNs3933 (d.proj i ≫ p) (d.center i) (d.aux_sym_5934 E i))
    (h_step_26621 : ∀ i, i < d.length →
      aux_sym_2398 (d.schemeSheafComapDef_4 J (m * s) i) (m * s) = aux_sym_2398 (d.schemeSheafComapDef_4 I m i) m →
      ((d.center i).support : Set ↥(d.obj i)) ⊆ aux_sym_2398 (d.schemeSheafComapDef_4 I m i) m) :
    (∀ i, i ≤ d.length →
        aux_sym_2398 (d.schemeSheafComapDef_4 J (m * s) i) (m * s) = aux_sym_2398 (d.schemeSheafComapDef_4 I m i) m) ∧
    (∀ i, i < d.length → ∃ B : (d.obj (i + 1)).IdealSheafData,
        schemeSheafComapDef_21 (d.map i) (d.center i) ^ m * B = (d.schemeSheafComapDef_4 I m i).comap (d.map i)) ∧
    (∀ i, i < d.length → ∃ B : (d.obj (i + 1)).IdealSheafData,
        schemeSheafComapDef_21 (d.map i) (d.center i) ^ (m * s) * B =
          (d.schemeSheafComapDef_4 J (m * s) i).comap (d.map i)) := by
  have aux_sym_4595 : ∀ i, i ≤ d.length → AlgebraicGeometry.Smooth (d.proj i ≫ p) :=
    le_of_scheme_sheaf_lem_77 k p E d hiso h_step_52795
  have key : ∀ i, i ≤ d.length →
      (d.schemeSheafComapDef_4 I m i) ^ s ≤ d.schemeSheafComapDef_4 J (m * s) i ∧
      ∀ [_hq : LocallyOfFiniteType (d.proj i ≫ p)],
        d.schemeSheafComapDef_4 J (m * s) i ≤
          schemeSheafFinsetDef_3 k (d.proj i ≫ p) (d.schemeSheafComapDef_4 I m i) m (m * s) := by
    intro i
    induction i with
    | zero =>
        intro _
        constructor
        · simp only [AuxStruct155.comap_eq_of_scheme_sheaf_lem_220]
          rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2]
          exact Scheme.IdealSheafData.comap_mono _ h1
        · intro aux_sym_2439
          have := aux_sym_2439
          have := hiso
          simp only [AuxStruct155.comap_eq_of_scheme_sheaf_lem_220]
          have heq : (schemeSheafFinsetDef_3 k p I m (m * s)).comap d.isoZero.hom
              = schemeSheafFinsetDef_3 k (d.proj 0 ≫ p) (I.comap d.isoZero.hom) m (m * s) :=
            comap_eq_of_scheme_sheaf_lem_144 k p d.isoZero.hom (d.proj 0 ≫ p) rfl I m (m * s)
          rw [← heq]
          exact Scheme.IdealSheafData.comap_mono _ h2
    | succ j ih =>
        intro hj
        have hj' : j < d.length := hj
        have h_step_3397 : j ≤ d.length := Nat.le_of_succ_le hj
        obtain ⟨ih1, ih2⟩ := ih h_step_3397
        have := aux_sym_4595 j h_step_3397
        have := hft j h_step_3397
        have := hft (j + 1) hj
        have h_step_37659 : aux_sym_2398 (d.schemeSheafComapDef_4 J (m * s) j) (m * s)
            = aux_sym_2398 (d.schemeSheafComapDef_4 I m j) m :=
          eq_of_scheme_sheaf_lem_16 k (d.proj j ≫ p) _ _ m hs ih1 ih2
        have h_step_8445 := h_step_26621 j hj' h_step_37659
        have h_step_7981 : d.schemeSheafComapDef_4 I m j ≤ d.center j ^ m :=
          le_of_scheme_sheaf_lem_56 (d.proj j ≫ p) (d.center j) _ (d.aux_sym_5934 E j) (h_step_52795 j hj') m h_step_8445
        have h_step_10233 : d.schemeSheafComapDef_4 J (m * s) j ≤ d.center j ^ (m * s) := by
          refine le_of_scheme_sheaf_lem_56 (d.proj j ≫ p) (d.center j) _ (d.aux_sym_5934 E j)
            (h_step_52795 j hj') (m * s) ?_
          rw [h_step_37659]
          exact h_step_8445
        have : IsLocallyNoetherian (d.obj (j + 1)) :=
          LocallyOfFiniteType.isLocallyNoetherian (d.proj (j + 1) ≫ p)
        obtain ⟨A1, hA1, -⟩ := sheaf_comap_eq_lem_2 (d.map j) (d.center j)
          (d.schemeSheafComapDef_4 I m j) m (d.fld_1324 j hj') h_step_7981
        obtain ⟨aux_sym_10729, hB1, -⟩ := sheaf_comap_eq_lem_2 (d.map j) (d.center j)
          (d.schemeSheafComapDef_4 J (m * s) j) (m * s) (d.fld_1324 j hj') h_step_10233
        have h_step_50050 : schemeSheafComapDef_21 (d.map j) (d.center j) ^ m * d.schemeSheafComapDef_4 I m (j + 1)
            = (d.schemeSheafComapDef_4 I m j).comap (d.map j) :=
          d.comap_of_scheme_sheaf_lem_29 I m j ⟨A1, hA1⟩
        have h_step_46224 : schemeSheafComapDef_21 (d.map j) (d.center j) ^ (m * s) *
              d.schemeSheafComapDef_4 J (m * s) (j + 1)
            = (d.schemeSheafComapDef_4 J (m * s) j).comap (d.map j) :=
          d.comap_of_scheme_sheaf_lem_29 J (m * s) j ⟨aux_sym_10729, hB1⟩
        have hp1 : d.proj (j + 1) ≫ p = d.map j ≫ (d.proj j ≫ p) := by
          rw [AuxStruct155.aux_sym_4439, Category.assoc]
        obtain ⟨r1, r2⟩ := le_of_scheme_sheaf_lem_49 k (d.proj j ≫ p) (d.map j)
          (d.proj (j + 1) ≫ p) hp1
          (d.center j) (d.aux_sym_5934 E j) (h_step_52795 j hj') (d.fld_1324 j hj') m s
          (d.schemeSheafComapDef_4 I m j) (d.schemeSheafComapDef_4 J (m * s) j) (d.schemeSheafComapDef_4 I m (j + 1))
          (d.schemeSheafComapDef_4 J (m * s) (j + 1)) h_step_7981 h_step_50050 h_step_46224 ih1 ih2
        refine ⟨r1, ?_⟩
        intro _
        exact r2
  have hcos : ∀ i, i ≤ d.length →
      aux_sym_2398 (d.schemeSheafComapDef_4 J (m * s) i) (m * s) = aux_sym_2398 (d.schemeSheafComapDef_4 I m i) m := by
    intro i hi
    have := aux_sym_4595 i hi
    have := hft i hi
    exact eq_of_scheme_sheaf_lem_16 k (d.proj i ≫ p) _ _ m hs
      (key i hi).1 (key i hi).2
  have aux_sym_2075 : ∀ i, i < d.length →
      (d.schemeSheafComapDef_4 I m i ≤ d.center i ^ m) ∧
        (d.schemeSheafComapDef_4 J (m * s) i ≤ d.center i ^ (m * s)) := by
    intro i hi
    have := aux_sym_4595 i (Nat.le_of_succ_le hi)
    have h_step_20158 := h_step_26621 i hi (hcos i (Nat.le_of_succ_le hi))
    constructor
    · exact le_of_scheme_sheaf_lem_56 (d.proj i ≫ p) (d.center i) _ (d.aux_sym_5934 E i) (h_step_52795 i hi) m h_step_20158
    · refine le_of_scheme_sheaf_lem_56 (d.proj i ≫ p) (d.center i) _ (d.aux_sym_5934 E i)
        (h_step_52795 i hi) (m * s) ?_
      rw [hcos i (Nat.le_of_succ_le hi)]
      exact h_step_20158
  refine ⟨hcos, ?_, ?_⟩
  · intro i hi
    have := hft (i + 1) hi
    have : IsLocallyNoetherian (d.obj (i + 1)) :=
      LocallyOfFiniteType.isLocallyNoetherian (d.proj (i + 1) ≫ p)
    obtain ⟨B, hB, -⟩ := sheaf_comap_eq_lem_2 (d.map i) (d.center i)
      (d.schemeSheafComapDef_4 I m i) m (d.fld_1324 i hi) (aux_sym_2075 i hi).1
    exact ⟨B, hB⟩
  · intro i hi
    have := hft (i + 1) hi
    have : IsLocallyNoetherian (d.obj (i + 1)) :=
      LocallyOfFiniteType.isLocallyNoetherian (d.proj (i + 1) ≫ p)
    obtain ⟨B, hB, -⟩ := sheaf_comap_eq_lem_2 (d.map i) (d.center i)
      (d.schemeSheafComapDef_4 J (m * s) i) (m * s) (d.fld_1324 i hi) (aux_sym_2075 i hi).2
    exact ⟨B, hB⟩

theorem aux_sym_9574 : schemeSheafListDef_26.{u} := by
  intro k aux_sym_6640 aux_sym_969 aux_sym_9068 X p hp1 hp2 I m _hm h_step_42662 s hs J h1 h2 E d
  have hiso : AlgebraicGeometry.Smooth d.isoZero.hom := inferInstance
  constructor
  · constructor
    · intro hI
      have hft := le_of_scheme_sheaf_lem_45 k p E d hiso hI.aux_sym_2162
      obtain ⟨hc, -, h_step_9185⟩ := sheaf_comap_le_of_scheme_lem_2 k p I J m s hs h1 h2 E d
        hiso hft hI.aux_sym_2162 (fun i hi _ => hI.fld_1330 i hi)
      exact { aux_sym_1817 := h_step_9185
              fld_1330 := fun i hi => by
                rw [hc i (Nat.le_of_succ_le hi)]
                exact hI.fld_1330 i hi
              aux_sym_4760 := hI.aux_sym_4760
              aux_sym_2162 := hI.aux_sym_2162 }
    · intro aux_sym_5952
      have hft := le_of_scheme_sheaf_lem_45 k p E d hiso aux_sym_5952.aux_sym_2162
      obtain ⟨hc, h_step_32197, -⟩ := sheaf_comap_le_of_scheme_lem_2 k p I J m s hs h1 h2 E d
        hiso hft aux_sym_5952.aux_sym_2162
        (fun i hi heq => by
          rw [← heq]
          exact aux_sym_5952.fld_1330 i hi)
      exact { aux_sym_1817 := h_step_32197
              fld_1330 := fun i hi => by
                rw [← hc i (Nat.le_of_succ_le hi)]
                exact aux_sym_5952.fld_1330 i hi
              aux_sym_4760 := aux_sym_5952.aux_sym_4760
              aux_sym_2162 := aux_sym_5952.aux_sym_2162 }
  · intro hI i hi
    have hft := le_of_scheme_sheaf_lem_45 k p E d hiso hI.aux_sym_2162
    obtain ⟨hc, -, -⟩ := sheaf_comap_le_of_scheme_lem_2 k p I J m s hs h1 h2 E d
      hiso hft hI.aux_sym_2162 (fun i hi _ => hI.fld_1330 i hi)
    exact hc i hi

theorem aux_sym_7664 : schemeSheafListDef_16.{u} := by
  intro k aux_sym_6640 aux_sym_969 aux_sym_9068 X p hp1 hp2 I m hm hmax E d
  obtain ⟨r, s, hr, aux_sym_8919, hs, hms⟩ := aux_le_lem_5756 hm
  have h_step_10076 : schemeSheafDef_39 k p I m = schemeSheafFinsetDef_3 k p I m (m * s) := by rw [eq_of_scheme_sheaf_lem_143, hms]
  have h1 : I ^ s ≤ schemeSheafDef_39 k p I m := by
    rw [h_step_10076]
    exact le_of_scheme_sheaf_lem_13 k p I hm s
  have h2 : schemeSheafDef_39 k p I m ≤ schemeSheafFinsetDef_3 k p I m (m * s) := le_of_eq h_step_10076
  have h_step_40367 := aux_sym_9574.{u} k X p I m hm hmax s hs
    (schemeSheafDef_39 k p I m) h1 h2 E d
  rw [← hms] at h_step_40367
  have he1 : 1 ≤ auxDef_11915 m := by
    rw [hms]
    exact Nat.mul_pos hm hs
  refine ⟨h_step_40367.1, h_step_40367.2, ?_, ?_⟩
  · have h5 := aux_sym_9565.{u} k X p I m hm hmax
      (auxDef_11915 m) he1
    rw [eq_of_scheme_sheaf_lem_143]
    exact h5
  · have h_step_21241 := aux_sym_1294.{u} k X p I m hm hmax r hr
    rw [← aux_sym_8919] at h_step_21241
    rw [eq_of_scheme_sheaf_lem_143]
    exact h_step_21241

theorem aux_lem_21927 (h1 : schemeSheafDef_18.{u}) (h2 : schemeSheafDef_46.{u}) :
    AuxStruct39.{u} where
  aux_sym_7664 := aux_sym_7664.{u}
  aux_sym_1273 := h1
  aux_sym_3830 := h2
  aux_sym_7929 := aux_sym_7929.{u}
  aux_sym_8083 := aux_sym_8083.{u}
  aux_sym_9565 :=
    aux_sym_9565.{u}
  aux_sym_8759 := aux_sym_8759.{u}
  aux_sym_6555 := aux_sym_6555.{u}
  aux_sym_1294 := aux_sym_1294.{u}
  aux_sym_3536 := aux_sym_3536.{u}
  aux_sym_9574 := aux_sym_9574.{u}

end AuxNs6572
