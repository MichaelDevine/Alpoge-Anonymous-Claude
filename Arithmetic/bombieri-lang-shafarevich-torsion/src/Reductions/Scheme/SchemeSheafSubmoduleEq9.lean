import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule3
import Reductions.Scheme.SchemeSheafMvpolyEq11
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafDerivationEq
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeISupMem
import Reductions.Derivation.DerivationKaehlerSubmoduleMem
import Reductions.Scheme.SchemeSheafSubmoduleMem5
import Reductions.Scheme.SchemeSheafList6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

variable {X : Scheme.{u}}

theorem eq_of_sheaf_local_ring_lem_2 [IsLocallyNoetherian X]
    (M : X.IdealSheafData) (η : X) (a : ℕ)
    (hM : sheafIdealDef M η = IsLocalRing.maximalIdeal ↥(X.presheaf.stalk η) ^ a)
    (hfin : aux_sym_9990 M η ≠ ⊤) :
    aux_sym_9990 M η = (a : ℕ∞) := by
  have h_step_27135 : IsNoetherianRing (X.presheaf.stalk η) := inferInstance
  have hbot : sheafIdealDef M η ≠ ⊥ := fun h => hfin ((iff_of_sheaf_lem_9 M η).mpr h)
  have hle : (a : ℕ∞) ≤ aux_sym_9990 M η := (local_ring_iff_of_sheaf_lem_2 M η a).mpr (le_of_eq hM)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  have h_step_48310 : aux_sym_9990 M η = (n : ℕ∞) := hn.symm
  have han : a ≤ n := by
    rw [h_step_48310] at hle
    exact_mod_cast hle
  have hna : n ≤ a := by
    by_contra hc
    push Not at hc
    have hc' : a + 1 ≤ n := by omega
    have h1 : ((a + 1 : ℕ) : ℕ∞) ≤ aux_sym_9990 M η := by
      rw [h_step_48310]
      exact_mod_cast hc'
    have h2 : sheafIdealDef M η ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ (a + 1) :=
      (local_ring_iff_of_sheaf_lem_2 M η (a + 1)).mp h1
    have hps : IsLocalRing.maximalIdeal (X.presheaf.stalk η) •
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a)
        = IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ (a + 1) := by
      rw [Ideal.smul_eq_mul, pow_succ, mul_comm]
    have aux_sym_4595 : (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a) ≤
        IsLocalRing.maximalIdeal (X.presheaf.stalk η) •
          (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a) := by
      rw [hps, ← hM]
      exact h2
    have hz : (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η))
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a)
        (IsNoetherian.noetherian _) aux_sym_4595
        (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    exact hbot (by rw [hM, hz])
  rw [h_step_48310]
  exact_mod_cast le_antisymm hna han

def sheafListProdDef_2 (E : List X.IdealSheafData) (M : X.IdealSheafData) (U : X.Opens)
    (a : Fin E.length → ℕ) : Prop :=
  schemeSheafComapDef_13 M U =
    ((List.finRange E.length).map (fun j => schemeSheafComapDef_13 (E.get j) U ^ a j)).prod

theorem list_prod_iff_of_sheaf_lem (E : List X.IdealSheafData) (M : X.IdealSheafData) (U : X.Opens)
    (a : Fin E.length → ℕ) :
    sheafListProdDef_2 E M U a ↔
      schemeSheafComapDef_13 M U =
        ((List.finRange E.length).map (fun j => schemeSheafComapDef_13 (E.get j) U ^ a j)).prod :=
  Iff.rfl

private theorem ideal_prod_eq_of_ring_hom_lem {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (L : List (Ideal R)) :
    Ideal.map f L.prod = (L.map (fun I => Ideal.map f I)).prod :=
  map_list_prod (Ideal.mapHom f) L

private theorem eq_of_ideal_ring_hom_lem_14 {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : S →+* R) (hgf : ∀ z, g (f z) = z) {A B : Ideal R}
    (hAB : Ideal.map f A = Ideal.map f B) : A = B := by
  have hcomp : g.comp f = RingHom.id R := RingHom.ext hgf
  have hA : Ideal.map g (Ideal.map f A) = A := by rw [Ideal.map_map, hcomp, Ideal.map_id]
  have hB : Ideal.map g (Ideal.map f B) = B := by rw [Ideal.map_map, hcomp, Ideal.map_id]
  rw [← hA, ← hB, hAB]

private theorem aux_eq_lem_9017 {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (k : A ⟶ C) (hk : f ≫ g = k) (z : A) : g.hom (f.hom z) = k.hom z := by
  rw [← hk, CommRingCat.hom_comp]
  rfl

private theorem aux_eq_lem_4144 {A B : CommRingCat.{u}} (f : A ⟶ B) [IsIso f]
    (z : A) : (inv f).hom (f.hom z) = z := by
  rw [aux_eq_lem_9017 f (inv f) (𝟙 A) (IsIso.hom_inv_id f) z, CommRingCat.hom_id]
  rfl

theorem list_prod_of_sheaf_lem (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (U : X.Opens) (a : Fin E.length → ℕ) (h : sheafListProdDef_2 E M U a) (x : X) (hx : x ∈ U) :
    sheafIdealDef M x =
      ((List.finRange E.length).map (fun j => sheafIdealDef (E.get j) x ^ a j)).prod := by
  have h' : schemeSheafComapDef_13 M U
      = ((List.finRange E.length).map (fun j => schemeSheafComapDef_13 (E.get j) U ^ a j)).prod := h
  have hxr : x ∈ Set.range (⇑U.ι.base) := by
    rw [Scheme.Opens.range_ι]
    exact hx
  obtain ⟨y, hy⟩ := hxr
  subst hy
  have hgf : ∀ z, (inv (U.ι.stalkMap y)).hom ((U.ι.stalkMap y).hom z) = z :=
    fun z => aux_eq_lem_4144 (U.ι.stalkMap y) z
  refine eq_of_ideal_ring_hom_lem_14 (U.ι.stalkMap y).hom (inv (U.ι.stalkMap y)).hom hgf ?_
  have hL : ((List.finRange E.length).map
        (fun j => sheafIdealDef (E.get j) (U.ι.base y) ^ a j)).map
        (fun I => Ideal.map (U.ι.stalkMap y).hom I)
      = ((List.finRange E.length).map (fun j => schemeSheafComapDef_13 (E.get j) U ^ a j)).map
        (fun I => sheafIdealDef I y) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left ?_
    intro j _
    show Ideal.map (U.ι.stalkMap y).hom (sheafIdealDef (E.get j) (U.ι.base y) ^ a j)
        = sheafIdealDef (schemeSheafComapDef_13 (E.get j) U ^ a j) y
    rw [eq_of_sheaf_lem_35, comap_eq_of_scheme_sheaf_lem_196, comap_of_scheme_sheaf_lem_79, Ideal.map_pow]
  rw [ideal_prod_eq_of_ring_hom_lem, hL, ← prod_eq_of_sheaf_list_lem_3, ← h', comap_eq_of_scheme_sheaf_lem_196,
    comap_of_scheme_sheaf_lem_79]

theorem eq_of_scheme_sheaf_lem_274 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (h_step_45093 : AuxNs918 p E) {I M N : X.IdealSheafData}
    (_hI : AuxNs2963 I) (hsplit : AuxNs6137 E I M N)
    {D : X.IdealSheafData} (hD : D ∈ E) {C : Set X} (hC : AuxNs3751 D C) :
    aux_sym_9990 M hC.isIrreducible.genericPoint = aux_sym_9990 I hC.isIrreducible.genericPoint := by
  have h_step_5434 : ∀ C' : Set X, IsIrreducible C' → C' ⊆ (D.support : Set X) → C ⊆ C' → C' ⊆ C := by
    intro C' h1 h2 h3
    have he := hC.maximal C' h1 h3 h2
    intro y hy
    rw [he] at hy
    exact hy
  have h_step_23429 : ¬ C ⊆ (N.support : Set X) :=
    hsplit.fld_2157 D hD C hC.isIrreducible hC.fld_910 h_step_5434
  have h_step_5579 : hC.isIrreducible.genericPoint ∉ N.support := by
    intro h
    refine h_step_23429 ?_
    rw [← hC.aux_eq_lem_209]
    exact (N.support.2).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h)
  have h0 : aux_sym_9990 N hC.isIrreducible.genericPoint = 0 :=
    (iff_of_sheaf_lem_6 N hC.isIrreducible.genericPoint).mpr h_step_5579
  rw [hsplit.eq_mul, eq_of_scheme_sheaf_lem_206 k p M N hC.isIrreducible.genericPoint, h0, add_zero]

theorem le_of_scheme_sheaf_lem_82 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (h_step_45093 : AuxNs918 p E) {I M N : X.IdealSheafData}
    (hI : AuxNs2963 I) (hsplit : AuxNs6137 E I M N)
    (U : X.Opens) (a : Fin E.length → ℕ) (ha : sheafListProdDef_2 E M U a)
    (l : Fin E.length) {C' : Set X} (hC' : AuxNs3751 (E.get l) C')
    (x : X) (hxU : x ∈ U) (hxC : x ∈ C') :
    a l ≤ sheafDef I hC'.isIrreducible := by
  have h_step_31113 : x ∈ closure ({hC'.isIrreducible.genericPoint} : Set X) := by
    rw [hC'.aux_eq_lem_209]
    exact hxC
  have h_step_14036 : hC'.isIrreducible.genericPoint ∈ U := by
    obtain ⟨z, h_step_25586, hz⟩ := mem_closure_iff.mp h_step_31113 (U : Set X) U.isOpen hxU
    rw [Set.mem_singleton_iff] at hz
    rw [← hz]
    exact h_step_25586
  have aux_sym_8200 : sheafIdealDef M hC'.isIrreducible.genericPoint =
      ((List.finRange E.length).map
        (fun j => sheafIdealDef (E.get j) hC'.isIrreducible.genericPoint ^ a j)).prod :=
    list_prod_of_sheaf_lem E M U a ha hC'.isIrreducible.genericPoint h_step_14036
  have hlen : (l : ℕ) <
      ((List.finRange E.length).map
        (fun j => sheafIdealDef (E.get j) hC'.isIrreducible.genericPoint ^ a j)).length := by
    simp
  have h_step_29053 : ((List.finRange E.length).map
        (fun j => sheafIdealDef (E.get j) hC'.isIrreducible.genericPoint ^ a j))[(l : ℕ)]'hlen
      = sheafIdealDef (E.get l) hC'.isIrreducible.genericPoint ^ a l := by
    simp
  have h1 : sheafIdealDef M hC'.isIrreducible.genericPoint ≤
      sheafIdealDef (E.get l) hC'.isIrreducible.genericPoint ^ a l := by
    rw [aux_sym_8200, ← h_step_29053]
    exact Ideal.prod_le_of_ideal_list_lem_3 _ _ hlen
  have hle : sheafIdealDef (E.get l) hC'.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC'.isIrreducible.genericPoint) :=
    (local_ring_iff_of_sheaf_lem (E.get l)
      hC'.isIrreducible.genericPoint).mp hC'.aux_mem_lem_2178
  have h2 : (a l : ℕ∞) ≤ aux_sym_9990 M hC'.isIrreducible.genericPoint :=
    (local_ring_iff_of_sheaf_lem_2 M hC'.isIrreducible.genericPoint (a l)).mpr
      (h1.trans (Ideal.pow_right_mono hle (a l)))
  have hIM : I ≤ M := by
    rw [hsplit.eq_mul]
    refine (iff_of_scheme_sheaf_lem_8 _ _).mpr (fun y => ?_)
    rw [eq_of_sheaf_lem_50]
    exact Ideal.mul_le_inf.trans inf_le_left
  have h3 : aux_sym_9990 M hC'.isIrreducible.genericPoint ≤
      aux_sym_9990 I hC'.isIrreducible.genericPoint :=
    le_of_sheaf_lem_17 hIM hC'.isIrreducible.genericPoint
  have h4 : (a l : ℕ∞) ≤ (sheafDef I hC'.isIrreducible : ℕ∞) := by
    rw [eq_of_sheaf_lem hC' hI]
    exact h2.trans h3
  exact_mod_cast h4

private theorem prod_le_of_ideal_list_lem_4 {R : Type*} [CommRing R] (L : List (Ideal R)) :
    ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
      L.prod ≤ (L[i]'hi) * (L[j]'hj) := by
  induction L with
  | nil =>
      intro i _ hi _ _
      simp at hi
  | cons A L ih =>
      intro i j hi hj hij
      cases i with
      | zero =>
          cases j with
          | zero => exact absurd hij (lt_irrefl 0)
          | succ j' =>
              have hj' : j' < L.length := by simpa using hj
              simp only [List.prod_cons, List.getElem_cons_zero, List.getElem_cons_succ]
              exact Ideal.mul_mono le_rfl (Ideal.prod_le_of_ideal_list_lem_3 L j' hj')
      | succ i' =>
          cases j with
          | zero => exact absurd hij (Nat.not_lt_zero _)
          | succ j' =>
              have hi' : i' < L.length := by simpa using hi
              have hj' : j' < L.length := by simpa using hj
              simp only [List.prod_cons, List.getElem_cons_succ]
              exact le_trans (le_trans Ideal.mul_le_inf inf_le_right)
                (ih i' j' hi' hj' (by omega))

private theorem prod_le_of_ideal_list_lem {R : Type*} [CommRing R] (L : List (Ideal R))
    (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j) :
    L.prod ≤ (L[i]'hi) * (L[j]'hj) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact prod_le_of_ideal_list_lem_4 L i j hi hj h
  · rw [mul_comm]
    exact prod_le_of_ideal_list_lem_4 L j i hj hi h

private theorem prod_le_of_ideal_list_lem_2 {R : Type*} [CommRing R] (m : Ideal R)
    (L : List (Ideal R)) (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j)
    (b c : ℕ) (aux_sym_6026 : (L[i]'hi) ≤ m ^ b) (hcj : (L[j]'hj) ≤ m ^ c) :
    L.prod ≤ m ^ (b + c) := by
  refine le_trans (prod_le_of_ideal_list_lem L i j hi hj hij) ?_
  rw [pow_add]
  exact Ideal.mul_mono aux_sym_6026 hcj

theorem eq_zero_of_scheme_sheaf_lem_4 {k : Type u} [Field k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : AuxNs918 p E) {I : X.IdealSheafData}
    (hI : AuxNs2963 I) {D D' : X.IdealSheafData} (hD : D ∈ E) (hD' : D' ∈ E)
    (aux_sym_8036 : D ≠ D') {C C' : Set X} (hC : AuxNs3751 D C)
    (hC' : AuxNs3751 D' C') (hmem : hC.isIrreducible.genericPoint ∈ C') :
    sheafDef I hC'.isIrreducible = 0 := by
  have h_step_35073 : schemeSheafDef_37 p D := of_scheme_sheaf_lem_76 p E hE D hD
  have h_step_30008 : schemeSheafDef_37 p D' := of_scheme_sheaf_lem_76 p E hE D' hD'
  have h_step_39502 : sheafIdealDef (sheafDef_25 I D) hC.isIrreducible.genericPoint =
      sheafIdealDef D hC.isIrreducible.genericPoint ^ sheafDef I hC.isIrreducible :=
    eq_of_scheme_sheaf_lem_33 p I h_step_35073 hC hC.aux_mem_lem_2726
  have h_step_20025 : sheafIdealDef (sheafDef_25 I D') hC.isIrreducible.genericPoint =
      sheafIdealDef D' hC.isIrreducible.genericPoint ^ sheafDef I hC'.isIrreducible :=
    eq_of_scheme_sheaf_lem_33 p I h_step_30008 hC' hmem
  have h_step_19628 : sheafIdealDef D hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    (local_ring_iff_of_sheaf_lem D hC.isIrreducible.genericPoint).mp
      hC.aux_mem_lem_2178
  have h_step_52658 : sheafIdealDef D' hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    (local_ring_iff_of_sheaf_lem D' hC.isIrreducible.genericPoint).mp
      (hC'.fld_910 hmem)
  have h_step_34884 : sheafIdealDef (sheafDef_25 I D) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        sheafDef I hC.isIrreducible := by
    rw [h_step_39502]
    exact Ideal.pow_right_mono h_step_19628 _
  have h_step_52503 : sheafIdealDef (sheafDef_25 I D') hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        sheafDef I hC'.isIrreducible := by
    rw [h_step_20025]
    exact Ideal.pow_right_mono h_step_52658 _
  obtain ⟨i, hi, h_step_53596⟩ := List.mem_iff_getElem.mp hD
  obtain ⟨j, hj, h_step_4186⟩ := List.mem_iff_getElem.mp hD'
  have hij : i ≠ j := by
    intro h
    apply aux_sym_8036
    subst h
    exact h_step_53596.symm.trans h_step_4186
  have h_step_12922 : i < (E.map (fun aux_sym_4596 => sheafIdealDef (sheafDef_25 I aux_sym_4596)
      hC.isIrreducible.genericPoint)).length := by simpa using hi
  have h_step_55806 : j < (E.map (fun aux_sym_4596 => sheafIdealDef (sheafDef_25 I aux_sym_4596)
      hC.isIrreducible.genericPoint)).length := by simpa using hj
  have hgi : (E.map (fun aux_sym_4596 => sheafIdealDef (sheafDef_25 I aux_sym_4596)
      hC.isIrreducible.genericPoint))[i]'h_step_12922 =
      sheafIdealDef (sheafDef_25 I D) hC.isIrreducible.genericPoint := by
    simp [h_step_53596]
  have h_step_9107 : (E.map (fun aux_sym_4596 => sheafIdealDef (sheafDef_25 I aux_sym_4596)
      hC.isIrreducible.genericPoint))[j]'h_step_55806 =
      sheafIdealDef (sheafDef_25 I D') hC.isIrreducible.genericPoint := by
    simp [h_step_4186]
  have h_step_39703 : sheafIdealDef (sheafListProdDef E I) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        (sheafDef I hC.isIrreducible + sheafDef I hC'.isIrreducible) := by
    rw [prod_of_sheaf_list_lem E I hC.isIrreducible.genericPoint]
    refine prod_le_of_ideal_list_lem_2 _ _ i j h_step_12922 h_step_55806 hij _ _ ?_ ?_
    · rw [hgi]
      exact h_step_34884
    · rw [h_step_9107]
      exact h_step_52503
  have h_step_26621 : ((sheafDef I hC.isIrreducible +
        sheafDef I hC'.isIrreducible : ℕ) : ℕ∞) ≤
      aux_sym_9990 (sheafListProdDef E I) hC.isIrreducible.genericPoint :=
    (local_ring_iff_of_sheaf_lem_2 (sheafListProdDef E I) hC.isIrreducible.genericPoint
      (sheafDef I hC.isIrreducible + sheafDef I hC'.isIrreducible)).mpr h_step_39703
  rw [of_scheme_sheaf_lem_162 p E I hE hI hD hC] at h_step_26621
  have aux_sym_1276 : sheafDef I hC.isIrreducible + sheafDef I hC'.isIrreducible ≤
      sheafDef I hC.isIrreducible := by exact_mod_cast h_step_26621
  omega

private theorem list_prod_eq_of_ideal_lem {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin n → Ideal R) (j : Fin n) (h : ∀ l : Fin n, l ≠ j → f l = ⊤) :
    ((List.finRange n).map f).prod = f j := by
  rw [← Fin.prod_univ_def]
  refine Finset.prod_eq_single j (fun l _ hl => ?_) (fun hj => absurd (Finset.mem_univ j) hj)
  rw [h l hl, Ideal.one_eq_top]

theorem eq_of_scheme_sheaf_lem_268 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : AuxNs918 p E) {I M N : X.IdealSheafData}
    (hI : AuxNs2963 I) (hsplit : AuxNs6137 E I M N)
    (U : X.Opens) (a : Fin E.length → ℕ) (ha : sheafListProdDef_2 E M U a)
    (j : Fin E.length) {C : Set X} (hC : AuxNs3751 (E.get j) C)
    (x : X) (hxU : x ∈ U) (hxC : x ∈ C) :
    a j = sheafDef I hC.isIrreducible := by
  have hD : E.get j ∈ E := by simp
  have h_step_31113 : x ∈ closure ({hC.isIrreducible.genericPoint} : Set X) := by
    rw [hC.aux_eq_lem_209]
    exact hxC
  have h_step_14036 : hC.isIrreducible.genericPoint ∈ U := by
    obtain ⟨z, h_step_25586, hz⟩ := mem_closure_iff.mp h_step_31113 (U : Set X) U.isOpen hxU
    rw [Set.mem_singleton_iff] at hz
    rw [← hz]
    exact h_step_25586
  have h_step_31853 : hC.isIrreducible.genericPoint ∈ C := hC.aux_mem_lem_2726
  have h_step_53349 : schemeSheafDef_37 p (E.get j) :=
    of_scheme_sheaf_lem_76 p E hE (E.get j) hD
  have h_step_47892 : sheafIdealDef (E.get j) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    (local_ring_iff_of_sheaf_lem (E.get j)
      hC.isIrreducible.genericPoint).mp hC.aux_mem_lem_2178
  have h_step_30484 : sheafIdealDef (sheafDef_25 I (E.get j)) hC.isIrreducible.genericPoint =
      sheafIdealDef (E.get j) hC.isIrreducible.genericPoint ^
        sheafDef I hC.isIrreducible :=
    eq_of_scheme_sheaf_lem_33 p I h_step_53349 hC h_step_31853
  have hbj : sheafIdealDef (sheafDef_25 I (E.get j)) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        sheafDef I hC.isIrreducible := by
    rw [h_step_30484]
    exact Ideal.pow_right_mono h_step_47892 _
  have h_step_16701 : sheafIdealDef (sheafListProdDef E I) hC.isIrreducible.genericPoint =
      (E.map (fun D => sheafIdealDef (sheafDef_25 I D) hC.isIrreducible.genericPoint)).prod :=
    prod_of_sheaf_list_lem E I hC.isIrreducible.genericPoint
  have h_step_54360 : aux_sym_9990 (sheafListProdDef E I) hC.isIrreducible.genericPoint =
      (sheafDef I hC.isIrreducible : ℕ∞) :=
    of_scheme_sheaf_lem_162 p E I hE hI hD hC
  have aux_sym_6647 : ∀ l : Fin E.length, l ≠ j →
      sheafIdealDef (E.get l) hC.isIrreducible.genericPoint ^ a l = ⊤ := by
    intro l hlj
    by_cases hs : hC.isIrreducible.genericPoint ∈ ((E.get l).support : Set X)
    · have aux_sym_8854 : a l = 0 := by
        obtain ⟨C', hC', h_step_41996⟩ :=
          mem_of_scheme_sheaf_lem_8 (E.get l) hC.isIrreducible.genericPoint hs
        have h_step_44293 : E.get l ∈ E := by simp
        have h_step_14284 : schemeSheafDef_37 p (E.get l) :=
          of_scheme_sheaf_lem_76 p E hE (E.get l) h_step_44293
        have hle : a l ≤ sheafDef I hC'.isIrreducible :=
          le_of_scheme_sheaf_lem_82 p E hE hI hsplit U a ha l hC'
            hC.isIrreducible.genericPoint h_step_14036 h_step_41996
        have h_step_4393 : sheafIdealDef (sheafDef_25 I (E.get l)) hC.isIrreducible.genericPoint =
            sheafIdealDef (E.get l) hC.isIrreducible.genericPoint ^
              sheafDef I hC'.isIrreducible :=
          eq_of_scheme_sheaf_lem_33 p I h_step_14284 hC' h_step_41996
        have h_step_1199 : sheafIdealDef (E.get l) hC.isIrreducible.genericPoint ≤
            IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
          (local_ring_iff_of_sheaf_lem (E.get l)
            hC.isIrreducible.genericPoint).mp hs
        have hbl : sheafIdealDef (sheafDef_25 I (E.get l)) hC.isIrreducible.genericPoint ≤
            IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^ a l := by
          rw [h_step_4393]
          exact le_trans (Ideal.pow_right_mono h_step_1199 _) (Ideal.pow_le_pow_right hle)
        have h_step_55806 : (j : ℕ) <
            (E.map (fun D => sheafIdealDef (sheafDef_25 I D)
              hC.isIrreducible.genericPoint)).length := by
          simp
        have h_step_15582 : (l : ℕ) <
            (E.map (fun D => sheafIdealDef (sheafDef_25 I D)
              hC.isIrreducible.genericPoint)).length := by
          simp
        have h_step_40439 : (j : ℕ) ≠ (l : ℕ) := by
          intro aux_sym_6589
          apply hlj
          ext
          exact aux_sym_6589.symm
        have h_step_9107 : (E.map (fun D => sheafIdealDef (sheafDef_25 I D)
            hC.isIrreducible.genericPoint))[(j : ℕ)]'h_step_55806 =
            sheafIdealDef (sheafDef_25 I (E.get j)) hC.isIrreducible.genericPoint := by
          simp
        have hgl : (E.map (fun D => sheafIdealDef (sheafDef_25 I D)
            hC.isIrreducible.genericPoint))[(l : ℕ)]'h_step_15582 =
            sheafIdealDef (sheafDef_25 I (E.get l)) hC.isIrreducible.genericPoint := by
          simp
        have h_step_39703 : sheafIdealDef (sheafListProdDef E I) hC.isIrreducible.genericPoint ≤
            IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
              (sheafDef I hC.isIrreducible + a l) := by
          rw [h_step_16701]
          refine prod_le_of_ideal_list_lem_2 _ _ (j : ℕ) (l : ℕ) h_step_55806 h_step_15582 h_step_40439 _ _ ?_ ?_
          · rw [h_step_9107]
            exact hbj
          · rw [hgl]
            exact hbl
        have h_step_26621 : ((sheafDef I hC.isIrreducible + a l : ℕ) : ℕ∞) ≤
            aux_sym_9990 (sheafListProdDef E I) hC.isIrreducible.genericPoint :=
          (local_ring_iff_of_sheaf_lem_2 (sheafListProdDef E I) hC.isIrreducible.genericPoint
            (sheafDef I hC.isIrreducible + a l)).mpr h_step_39703
        rw [h_step_54360] at h_step_26621
        have aux_sym_1276 : sheafDef I hC.isIrreducible + a l ≤
            sheafDef I hC.isIrreducible := by exact_mod_cast h_step_26621
        omega
      rw [aux_sym_8854, pow_zero, Ideal.one_eq_top]
    · have hstop : sheafIdealDef (E.get l) hC.isIrreducible.genericPoint = ⊤ := by
        by_contra hcon
        exact hs ((iff_of_sheaf_lem_13 (E.get l)
          hC.isIrreducible.genericPoint).mpr hcon)
      rw [hstop, ← Ideal.one_eq_top, one_pow]
  have aux_sym_8200 : sheafIdealDef M hC.isIrreducible.genericPoint =
      ((List.finRange E.length).map
        (fun i => sheafIdealDef (E.get i) hC.isIrreducible.genericPoint ^ a i)).prod :=
    list_prod_of_sheaf_lem E M U a ha hC.isIrreducible.genericPoint h_step_14036
  have h_step_15169 : sheafIdealDef M hC.isIrreducible.genericPoint =
      sheafIdealDef (E.get j) hC.isIrreducible.genericPoint ^ a j := by
    rw [aux_sym_8200]
    exact list_prod_eq_of_ideal_lem
      (fun i => sheafIdealDef (E.get i) hC.isIrreducible.genericPoint ^ a i) j aux_sym_6647
  have h_step_27922 : sheafIdealDef (E.get j) hC.isIrreducible.genericPoint =
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    local_ring_of_sheaf_lem p (E.get j) h_step_53349 hC.isIrreducible
      hC.fld_910 hC.maximal
  have hMI : aux_sym_9990 M hC.isIrreducible.genericPoint =
      aux_sym_9990 I hC.isIrreducible.genericPoint :=
    eq_of_scheme_sheaf_lem_274 p E hE hI hsplit hD hC
  have hfin : aux_sym_9990 M hC.isIrreducible.genericPoint ≠ ⊤ := by
    rw [hMI]
    exact ne_of_scheme_sheaf_lem_6 I hI hC.isIrreducible.genericPoint
  have h_step_31779 : aux_sym_9990 M hC.isIrreducible.genericPoint = (a j : ℕ∞) :=
    eq_of_sheaf_local_ring_lem_2 M hC.isIrreducible.genericPoint (a j)
      (by rw [h_step_15169, h_step_27922]) hfin
  have aux_sym_8282 : (sheafDef I hC.isIrreducible : ℕ∞) =
      aux_sym_9990 I hC.isIrreducible.genericPoint := eq_of_sheaf_lem hC hI
  have h_step_26588 : ((a j : ℕ) : ℕ∞) = ((sheafDef I hC.isIrreducible : ℕ) : ℕ∞) := by
    rw [← h_step_31779, hMI, ← aux_sym_8282]
  exact_mod_cast h_step_26588

private theorem list_eq_lem_37 {α : Type*} {β : Type*} (l : List α) (g : α → β) :
    (List.finRange l.length).map (fun j => g (l.get j)) = l.map g := by
  refine List.ext_getElem (by simp) ?_
  intro n h1 h2
  simp

theorem eq_of_scheme_sheaf_lem_192 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : AuxNs918 p E) {I M N : X.IdealSheafData}
    (hI : AuxNs2963 I) (hsplit : AuxNs6137 E I M N) (x : X) :
    sheafIdealDef M x = sheafIdealDef (sheafListProdDef E I) x := by
  obtain ⟨U, hxU, a, haU⟩ := hsplit.monomial x
  have h_step_16576 : sheafListProdDef_2 E M U a := by
    show M.comap U.ι
        = ((List.finRange E.length).map (fun j => (E.get j).comap U.ι ^ a j)).prod
    rw [haU, Fin.prod_univ_def]
  have aux_sym_5024 : ∀ j : Fin E.length,
      sheafIdealDef (E.get j) x ^ a j = sheafIdealDef (sheafDef_25 I (E.get j)) x := by
    intro j
    have hmem : E.get j ∈ E := by simp
    by_cases hx : x ∈ ((E.get j).support : Set X)
    · obtain ⟨C, hC, hxC⟩ := mem_of_scheme_sheaf_lem_8 (E.get j) x hx
      have hloc : schemeSheafDef_37 p (E.get j) :=
        of_scheme_sheaf_lem_76 p E hE (E.get j) hmem
      rw [eq_of_scheme_sheaf_lem_33 p I hloc hC hxC,
        eq_of_scheme_sheaf_lem_268 p E hE hI hsplit U a h_step_16576 j hC x hxU hxC]
    · have h1 : sheafIdealDef (E.get j) x = ⊤ := by
        by_contra aux_sym_8036
        exact hx ((iff_of_sheaf_lem_13 (E.get j) x).mpr aux_sym_8036)
      rw [eq_of_sheaf_lem_9 I (E.get j) hx, h1,
        ← Ideal.one_eq_top, one_pow]
  have hlist : (List.finRange E.length).map (fun j => sheafIdealDef (E.get j) x ^ a j)
      = E.map (fun D => sheafIdealDef (sheafDef_25 I D) x) := by
    rw [← list_eq_lem_37 E (fun D => sheafIdealDef (sheafDef_25 I D) x)]
    exact List.map_congr_left (fun j _ => aux_sym_5024 j)
  rw [list_prod_of_sheaf_lem E M U a h_step_16576 x hxU,
    prod_of_sheaf_list_lem E I x, hlist]

theorem eq_of_scheme_sheaf_lem_118 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : AuxNs918 p E) {I M N : X.IdealSheafData}
    (hI : AuxNs2963 I) (hsplit : AuxNs6137 E I M N) :
    M = sheafListProdDef E I := by
  have h_step_10145 : ∀ x : X, sheafIdealDef M x = sheafIdealDef (sheafListProdDef E I) x :=
    fun x => eq_of_scheme_sheaf_lem_192 p E hE hI hsplit x
  refine le_antisymm ?_ ?_
  · exact (iff_of_scheme_sheaf_lem_8 M (sheafListProdDef E I)).mpr
      (fun x => le_of_eq (h_step_10145 x))
  · exact (iff_of_scheme_sheaf_lem_8 (sheafListProdDef E I) M).mpr
      (fun x => le_of_eq (h_step_10145 x).symm)

theorem of_scheme_sheaf_lem_79 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : AuxNs918 p E) {I M N : X.IdealSheafData}
    (hI : AuxNs2963 I) (hsplit : AuxNs6137 E I M N) :
    AuxNs5008 M := by
  have h : M = sheafListProdDef E I := eq_of_scheme_sheaf_lem_118 p E hE hI hsplit
  rw [h]
  exact of_scheme_sheaf_lem_6 p E I hE

theorem eq_of_scheme_sheaf_lem_161 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : AuxNs918 p E) {I M N : X.IdealSheafData}
    (hI : AuxNs2963 I) (hsplit : AuxNs6137 E I M N) :
    N = sheafListDef_16 E I := by
  have hM : M = sheafListProdDef E I := eq_of_scheme_sheaf_lem_118 p E hE hI hsplit
  have hF : AuxNs5008 (sheafListProdDef E I) :=
    of_scheme_sheaf_lem_6 p E I hE
  have hIM : I ≤ sheafListProdDef E I := by
    rw [← hM, hsplit.eq_mul]
    refine (iff_of_scheme_sheaf_lem_8 _ _).mpr (fun y => ?_)
    rw [eq_of_sheaf_lem_50]
    exact Ideal.mul_le_inf.trans inf_le_left
  have hmul : sheafListProdDef E I * N
      = sheafListProdDef E I * sheafListDef_16 E I := by
    rw [eq_of_sheaf_list_lem_27, hF.eq_of_sheaf_lem_22 hIM, ← hM]
    exact hsplit.eq_mul.symm
  exact hF.aux_eq_lem_5972 hmul

theorem eq_of_scheme_sheaf_lem_372 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : AuxNs918 p E) {I M N M' N' : X.IdealSheafData}
    (hI : AuxNs2963 I) (hsplit : AuxNs6137 E I M N)
    (h_step_19651 : AuxNs6137 E I M' N') :
    M = M' ∧ N = N' :=
  ⟨(eq_of_scheme_sheaf_lem_118 p E hE hI hsplit).trans
      (eq_of_scheme_sheaf_lem_118 p E hE hI h_step_19651).symm,
    (eq_of_scheme_sheaf_lem_161 p E hE hI hsplit).trans
      (eq_of_scheme_sheaf_lem_161 p E hE hI h_step_19651).symm⟩

theorem sheaf_eq_of_scheme_list_lem_2 {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : AuxNs918 p E) {I M N M' N' : X.IdealSheafData}
    (hI : AuxNs2963 I) (hsplit : AuxNs6137 E I M N)
    (h_step_19651 : AuxNs6137 E I M' N') :
    ((M, N) : X.IdealSheafData × X.IdealSheafData) = (M', N') := by
  have hM : M = sheafListProdDef E I := eq_of_scheme_sheaf_lem_118 p E hE hI hsplit
  have hM' : M' = sheafListProdDef E I := eq_of_scheme_sheaf_lem_118 p E hE hI h_step_19651
  have hN : N = sheafListDef_16 E I := eq_of_scheme_sheaf_lem_161 p E hE hI hsplit
  have hN' : N' = sheafListDef_16 E I := eq_of_scheme_sheaf_lem_161 p E hE hI h_step_19651
  rw [hM, hM', hN, hN']

end AuxNs6572

end
