import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafMvpolyEq5
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafFinset

universe u

open AlgebraicGeometry CategoryTheory

namespace AuxNs6572

private theorem le_of_scheme_sheaf_lem_20 {X : Scheme.{u}} {A B C D : X.IdealSheafData}
    (h1 : A ≤ B) (h2 : C ≤ D) : A * C ≤ B * D := by
  have h : ∀ U : X.affineOpens, (A * C).ideal U ≤ (B * D).ideal U := by
    intro U
    rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_mul]
    exact Ideal.mul_mono (h1 U) (h2 U)
  exact h

private theorem le_of_scheme_sheaf_lem_69 {X : Scheme.{u}} (I : X.IdealSheafData) {a b : ℕ}
    (h : b ≤ a) : I ^ a ≤ I ^ b := by
  have hU : ∀ U : X.affineOpens, (I ^ a).ideal U ≤ (I ^ b).ideal U := by
    intro U
    rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow]
    exact Ideal.pow_le_pow_right h
  exact hU

private theorem list_prod_le_of_scheme_lem_2 {X : Scheme.{u}} (f g : ℕ → X.IdealSheafData) :
    ∀ L : List ℕ, (∀ j ∈ L, f j ≤ g j) → (L.map f).prod ≤ (L.map g).prod := by
  intro L
  induction L with
  | nil =>
      intro _
      exact le_rfl
  | cons a L ih =>
      intro h
      simp only [List.map_cons, List.prod_cons]
      exact le_of_scheme_sheaf_lem_20 (h a (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem list_prod_eq_of_scheme_lem {X : Scheme.{u}} (f : ℕ → X.IdealSheafData) :
    ((List.range 1).map f).prod = f 0 := by
  have h : List.range 1 = [0] := rfl
  rw [h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

private def auxDef_7600 (m s : ℕ) (t : Fin m → Fin (s + 1)) (j : ℕ) : ℕ :=
  if h : j < m then (t ⟨j, h⟩ : ℕ) else 0

private theorem aux_eq_lem_8104 (m s : ℕ) (t : Fin m → Fin (s + 1)) (j : ℕ) (hj : j < m) :
    auxDef_7600 m s t j = (t ⟨j, hj⟩ : ℕ) :=
  dif_pos hj

private theorem finset_sum_le_lem_41 (m s : ℕ) (c : ℕ → ℕ)
    (hc : s ≤ ∑ j ∈ Finset.range m, (m - j) * c j) :
    s ≤ ∑ j ∈ Finset.range m, (m - j) * min (c j) s := by
  by_cases h : ∀ j ∈ Finset.range m, c j ≤ s
  · refine le_trans hc (le_of_eq (Finset.sum_congr rfl ?_))
    intro j hj
    rw [min_eq_left (h j hj)]
  · push Not at h
    obtain ⟨j, hj, hjs⟩ := h
    have hjm : j < m := Finset.mem_range.mp hj
    have h1 : 1 ≤ m - j := by omega
    have h_step_12338 : s ≤ (m - j) * min (c j) s := by
      have aux_sym_2099 : min (c j) s = s := min_eq_right (le_of_lt hjs)
      rw [aux_sym_2099]
      calc s = 1 * s := (one_mul s).symm
        _ ≤ (m - j) * s := Nat.mul_le_mul h1 (le_refl s)
    refine le_trans h_step_12338 (Finset.single_le_sum
      (f := fun j : ℕ => (m - j) * min (c j) s) ?_ hj)
    intro i _
    exact Nat.zero_le _

theorem list_prod_le_of_scheme_lem_3 (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) (c : ℕ → ℕ)
    (hc : s ≤ ∑ j ∈ Finset.range m, (m - j) * c j) :
    ((List.range m).map (fun j => schemeSheafDef_58 k p j I ^ c j)).prod ≤
      schemeSheafFinsetDef_3 k p I m s := by
  rw [finset_list_le_of_scheme_lem]
  exact le_iSup (fun c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
    ((List.range m).map (fun j => schemeSheafDef_58 k p j I ^ (c.1 j))).prod) ⟨c, hc⟩

private theorem finset_list_le_of_scheme_lem_2 (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) :
    schemeSheafFinsetDef_3 k p I m s =
      ⨆ t : {t : Fin m → Fin (s + 1) //
          s ≤ ∑ j ∈ Finset.range m, (m - j) * auxDef_7600 m s t j},
        ((List.range m).map
          (fun j => schemeSheafDef_58 k p j I ^ auxDef_7600 m s t.1 j)).prod := by
  rw [finset_list_le_of_scheme_lem]
  refine le_antisymm (iSup_le ?_) (iSup_le ?_)
  · rintro ⟨c, hc⟩
    have hex : ∀ j : ℕ, j < m →
        auxDef_7600 m s (fun i : Fin m =>
            (⟨min (c i.1) s, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (s + 1))) j
          = min (c j) s := fun j hj => aux_eq_lem_8104 m s _ j hj
    have h_step_29603 : s ≤ ∑ j ∈ Finset.range m, (m - j) *
        auxDef_7600 m s (fun i : Fin m =>
          (⟨min (c i.1) s, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (s + 1))) j := by
      refine le_trans (finset_sum_le_lem_41 m s c hc) (le_of_eq (Finset.sum_congr rfl ?_))
      intro j hj
      rw [hex j (Finset.mem_range.mp hj)]
    have aux_sym_8200 : ((List.range m).map (fun j => schemeSheafDef_58 k p j I ^ c j)).prod ≤
        ((List.range m).map (fun j => schemeSheafDef_58 k p j I ^
          auxDef_7600 m s (fun i : Fin m =>
            (⟨min (c i.1) s, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (s + 1))) j)).prod := by
      refine list_prod_le_of_scheme_lem_2 _ _ (List.range m) fun j hj => ?_
      rw [hex j (List.mem_range.mp hj)]
      exact le_of_scheme_sheaf_lem_69 _ (min_le_left _ _)
    exact le_iSup_of_le ⟨_, h_step_29603⟩ aux_sym_8200
  · rintro ⟨t, ht⟩
    exact le_iSup_of_le ⟨auxDef_7600 m s t, ht⟩ le_rfl

theorem le_of_scheme_sheaf_lem_47 {X : Scheme.{u}} (I : X.IdealSheafData) {c : ℕ}
    (hc : 1 ≤ c) : I ^ c ≤ I := by
  have h : ∀ U : X.affineOpens, (I ^ c).ideal U ≤ I.ideal U := by
    intro U
    rw [Scheme.IdealSheafData.ideal_pow]
    exact Ideal.pow_le_self (by omega)
  exact h

theorem eq_of_scheme_sheaf_lem_54 (k : Type u) [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    schemeSheafFinsetDef_3 k p I 1 1 = I := by
  rw [finset_list_le_of_scheme_lem]
  refine le_antisymm (iSup_le ?_) ?_
  · rintro ⟨c, hc⟩
    have hc1 : 1 ≤ c 0 := by simpa using hc
    have key : ((List.range 1).map (fun j => schemeSheafDef_58 k p j I ^ c j)).prod ≤ I := by
      rw [list_prod_eq_of_scheme_lem]
      exact le_of_scheme_sheaf_lem_47 I hc1
    exact key
  · have key : I ≤ ((List.range 1).map
        (fun j => schemeSheafDef_58 k p j I ^ ((fun _ : ℕ => 1) j))).prod := by
      rw [list_prod_eq_of_scheme_lem]
      exact le_of_eq (pow_one I).symm
    exact le_trans key (le_iSup
      (fun c : {c : ℕ → ℕ // 1 ≤ ∑ j ∈ Finset.range 1, (1 - j) * c j} =>
        ((List.range 1).map (fun j => schemeSheafDef_58 k p j I ^ (c.1 j))).prod)
      ⟨fun _ => 1, by simp⟩)

theorem eq_of_scheme_sheaf_lem_215 (k : Type u) [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    schemeSheafDef_39 k p I 1 = I := by
  rw [eq_of_scheme_sheaf_lem_143, aux_eq_lem_10377, eq_of_scheme_sheaf_lem_54]

theorem eq_of_scheme_sheaf_lem_231 (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) (s : ℕ) (h : aux_sym_2398 I m = (∅ : Set X)) :
    schemeSheafFinsetDef_3 k p I m s = ⊤ := by
  classical
  have hm1 : m - 1 + 1 = m := by omega
  have htop : schemeSheafDef_58 k p (m - 1) I = ⊤ :=
    eq_of_scheme_sheaf_lem_168 k p I (m - 1) (by rw [hm1]; exact h)
  have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have aux_sym_3668 : m - (m - 1) = 1 := by omega
  have heq : ∑ j ∈ Finset.range m, (m - j) * (if j = m - 1 then s else 0)
      = (m - (m - 1)) * (if m - 1 = m - 1 then s else 0) :=
    Finset.sum_eq_single (m - 1) (fun b _ hb => by rw [if_neg hb, mul_zero])
      (fun hb => absurd hmem hb)
  have h3 : (m - (m - 1)) * (if m - 1 = m - 1 then s else 0) = s := by simp [aux_sym_3668]
  have hsum : s ≤ ∑ j ∈ Finset.range m, (m - j) * (if j = m - 1 then s else 0) :=
    (heq.trans h3).ge
  have aux_sym_8200 : ((List.range m).map (fun j => schemeSheafDef_58 k p j I ^
      (if j = m - 1 then s else 0))).prod = ⊤ := by
    have h1 : ((List.range m).map (fun j => schemeSheafDef_58 k p j I ^
        (if j = m - 1 then s else 0))).prod = 1 := by
      refine List.prod_eq_one ?_
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨j, -, rfl⟩ := hx
      by_cases hj : j = m - 1
      · subst hj
        rw [htop, ← Scheme.IdealSheafData.one_eq_top, one_pow]
      · rw [if_neg hj, pow_zero]
    rw [h1, Scheme.IdealSheafData.one_eq_top]
  rw [finset_list_le_of_scheme_lem]
  exact top_le_iff.mp (le_trans (le_of_eq aux_sym_8200.symm)
    (le_iSup (fun c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
      ((List.range m).map (fun j => schemeSheafDef_58 k p j I ^ (c.1 j))).prod)
      ⟨fun j => if j = m - 1 then s else 0, hsum⟩))

theorem eq_of_scheme_sheaf_lem_146 (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) (h : aux_sym_2398 I m = (∅ : Set X)) :
    schemeSheafDef_39 k p I m = ⊤ := by
  rw [eq_of_scheme_sheaf_lem_143]
  exact eq_of_scheme_sheaf_lem_231 k p I hm (auxDef_11915 m) h

theorem comap_eq_of_scheme_sheaf_lem_128 (k : Type u) [Field k] [IsNoetherianRing k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] [LocallyOfFiniteType (h ≫ p)]
    (I : X.IdealSheafData) (m s : ℕ) :
    schemeSheafFinsetDef_3 k (h ≫ p) (I.comap h) m s = (schemeSheafFinsetDef_3 k p I m s).comap h := by
  rw [finset_list_le_of_scheme_lem_2 k (h ≫ p) (I.comap h) m s, finset_list_le_of_scheme_lem_2 k p I m s,
    Scheme.IdealSheafData.comap_i_sup_eq_of_scheme_lem]
  refine iSup_congr fun t => ?_
  have h_step_55675 : (fun j : ℕ =>
        schemeSheafDef_58 k (h ≫ p) j (I.comap h) ^ auxDef_7600 m s t.1 j)
      = (fun J : X.IdealSheafData => J.comap h) ∘
        (fun j : ℕ => schemeSheafDef_58 k p j I ^ auxDef_7600 m s t.1 j) := by
    funext j
    show schemeSheafDef_58 k (h ≫ p) j (I.comap h) ^ auxDef_7600 m s t.1 j
        = (schemeSheafDef_58 k p j I ^ auxDef_7600 m s t.1 j).comap h
    rw [comap_eq_of_scheme_sheaf_lem_13 k p h j I, Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2]
  rw [Scheme.IdealSheafData.comap_prod_eq_of_scheme_lem_3, List.map_map]
  exact congrArg List.prod
    (congrArg (fun F : ℕ → Y.IdealSheafData => List.map F (List.range m)) h_step_55675)

theorem comap_eq_of_scheme_sheaf_lem_191 (k : Type u) [Field k] [IsNoetherianRing k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] [LocallyOfFiniteType (h ≫ p)]
    (I : X.IdealSheafData) (m : ℕ) :
    schemeSheafDef_39 k (h ≫ p) (I.comap h) m = (schemeSheafDef_39 k p I m).comap h := by
  rw [eq_of_scheme_sheaf_lem_143, eq_of_scheme_sheaf_lem_143]
  exact comap_eq_of_scheme_sheaf_lem_128 k p h I m (auxDef_11915 m)

end AuxNs6572
