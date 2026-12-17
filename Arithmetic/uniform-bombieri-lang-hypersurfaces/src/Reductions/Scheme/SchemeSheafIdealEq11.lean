import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal16
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafFinsetSubset2
import Reductions.Scheme.SchemeSheafListEq3
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafRingHom21
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxStruct155

theorem sheaf_list_eq_of_scheme_lem_12 {X : Scheme.{u}} (d : AuxStruct155 X)
    (L : List X.IdealSheafData) (i : ℕ) :
    d.aux_sym_5934 L i = L.map (d.aux_sym_166 i) ++ d.aux_sym_5934 ([] : List X.IdealSheafData) i := by
  have h := d.eq_of_scheme_sheaf_lem_176 L ([] : List X.IdealSheafData) i
  rwa [List.append_nil] at h

private theorem subset_of_scheme_sheaf_lem_27 {X : Scheme.{u}} (d : AuxStruct155 X)
    (D : X.IdealSheafData)
    (K : ∀ t : ℕ, (d.obj t).IdealSheafData) (h0 : K 0 = D.comap d.isoZero.hom)
    (aux_sym_5024 : ∀ t, t < d.length →
      K (t + 1) = schemeSheafDef_9 (d.map t) (d.center t) (K t) ∨
        K (t + 1) = (K t).comap (d.map t))
    (hsupp : ∀ (i : ℕ), i < d.length → ∀ (A B : (d.obj i).IdealSheafData),
      ((A.support : Set ↥(d.obj i)) ⊆ (B.support : Set ↥(d.obj i))) →
      ((schemeSheafDef_9 (d.map i) (d.center i) A).support : Set ↥(d.obj (i + 1))) ⊆
        ((schemeSheafDef_9 (d.map i) (d.center i) B).support : Set ↥(d.obj (i + 1))))
    (t : ℕ) (ht : t ≤ d.length) :
    ((d.aux_sym_166 t D).support : Set ↥(d.obj t)) ⊆ ((K t).support : Set ↥(d.obj t)) := by
  have key : ∀ s, s ≤ d.length →
      ((d.aux_sym_166 s D).support : Set ↥(d.obj s)) ⊆ ((K s).support : Set ↥(d.obj s)) := by
    intro s
    induction s with
    | zero =>
        intro _ x hx
        have hz : K 0 = d.aux_sym_166 0 D := by rw [h0, comap_eq_of_scheme_sheaf_lem_41]
        rw [hz]
        exact hx
    | succ n ih =>
        intro hn
        have hlt : n < d.length := hn
        have hle := ih (Nat.le_of_lt hlt)
        rcases aux_sym_5024 n hlt with hh | hh
        · rw [hh, eq_of_scheme_sheaf_lem_182]
          exact hsupp n hlt (d.aux_sym_166 n D) (K n) hle
        · rw [hh, eq_of_scheme_sheaf_lem_182]
          intro y hy
          have h1 := subset_of_scheme_sheaf_lem_28 (d.map n) (d.center n)
            (d.aux_sym_166 n D) hy
          have h2 := hle h1
          exact (iff_of_sheaf_lem_11 ((K n).comap (d.map n)) y).1
            (le_trans ((iff_of_sheaf_lem_11 (K n) _).2 h2)
              (comap_le_of_scheme_sheaf_lem_20 (d.map n) (K n) y))
  exact key t ht

theorem subset_of_scheme_sheaf_lem_16 {X : Scheme.{u}} (d : AuxStruct155 X)
    (hN : ∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i))
    (D : X.IdealSheafData) (K : ∀ t : ℕ, (d.obj t).IdealSheafData)
    (h0 : K 0 = D.comap d.isoZero.hom)
    (aux_sym_5024 : ∀ t, t < d.length →
      K (t + 1) = schemeSheafDef_9 (d.map t) (d.center t) (K t) ∨
        K (t + 1) = (K t).comap (d.map t))
    (t : ℕ) (ht : t ≤ d.length) :
    ((d.aux_sym_166 t D).support : Set ↥(d.obj t)) ⊆ ((K t).support : Set ↥(d.obj t)) := by
  refine subset_of_scheme_sheaf_lem_27 d D K h0 aux_sym_5024 ?_ t ht
  intro i hi A B hAB
  have := hN (i + 1) hi
  have := AuxNs6572.of_scheme_sheaf_lem_135 (d.map i) (d.center i) A
  have := AuxNs6572.of_scheme_sheaf_lem_135 (d.map i) (d.center i) B
  rw [of_scheme_sheaf_lem_252, of_scheme_sheaf_lem_252]
  exact closure_mono (Set.sdiff_subset_sdiff_left (Set.preimage_mono hAB))

end AuxStruct155

namespace AuxNs1715

private theorem eq_of_scheme_sheaf_lem_10 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : 1 ≤ m)
    (hempty : aux_sym_2398 A m = ∅) : sheafDef_2 k p A m = ⊤ := by
  have hlt : m - 1 < m := by omega
  have h := eq_of_scheme_sheaf_lem_209 k p A (r := m - 1) (m := m) hlt
  rw [show m - (m - 1) = 1 from by omega, hempty] at h
  refine (Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 _).2 ?_
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have hy' : y ∈ aux_sym_2398 (schemeSheafDef_58 k p (m - 1) A) 1 := by
    refine (iff_of_sheaf_lem_5 _ y).2 ?_
    rw [← eq_of_sheaf_lem_46]
    exact hy
  rw [h] at hy'
  exact hy'

private theorem list_prod_le_of_scheme_lem (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (c : ℕ → ℕ)
    (hc : auxDef_11915 μ ≤ ∑ j ∈ Finset.range μ, (μ - j) * c j) :
    (List.map (fun j => schemeSheafDef_58 k p j A ^ c j) (List.range μ)).prod ≤
      schemeSheafDef_39 k p A μ := by
  unfold AuxNs6572.schemeSheafDef_39 AuxNs6572.schemeSheafFinsetDef_3
  exact le_iSup
    (fun d : {e : ℕ → ℕ // auxDef_11915 μ ≤ ∑ j ∈ Finset.range μ, (μ - j) * e j} =>
      (List.map (fun j => schemeSheafDef_58 k p j A ^ d.1 j) (List.range μ)).prod) ⟨c, hc⟩

private theorem sheaf_list_eq_of_scheme_lem_8 {X : Scheme.{u}} (x : ↥X) :
    ∀ L : List X.IdealSheafData, (∀ I ∈ L, sheafIdealDef I x = ⊤) → sheafIdealDef L.prod x = ⊤ := by
  intro L
  induction L with
  | nil =>
      intro _
      have h0 := eq_of_sheaf_lem_35 (⊤ : X.IdealSheafData) 0 x
      rw [pow_zero, pow_zero] at h0
      rw [List.prod_nil, h0, Ideal.one_eq_top]
  | cons I L ih =>
      intro h
      rw [List.prod_cons, eq_of_sheaf_lem_50, h I (by simp),
        ih (fun J aux_sym_5952 => h J (by simp [aux_sym_5952]))]
      simp

private theorem eq_of_scheme_sheaf_lem_65 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hempty : aux_sym_2398 A μ = ∅) : aux_sym_2398 (schemeSheafDef_39 k p A μ) (auxDef_11915 μ) = ∅ := by
  have hE : 1 ≤ auxDef_11915 μ := aux_le_lem_7100 μ
  have aux_sym_2239 : sheafDef_2 k p A μ = ⊤ :=
    eq_of_scheme_sheaf_lem_10 k p A μ hμ hempty
  have h_step_10145 : ∀ y : ↥P, sheafIdealDef (schemeSheafDef_58 k p (μ - 1) A) y = ⊤ := by
    intro y
    rw [← eq_of_sheaf_lem_46, aux_sym_2239]
    exact sheaf_eq_lem_6 y
  have hsum : (∑ j ∈ Finset.range μ, (μ - j) * (if j = μ - 1 then auxDef_11915 μ else 0))
      = auxDef_11915 μ := by
    rw [Finset.sum_eq_single (μ - 1)]
    · simp [show μ - (μ - 1) = 1 from by omega]
    · intro b _ hb
      simp [hb]
    · intro hcon
      exact absurd (Finset.mem_range.mpr (show μ - 1 < μ from by omega)) hcon
  have hle : (List.map
      (fun j => schemeSheafDef_58 k p j A ^ (if j = μ - 1 then auxDef_11915 μ else 0))
      (List.range μ)).prod ≤ schemeSheafDef_39 k p A μ :=
    list_prod_le_of_scheme_lem k p A μ
      (fun j => if j = μ - 1 then auxDef_11915 μ else 0) (le_of_eq hsum.symm)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have aux_sym_8200 : sheafIdealDef (List.map
      (fun j => schemeSheafDef_58 k p j A ^ (if j = μ - 1 then auxDef_11915 μ else 0))
      (List.range μ)).prod x = ⊤ := by
    refine sheaf_list_eq_of_scheme_lem_8 x _ ?_
    intro I hI
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hI
    simp only [eq_of_sheaf_lem_35]
    split_ifs with h_step_34372
    · rw [h_step_34372, h_step_10145 x, ← Ideal.one_eq_top, one_pow]
    · rw [pow_zero]
      exact Ideal.one_eq_top
  have hmono := le_of_sheaf_lem_7 hle x
  rw [aux_sym_8200] at hmono
  have htop : sheafIdealDef (schemeSheafDef_39 k p A μ) x = ⊤ := top_le_iff.mp hmono
  have hx1 : x ∈ aux_sym_2398 (schemeSheafDef_39 k p A μ) 1 :=
    subset_of_sheaf_lem_2 (schemeSheafDef_39 k p A μ) hE hx
  have hxs : x ∈ (schemeSheafDef_39 k p A μ).support := (iff_of_sheaf_lem_5 _ x).1 hx1
  exact ((iff_of_sheaf_lem_13 _ x).1 hxs) htop

theorem of_scheme_sheaf_lem_62 (h_step_14244 : AuxNs2545.{u}) (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (h_step_26621 : ∀ x : ↥P, aux_sym_9990 A x ≤ (μ : ℕ∞)) (H : P.IdealSheafData)
    (hH : AuxNs4589 k p A μ H) :
    AuxNs4589 k p (schemeSheafDef_39 k p A μ) (auxDef_11915 μ) H := by
  by_cases aux_sym_8036 : (aux_sym_2398 A μ).Nonempty
  · have hmax : SheafStruct A μ := ⟨(iff_of_sheaf_lem_2 A μ).2 h_step_26621, aux_sym_8036⟩
    have hcs : aux_sym_2398 (schemeSheafDef_39 k p A μ) (auxDef_11915 μ) = aux_sym_2398 A μ :=
      (h_step_14244.fld_2868.aux_sym_3536 k P p A μ hμ hmax (auxDef_11915 μ)
        (aux_le_lem_7100 μ)).1
    have hmi : sheafDef_2 k p (schemeSheafDef_39 k p A μ) (auxDef_11915 μ) = sheafDef_2 k p A μ :=
      h_step_14244.fld_2868.aux_sym_8083 k P p A μ hμ hmax (auxDef_11915 μ)
        (aux_le_lem_7100 μ)
    intro x
    obtain ⟨U, h_step_32797, hxU, h_step_49023⟩ := hH x
    refine ⟨U, h_step_32797, hxU, ?_⟩
    rcases h_step_49023 with ⟨hdisj, htop⟩ | ⟨n, c, j, h_step_40667, h_step_38960⟩
    · refine Or.inl ⟨?_, htop⟩
      rw [hcs]
      exact hdisj
    · refine Or.inr ⟨n, c, j, h_step_40667, ?_⟩
      intro i
      rw [hmi]
      exact h_step_38960 i
  · rw [Set.not_nonempty_iff_eq_empty] at aux_sym_8036
    have hcs : aux_sym_2398 (schemeSheafDef_39 k p A μ) (auxDef_11915 μ) = ∅ :=
      eq_of_scheme_sheaf_lem_65 k p A μ hμ aux_sym_8036
    have h1 : sheafDef_2 k p A μ = ⊤ :=
      eq_of_scheme_sheaf_lem_10 k p A μ hμ aux_sym_8036
    have h2 : sheafDef_2 k p (schemeSheafDef_39 k p A μ) (auxDef_11915 μ) = ⊤ :=
      eq_of_scheme_sheaf_lem_10 k p (schemeSheafDef_39 k p A μ) (auxDef_11915 μ)
        (aux_le_lem_7100 μ) hcs
    intro x
    obtain ⟨U, h_step_32797, hxU, h_step_49023⟩ := hH x
    refine ⟨U, h_step_32797, hxU, ?_⟩
    rcases h_step_49023 with ⟨hdisj, htop⟩ | ⟨n, c, j, h_step_40667, h_step_38960⟩
    · refine Or.inl ⟨?_, htop⟩
      rw [hcs]
      exact Set.disjoint_left.2 (fun y hy => ((Set.mem_empty_iff_false y).mp hy).elim)
    · refine Or.inr ⟨n, c, j, h_step_40667, ?_⟩
      intro i
      rw [h2, ← h1]
      exact h_step_38960 i

theorem aux_lem_32272 (h_step_14244 : AuxNs2545.{u}) (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.LocallyOfFiniteType (s.proj i ≫ S.aux_sym_535) := by
  have h := (h_step_14244.h_step_16567 S hV s.auxDef_2183 i hi).fld_2769
  simp at h
  with_unfolding_all exact h

theorem aux_lem_25327 (h_step_14244 : AuxNs2545.{u}) (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.Smooth (s.proj i ≫ S.aux_sym_535) := by
  have h := (h_step_14244.h_step_16567 S hV s.auxDef_2183 i hi).smooth
  simp at h
  with_unfolding_all exact h

theorem eq_of_scheme_sheaf_lem_323 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs3839 p I m E) (H : X.IdealSheafData) (i : ℕ) :
    AuxNs2495.sheafComapDef_15 s H i = s.toAuxStruct155.aux_sym_166 i H := by
  induction i with
  | zero =>
      rewrite [AuxNs2495.comap_eq_of_sheaf_lem_21, AuxStruct155.comap_eq_of_scheme_sheaf_lem_41]
      rfl
  | succ n ih =>
      rewrite [AuxNs2495.of_sheaf_lem_24, AuxStruct155.eq_of_scheme_sheaf_lem_182, ih]
      rfl

theorem of_sheaf_lem_26 (S : AuxNs6492.{u})
    (u : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary) (H : S.scheme.IdealSheafData)
    (hH : AuxNs918 S.aux_sym_535 [H]) :
    AuxNs918 (u.proj 0 ≫ S.aux_sym_535) [AuxNs2495.sheafComapDef_15 u H 0] := by
  have h_step_23906 : u.proj 0 = u.isoZero.hom := u.proj_zero
  have h := comap_of_scheme_sheaf_lem_54 S.aux_sym_535 u.isoZero [H] hH
  rw [AuxNs2495.comap_eq_of_sheaf_lem_21 u H, h_step_23906]
  exact h

private theorem list_prod_eq_of_scheme_lem_3 {X : Scheme.{u}} (f : ℕ → X.IdealSheafData)
    (hf : ∀ j, j ≠ 0 → f j = 1) (n : ℕ) :
    (List.map f (List.range (n + 1))).prod = f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      simp [hf (m + 1) (Nat.succ_ne_zero m)]

private theorem subset_of_scheme_sheaf_lem_30 {X : Scheme.{u}} (A : X.IdealSheafData) (e : ℕ) :
    ((A ^ e).support : Set ↥X) ⊆ (A.support : Set ↥X) := by
  intro x hx
  have hx' : sheafIdealDef (A ^ e) x ≠ ⊤ := (iff_of_sheaf_lem_13 (A ^ e) x).1 hx
  refine (iff_of_sheaf_lem_13 A x).2 ?_
  intro htop
  exact hx' (by rw [eq_of_sheaf_lem_35, htop, ← Ideal.one_eq_top, one_pow])

private theorem le_of_scheme_sheaf_lem_40 (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) :
    A ^ auxDef_11915 μ ≤ schemeSheafDef_39 k p A μ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, μ = n + 1 := ⟨μ - 1, by omega⟩
  have aux_sym_6653 : schemeSheafDef_58 k p 0 A = A := rfl
  have hsum : (∑ j ∈ Finset.range (n + 1),
      ((n + 1) - j) * (if j = 0 then auxDef_11915 (n + 1) else 0)) = (n + 1) * auxDef_11915 (n + 1) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hcon
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hcon
  have hc : auxDef_11915 (n + 1) ≤ ∑ j ∈ Finset.range (n + 1),
      ((n + 1) - j) * (if j = 0 then auxDef_11915 (n + 1) else 0) := by
    rw [hsum]
    calc auxDef_11915 (n + 1) = 1 * auxDef_11915 (n + 1) := (one_mul _).symm
      _ ≤ (n + 1) * auxDef_11915 (n + 1) :=
          Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) (le_refl _)
  have hle := list_prod_le_of_scheme_lem k p A (n + 1)
    (fun j => if j = 0 then auxDef_11915 (n + 1) else 0) hc
  have hf : ∀ j : ℕ, j ≠ 0 →
      schemeSheafDef_58 k p j A ^ (if j = 0 then auxDef_11915 (n + 1) else 0) = 1 := by
    intro j hj
    simp [hj]
  have hA : A ^ auxDef_11915 (n + 1) ≤
      (List.map (fun j => schemeSheafDef_58 k p j A ^ (if j = 0 then auxDef_11915 (n + 1) else 0))
        (List.range (n + 1))).prod := by
    rw [list_prod_eq_of_scheme_lem_3
      (fun j => schemeSheafDef_58 k p j A ^ (if j = 0 then auxDef_11915 (n + 1) else 0)) hf n]
    simp [aux_sym_6653]
  exact le_trans hA hle

theorem of_sheaf_list_lem_4 (h_step_14244 : AuxNs2545.{u}) (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (h_step_52795 : AuxNs918 (s.proj s.length ≫ S.aux_sym_535)
      (extra ++ (s.boundary s.length).drop keep)) :
    (AuxNs3509.sheafListDef_2 S s hft extra keep).AuxNs91 := by
  have h_step_21305 := h_step_14244.h_step_16567 S hV s.auxDef_2183 s.length (le_refl s.length)
  constructor
  case charZero => exact hV.charZero
  case fld_2769 =>
    rw [AuxNs3509.eq_of_sheaf_list_lem_12]
    exact hft
  case one_le_mult =>
    rw [AuxNs3509.eq_of_sheaf_list_lem_9]
    exact aux_le_lem_7100 S.mult
  case fld_16 =>
    have h := h_step_21305.fld_16
    rw [AuxNs3509.eq_of_sheaf_list_lem_12]
    simp at h
    with_unfolding_all exact h
  case smooth =>
    rw [AuxNs3509.eq_of_sheaf_list_lem_12]
    exact aux_lem_25327 h_step_14244 S hV s s.length (le_refl s.length)
  case aux_sym_2968 =>
    rw [AuxNs3509.eq_of_sheaf_list_lem_12, AuxNs3509.eq_of_sheaf_list_lem]
    exact h_step_52795
  case fld_1223 =>
    have h_step_25364 := h_step_21305.fld_1223
    have hsupp : ((AuxNs1396.sheafDef_21 S s hft).support : Set ↥(s.obj s.length)) ⊆
        ((s.ideal s.length).support : Set ↥(s.obj s.length)) := by
      have : CharZero S.base := hV.charZero
      have : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.aux_sym_535) :=
        aux_lem_25327 h_step_14244 S hV s s.length (le_refl s.length)
      have := hft
      have aux_sym_5406 := le_of_scheme_sheaf_lem_40 S.base (s.proj s.length ≫ S.aux_sym_535)
        (s.ideal s.length) S.mult hV.one_le_mult
      exact Set.Subset.trans (Scheme.IdealSheafData.support_antitone aux_sym_5406)
        (subset_of_scheme_sheaf_lem_30 (s.ideal s.length) (auxDef_11915 S.mult))
    rw [AuxNs1396.eq_of_sheaf_list_lem_25]
    unfold AuxNs6572.AuxNs2963
    intro T hT hsub
    exact h_step_25364 T hT (Set.Subset.trans hsub hsupp)

theorem of_sheaf_list_lem_37 (h_step_20403 : AuxNs2545.{u}) (S : AuxNs6492.{u})
    (_hV : S.AuxNs91) (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (AuxNs3509.sheafListDef_2 S s hft extra keep).AuxNs91)
    (u : AuxNs1396.sheafListDef_14 S s hft extra keep) (i : ℕ) (hi : i ≤ u.length) :
    AlgebraicGeometry.IsLocallyNoetherian ((AuxStruct155.auxDef_8343 u.toAuxStruct71).obj i) := by
  have hi' : i ≤ u.toAuxStruct71.length := hi
  have hN : AlgebraicGeometry.IsNoetherian (u.toAuxStruct71.auxDef_136 i) :=
    AuxNs4161.aux_lem_2317 aux_lem_22218 hVc u i hi'
  exact inferInstanceAs (AlgebraicGeometry.IsLocallyNoetherian (u.toAuxStruct71.auxDef_136 i))

abbrev sheafListDef_6 (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (u : AuxNs1396.sheafListDef_14 S s hft extra keep)
    (aux_sym_1068 : (AuxStruct155.auxDef_8343 u.toAuxStruct71).AuxNs5738 (s.proj s.length ≫ S.aux_sym_535)
      (s.ideal s.length) S.mult (s.boundary s.length)) :
    AuxNs3839 (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length) S.mult
      (s.boundary s.length) :=
  (AuxStruct155.auxDef_8343 u.toAuxStruct71).schemeSheafListDef_44 (s.proj s.length ≫ S.aux_sym_535)
    (s.ideal s.length) S.mult (s.boundary s.length) aux_sym_1068

theorem aux_lem_16126 (h_step_14244 : AuxNs2545.{u}) (P : ℕ → Prop) (T : AuxNs6492.{u})
    (h : AuxNs2242.AuxNs327 P T) :
    (AuxNs3509.auxDef_9862 T h.valid).AuxNs91 :=
  h_step_14244.h_step_42130 T h.valid h.aux_sym_10154
    (AuxNs3509.aux_lem_25791 T h.valid
      (h_step_14244.h_step_53125 T h.valid h.aux_sym_10154))

theorem aux_le_lem_4753 (h_step_14244 : AuxNs2545.{u}) (P : ℕ → Prop) (T : AuxNs6492.{u})
    (h : AuxNs2242.AuxNs327 P T) :
    ∀ x : ↥(AuxNs3509.auxDef_9862 T h.valid).scheme,
      aux_sym_9990 (AuxNs3509.auxDef_9862 T h.valid).ideal x ≤
        ((AuxNs3509.auxDef_9862 T h.valid).mult : ℕ∞) := by
  have := h.valid.fld_2769
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  have hμ : 1 ≤ T.mult := h.valid.one_le_mult
  have hmax : SheafStruct T.ideal T.mult :=
    ⟨(iff_of_sheaf_lem_2 T.ideal T.mult).2 h.aux_sym_10154, h.fld_1585⟩
  have H := h_step_14244.fld_2868.aux_sym_3536 T.base T.scheme T.aux_sym_535 T.ideal
    T.mult hμ hmax (auxDef_11915 T.mult) (aux_le_lem_7100 T.mult)
  intro x
  exact (aux_sym_7727 T.base T.aux_sym_535 (AuxNs3509.auxDef_11962 T h.valid)
    (AuxNs3509.auxDef_710 T h.valid) x).trans_le (H.2 _)

theorem aux_lem_25670 (h_step_14244 : AuxNs2545.{u}) (P : ℕ → Prop)
    (T : AuxNs6492.{u}) (h : AuxNs2242.AuxNs327 P T) :
    @AuxNs4589 (AuxNs3509.auxDef_9862 T h.valid).base _
      (AuxNs3509.auxDef_9862 T h.valid).scheme
      (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535
      (aux_lem_16126 h_step_14244 P T h).fld_2769
      (AuxNs3509.auxDef_9862 T h.valid).ideal
      (AuxNs3509.auxDef_9862 T h.valid).mult
      (AuxNs3509.sheafDef_10 T h.valid) := by
  have hft : AlgebraicGeometry.LocallyOfFiniteType
      (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535 :=
    (aux_lem_16126 h_step_14244 P T h).fld_2769
  have key := h_step_14244.h_step_28568 T h.valid
    (AuxNs3509.aux_lem_25791 T h.valid
      (h_step_14244.h_step_53125 T h.valid h.aux_sym_10154))
  rw [AuxNs3509.aux_eq_lem_7430]
  exact key

theorem aux_lem_11991 (h_step_14244 : AuxNs2545.{u}) (P : ℕ → Prop) (T : AuxNs6492.{u})
    (h : AuxNs2242.AuxNs327 P T) :
    AuxNs918 (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535
      [AuxNs3509.sheafDef_10 T h.valid] :=
  h_step_14244.h_step_37650 T h.valid
    (AuxNs3509.aux_lem_25791 T h.valid
      (h_step_14244.h_step_53125 T h.valid h.aux_sym_10154))

end AuxNs1715

end AuxNs6572

end
