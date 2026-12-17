import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeCompactEq
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafComap5
import Reductions.Scheme.SchemeSheafComapIff2
import Reductions.Scheme.SchemeComapLe
import Reductions.Scheme.SchemeSheafComapLe8
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem sheaf_comap_of_scheme_lem {A C : Scheme.{u}} (h : A ⟶ C) (x : ↥A) :
    x ∉ ((⊤ : C.IdealSheafData).comap h).support := by
  rw [Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.support_top]
  intro hx
  have hx' : x ∈ ((⊥ : TopologicalSpace.Closeds ↥A) : Set ↥A) := hx
  simp at hx'

theorem lt_of_scheme_lem_10 {X : Scheme.{u}} (s : AuxStruct71 X)
    (h : AuxNs3978 (𝟙 X) s s) :
    ∀ i : ℕ, i < s.length → s.center i ≠ ⊤ := by
  obtain ⟨r, _e, _hlt, hmono, htop, hsupp, -⟩ := h
  have h_step_21880 : ∀ i : ℕ, i ≤ s.length → i ≤ r i := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 : r n < r (n + 1) := hmono n (n + 1) hn (Nat.lt_succ_self n)
      have h2 : n ≤ r n := ih (Nat.le_of_succ_le hn)
      omega
  have h_step_19402 : ∀ d i : ℕ, i + d = s.length → r i + d ≤ s.length := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hii : i = s.length := by omega
      subst hii
      rw [htop]
      omega
    | succ m ih =>
      intro i hi
      have hi1 : (i + 1) + m = s.length := by omega
      have h2 := ih (i + 1) hi1
      have h3 : r i < r (i + 1) := hmono i (i + 1) (by omega) (Nat.lt_succ_self i)
      omega
  have h_step_45190 : ∀ i : ℕ, i ≤ s.length → r i = i := by
    intro i hi
    have h1 := h_step_21880 i hi
    have h2 := h_step_19402 (s.length - i) i (by omega)
    omega
  intro i hi hc
  obtain ⟨x, hx⟩ := (hsupp i hi).mpr ⟨i, hi, h_step_45190 i hi.le⟩
  rw [hc] at hx
  exact sheaf_comap_of_scheme_lem _ x hx

theorem AuxNs2866.aux_sym_3232 (B : AuxNs2866.{u}) (hB : schemeDef_291 B)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    ∀ i : ℕ, i < (B k Y p).length → (B k Y p).center i ≠ ⊤ :=
  lt_of_scheme_lem_10 (B k Y p) (hB k Y Y p p (𝟙 Y) (Category.id_comp p))

theorem aux_lem_23437 (B : AuxNs2866.{u}) : schemeDef_33 B := by
  intro h_step_36207 hfe F hF k _ _ X f _ _ _ K _ _ _ _
  obtain ⟨W, c, g, h_step_45073, h_step_20367, h_step_14719, h_step_9091, h_step_28304, h_step_43536, h_step_45620, h_step_4465, h_step_43017, h_step_54190, h_step_29053,
    h_step_15957, h_step_19739, h_step_54868⟩ := scheme_eq_lem_40 X f K
  have := h_step_45073
  have := h_step_20367
  have := h_step_14719
  have := h_step_9091
  have := h_step_28304
  have := h_step_43536
  have := h_step_45620
  have := h_step_4465
  have := h_step_43017
  have := h_step_54190
  have := h_step_29053
  have := h_step_15957
  have h0 : AuxNs1146 (schemeDef_148 f K)
      ((F k X f).schemeComapDef_4 (schemeDef_148 f K)) (F k X f) :=
    of_scheme_lem_425 _ _
  have hw : AuxNs1146 g
      (((F k X f).schemeComapDef_4 (schemeDef_148 f K)).schemeComapDef_4 g)
      ((F k X f).schemeComapDef_4 (schemeDef_148 f K)) :=
    of_scheme_lem_425 _ _
  have hcomp := hw.comp h0
  rw [h_step_54868] at hcomp
  have h_step_26790 : AuxNs1146 c (B k W (c ≫ f)) (F k X f) :=
    hF k X f W (c ≫ f) c rfl AlgebraicGeometry.Surjective.surj
  have aux_sym_9582 : AuxNs1146 (schemeDef_148 (c ≫ f) K)
      (B K (aux_sym_125 (c ≫ f) K) (schemeDef_229 (c ≫ f) K)) (B k W (c ≫ f)) :=
    hfe k W (c ≫ f) K
  have h_step_36587 := hcomp.aux_lem_392 (aux_sym_9582.comp h_step_26790)
  have h_step_47879 := AuxNs2866.aux_sym_3232 B h_step_36207 K (aux_sym_125 (c ≫ f) K)
      (schemeDef_229 (c ≫ f) K)
  have h_step_12015 := (AuxStruct71.AuxNs202.aux_decl_619 h_step_36587).trans (AuxStruct71.of_scheme_lem_11 _ h_step_47879)
  have h₂ : AuxNs1146 g (B K (aux_sym_125 (c ≫ f) K) (schemeDef_229 (c ≫ f) K))
      (F K (aux_sym_125 f K) (schemeDef_229 f K)) :=
    hF K (aux_sym_125 f K) (schemeDef_229 f K) (aux_sym_125 (c ≫ f) K)
      (schemeDef_229 (c ≫ f) K) g h_step_19739 AlgebraicGeometry.Surjective.surj
  have hdesc := AuxNs1146.aux_sym_188 hw.aux_decl_619 h₂ h_step_12015
  exact h0.of_scheme_lem_252.aux_lem_132 hdesc

end AuxNs6572

end
