import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafDerivationEq
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListEq11
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem i_sup_le_of_scheme_sheaf_lem_4 {Y : Scheme.{u}} (G : ℕ → Y.IdealSheafData) :
    (⨆ l, ⨆ _ : l ≤ 0, G l) = G 0 := by
  simp only [Nat.le_zero]
  exact iSup_iSup_eq_left

namespace AuxStruct155

theorem eq_of_scheme_sheaf_lem_385 {X : Scheme.{u}} (d : AuxStruct155 X) (I I' : X.IdealSheafData)
    (h : I.comap (d.proj 0) = I'.comap (d.proj 0)) (m t : ℕ) :
    d.schemeSheafComapDef_4 I m t = d.schemeSheafComapDef_4 I' m t := by
  induction t with
  | zero =>
    rw [comap_eq_of_scheme_sheaf_lem_220, comap_eq_of_scheme_sheaf_lem_220, ← d.aux_eq_lem_45]
    exact h
  | succ t ih =>
    rw [comap_of_scheme_sheaf_lem_99, comap_of_scheme_sheaf_lem_99, ih]

theorem eq_of_scheme_sheaf_lem_368 {X : Scheme.{u}} (d : AuxStruct155 X) (E E' : List X.IdealSheafData)
    (h : List.map (fun D => D.comap (d.proj 0)) E = List.map (fun D => D.comap (d.proj 0)) E')
    (t : ℕ) :
    d.aux_sym_5934 E t = d.aux_sym_5934 E' t := by
  induction t with
  | zero =>
    rw [comap_eq_of_scheme_sheaf_lem_88, comap_eq_of_scheme_sheaf_lem_88, ← d.aux_eq_lem_45]
    exact h
  | succ t ih =>
    rw [of_scheme_sheaf_lem_39, of_scheme_sheaf_lem_39, ih]

theorem le_of_scheme_sheaf_lem_8 {X : Scheme.{u}} (d : AuxStruct155 X)
    (K A : X.IdealSheafData) (m l t : ℕ)
    (h_step_47782 : AuxNs5008 (schemeSheafComapDef_21 (d.map t) (d.center t)))
    (hK : ∃ B : (d.obj (t + 1)).IdealSheafData,
      schemeSheafComapDef_21 (d.map t) (d.center t) ^ (m - l) * B =
        (d.schemeSheafComapDef_4 K (m - l) t).comap (d.map t))
    (hA : ∃ B : (d.obj (t + 1)).IdealSheafData,
      schemeSheafComapDef_21 (d.map t) (d.center t) ^ m * B = (d.schemeSheafComapDef_4 A m t).comap (d.map t))
    (hle : d.schemeSheafComapDef_4 K (m - l) t ^ m ≤ d.schemeSheafComapDef_4 A m t ^ (m - l)) :
    d.schemeSheafComapDef_4 K (m - l) (t + 1) ^ m ≤ d.schemeSheafComapDef_4 A m (t + 1) ^ (m - l) := by
  have hKs := d.comap_of_scheme_sheaf_lem_29 K (m - l) t hK
  have hAs := d.comap_of_scheme_sheaf_lem_29 A m t hA
  have hcomap : (d.schemeSheafComapDef_4 K (m - l) t ^ m).comap (d.map t) ≤
      (d.schemeSheafComapDef_4 A m t ^ (m - l)).comap (d.map t) :=
    Scheme.IdealSheafData.comap_mono _ hle
  rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2, Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2, ← hKs, ← hAs,
    mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (m - l) m] at hcomap
  exact (h_step_47782.pow (m * (m - l))).le_of_sheaf_lem_25 hcomap

end AuxStruct155

theorem subset_of_scheme_sheaf_lem_9 (k : Type u) [Field k] [CharZero k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (K A : Y.IdealSheafData) (l m : ℕ) (hlm : l < m) (h : K ^ m ≤ A ^ (m - l)) :
    aux_sym_2398 A m ⊆ aux_sym_2398 K (m - l) := by
  intro x hx
  rw [iff_of_sheaf_lem_16] at hx
  rw [iff_of_sheaf_lem_16]
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by omega)
  have hml : 1 ≤ m - l := by omega
  have h1 : aux_sym_9990 (A ^ (m - l)) x ≤ aux_sym_9990 (K ^ m) x := le_of_sheaf_lem_17 h x
  rw [eq_of_scheme_sheaf_lem_332 k p A (m - l) x, eq_of_scheme_sheaf_lem_332 k p K m x] at h1
  have h2 : ((m - l : ℕ) : ℕ∞) * ((m : ℕ) : ℕ∞) ≤ ((m - l : ℕ) : ℕ∞) * aux_sym_9990 A x :=
    (aux_iff_lem_1390 hml m (aux_sym_9990 A x)).mpr hx
  have h3 : ((m : ℕ) : ℕ∞) * ((m - l : ℕ) : ℕ∞) ≤ ((m : ℕ) : ℕ∞) * aux_sym_9990 K x := by
    calc ((m : ℕ) : ℕ∞) * ((m - l : ℕ) : ℕ∞)
        = ((m - l : ℕ) : ℕ∞) * ((m : ℕ) : ℕ∞) := mul_comm _ _
      _ ≤ ((m - l : ℕ) : ℕ∞) * aux_sym_9990 A x := h2
      _ ≤ ((m : ℕ) : ℕ∞) * aux_sym_9990 K x := h1
  exact (aux_iff_lem_1390 hm (m - l) (aux_sym_9990 K x)).mp h3

theorem comap_i_sup_le_of_scheme_lem {Y Y' : Scheme.{u}} (f : Y' ⟶ Y) (n : ℕ) (G : ℕ → Y.IdealSheafData) :
    (⨆ l ≤ n, G l).comap f = ⨆ l ≤ n, (G l).comap f := by
  induction n with
  | zero => rw [i_sup_le_of_scheme_sheaf_lem_4, i_sup_le_of_scheme_sheaf_lem_4]
  | succ n ih =>
    rw [Nat.iSup_le_succ, Nat.iSup_le_succ, Scheme.IdealSheafData.comap_sup, ih]

theorem i_sup_le_of_scheme_sheaf_lem {Y : Scheme.{u}} (n : ℕ) (G : ℕ → Y.IdealSheafData) (y : Y)
    (h : ∀ l ≤ n, y ∈ (G l).support) : y ∈ (⨆ l ≤ n, G l).support := by
  revert h
  induction n with
  | zero =>
    intro h
    rw [i_sup_le_of_scheme_sheaf_lem_4]
    exact h 0 le_rfl
  | succ n ih =>
    intro h
    rw [Nat.iSup_le_succ, local_ring_iff_of_sheaf_lem, eq_of_sheaf_lem_57]
    refine sup_le ?_ ?_
    · exact (local_ring_iff_of_sheaf_lem _ _).mp
        (ih fun l hl => h l (hl.trans (Nat.le_succ n)))
    · exact (local_ring_iff_of_sheaf_lem _ _).mp (h (n + 1) le_rfl)

namespace aux_sym_694

variable (hres : AuxNs5746.{u}) (hno : schemeSheafDef_62.{u})
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)

noncomputable abbrev auxDef_10328 : (sheafListComapDef T j hj I₀ E₀).scheme ⟶ T.scheme :=
  (T.boundary.get ⟨j, hj⟩).subschemeι

noncomputable abbrev schemeDef_52 (t : ℕ) :
    (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj t ⟶ Spec (CommRingCat.of T.base) :=
  (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.aux_sym_535

noncomputable abbrev sheafDef_30 [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535]
    (l t : ℕ) : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj t).IdealSheafData :=
  (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4
    (schemeSheafDef_58 T.base T.aux_sym_535 l I₀) (T.mult - l) t

theorem aux_lem_3307 (t : ℕ) :
    sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t ≫ (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t =
      s.aux_sym_535 t ≫ auxDef_10328 T j hj I₀ E₀ := by
  induction t with
  | zero =>
    have h0 : (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).isoZero = Iso.refl T.scheme :=
      eq_of_scheme_lem_290 (T.boundary.get ⟨j, hj⟩).subschemeι
        (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr
    rw [AuxStruct155.aux_eq_lem_45, h0, aux_lem_17211, AuxNs4161.aux_eq_lem_621, Iso.refl_hom]
    exact Category.comp_id _
  | succ t ih =>
    have aux_sym_5060 := aux_lem_6069 hres hno T j hj I₀ E₀ s hpr t
    have h_step_9727 : s.aux_sym_1013 t ≫ s.aux_sym_535 t = s.aux_sym_535 (t + 1) := by
      rw [AuxStruct71.aux_eq_lem_9810]
      exact AuxStruct71.aux_eq_lem_4611 s.toAuxStruct71 (Nat.le_succ t)
    have e1 : sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj (t + 1) =
        sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t ≫
            (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t) :=
      congrArg (fun f => sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫ f)
        (AuxStruct155.aux_sym_4439 (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr) t)
    have e2 : sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t ≫
            (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t) =
        (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t) ≫
            (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t :=
      (Category.assoc _ _ _).symm
    have aux_sym_7858 : (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t) ≫
            (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t =
        (s.aux_sym_1013 t ≫ sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) ≫
          (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t :=
      congrArg (fun f => f ≫ (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t) aux_sym_5060
    have aux_sym_755 : (s.aux_sym_1013 t ≫ sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) ≫
          (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t =
        s.aux_sym_1013 t ≫ (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t ≫
          (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t) :=
      Category.assoc _ _ _
    have aux_sym_6595 : s.aux_sym_1013 t ≫ (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t ≫
          (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t) =
        s.aux_sym_1013 t ≫ (s.aux_sym_535 t ≫ auxDef_10328 T j hj I₀ E₀) :=
      congrArg (fun f => s.aux_sym_1013 t ≫ f) ih
    have aux_sym_8197 : s.aux_sym_1013 t ≫ (s.aux_sym_535 t ≫ auxDef_10328 T j hj I₀ E₀) =
        (s.aux_sym_1013 t ≫ s.aux_sym_535 t) ≫ auxDef_10328 T j hj I₀ E₀ :=
      (Category.assoc _ _ _).symm
    have h_step_33036 : (s.aux_sym_1013 t ≫ s.aux_sym_535 t) ≫ auxDef_10328 T j hj I₀ E₀ =
        s.aux_sym_535 (t + 1) ≫ auxDef_10328 T j hj I₀ E₀ :=
      congrArg (fun f => f ≫ auxDef_10328 T j hj I₀ E₀) h_step_9727
    exact e1.trans (e2.trans (aux_sym_7858.trans (aux_sym_755.trans (aux_sym_6595.trans (aux_sym_8197.trans h_step_33036)))))

end aux_sym_694

end AuxNs6572

end
