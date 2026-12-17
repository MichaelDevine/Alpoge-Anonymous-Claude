import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafList28
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq3
import Reductions.Scheme.SchemeSheafMvpolyEq8
import Reductions.Scheme.SchemeSheafIdealEq3
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Derivation.DerivationSubmoduleIdeal3
import Reductions.Scheme.SchemeSheafKaehler
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListLe
import Reductions.Scheme.SchemeSheafIdeal8

universe u v

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

private noncomputable def schemeSheafIdealDef_4 {Y : Scheme.{u}} {ι : Sort v} (J : ι → Y.IdealSheafData) :
    Y.IdealSheafData where
  ideal U := ⨆ i, (J i).ideal U
  map_ideal_basicOpen := by
    intro U f
    simp only [Ideal.map_iSup]
    exact iSup_congr fun i => (J i).map_ideal_basicOpen U f

private theorem i_sup_eq_of_scheme_sheaf_lem_3 {Y : Scheme.{u}} {ι : Sort v} (J : ι → Y.IdealSheafData)
    (U : Y.affineOpens) : (schemeSheafIdealDef_4 J).ideal U = ⨆ i, (J i).ideal U := rfl

private theorem i_sup_le_of_scheme_sheaf_lem_2 {Y : Scheme.{u}} {ι : Sort v} (J : ι → Y.IdealSheafData)
    (U : Y.affineOpens) : (⨆ i, J i).ideal U ≤ ⨆ i, (J i).ideal U := by
  have h : (⨆ i, J i) ≤ schemeSheafIdealDef_4 J := by
    refine iSup_le fun i => Scheme.IdealSheafData.le_def.mpr fun V => ?_
    rw [i_sup_eq_of_scheme_sheaf_lem_3 J V]
    exact le_iSup (fun i' => (J i').ideal V) i
  have h2 := Scheme.IdealSheafData.le_def.mp h U
  rwa [i_sup_eq_of_scheme_sheaf_lem_3 J U] at h2

private theorem le_of_scheme_sheaf_lem_23 {Y : Scheme.{u}} (F : Y.IdealSheafData)
    {A B : Y.IdealSheafData} (h : A ≤ B) : F * A ≤ F * B := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  have e1 : (F * A).ideal U = F.ideal U * A.ideal U := rfl
  have e2 : (F * B).ideal U = F.ideal U * B.ideal U := rfl
  rw [e1, e2]
  exact Ideal.mul_mono le_rfl (Scheme.IdealSheafData.le_def.mp h U)

theorem i_sup_le_of_scheme_sheaf_lem_8 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (P : Y.IdealSheafData)
    {ι : Sort v} (J : ι → Y.IdealSheafData) :
    schemeSheafDef_21 k p P (⨆ i, J i) ≤ ⨆ i, schemeSheafDef_21 k p P (J i) := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  refine le_trans (@ideal_mono_lem k _ _ _ (schemeDef_172 k p U.1) (P.ideal U) _ _
    (i_sup_le_of_scheme_sheaf_lem_2 J U)) ?_
  refine le_trans (@i_sup_le_of_ideal_lem_2 k _ _ _ (schemeDef_172 k p U.1) ι (P.ideal U)
    (fun i => (J i).ideal U)) ?_
  exact iSup_le fun i =>
    Scheme.IdealSheafData.le_def.mp (le_iSup (fun i' => schemeSheafDef_21 k p P (J i')) i) U

theorem i_sup_le_of_scheme_sheaf_lem_6 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (P : Y.IdealSheafData) (r : ℕ)
    {ι : Sort v} (J : ι → Y.IdealSheafData) :
    schemeSheafDef_30 k p P r (⨆ i, J i) ≤ ⨆ i, schemeSheafDef_30 k p P r (J i) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      have h1 : schemeSheafDef_30 k p P (r + 1) (⨆ i, J i)
          ≤ ⨆ i, schemeSheafDef_21 k p P (schemeSheafDef_30 k p P r (J i)) := by
        rw [of_scheme_sheaf_lem_45]
        exact le_trans (mono_of_scheme_sheaf_lem k p P ih)
          (i_sup_le_of_scheme_sheaf_lem_8 k p P
            (fun i => schemeSheafDef_30 k p P r (J i)))
      refine h1.trans (iSup_le fun i => le_iSup_of_le i ?_)
      exact le_of_eq (of_scheme_sheaf_lem_45 k p P r (J i)).symm

theorem i_sup_le_of_scheme_sheaf_lem_5 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (P : Y.IdealSheafData) (r n : ℕ)
    (J : ℕ → Y.IdealSheafData) :
    schemeSheafDef_30 k p P r (⨆ l, ⨆ _ : l ≤ n, J l) ≤
      ⨆ l, ⨆ _ : l ≤ n, schemeSheafDef_30 k p P r (J l) := by
  refine le_trans (i_sup_le_of_scheme_sheaf_lem_6 k p P r
    (fun l => ⨆ _ : l ≤ n, J l)) ?_
  refine iSup_le fun l => ?_
  refine le_trans (i_sup_le_of_scheme_sheaf_lem_6 k p P r (fun _ : l ≤ n => J l)) ?_
  exact iSup_le fun h => le_iSup_of_le l (le_iSup_of_le h le_rfl)

theorem of_scheme_sheaf_lem_200
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (schemeSheafComapDef_18 π Z H)]
    (h_step_52795 : AuxNs3933 p Z (H :: E)) (h_step_29535 : H ≤ Z) (hπ : AuxNs5124 π Z)
    (m : ℕ) (K : ℕ → X.IdealSheafData) (hK : ∀ l ≤ m, K l ≤ Z ^ (m - l))
    (hest : ∀ n < m,
      schemeSheafDef_58 k p n (K 0) ≤
        ⨆ l, ⨆ _ : l ≤ n, schemeSheafDef_30 k p H (n - l) (K l))
    (K' : ℕ → X₁.IdealSheafData)
    (hK' : ∀ l ≤ m, schemeSheafComapDef_21 π Z ^ (m - l) * K' l = (K l).comap π)
    (n : ℕ) (hn : n < m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := aux_lem_11688 h_step_52795 hπ
    schemeSheafDef_58 k (π ≫ p) n (K' 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        schemeSheafDef_30 k (π ≫ p) (schemeSheafDef_9 π Z H) (n - l) (K' l) := by
  have aux_sym_4595 : AlgebraicGeometry.Smooth (π ≫ p) := aux_lem_11688 h_step_52795 hπ
  show schemeSheafDef_58 k (π ≫ p) n (K' 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        schemeSheafDef_30 k (π ≫ p) (schemeSheafDef_9 π Z H) (n - l) (K' l)
  have h_step_47782 : AuxNs5008 (schemeSheafComapDef_21 π Z) := hπ.1
  have hK0 : K 0 ≤ Z ^ m := by simpa using hK 0 (Nat.zero_le m)
  have hA : ∀ l : ℕ, schemeSheafDef_58 k p l (K 0) ≤ Z ^ (m - l) := fun l =>
    le_of_scheme_sheaf_lem_91 k p Z (K 0) (H :: E) h_step_52795 m hK0 l
  obtain ⟨L, h_step_29030⟩ : ∃ L : ℕ → X₁.IdealSheafData, ∀ l : ℕ,
      schemeSheafComapDef_21 π Z ^ (m - l) * L l = (schemeSheafDef_58 k p l (K 0)).comap π :=
    ⟨fun l => sheafComapDef_6 π Z (schemeSheafDef_58 k p l (K 0)) (m - l) hπ (hA l),
      fun l => comap_eq_of_sheaf_lem_7 π Z (schemeSheafDef_58 k p l (K 0)) (m - l) hπ (hA l)⟩
  have h_step_14704 : L 0 = K' 0 := by
    refine AuxNs5008.aux_eq_lem_5972 (h_step_47782.pow (m - 0)) ?_
    rw [h_step_29030 0, hK' 0 (Nat.zero_le m), eq_of_scheme_sheaf_lem_14]
  have aux_sym_5024 : ∀ l, l ≤ n → L l ≤
      ⨆ j, ⨆ _ : j ≤ l,
        schemeSheafDef_30 k (π ≫ p) (schemeSheafDef_9 π Z H) (l - j) (K' j) := by
    intro l hl
    have hlm : l < m := lt_of_le_of_lt hl hn
    have key : ∀ j, j ≤ l → (schemeSheafDef_30 k p H (l - j) (K j)).comap π ≤
        schemeSheafComapDef_21 π Z ^ (m - l) *
          schemeSheafDef_30 k (π ≫ p) (schemeSheafDef_9 π Z H) (l - j) (K' j) := by
      intro j hj
      have hjm : j ≤ m := by omega
      have ha : l - j ≤ m - j := by omega
      have h3 := of_scheme_sheaf_lem_139 k p π Z H E h_step_52795 h_step_29535 hπ
        (K j) (m - j) (hK j hjm) (l - j) ha
      have h4 : K' j = sheafComapDef_6 π Z (K j) (m - j) hπ (hK j hjm) :=
        eq_of_sheaf_comap_lem π Z (K j) (m - j) hπ (hK j hjm) (K' j) (hK' j hjm)
      have h_step_21562 : m - j - (l - j) = m - l := by omega
      rw [h4, ← h_step_21562]
      exact h3
    refine AuxNs5008.le_of_sheaf_lem_25 (h_step_47782.pow (m - l)) ?_
    rw [h_step_29030 l]
    refine le_trans (Scheme.IdealSheafData.comap_mono π (hest l hlm)) ?_
    refine le_trans (le_of_eq (comap_i_sup_le_of_scheme_lem π l
      (fun j => schemeSheafDef_30 k p H (l - j) (K j)))) ?_
    refine iSup_le fun j => iSup_le fun hj => ?_
    exact le_trans (key j hj) (le_of_scheme_sheaf_lem_23 _
      (le_iSup_of_le j (le_iSup_of_le hj le_rfl)))
  have h_step_7688 := of_scheme_sheaf_lem_7
    k p π Z H E h_step_52795 h_step_29535 hπ (K 0) m L (fun l _ => h_step_29030 l) n hn.le
  rw [h_step_14704] at h_step_7688
  refine le_trans h_step_7688 (iSup_le fun l => iSup_le fun hl => ?_)
  refine le_trans (mono_of_scheme_sheaf_lem_2 k (π ≫ p) (schemeSheafDef_9 π Z H) (n - l)
    (aux_sym_5024 l hl)) ?_
  refine le_trans (i_sup_le_of_scheme_sheaf_lem_5 k (π ≫ p) (schemeSheafDef_9 π Z H)
    (n - l) l
    (fun j => schemeSheafDef_30 k (π ≫ p) (schemeSheafDef_9 π Z H) (l - j) (K' j))) ?_
  refine iSup_le fun j => iSup_le fun hj => ?_
  rw [← of_scheme_sheaf_lem_256]
  have h_step_18022 : n - l + (l - j) = n - j := by omega
  rw [h_step_18022]
  exact le_iSup_of_le j (le_iSup_of_le (le_trans hj hl) le_rfl)

end AuxNs6572
