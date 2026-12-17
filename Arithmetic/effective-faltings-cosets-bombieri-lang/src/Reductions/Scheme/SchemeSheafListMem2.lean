import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationSubset
import Reductions.Scheme.SchemeSheafIdealIff3
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafComapLe8
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.General.AuxLemmas5
import Reductions.General.AuxLemmas2
import Reductions.Scheme.SchemeSheafComapEq16
import Reductions.Scheme.SchemeSheafList10
import Reductions.Scheme.SchemeSheafListEq2
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafFinsetEq6
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace SchemeSheafNs12

private theorem mem_of_scheme_sheaf_lem_23 {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : AuxNs4161 p I m E) (hm : 1 ≤ m)
    (aux_sym_4595 : ∀ i, i ≤ s.length → AlgebraicGeometry.Smooth (AuxNs4161.schemeDef_142 s i))
    (hno : ∀ i, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.auxDef_136 i))
    (i : ℕ) (hi : i < s.length) (z : s.auxDef_136 (i + 1))
    (hz : z ∈ aux_sym_2398 (s.ideal (i + 1)) m) :
    (s.aux_sym_1013 i) z ∈ aux_sym_2398 (s.ideal i) m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos hm).symm⟩
  have := aux_sym_4595 i hi.le
  have := hno (i + 1) hi
  have h_step_52795 : AuxNs3933 (AuxNs4161.schemeDef_142 s i) (s.center i) (s.boundary i) := by
    rw [AuxNs4161.aux_eq_lem_10800]
    exact s.aux_sym_2162 i hi
  have h_step_26621 : (↑(s.center i).support : Set (s.auxDef_136 i)) ⊆ aux_sym_2398 (s.ideal i) n :=
    (s.fld_1330 i hi).trans
      (subset_of_sheaf_lem_2 (s.ideal i) (Nat.le_succ n))
  have hI : s.ideal i ≤ s.center i ^ n :=
    le_of_scheme_sheaf_lem_56 (AuxNs4161.schemeDef_142 s i) (s.center i) (s.ideal i)
      (s.boundary i) h_step_52795 n h_step_26621
  have hpb : AuxNs5124 (s.aux_sym_1013 i) (s.center i) := s.aux_lem_28122 i hi
  have key := subset_of_scheme_sheaf_lem_3 k
      (AuxNs4161.schemeDef_142 s i) (s.aux_sym_1013 i) (s.center i) (s.boundary i) h_step_52795 hpb
      (s.ideal i) n hI
  have hmul : schemeSheafComapDef_21 (s.aux_sym_1013 i) (s.center i) ^ n *
      (schemeSheafComapDef_21 (s.aux_sym_1013 i) (s.center i) * s.ideal (i + 1))
      = (s.ideal i).comap (s.aux_sym_1013 i) := by
    rw [← mul_assoc, ← pow_succ]
    exact s.fld_2193 i hi
  have heq := eq_of_sheaf_comap_lem (s.aux_sym_1013 i) (s.center i) (s.ideal i) n hpb hI
      (schemeSheafComapDef_21 (s.aux_sym_1013 i) (s.center i) * s.ideal (i + 1)) hmul
  have hz' : z ∈ aux_sym_2398
      (schemeSheafComapDef_21 (s.aux_sym_1013 i) (s.center i) * s.ideal (i + 1)) (n + 1) := by
    rw [iff_of_sheaf_lem_16] at hz ⊢
    exact hz.trans ((self_le_add_left _ _).trans
      (le_of_sheaf_lem_30 (schemeSheafComapDef_21 (s.aux_sym_1013 i) (s.center i))
        (s.ideal (i + 1)) z))
  rw [heq] at hz'
  exact key hz'

private theorem aux_le_lem_2160 {T : AuxNs6492.{u}} (hV : T.AuxNs91) (s : T.AuxNs274) :
    ∀ i, i ≤ s.length → ∀ z : s.auxDef_136 i,
      z ∈ aux_sym_2398 (s.ideal i) T.mult → (s.aux_sym_535 i) z ∈ aux_sym_2398 T.ideal T.mult := by
  have := hV.charZero
  intro i
  induction i with
  | zero =>
      intro _ z hz
      rw [comap_eq_lem_42 s, AuxNs4161.aux_eq_lem_621 s, comap_eq_of_scheme_sheaf_lem_22] at hz
      rw [AuxNs4161.aux_eq_lem_621 s]
      exact hz
  | succ i ih =>
      intro hi z hz
      rw [AuxNs4161.aux_lem_5189]
      refine ih (Nat.le_of_succ_le hi) _ ?_
      exact mem_of_scheme_sheaf_lem_23 s hV.one_le_mult
        (fun j hj => AuxNs4161.aux_lem_15163 aux_lem_22218 hV s j hj)
        (fun j hj => AuxNs4161.aux_lem_2317 aux_lem_22218 hV s j hj)
        i (Nat.lt_of_succ_le hi) z hz

theorem lt_of_scheme_lem_25
    {T : AuxNs6492.{u}} (hV : T.AuxNs91) {Y : Scheme.{u}} (h : Y ⟶ T.scheme)
    (hempty : (⇑h ⁻¹' aux_sym_2398 T.ideal T.mult) = ∅) (s : T.AuxNs274) :
    ∀ i < s.length, ∀ z : s.auxDef_136 i, z ∈ (s.center i).support →
      ∀ y : Y, h y ≠ (s.aux_sym_535 i) z := by
  intro i hi z hz y hy
  have hz' : z ∈ (↑((s.center i).support) : Set (s.auxDef_136 i)) := hz
  have aux_sym_1439 : z ∈ aux_sym_2398 (s.ideal i) T.mult := s.fld_1330 i hi hz'
  have h_step_5657 := aux_le_lem_2160 hV s i hi.le z aux_sym_1439
  rw [← hy] at h_step_5657
  have hmem : y ∈ (⇑h ⁻¹' aux_sym_2398 T.ideal T.mult) := h_step_5657
  rw [hempty] at hmem
  simp at hmem

theorem of_scheme_lem_319
    {T : AuxNs6492.{u}} (hV : T.AuxNs91) {Y : Scheme.{u}} (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Flat h]
    (hempty : (⇑h ⁻¹' aux_sym_2398 T.ideal T.mult) = ∅) (s : T.AuxNs274)
    (B' : AuxStruct71 Y) (hB' : B'.length = 0) :
    AuxNs3978 h B' s.toAuxStruct71 := by
  have h_step_55447 := lt_of_scheme_lem_25 hV h hempty s
  refine (AuxNs4672.auxDef_2187
      (AuxNs4672.schemeDef_273 h (AuxStruct155.auxDef_8343 s.toAuxStruct71) ?_
        (AuxStruct155.auxDef_8343 B') ?_)).aux_lem_1567
  · intro i hi z hz y
    rw [AuxStruct155.aux_eq_lem_5169]
    exact h_step_55447 i hi z hz y
  · exact hB'

theorem of_scheme_sheaf_lem_233
    (hres : AuxNs5746.{u})
    (L : AuxNs588.{u}) (j : ℕ) (T : AuxNs6492.{u})
    (hV : T.AuxNs91) (_hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (_hq : h ≫ T.aux_sym_535 = q) (E' : List Y.IdealSheafData)
    (h_step_272 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91)
    (_hne : (aux_sym_2398 T.ideal T.mult).Nonempty)
    (hempty : aux_sym_2398 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal T.mult = ∅)
    (B' : AuxStruct71 Y) (hB' : B'.length = 0) :
    AuxNs3978 h B' ((auxDef_8794 hres).auxDef_9332 L j T).toAuxStruct71 := by
  have := hV.charZero
  have := hV.smooth
  have hsub : (⇑h ⁻¹' aux_sym_2398 T.ideal T.mult) ⊆ ∅ := by
    intro y hy
    have hy' : y ∈ aux_sym_2398 (T.ideal.comap h) T.mult := by
      rw [aux_sym_2465 T.base T.aux_sym_535 h T.ideal T.mult]
      exact hy
    have hy2 : y ∈ aux_sym_2398 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal T.mult := hy'
    rw [hempty] at hy2
    exact hy2
  exact of_scheme_lem_319 hV h (Set.subset_empty_iff.mp hsub)
    ((auxDef_8794 hres).auxDef_9332 L j T) B' hB'

end SchemeSheafNs12

end AuxNs6572

end
