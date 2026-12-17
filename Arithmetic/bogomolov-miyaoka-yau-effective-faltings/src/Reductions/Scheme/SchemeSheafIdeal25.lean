import Mathlib
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationEq2
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdeal
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafIdealLe3
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListEq3
import Reductions.Scheme.SchemeSheafIdealLe2
import Reductions.Scheme.SchemeSheafList27
import Reductions.Scheme.SchemeSheafIdealEq13
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeLe
import Reductions.Scheme.SchemeSheafCompact2
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs6528

def schemeDef_15 : Prop :=
  ∀ (T : AuxNs6492.{u}), T.AuxNs91 → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.aux_sym_535 = q → (T.aux_sym_1880 Y q h).AuxNs91

theorem scheme_iff_lem_6 :
    schemeDef_15.{u} ↔
      ∀ (T : AuxNs6492.{u}), T.AuxNs91 → ∀ (Y : Scheme.{u})
        (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
        h ≫ T.aux_sym_535 = q → (T.aux_sym_1880 Y q h).AuxNs91 :=
  Iff.rfl

theorem AuxNs1972.aux_lem_11958 (ci : AuxNs1972.{u}) :
    schemeDef_15.{u} :=
  ci.scheme_fld_9

end AuxNs6528

namespace AuxNs3509

private theorem subset_of_scheme_sheaf_lem_29 {X : Scheme.{u}} (I : X.IdealSheafData) (s : ℕ) :
    ((I ^ s).support : Set ↥X) ⊆ (I.support : Set ↥X) := by
  intro x hx
  simp only [SetLike.mem_coe] at hx ⊢
  rw [iff_of_sheaf_lem_13] at hx ⊢
  intro hI
  refine hx ?_
  rw [eq_of_sheaf_lem_35, hI, Ideal.top_pow]

private theorem list_prod_eq_of_scheme_lem_2 {X : Scheme.{u}} (A : ℕ → X.IdealSheafData) (n s : ℕ) :
    (List.map (fun j => A j ^ (if j = n then s else 0)) (List.range (n + 1))).prod = A n ^ s := by
  have h1 : (List.map (fun j => A j ^ (if j = n then s else 0)) (List.range n)).prod = 1 := by
    refine List.prod_eq_one ?_
    intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [if_neg (Nat.ne_of_lt hj), pow_zero]
  rw [List.range_succ, List.map_append, List.prod_append, h1, one_mul]
  simp

private theorem sheaf_le_of_scheme_lem (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (I : X.IdealSheafData) (m s : ℕ) (hm : 1 ≤ m) :
    ∃ J : X.IdealSheafData, I ≤ J ∧ J ^ s ≤ schemeSheafFinsetDef_3 k p I m s := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨schemeSheafDef_58 k p n I, le_of_scheme_sheaf_lem_46 k p n I, ?_⟩
  have h0 : (∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0))
      = (n + 1 - n) * (if n = n then s else 0) := by
    refine Finset.sum_eq_single n (fun b _ hb => by simp [hb]) (fun h => ?_)
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h
  have hsum : (∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0)) = s := by
    rw [h0, if_pos rfl, Nat.add_sub_cancel_left, one_mul]
  have hc : s ≤ ∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0) := hsum.ge
  have h := list_prod_le_of_scheme_lem_3 k p I (n + 1) s
    (fun j => if j = n then s else 0) hc
  rw [list_prod_eq_of_scheme_lem_2] at h
  exact h

theorem aux_eq_lem_7653 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535] :
    auxDef_710 T aux_sym_6589 = AuxNs6572.schemeSheafDef_39 T.base T.aux_sym_535 T.ideal T.mult :=
  rfl

theorem aux_lem_5907 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    AuxNs2963 (auxDef_710 T aux_sym_6589) := by
  have := aux_sym_6589.fld_2769
  obtain ⟨J, hIJ, aux_sym_5952⟩ :=
    sheaf_le_of_scheme_lem T.base T.aux_sym_535 T.ideal T.mult (auxDef_11915 T.mult) aux_sym_6589.one_le_mult
  have hle : J ^ auxDef_11915 T.mult ≤ auxDef_710 T aux_sym_6589 := by
    rw [aux_eq_lem_7653 T aux_sym_6589, eq_of_scheme_sheaf_lem_143]
    exact aux_sym_5952
  have hnz := aux_sym_6589.fld_1223
  rw [iff_of_scheme_sheaf_lem] at hnz ⊢
  intro C hC hsub
  refine hnz C hC ?_
  intro x hx
  have h1 := hsub hx
  have h2 := SetLike.coe_subset_coe.2 (Scheme.IdealSheafData.support_antitone hle) h1
  have h3 := subset_of_scheme_sheaf_lem_29 J (auxDef_11915 T.mult) h2
  exact SetLike.coe_subset_coe.2 (Scheme.IdealSheafData.support_antitone hIJ) h3

theorem aux_le_lem_1757 (htf : AuxStruct39.{u}) (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (h_step_26621 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) (x : ↥T.scheme) :
    aux_sym_9990 (auxDef_710 T aux_sym_6589) x ≤ ((auxDef_11811 T : ℕ) : ℕ∞) := by
  have := aux_sym_6589.fld_2769
  have := aux_sym_6589.charZero
  have := aux_sym_6589.smooth
  by_cases hemp : aux_sym_2398 T.ideal T.mult = ∅
  · have htop : auxDef_710 T aux_sym_6589 = ⊤ := by
      rw [aux_eq_lem_7653 T aux_sym_6589]
      exact eq_of_scheme_sheaf_lem_146 T.base T.aux_sym_535 T.ideal aux_sym_6589.one_le_mult hemp
    rw [htop, sheaf_eq_zero_lem]
    simp
  · have hmax : SheafStruct T.ideal T.mult :=
      ⟨(iff_of_sheaf_lem_2 T.ideal T.mult).2 h_step_26621, Set.nonempty_iff_ne_empty.2 hemp⟩
    have hLE := htf.aux_sym_3536.aux_sym_10154 T.base T.scheme T.aux_sym_535
      T.ideal T.mult aux_sym_6589.one_le_mult hmax (auxDef_11915 T.mult) (aux_le_lem_7100 T.mult)
    rw [iff_of_sheaf_lem_2] at hLE
    have h2 : auxDef_710 T aux_sym_6589 = schemeSheafFinsetDef_3 T.base T.aux_sym_535 T.ideal T.mult (auxDef_11915 T.mult) := by
      rw [aux_eq_lem_7653 T aux_sym_6589, eq_of_scheme_sheaf_lem_143]
    rw [h2]
    exact hLE x

theorem aux_lem_23047 (hpb : AuxNs6528.schemeDef_15.{u})
    (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (h_step_52168 : AuxNs2495.SheafISupStruct T (auxDef_8956 T aux_sym_6589) aux_sym_6589.fld_2769
      (auxDef_710 T aux_sym_6589) (auxDef_11811 T)) :
    (auxDef_9862 T aux_sym_6589).AuxNs91 := by
  have hvt := SchemeSheafNs24.aux_lem_11631 T aux_sym_6589 (aux_lem_5907 T aux_sym_6589)
  have hqc := SchemeSheafNs24.aux_lem_23057 T aux_sym_6589 h_step_52168
  rw [SchemeSheafNs24.aux_lem_23016 T aux_sym_6589]
  exact @hpb (SchemeSheafNs24.auxDef_7150 T aux_sym_6589) hvt (auxDef_8956 T aux_sym_6589).aux_sym_134
    (auxDef_11962 T aux_sym_6589 ≫ T.aux_sym_535) (auxDef_11962 T aux_sym_6589) (AuxNs3509.h_step_12927 T aux_sym_6589) hqc rfl

theorem aux_lem_10270 (h_step_17392 : AuxNs6528.schemeDef_15.{u})
    (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (h_step_52168 : AuxNs2495.SheafISupStruct T (auxDef_8956 T aux_sym_6589) aux_sym_6589.fld_2769
      (auxDef_710 T aux_sym_6589) (auxDef_11811 T)) :
    schemeSheafDef_14 (auxDef_9862 T aux_sym_6589).aux_sym_535 (sheafDef_10 T aux_sym_6589) := by
  refine AuxNs6572.of_sheaf_lem_19 (sheafDef_10 T aux_sym_6589) ?_
  intro x
  obtain ⟨U, hxU, m, c, a, h_step_3659, hnone, hsome⟩ :=
    (SchemeSheafNs28.aux_lem_28936 T aux_sym_6589 h_step_52168 x).aux_lem_7012
  refine ⟨U, hxU, m, c, ?_⟩
  rcases ha : a 0 with _ | t
  · exact Or.inl (hnone 0 (by simp) ha)
  · exact Or.inr ⟨t, hsome 0 (by simp) t ha⟩

end AuxNs3509

namespace AuxNs6528

theorem aux_lem_15143 (htf : AuxStruct39.{u}) (hdim : auxDef_12866.{u})
    (hpb : schemeDef_15.{u}) : AuxNs2545.{u} := by
  refine
    { h_step_23494 := ?_
      h_step_4648 := ?_
      h_step_36805 := ?_
      h_step_53125 := ?_
      h_step_32853 := ?_
      h_step_16567 := ?_
      aux_le_lem_2157 := ?_
      aux_le_lem_6586 := ?_
      h_step_42130 := ?_
      h_step_28568 := ?_
      h_step_37650 := ?_
      fld_2868 := htf }
  · intro k _ _ P P₁ p _ _ _ π _ Z E aux_sym_5944 hπ A A₁ μ hμ h_step_15717 hsupp aux_sym_6778 H hH
    exact AuxNs6572.of_scheme_sheaf_lem_117 k p π Z E aux_sym_5944 hπ A A₁ μ hμ h_step_15717
      hsupp aux_sym_6778 H hH
  · intro X X₁ π Z hπ A A₁ μ aux_sym_6778 hsupp
    exact AuxNs6572.SchemeSheafNs2.subset_of_scheme_sheaf_lem_20 π Z hπ A A₁ μ aux_sym_6778 hsupp
  · intro T hT s i hi
    exact hdim T hT s i hi
  · intro T aux_sym_6589 h_step_26621
    exact SchemeSheafNs24.aux_exists_lem_262 T aux_sym_6589 (AuxNs3509.aux_le_lem_1757 htf T aux_sym_6589 h_step_26621)
  · intro k _ P p _ Z H N h_step_35474 h_step_52795 h_step_45072 h_step_29535
    exact AuxNs6572.of_scheme_sheaf_lem_302 p Z H N h_step_52795 h_step_45072 h_step_29535
  · intro T hT s i hi
    exact AuxNs6492.AuxNs91.aux_sym_217 aux_lem_22218 hT s i hi
  · intro T hT h_step_26621 s i hi x
    exact AuxNs6572.aux_le_lem_2157 T hT h_step_26621 s i hi x
  · intro T aux_sym_6589
    exact SchemeSheafNs24.aux_le_lem_6586 T aux_sym_6589
  · intro T aux_sym_6589 h_step_37313 h_step_52168
    exact AuxNs3509.aux_lem_23047 hpb T aux_sym_6589 h_step_52168
  · intro T aux_sym_6589 h_step_52168 _
    exact SchemeSheafNs28.aux_lem_6403 T aux_sym_6589 h_step_52168
  · intro T aux_sym_6589 h_step_52168
    exact SchemeSheafNs28.aux_lem_32216 T aux_sym_6589 h_step_52168
      (AuxNs3509.aux_lem_10270 hpb T aux_sym_6589 h_step_52168)

theorem aux_lem_3070 (htf : AuxStruct39.{u}) (hdim : auxDef_12866.{u})
    (ci : AuxNs1972.{u}) : AuxNs2545.{u} :=
  aux_lem_15143 htf hdim (AuxNs1972.aux_lem_11958 ci)

end AuxNs6528

end AuxNs6572

end
