import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealEq14
import Reductions.Scheme.SchemeSheafKaehler
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListLe

universe u

open AlgebraicGeometry CategoryTheory

namespace AuxNs6572

section GoingUp

variable (k : Type u) [Field k] [CharZero k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (ι : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion ι]
    [AlgebraicGeometry.Smooth (ι ≫ p)]

theorem mem_of_sheaf_comap_lem_2
    (m : ℕ) (hm : 1 ≤ m) (A : X.IdealSheafData) (K : ℕ → X.IdealSheafData)
    (hdom : schemeSheafDef_58 k p (m - 1) A
      ≤ ⨆ l ≤ m - 1, schemeSheafDef_30 k p ι.ker (m - 1 - l) (K l))
    (h_step_43223 : ∀ l < m, K l ^ m ≤ A ^ (m - l))
    (y : S) (hy : y ∈ aux_sym_2398 (A.comap ι) m) :
    ι.base y ∈ aux_sym_2398 A m := by
  have hsupp : ι.base y ∈
      (⨆ l ≤ m - 1, schemeSheafDef_30 k p ι.ker (m - 1 - l) (K l)).support := by
    refine i_sup_le_of_scheme_sheaf_lem (m - 1)
      (fun l => schemeSheafDef_30 k p ι.ker (m - 1 - l) (K l)) (ι.base y) ?_
    intro l hl
    have hlm : l < m := by omega
    have hml : 1 ≤ m - l := by omega
    apply (Scheme.IdealSheafData.comap_of_sheaf_lem_21).mp
    refine Scheme.IdealSheafData.support_antitone
      (comap_le_of_scheme_sheaf_lem_10 k p ι (K l) (m - 1 - l)) ?_
    have aux_sym_5406 : ((K l).comap ι) ^ m ≤ (A.comap ι) ^ (m - l) := by
      have h1 : (K l ^ m).comap ι ≤ (A ^ (m - l)).comap ι :=
        Scheme.IdealSheafData.comap_mono ι (h_step_43223 l hlm)
      rwa [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2, Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2] at h1
    have hy2 : y ∈ aux_sym_2398 ((K l).comap ι) (m - l) :=
      subset_of_scheme_sheaf_lem_9 k (ι ≫ p) ((K l).comap ι) (A.comap ι) l m hlm aux_sym_5406 hy
    have aux_sym_5024 := eq_of_scheme_sheaf_lem_42 k (ι ≫ p) ((K l).comap ι) hml
    rw [← aux_sym_5024] at hy2
    have aux_sym_4200 : m - 1 - l = m - l - 1 := by omega
    rw [aux_sym_4200]
    exact hy2
  rw [← eq_of_scheme_sheaf_lem_42 k p A hm]
  exact Scheme.IdealSheafData.support_antitone hdom hsupp

end GoingUp

end AuxNs6572
