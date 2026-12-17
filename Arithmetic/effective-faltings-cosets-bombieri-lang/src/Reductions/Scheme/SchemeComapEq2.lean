import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafComapEq17
import Reductions.Scheme.SchemeSheafComapEq8
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs6746

private theorem scheme_eq_lem_64 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Scheme.Hom.ker (f ≫ g) = Scheme.Hom.ker ((Scheme.Hom.ker f).subschemeι ≫ g) :=
  (eq_of_scheme_lem_69 f g).trans (eq_of_scheme_sheaf_lem_244 g f.ker)

theorem comp {Y H X : Scheme.{u}} (σ : Y ⟶ H) [IsClosedImmersion σ]
    (ρ : H ⟶ X) [IsClosedImmersion ρ]
    {s : AuxStruct71 Y} {t : AuxStruct71 H} {u : AuxStruct71 X}
    (h_step_41961 : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.auxDef_136 i))
    (h_step_3933 : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsNoetherian (u.auxDef_136 i))
    (hst : AuxNs6746 σ s t) (htu : AuxNs6746 ρ t u) :
    AuxNs6746 (σ ≫ ρ) s u := by
  obtain ⟨aux_sym_2961, a, h_step_43619, ha0, hasq, hac, hak⟩ := hst
  obtain ⟨aux_sym_7560, b, h_step_45703, aux_sym_989, h_step_36698, hbc, h_step_2843⟩ := htu
  refine ⟨aux_sym_2961.trans aux_sym_7560, fun i hi => a i hi ≫ b i (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have aux_sym_6565 : i ≤ t.length := by omega
    have := h_step_43619 i hi
    have := h_step_45703 i aux_sym_6565
    show IsClosedImmersion (a i hi ≫ b i aux_sym_6565)
    infer_instance
  · show (a 0 (Nat.zero_le _) ≫ b 0 (Nat.zero_le _)) ≫ u.isoZero.hom
      = s.isoZero.hom ≫ (σ ≫ ρ)
    rw [Category.assoc, aux_sym_989, ← Category.assoc, ha0, Category.assoc]
  · intro i hi
    have aux_sym_6565 : i < t.length := by omega
    show (a (i + 1) hi ≫ b (i + 1) aux_sym_6565) ≫ u.aux_sym_1013 i
      = s.aux_sym_1013 i ≫ (a i hi.le ≫ b i aux_sym_6565.le)
    rw [Category.assoc, h_step_36698 i aux_sym_6565, ← Category.assoc, hasq i hi, Category.assoc]
  · intro i hi
    have aux_sym_6565 : i < t.length := by omega
    have := h_step_43619 i hi.le
    have := h_step_45703 i aux_sym_6565.le
    show u.center i = schemeSheafDef_75 (a i hi.le ≫ b i aux_sym_6565.le) (s.center i)
    rw [hbc i aux_sym_6565, hac i hi, eq_of_scheme_sheaf_lem_282]
  · intro i hi
    have aux_sym_6565 : i < t.length := by omega
    have hiu : i < u.length := by omega
    have := h_step_45703 i aux_sym_6565.le
    have := h_step_45703 (i + 1) aux_sym_6565
    have := h_step_43619 i hi.le
    have := h_step_43619 (i + 1) hi
    have := h_step_41961 (i + 1) aux_sym_6565
    have := h_step_3933 (i + 1) hiu
    have aux_sym_5181 : Scheme.Hom.ker (b (i + 1) aux_sym_6565)
        = schemeSheafDef_9 (u.aux_sym_1013 i)
            (Scheme.Hom.ker ((t.center i).subschemeι ≫ b i aux_sym_6565.le))
            (Scheme.Hom.ker (b i aux_sym_6565.le)) := by
      rw [h_step_2843 i aux_sym_6565, hbc i aux_sym_6565, eq_of_scheme_sheaf_lem_244]
    have key := scheme_of_sheaf_lem_2 (b i aux_sym_6565.le) (t.center i)
      (Scheme.Hom.ker (a i hi.le)) (t.aux_sym_1013 i) (u.aux_sym_1013 i) (b (i + 1) aux_sym_6565)
      (h_step_36698 i aux_sym_6565) aux_sym_5181
    have hL : Scheme.Hom.ker (a (i + 1) hi ≫ b (i + 1) aux_sym_6565)
        = Scheme.Hom.ker ((schemeSheafDef_9 (t.aux_sym_1013 i) (t.center i)
            (Scheme.Hom.ker (a i hi.le))).subschemeι ≫ b (i + 1) aux_sym_6565) := by
      rw [scheme_eq_lem_64, hak i hi]
    have hD : Scheme.Hom.ker (a i hi.le ≫ b i aux_sym_6565.le)
        = Scheme.Hom.ker ((Scheme.Hom.ker (a i hi.le)).subschemeι ≫ b i aux_sym_6565.le) :=
      scheme_eq_lem_64 _ _
    have hC : u.center i = Scheme.Hom.ker ((t.center i).subschemeι ≫ b i aux_sym_6565.le) := by
      rw [hbc i aux_sym_6565, eq_of_scheme_sheaf_lem_244]
    show Scheme.Hom.ker (a (i + 1) hi ≫ b (i + 1) aux_sym_6565)
      = schemeSheafDef_9 (u.aux_sym_1013 i) (u.center i)
          (Scheme.Hom.ker (a i hi.le ≫ b i aux_sym_6565.le))
    rw [hL, key, hC, hD]

theorem of_scheme_lem_103 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {s s' : AuxStruct71 S} {t : AuxStruct71 X}
    (hs : s.AuxNs202 s') (h : AuxNs6746 j s t) :
    AuxNs6746 j s' t := by
  obtain ⟨hlen, e, h0, h_step_41723, hce⟩ := hs
  have hpb : AuxNs1146 (𝟙 S) s' s := by
    refine ⟨hlen.symm, fun i hi => (e i (by omega)).inv, ?_, ?_, ?_⟩
    · show (e 0 (Nat.zero_le _)).inv ≫ s.isoZero.hom = s'.isoZero.hom ≫ 𝟙 S
      rw [Category.comp_id, ← h0, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    · intro i hi
      have hi' : i < s.length := by omega
      have hsq : (e (i + 1) hi').inv ≫ s.aux_sym_1013 i
          = s'.aux_sym_1013 i ≫ (e i hi'.le).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, h_step_41723 i hi', Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      show IsPullback ((e (i + 1) hi').inv) (s'.aux_sym_1013 i) (s.aux_sym_1013 i)
        ((e i hi'.le).inv)
      exact IsPullback.of_horiz_isIso ⟨hsq⟩
    · intro i hi
      have hi' : i < s.length := by omega
      have h1 : schemeSheafDef_75 (e i hi'.le).hom ((s'.center i).comap (e i hi'.le).hom)
          = schemeSheafDef_75 (e i hi'.le).hom (s.center i) := by rw [hce i hi']
      rw [comap_eq_of_scheme_sheaf_lem_14] at h1
      have h2 : inv (e i hi'.le).hom = (e i hi'.le).inv :=
        IsIso.inv_eq_of_hom_inv_id (Iso.hom_inv_id (e i hi'.le))
      show s'.center i = (s.center i).comap ((e i hi'.le).inv)
      rw [h1, comap_eq_of_scheme_sheaf_lem_161, h2]
  exact AuxNs6746.of_scheme_lem_190 (𝟙 S) j j (Category.id_comp j).symm hpb h

theorem of_scheme_lem_263 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {s s' : AuxStruct71 S} {t t' : AuxStruct71 X}
    (hs : s.AuxNs202 s') (ht : t.AuxNs202 t') (h : AuxNs6746 j s t) :
    AuxNs6746 j s' t' :=
  AuxNs6746.aux_lem_132 j (of_scheme_lem_103 j hs h) ht

end AuxNs6746

end AuxNs6572
