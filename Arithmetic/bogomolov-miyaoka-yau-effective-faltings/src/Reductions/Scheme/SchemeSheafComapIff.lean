import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

private theorem comap_of_sheaf_lem_21 {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData)
    (x : ↥A) : x ∈ (I.comap f).support ↔ f.base x ∈ I.support := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
  exact Iff.rfl

private theorem comap_iff_of_scheme_sheaf_lem {W V Y T : Scheme.{u}} (u : V ⟶ Y) (c : W ⟶ V)
    [AlgebraicGeometry.Surjective c] (g : T ⟶ Y) (I : T.IdealSheafData) :
    (∃ x, x ∈ (I.comap (Limits.pullback.snd (c ≫ u) g)).support) ↔
      (∃ x, x ∈ (I.comap (Limits.pullback.snd u g)).support) := by
  obtain ⟨q, aux_sym_1386, aux_sym_5010⟩ :
      ∃ q : Limits.pullback (c ≫ u) g ⟶ Limits.pullback u g,
        q ≫ Limits.pullback.fst u g = Limits.pullback.fst (c ≫ u) g ≫ c ∧
          q ≫ Limits.pullback.snd u g = Limits.pullback.snd (c ≫ u) g :=
    ⟨Limits.pullback.lift (Limits.pullback.fst (c ≫ u) g ≫ c)
        (Limits.pullback.snd (c ≫ u) g)
        (by rw [Category.assoc]; exact Limits.pullback.condition),
      Limits.pullback.lift_fst _ _ _, Limits.pullback.lift_snd _ _ _⟩
  have hA : IsPullback (Limits.pullback.fst (c ≫ u) g) q c (Limits.pullback.fst u g) := by
    refine IsPullback.of_bot ?_ aux_sym_1386.symm (IsPullback.of_hasPullback u g)
    rw [aux_sym_5010]
    exact IsPullback.of_hasPullback (c ≫ u) g
  have hqs : AlgebraicGeometry.Surjective q := by
    rw [← hA.isoPullback_hom_snd]
    infer_instance
  have hbase : ∀ x : ↥(Limits.pullback (c ≫ u) g),
      (Limits.pullback.snd (c ≫ u) g).base x =
        (Limits.pullback.snd u g).base (q.base x) := by
    intro x
    rw [← aux_sym_5010]
    simp
  constructor
  · rintro ⟨x, hx⟩
    rw [comap_of_sheaf_lem_21] at hx
    refine ⟨q.base x, ?_⟩
    rw [comap_of_sheaf_lem_21, ← hbase x]
    exact hx
  · rintro ⟨y, hy⟩
    rw [comap_of_sheaf_lem_21] at hy
    obtain ⟨x, hx⟩ := hqs.surj y
    refine ⟨x, ?_⟩
    rw [comap_of_sheaf_lem_21, hbase x, hx]
    exact hy

namespace AuxNs3978

theorem of_scheme_lem_183 {W V Y : Scheme.{u}} {u : V ⟶ Y} {c : W ⟶ V}
    [AlgebraicGeometry.Surjective c]
    {s : AuxStruct71 Y} {s' : AuxStruct71 V} {t : AuxStruct71 W}
    (h : AuxNs3978 u s' s) (hc : AuxNs1146 c t s') :
    AuxNs3978 (c ≫ u) t s := by
  unfold AuxNs6572.AuxNs3978 at h ⊢
  unfold AuxNs6572.AuxNs1146 at hc
  obtain ⟨r, e, hr1, aux_sym_4352, h_step_19514, h_step_45546, h_step_49009, h_step_6548, h_step_2167⟩ := h
  obtain ⟨hlen, σ, aux_sym_6647, aux_sym_5024, h_step_12407⟩ := hc
  have hle : ∀ i : ℕ, i ≤ t.length → i ≤ s'.length := by
    intro i hi
    omega
  have hsq : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (σ i hi) (t.aux_sym_535 i) (s'.aux_sym_535 i) c :=
    le_of_scheme_lem_16 c t s' t.length σ aux_sym_6647 aux_sym_5024
  have h_step_43124 : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (t.aux_sym_535 i)
        (σ i hi ≫ (e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.aux_sym_535 (r i)))
        (c ≫ u) (s.aux_sym_535 (r i)) := by
    intro i hi
    have hcomm : s'.aux_sym_535 i ≫ u =
        ((e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.aux_sym_535 (r i))) ≫
          s.aux_sym_535 (r i) := by
      rw [← h_step_49009 i (hle i hi), Category.assoc, Category.assoc, Limits.pullback.condition]
    exact (hsq i hi).flip.paste_vert
      (IsPullback.of_iso_pullback ⟨hcomm⟩ (e i (hle i hi)) (h_step_49009 i (hle i hi)) rfl)
  have h_step_22550 : ∀ (i : ℕ) (hi : i ≤ t.length),
      ((h_step_43124 i hi).isoPullback).hom ≫
          Limits.pullback.fst (c ≫ u) (s.aux_sym_535 (r i)) = t.aux_sym_535 i :=
    fun i hi => (h_step_43124 i hi).isoPullback_hom_fst
  have h_step_37576 : ∀ (i : ℕ) (hi : i ≤ t.length),
      ((h_step_43124 i hi).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.aux_sym_535 (r i)) =
        σ i hi ≫ (e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.aux_sym_535 (r i)) :=
    fun i hi => (h_step_43124 i hi).isoPullback_hom_snd
  have h_step_48260 : ∀ (i : ℕ) (hi : i ≤ t.length) {Z : Scheme.{u}} (k : s.auxDef_136 (r i) ⟶ Z),
      ((h_step_43124 i hi).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.aux_sym_535 (r i)) ≫ k =
        σ i hi ≫ (e i (hle i hi)).hom ≫
          Limits.pullback.snd u (s.aux_sym_535 (r i)) ≫ k := by
    intro i hi Z k
    rw [← Category.assoc, h_step_37576, Category.assoc, Category.assoc]
  have hc1 : ∀ i < t.length, r i < s.length := by
    intro i hi
    exact hr1 i (by omega)
  have aux_sym_514 : ∀ (i j : ℕ), j ≤ t.length → i < j → r i < r j := by
    intro i j hj hij
    exact aux_sym_4352 i j (by omega) hij
  have hc3 : r t.length = s.length := by
    rw [hlen]
    exact h_step_19514
  have h_step_8279 : ∀ i < s.length,
      (∃ x, x ∈ ((s.center i).comap
        (Limits.pullback.snd (c ≫ u) (s.aux_sym_535 i))).support) ↔
        ∃ j < t.length, r j = i := by
    intro i hi
    refine (comap_iff_of_scheme_sheaf_lem u c (s.aux_sym_535 i) (s.center i)).trans ?_
    refine (h_step_45546 i hi).trans ?_
    constructor
    · rintro ⟨j, hj, hji⟩
      exact ⟨j, by omega, hji⟩
    · rintro ⟨j, hj, hji⟩
      exact ⟨j, by omega, hji⟩
  have h_step_46974 : ∀ (i : ℕ) (hi : i < t.length) (h_step_12771 : r i ≤ r (i + 1)),
      t.aux_sym_1013 i ≫ ((h_step_43124 i (Nat.le_of_lt hi)).isoPullback).hom =
        ((h_step_43124 (i + 1) hi).isoPullback).hom ≫ s.schemeDef_5 (c ≫ u) h_step_12771 := by
    intro i hi h_step_12771
    apply Limits.pullback.hom_ext
    · simp only [Category.assoc, AuxStruct71.eq_of_scheme_lem_6, h_step_22550]
      rw [t.aux_eq_lem_9810]
      exact t.aux_eq_lem_4611 _
    · simp only [Category.assoc, AuxStruct71.eq_of_scheme_lem_5, h_step_37576, h_step_48260]
      rw [← Category.assoc, ← (aux_sym_5024 i hi).w, Category.assoc,
        ← Category.assoc (s'.aux_sym_1013 i), h_step_6548 i (by omega) h_step_12771, Category.assoc,
        AuxStruct71.eq_of_scheme_lem_5]
  have h_step_39693 : ∀ (i : ℕ) (hi : i < t.length),
      t.center i = (s.center (r i)).comap
        (((h_step_43124 i (Nat.le_of_lt hi)).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.aux_sym_535 (r i))) := by
    intro i hi
    rw [h_step_12407 i hi, h_step_2167 i (by omega), h_step_37576,
      ← Scheme.IdealSheafData.comap_comp]
  exact ⟨r, fun i hi => (h_step_43124 i hi).isoPullback, hc1, aux_sym_514, hc3, h_step_8279, h_step_22550, h_step_46974, h_step_39693⟩

end AuxNs3978

end AuxNs6572
