import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

private theorem eq_of_scheme_lem_283 {X : Scheme.{u}} (u : AuxStruct71 X) {a : ℕ}
    (h : a ≤ a) : u.aux_decl_44 h = 𝟙 (u.auxDef_136 a) := by
  have h0 : (CategoryTheory.homOfLE h).op = 𝟙 (Opposite.op a) := rfl
  rw [u.aux_eq_lem_11837, h0, CategoryTheory.Functor.map_id]

theorem AuxStruct71.le_of_scheme_lem_83 {X : Scheme.{u}} (s t : AuxStruct71 X) (L : ℕ)
    (e : ∀ i : ℕ, i ≤ L → (s.auxDef_136 i ≅ t.auxDef_136 i))
    (aux_sym_5024 : ∀ i : ℕ, ∀ hi : i < L,
      (e (i + 1) hi).hom ≫ t.aux_sym_1013 i = s.aux_sym_1013 i ≫ (e i hi.le).hom) :
    ∀ a b : ℕ, ∀ hab : a ≤ b, ∀ hb : b ≤ L,
      (e b hb).hom ≫ t.aux_decl_44 hab = s.aux_decl_44 hab ≫ (e a (hab.trans hb)).hom := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      have ht : t.aux_decl_44 (le_refl a) = 𝟙 (t.auxDef_136 a) := eq_of_scheme_lem_283 t (le_refl a)
      have hs : s.aux_decl_44 (le_refl a) = 𝟙 (s.auxDef_136 a) := eq_of_scheme_lem_283 s (le_refl a)
      rw [ht, hs, Category.comp_id, Category.id_comp]
  | succ n hn ih =>
      intro hb
      have hn' : n ≤ L := Nat.le_of_succ_le hb
      have h1 : n ≤ n + 1 := Nat.le_succ n
      rw [← t.aux_eq_lem_9867 hn h1, ← s.aux_eq_lem_9867 hn h1, ← t.aux_eq_lem_9810 n,
        ← s.aux_eq_lem_9810 n, ← Category.assoc, aux_sym_5024 n hb, Category.assoc, ih hn']
      simp

theorem AuxStruct71.le_of_scheme_lem_21 {X : Scheme.{u}} (s t : AuxStruct71 X) (L : ℕ)
    (e : ∀ i : ℕ, i ≤ L → (s.auxDef_136 i ≅ t.auxDef_136 i))
    (aux_sym_5024 : ∀ i : ℕ, ∀ hi : i < L,
      (e (i + 1) hi).hom ≫ t.aux_sym_1013 i = s.aux_sym_1013 i ≫ (e i hi.le).hom)
    (aux_sym_6647 : (e 0 (Nat.zero_le _)).hom ≫ t.isoZero.hom = s.isoZero.hom) :
    ∀ b : ℕ, ∀ hb : b ≤ L, (e b hb).hom ≫ t.aux_sym_535 b = s.aux_sym_535 b := by
  intro b hb
  have hd := AuxNs6572.AuxStruct71.le_of_scheme_lem_83 s t L e aux_sym_5024 0 b (Nat.zero_le b) hb
  have h0 : (e 0 ((Nat.zero_le b).trans hb)).hom ≫ t.isoZero.hom = s.isoZero.hom := aux_sym_6647
  rw [AuxNs6572.AuxStruct71.aux_eq_lem_8889, AuxNs6572.AuxStruct71.aux_eq_lem_8889, ← Category.assoc,
    hd, Category.assoc, h0]

theorem le_of_scheme_lem_56 {X' X : Scheme.{u}}
    (t : AuxStruct71 X') (s : AuxStruct71 X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.auxDef_136 i ⟶ s.auxDef_136 i))
    (aux_sym_5024 : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.aux_sym_1013 i) (s.aux_sym_1013 i) (σ i hi.le)) :
    ∀ a b : ℕ, ∀ hab : a ≤ b, ∀ hb : b ≤ L,
      IsPullback (σ b hb) (t.aux_decl_44 hab) (s.aux_decl_44 hab) (σ a (hab.trans hb)) := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      rw [eq_of_scheme_lem_283, eq_of_scheme_lem_283]
      exact (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  | succ b hab ih =>
      intro hb
      have hlt : b < L := hb
      have key := (aux_sym_5024 b hlt).paste_vert (ih hlt.le)
      have e₁ : t.aux_sym_1013 b ≫ t.aux_decl_44 hab = t.aux_decl_44 (hab.trans (Nat.le_succ b)) := by
        rw [AuxStruct71.aux_eq_lem_9810, AuxStruct71.aux_eq_lem_9867]
      have e₂ : s.aux_sym_1013 b ≫ s.aux_decl_44 hab = s.aux_decl_44 (hab.trans (Nat.le_succ b)) := by
        rw [AuxStruct71.aux_eq_lem_9810, AuxStruct71.aux_eq_lem_9867]
      rw [e₁, e₂] at key
      exact key

theorem le_of_scheme_lem_16 {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : AuxStruct71 X') (s : AuxStruct71 X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.auxDef_136 i ⟶ s.auxDef_136 i))
    (aux_sym_6647 : σ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (aux_sym_5024 : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.aux_sym_1013 i) (s.aux_sym_1013 i) (σ i hi.le)) :
    ∀ b : ℕ, ∀ hb : b ≤ L,
      IsPullback (σ b hb) (t.aux_sym_535 b) (s.aux_sym_535 b) g := by
  intro b hb
  have hA := le_of_scheme_lem_56 t s L σ aux_sym_5024 0 b (Nat.zero_le b) hb
  have hsq : CommSq t.isoZero.hom (σ 0 ((Nat.zero_le b).trans hb)) g s.isoZero.hom :=
    ⟨aux_sym_6647.symm⟩
  have hB : IsPullback (σ 0 ((Nat.zero_le b).trans hb)) t.isoZero.hom s.isoZero.hom g :=
    (IsPullback.of_horiz_isIso hsq).flip
  rw [t.aux_eq_lem_8889 b, s.aux_eq_lem_8889 b]
  exact hA.paste_vert hB

theorem le_of_scheme_lem_51 {X' X : Scheme.{u}} (g : X' ⟶ X)
    [AlgebraicGeometry.Surjective g]
    (t : AuxStruct71 X') (s : AuxStruct71 X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.auxDef_136 i ⟶ s.auxDef_136 i))
    (aux_sym_6647 : σ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (aux_sym_5024 : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.aux_sym_1013 i) (s.aux_sym_1013 i) (σ i hi.le)) :
    ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Surjective (σ i hi) := by
  intro i hi
  have hsq : IsPullback (σ i hi) (t.aux_sym_535 i) (s.aux_sym_535 i) g :=
    le_of_scheme_lem_16 g t s L σ aux_sym_6647 aux_sym_5024 i hi
  have hg : AlgebraicGeometry.Surjective g := inferInstance
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) hsq.flip hg

namespace AuxNs1146

theorem comp {X'' X' X : Scheme.{u}} {ψ : X'' ⟶ X'} {φ : X' ⟶ X}
    {u : AuxStruct71 X''} {t : AuxStruct71 X'} {s : AuxStruct71 X}
    (hu : AuxNs1146 ψ u t) (ht : AuxNs1146 φ t s) :
    AuxNs1146 (ψ ≫ φ) u s := by
  obtain ⟨aux_sym_2961, σ, aux_sym_10234, hp1, hc1⟩ := hu
  obtain ⟨aux_sym_7560, τ, hz2, hp2, aux_sym_514⟩ := ht
  have hle : ∀ i : ℕ, i ≤ u.length → i ≤ t.length := fun i hi => by omega
  have hlt : ∀ i : ℕ, i < u.length → i < t.length := fun i hi => by omega
  refine ⟨aux_sym_2961.trans aux_sym_7560, fun i hi => σ i hi ≫ τ i (hle i hi), ?_, ?_, ?_⟩
  · rw [Category.assoc, hz2, ← Category.assoc, aux_sym_10234, Category.assoc]
  · intro i hi
    exact (hp1 i hi).paste_horiz (hp2 i (hlt i hi))
  · intro i hi
    rw [hc1 i hi, aux_sym_514 i (hlt i hi)]
    simp [Scheme.IdealSheafData.comap_comp]

theorem of_scheme_lem_298 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : AuxStruct71 X'} {s : AuxStruct71 X}
    (h : AuxNs1146 g t s) (he : t.AuxNs202 t') :
    AuxNs1146 g t' s := by
  have hlen : t.length = s.length := h.1
  obtain ⟨σ, aux_sym_6647, hpb, aux_sym_4296⟩ := h.2
  have hlen' : t.length = t'.length := he.1
  obtain ⟨e, h_step_25009, h_step_6548, h_step_40055⟩ := he.2
  have hconv : ∀ i : ℕ, i ≤ t'.length → i ≤ t.length := fun i hi => by omega
  refine ⟨hlen'.symm.trans hlen,
    fun i hi => (e i (hconv i hi)).inv ≫ σ i (hconv i hi), ?_, ?_, ?_⟩
  · have key : ((e 0 (hconv 0 (Nat.zero_le t'.length))).inv ≫
        σ 0 (hconv 0 (Nat.zero_le t'.length))) ≫ s.isoZero.hom = t'.isoZero.hom ≫ g := by
      rw [Category.assoc, aux_sym_6647, Iso.inv_comp_eq, ← Category.assoc, h_step_25009]
    exact key
  · intro i hi
    have hi' : i < t.length := by omega
    have hsq : CommSq (e (i + 1) hi').inv (t'.aux_sym_1013 i) (t.aux_sym_1013 i) (e i hi'.le).inv := by
      refine ⟨?_⟩
      rw [Iso.inv_comp_eq, ← Category.assoc, h_step_6548 i hi', Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    exact (IsPullback.of_horiz_isIso hsq).paste_horiz (hpb i hi')
  · intro i hi
    have hi' : i < t.length := by omega
    have key : t'.center i = (s.center i).comap ((e i hi'.le).inv ≫ σ i hi'.le) := by
      rw [Scheme.IdealSheafData.comap_comp, ← aux_sym_4296 i hi', ← h_step_40055 i hi',
        ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
    exact key

theorem of_scheme_lem_358 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : AuxStruct71 X'} {s s' : AuxStruct71 X}
    (h : AuxNs1146 g t s) (he : s.AuxNs202 s') :
    AuxNs1146 g t s' := by
  obtain ⟨aux_sym_2961, σ, aux_sym_10234, hp1, hc1⟩ := h
  obtain ⟨aux_sym_7560, e, hz2, hp2, aux_sym_514⟩ := he
  have hle : ∀ i : ℕ, i ≤ t.length → i ≤ s.length := fun i hi => by omega
  have hlt : ∀ i : ℕ, i < t.length → i < s.length := fun i hi => by omega
  refine ⟨aux_sym_2961.trans aux_sym_7560, fun i hi => σ i hi ≫ (e i (hle i hi)).hom, ?_, ?_, ?_⟩
  · rw [Category.assoc, hz2]
    exact aux_sym_10234
  · intro i hi
    refine (hp1 i hi).paste_horiz ?_
    exact IsPullback.of_horiz_isIso ⟨hp2 i (hlt i hi)⟩
  · intro i hi
    have h2 := aux_sym_514 i (hlt i hi)
    rw [hc1 i hi, ← h2]
    simp [Scheme.IdealSheafData.comap_comp]

private theorem eq_of_scheme_lem_179 {X : Scheme.{u}} (s : AuxStruct71 X) :
    s.aux_sym_535 0 = s.isoZero.hom := by
  rw [AuxStruct71.aux_eq_lem_8889, eq_of_scheme_lem_283 s (le_refl 0), Category.id_comp]

private theorem eq_of_scheme_lem_340 {X : Scheme.{u}} (s : AuxStruct71 X) (i : ℕ) :
    s.aux_sym_1013 i ≫ s.aux_sym_535 i = s.aux_sym_535 (i + 1) := by
  rw [AuxStruct71.aux_eq_lem_9810, AuxStruct71.aux_eq_lem_4611]

theorem aux_lem_392 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : AuxStruct71 X'} {s : AuxStruct71 X}
    (h : AuxNs1146 g t s) (h' : AuxNs1146 g t' s) :
    t.AuxNs202 t' := by
  obtain ⟨hl, σ, hz, hp, hc⟩ := h
  obtain ⟨hl', τ, hz', hp', hc'⟩ := h'
  have hlen : t.length ≤ t'.length := le_of_eq (hl.trans hl'.symm)
  have hA : ∀ i : ℕ, ∀ hi : i ≤ t.length,
      IsPullback (σ i hi) (t.aux_sym_535 i) (s.aux_sym_535 i) g :=
    le_of_scheme_lem_16 g t s t.length σ hz hp
  have hB : ∀ i : ℕ, ∀ hi : i ≤ t'.length,
      IsPullback (τ i hi) (t'.aux_sym_535 i) (s.aux_sym_535 i) g :=
    le_of_scheme_lem_16 g t' s t'.length τ hz' hp'
  have key : ∀ i : ℕ, ∀ hi : i ≤ t.length, ∃ e : t.auxDef_136 i ≅ t'.auxDef_136 i,
      e.hom ≫ τ i (hi.trans hlen) = σ i hi ∧ e.hom ≫ t'.aux_sym_535 i = t.aux_sym_535 i :=
    fun i hi =>
      ⟨(hA i hi).isoIsPullback _ _ (hB i (hi.trans hlen)),
        (hA i hi).isoIsPullback_hom_fst _ _ (hB i (hi.trans hlen)),
        (hA i hi).isoIsPullback_hom_snd _ _ (hB i (hi.trans hlen))⟩
  choose e he1 aux_sym_5187 using key
  refine ⟨hl.trans hl'.symm, e, ?_, ?_, ?_⟩
  · have h0 := aux_sym_5187 0 (Nat.zero_le t.length)
    rwa [eq_of_scheme_lem_179 t', eq_of_scheme_lem_179 t] at h0
  · intro i hi
    have aux_sym_3241 : i < t'.length := lt_of_lt_of_le hi hlen
    refine (hB i (hi.le.trans hlen)).hom_ext ?_ ?_
    · have aux_sym_3055 : τ (i + 1) aux_sym_3241 ≫ s.aux_sym_1013 i = t'.aux_sym_1013 i ≫ τ i aux_sym_3241.le :=
        (hp' i aux_sym_3241).w
      have aux_sym_2416 : σ (i + 1) hi ≫ s.aux_sym_1013 i = t.aux_sym_1013 i ≫ σ i hi.le := (hp i hi).w
      rw [Category.assoc, Category.assoc, ← aux_sym_3055, he1 i hi.le, ← Category.assoc,
        he1 (i + 1) hi]
      exact aux_sym_2416
    · rw [Category.assoc, Category.assoc, eq_of_scheme_lem_340 t' i,
        aux_sym_5187 (i + 1) hi, aux_sym_5187 i hi.le, eq_of_scheme_lem_340 t i]
  · intro i hi
    have aux_sym_3241 : i < t'.length := lt_of_lt_of_le hi hlen
    rw [hc' i aux_sym_3241, hc i hi, ← he1 i hi.le]
    simp [Scheme.IdealSheafData.comap_comp]

theorem eq_of_scheme_lem_415 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : AuxStruct71 X'} {s : AuxStruct71 X}
    (h : AuxNs1146 g t s) (i : ℕ) (hi : i < s.length)
    (hs : s.center i = ⊤) : t.center i = ⊤ := by
  obtain ⟨hlen, σ, -, -, aux_sym_4296⟩ := h
  have hi' : i < t.length := by omega
  rw [aux_sym_4296 i hi', hs, Scheme.IdealSheafData.comap_top]

theorem lt_of_scheme_lem_9 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : AuxStruct71 X'} {s : AuxStruct71 X}
    (h : AuxNs1146 g t s)
    (ht : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) :
    ∀ i : ℕ, i < s.length → s.center i ≠ ⊤ := by
  obtain ⟨hlen, _, _, _, aux_sym_4296⟩ := h
  intro i hi htop
  have hi' : i < t.length := by omega
  refine ht i hi' ?_
  rw [aux_sym_4296 i hi', htop]
  simp

private theorem eq_of_scheme_sheaf_lem_308 {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    [AlgebraicGeometry.Surjective f] (I : Z.IdealSheafData)
    (h : I.comap f = ⊤) : I = ⊤ := by
  refine (Scheme.IdealSheafData.support_eq_bot_iff I).mp ?_
  have hsup := Scheme.IdealSheafData.support_comap I f
  rw [h, Scheme.IdealSheafData.support_top] at hsup
  refine TopologicalSpace.Closeds.coe_eq_empty.mp (Set.eq_empty_of_forall_notMem ?_)
  intro z hz
  obtain ⟨y, hy⟩ := f.surjective z
  rw [← hy] at hz
  have h2 : y ∈ (⊥ : TopologicalSpace.Closeds ↥Y) := by
    rw [hsup]
    exact hz
  exact h2

theorem iff_of_scheme_lem {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g]
    {t : AuxStruct71 X'} {s : AuxStruct71 X}
    (h : AuxNs1146 g t s) (i : ℕ) (hi : i < s.length) :
    t.center i = ⊤ ↔ s.center i = ⊤ := by
  refine ⟨?_, fun hs => eq_of_scheme_lem_415 h i hi hs⟩
  intro ht
  obtain ⟨hlen, σ, aux_sym_6647, hpb, aux_sym_4296⟩ := h
  have hi' : i < t.length := by omega
  have hsurj : AlgebraicGeometry.Surjective (σ i hi'.le) :=
    le_of_scheme_lem_51 g t s t.length σ aux_sym_6647 hpb i hi'.le
  have hc := aux_sym_4296 i hi'
  rw [ht] at hc
  exact eq_of_scheme_sheaf_lem_308 (σ i hi'.le) (s.center i) hc.symm

end AuxNs1146

end AuxNs6572
