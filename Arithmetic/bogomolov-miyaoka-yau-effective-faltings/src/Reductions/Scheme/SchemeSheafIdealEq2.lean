import Mathlib
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeSheafDerivation
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdealEq4

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem eq_of_option_lem_82 {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    {o : Option (Fin n)} {j : Fin n}
    (h : o.bind (fun aux_sym_3336 => if P aux_sym_3336 then none else some aux_sym_3336) = some j) : o = some j ∧ ¬ P j := by
  cases o with
  | none => simp at h
  | some aux_sym_3336 =>
    by_cases hb : P aux_sym_3336
    · simp [hb] at h
    · simp [hb] at h
      subst h
      exact ⟨rfl, hb⟩

private theorem of_option_lem_6 {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    {o : Option (Fin n)} {j : Fin n} (hg : o = some j)
    (h : o.bind (fun aux_sym_3336 => if P aux_sym_3336 then none else some aux_sym_3336) = none) : P j := by
  subst hg
  by_contra hb
  simp [hb] at h

private theorem eq_of_scheme_sheaf_lem_55 {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : ∀ W : X.affineOpens, I.ideal W = ⊤) : I = ⊤ := by
  have h_step_55675 : I.ideal = (⊤ : X.IdealSheafData).ideal := by
    funext W
    have htop : (⊤ : X.IdealSheafData).ideal W = ⊤ := rfl
    rw [h W, htop]
  exact Scheme.IdealSheafData.ext h_step_55675

private theorem iff_of_scheme_sheaf_lem_20 {X : Scheme.{u}} (I : X.IdealSheafData)
    {x : ↥X} {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) :
    x ∈ I.support ↔ ∀ f ∈ I.ideal ⟨U, hU⟩, x ∉ X.basicOpen f := by
  have h0 : x ∈ I.support ↔
      x ∈ X.zeroLocus (↑(I.ideal ⟨U, hU⟩) : Set Γ(X, U)) :=
    Scheme.IdealSheafData.mem_support_iff_of_mem hx
  rw [h0, Scheme.mem_zeroLocus_iff]
  exact Iff.rfl

private theorem iff_of_scheme_lem_15 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (f : Γ(X, U)) (x : ↥U) :
    (x : ↥X) ∈ X.basicOpen f ↔ f ∉ (hU.primeIdealOf x).asIdeal := by
  have h2 : (AlgebraicGeometry.IsAffineOpen.fromSpec hU).base
      (AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x) = (x : ↥X) :=
    AlgebraicGeometry.IsAffineOpen.fromSpec_primeIdealOf hU x
  have h1 : AlgebraicGeometry.IsAffineOpen.fromSpec hU ⁻¹ᵁ X.basicOpen f
      = PrimeSpectrum.basicOpen f :=
    AlgebraicGeometry.IsAffineOpen.fromSpec_preimage_basicOpen hU f
  constructor
  · intro hx
    have hmem : AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x
        ∈ AlgebraicGeometry.IsAffineOpen.fromSpec hU ⁻¹ᵁ X.basicOpen f := by
      show (AlgebraicGeometry.IsAffineOpen.fromSpec hU).base
        (AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x) ∈ X.basicOpen f
      rw [h2]
      exact hx
    rw [h1] at hmem
    exact (PrimeSpectrum.mem_basicOpen f _).mp hmem
  · intro hx
    have hmem : AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x ∈ PrimeSpectrum.basicOpen f :=
      (PrimeSpectrum.mem_basicOpen f _).mpr hx
    rw [← h1] at hmem
    have h3 : (AlgebraicGeometry.IsAffineOpen.fromSpec hU).base
        (AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x) ∈ X.basicOpen f := hmem
    rw [h2] at h3
    exact h3

private theorem mem_of_scheme_sheaf_lem_38 {X : Scheme.{u}} (I : X.IdealSheafData) {x : ↥X}
    {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) (g : Γ(X, U))
    (hI : I.ideal ⟨U, hU⟩ = Ideal.span {g}) (hg : x ∉ X.basicOpen g) : x ∈ I.support := by
  rw [iff_of_scheme_sheaf_lem_20 I hU hx]
  intro f hf
  rw [hI, Ideal.mem_span_singleton] at hf
  obtain ⟨a, rfl⟩ := hf
  have hle : X.basicOpen (g * a) ≤ X.basicOpen g := by
    rw [Scheme.basicOpen_mul]
    exact inf_le_left
  exact fun hc => hg (hle hc)

private theorem mem_of_scheme_sheaf_lem_39 {X : Scheme.{u}} (I : X.IdealSheafData) {x : ↥X}
    {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) (g : Γ(X, U))
    (hI : I.ideal ⟨U, hU⟩ = Ideal.span {g}) (hs : x ∈ I.support) :
    g ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h := (iff_of_scheme_sheaf_lem_20 I hU hx).mp hs g
    (by rw [hI]; exact Ideal.mem_span_singleton_self g)
  by_contra hc
  exact h ((iff_of_scheme_lem_15 hU g ⟨x, hx⟩).mpr hc)

private theorem mem_of_scheme_sheaf_lem_42 {W : Scheme.{u}} (Z : W.IdealSheafData)
    (z : ↥Z.subscheme) : Z.subschemeι.base z ∈ Z.support := by
  have h : Z.subschemeι.base z ∈ Set.range Z.subschemeι.base := ⟨z, rfl⟩
  rwa [Scheme.IdealSheafData.range_subschemeι] at h

private theorem eq_of_scheme_sheaf_lem_221 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (I : X.IdealSheafData) (f : Γ(X, U))
    (hI : I.ideal ⟨U, hU⟩ = Ideal.span {f}) {V : X.Opens} (h_step_13759 : V ≤ X.basicOpen f) :
    schemeSheafComapDef_13 I V = ⊤ := by
  have h_step_5851 : X.basicOpen f ≤ U := X.basicOpen_le f
  have hVU : V ≤ U := h_step_13759.trans h_step_5851
  rw [comap_eq_of_scheme_sheaf_lem_196]
  refine eq_of_scheme_sheaf_lem_55 _ ?_
  intro h_step_55606
  have e : (h_step_55606 : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ U := fun x _ => hVU x.2
  have e' : (h_step_55606 : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ X.basicOpen f := fun x _ => h_step_13759 x.2
  rw [Scheme.IdealSheafData.ideal_comap_eq_of_sheaf_lem I V.ι ⟨U, hU⟩ h_step_55606 e {f} hI,
    Set.image_singleton, Ideal.span_singleton_eq_top]
  have hfac : V.ι.appLE U (h_step_55606 : (V.toScheme).Opens) e
      = X.presheaf.map (homOfLE h_step_5851).op ≫
        V.ι.appLE (X.basicOpen f) (h_step_55606 : (V.toScheme).Opens) e' := by
    rw [Scheme.Hom.map_appLE]
  have hcp : ((X.presheaf.map (homOfLE h_step_5851).op ≫
        V.ι.appLE (X.basicOpen f) (h_step_55606 : (V.toScheme).Opens) e').hom) f
      = (V.ι.appLE (X.basicOpen f) (h_step_55606 : (V.toScheme).Opens) e').hom
          ((X.presheaf.map (homOfLE h_step_5851).op).hom f) := rfl
  rw [hfac, hcp]
  exact IsUnit.map _ (X.toRingedSpace.isUnit_res_basicOpen f)

private def finsetCardOptionDef_2 (m : ℕ) (S : Finset (Fin m)) (t : Fin m) : Option (Fin (m - S.card)) :=
  if h : t ∈ S then none else some (Classical.choose (card_eq_of_finset_lem_15 m S h))

private theorem mem_of_finset_lem_97 (m : ℕ) (S : Finset (Fin m)) (t : Fin m) :
    finsetCardOptionDef_2 m S t =
      if h : t ∈ S then none else some (Classical.choose (card_eq_of_finset_lem_15 m S h)) :=
  rfl

private theorem iff_of_finset_card_lem (m : ℕ) (S : Finset (Fin m)) {t : Fin m}
    {j : Fin (m - S.card)} : finsetCardOptionDef_2 m S t = some j ↔ finsetCardDef_60 m S j = t := by
  constructor
  · intro h
    by_cases ht : t ∈ S
    · rw [mem_of_finset_lem_97, dif_pos ht] at h
      simp at h
    · rw [mem_of_finset_lem_97, dif_neg ht] at h
      have hj : Classical.choose (card_eq_of_finset_lem_15 m S ht) = j := Option.some.inj h
      have hspec := Classical.choose_spec (card_eq_of_finset_lem_15 m S ht)
      rw [hj] at hspec
      exact hspec
  · intro h
    have ht : t ∉ S := by
      rw [← h]
      exact of_finset_card_lem_5 m S j
    rw [mem_of_finset_lem_97, dif_neg ht]
    have hspec := Classical.choose_spec (card_eq_of_finset_lem_15 m S ht)
    have heq : Classical.choose (card_eq_of_finset_lem_15 m S ht) = j :=
      (finsetCardDef_60 m S).injective (by rw [hspec, h])
    rw [heq]

private theorem eq_of_finset_card_lem_3 (m : ℕ) (S : Finset (Fin m)) (o : Option (Fin m))
    (j : Fin (m - S.card)) (h : o.bind (finsetCardOptionDef_2 m S) = some j) :
    o = some (finsetCardDef_60 m S j) := by
  cases o with
  | none => simp at h
  | some t =>
    have h' : finsetCardOptionDef_2 m S t = some j := h
    rw [(iff_of_finset_card_lem m S).mp h']

private theorem eq_of_finset_option_lem (m : ℕ) (S : Finset (Fin m)) (o : Option (Fin m))
    (hnot : ∀ t, o = some t → t ∉ S) (h : o.bind (finsetCardOptionDef_2 m S) = none) : o = none := by
  cases o with
  | none => rfl
  | some t =>
    exfalso
    have h' : finsetCardOptionDef_2 m S t = none := h
    rw [mem_of_finset_lem_97, dif_neg (hnot t rfl)] at h'
    simp at h'

section Pullback

variable {Y Y' : Scheme.{u}} {k : Type u} [Field k] {p : Y ⟶ Spec (CommRingCat.of k)}
  {V : Y.Opens} {n : ℕ}

theorem eq_of_scheme_lem_109 (c : AuxNs4495 p V n) (f : Y' ⟶ Y)
    [IsOpenImmersion f] :
    (morphismRestrict f V ≫ c.map) ≫ schemeDef_107 k n = (f ⁻¹ᵁ V).ι ≫ (f ≫ p) := by
  rw [Category.assoc, c.fld_2632, ← Category.assoc, morphismRestrict_ι, Category.assoc]

theorem of_scheme_lem_51 (c : AuxNs4495 p V n) (f : Y' ⟶ Y) [IsOpenImmersion f] :
    Etale (morphismRestrict f V ≫ c.map) := by
  have h0 : IsOpenImmersion (morphismRestrict f V ≫ V.ι) := by
    rw [morphismRestrict_ι]
    infer_instance
  have h1 : IsOpenImmersion (morphismRestrict f V) :=
    IsOpenImmersion.of_comp (morphismRestrict f V) V.ι
  have h2 : Etale c.map := c.fld_2378
  have h3 : Etale (morphismRestrict f V) := inferInstance
  infer_instance

def AuxNs4495.schemeDef_62 (c : AuxNs4495 p V n) (f : Y' ⟶ Y) [IsOpenImmersion f] :
    AuxNs4495 (f ≫ p) (f ⁻¹ᵁ V) n :=
  ⟨morphismRestrict f V ≫ c.map, eq_of_scheme_lem_109 c f,
    of_scheme_lem_51 c f⟩

theorem AuxNs4495.eq_of_scheme_lem_241 (c : AuxNs4495 p V n) (f : Y' ⟶ Y)
    [IsOpenImmersion f] :
    (c.schemeDef_62 f).map = morphismRestrict f V ≫ c.map :=
  rfl

private theorem comap_eq_of_scheme_sheaf_lem_132 (c : AuxNs4495 p V n)
    (f : Y' ⟶ Y) [IsOpenImmersion f] (D : Y.IdealSheafData) (S : Finset (Fin n))
    (h : schemeSheafComapDef_13 D V = c.finsetDef_119 S) :
    schemeSheafComapDef_13 (D.comap f) (f ⁻¹ᵁ V) = (c.schemeDef_62 f).finsetDef_119 S := by
  have h1 : (c.schemeDef_62 f).finsetDef_119 S
      = (c.finsetDef_119 S).comap (morphismRestrict f V) := by
    rw [AuxNs4495.comap_eq_of_scheme_finset_lem_2, AuxNs4495.comap_eq_of_scheme_finset_lem_2,
      AuxNs4495.eq_of_scheme_lem_241, Scheme.IdealSheafData.comap_comp]
  rw [h1, ← h, comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_sheaf_lem_196, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι, Scheme.IdealSheafData.comap_comp]

end Pullback

theorem comap_eq_of_scheme_sheaf_lem_114 {Y Y' : Scheme.{u}} (f : Y' ⟶ Y) (V : Y.Opens)
    (D : Y.IdealSheafData) (h : schemeSheafComapDef_13 D V = ⊤) :
    schemeSheafComapDef_13 (D.comap f) (f ⁻¹ᵁ V) = ⊤ := by
  have h1 : schemeSheafComapDef_13 (D.comap f) (f ⁻¹ᵁ V)
      = (schemeSheafComapDef_13 D V).comap (morphismRestrict f V) := by
    rw [comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_sheaf_lem_196, ← Scheme.IdealSheafData.comap_comp,
      ← morphismRestrict_ι, Scheme.IdealSheafData.comap_comp]
  rw [h1, h, Scheme.IdealSheafData.comap_top]

theorem subset_of_continuous_lem_2 {α : Type*} {β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {A O : Set α} {g : α → β} {C : Set β} (hA : IsIrreducible A)
    (hO : IsOpen O) (h_step_16159 : (A ∩ O).Nonempty) (hg : Continuous g) (hC : IsClosed C)
    (h : g '' (A ∩ O) ⊆ C) : g '' A ⊆ C := by
  have hsub : A ⊆ closure (A ∩ O) := by
    intro x hx
    rw [mem_closure_iff]
    intro u hu hxu
    obtain ⟨z, hz⟩ := hA.2 u O hu hO ⟨x, hx, hxu⟩ h_step_16159
    exact ⟨z, hz.2.1, hz.1, hz.2.2⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 : g x ∈ g '' closure (A ∩ O) := ⟨x, hsub hx, rfl⟩
  exact closure_minimal h hC (image_closure_subset_closure_image hg h1)

section Normalize

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}

theorem option_lt_of_sheaf_list_lem (F : List X.IdealSheafData) (y : ↥X) (U : X.Opens)
    (hU : IsAffineOpen U) (hyU : y ∈ U) {n : ℕ} (c : AuxNs4495 p U n) (γ : ℕ → Option (Fin n))
    (hdesc : ∀ i, ∀ hi : i < F.length,
      (γ i = none → schemeSheafComapDef_13 (F[i]'hi) U = ⊤) ∧
        ∀ j, γ i = some j → schemeSheafComapDef_13 (F[i]'hi) U = c.finsetDef_119 {j})
    (hinj : ∀ i i', i < F.length → i' < F.length → ∀ j, γ i = some j → γ i' = some j → i = i') :
    ∃ (U' : X.Opens) (hU' : IsAffineOpen U') (hy' : y ∈ U') (n' : ℕ)
      (c' : AuxNs4495 p U' n') (γ' : ℕ → Option (Fin n')),
      (∀ i, ∀ hi : i < F.length,
        (γ' i = none → schemeSheafComapDef_13 (F[i]'hi) U' = ⊤) ∧
          ∀ j, γ' i = some j → schemeSheafComapDef_13 (F[i]'hi) U' = c'.finsetDef_119 {j}) ∧
      (∀ i i', i < F.length → i' < F.length → ∀ j, γ' i = some j → γ' i' = some j → i = i') ∧
      (∀ i, i < F.length → ∀ j, γ' i = some j →
        c'.aux_sym_271 j ∈ (hU'.primeIdealOf ⟨y, hy'⟩).asIdeal) := by
  classical
  set aux_sym_9380 : Finset (Fin n) :=
    Finset.univ.filter (fun j => c.aux_sym_271 j ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) with h_step_1358
  have h_step_54407 : ∀ j : Fin n, j ∈ aux_sym_9380 ↔ c.aux_sym_271 j ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    intro j
    rw [h_step_1358]
    simp
  set t : Γ(X, U) := ∏ j ∈ aux_sym_9380, c.aux_sym_271 j with h_step_40009
  have ht : t ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    have hmem : ∀ j ∈ aux_sym_9380, c.aux_sym_271 j ∈ Ideal.primeCompl (hU.primeIdealOf ⟨y, hyU⟩).asIdeal :=
      fun j hj => (h_step_54407 j).mp hj
    have aux_sym_8200 := Submonoid.prod_mem (Ideal.primeCompl (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) hmem
    rw [← h_step_40009] at aux_sym_8200
    exact aux_sym_8200
  have hUt : IsAffineOpen (X.basicOpen t) := hU.basicOpen t
  have hle : X.basicOpen t ≤ U := X.basicOpen_le t
  have hy' : y ∈ X.basicOpen t := (iff_of_scheme_lem_15 hU t ⟨y, hyU⟩).mpr ht
  have h_step_25796 : ∀ j ∈ aux_sym_9380, X.basicOpen t ≤ X.basicOpen (c.aux_sym_271 j) := by
    intro j hj
    have hsplit : t = c.aux_sym_271 j * ∏ i ∈ aux_sym_9380.erase j, c.aux_sym_271 i := by
      rw [h_step_40009]
      exact (Finset.mul_prod_erase aux_sym_9380 (fun i => c.aux_sym_271 i) hj).symm
    rw [hsplit, Scheme.basicOpen_mul]
    exact inf_le_left
  refine ⟨X.basicOpen t, hUt, hy', n, c.aux_decl_105 hle,
    fun i => (γ i).bind (fun aux_sym_3336 => if aux_sym_3336 ∈ aux_sym_9380 then none else some aux_sym_3336), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hA, hB⟩ := hdesc i hi
    constructor
    · intro hnone
      have h_step_41922 : (γ i).bind (fun aux_sym_3336 => if aux_sym_3336 ∈ aux_sym_9380 then none else some aux_sym_3336) = none := hnone
      by_cases hg : γ i = none
      · exact eq_of_scheme_sheaf_lem_278 _ hle (hA hg)
      · obtain ⟨aux_sym_3336, hj0⟩ := Option.ne_none_iff_exists'.mp hg
        have hb : aux_sym_3336 ∈ aux_sym_9380 := of_option_lem_6 (fun aux_sym_7167 => aux_sym_7167 ∈ aux_sym_9380) hj0 h_step_41922
        have h_step_30888 : (F[i]'hi).ideal ⟨U, hU⟩ = Ideal.span {c.aux_sym_271 aux_sym_3336} := by
          rw [c.ideal_eq_of_sheaf_finset_lem hU _ _ (hB aux_sym_3336 hj0), Finset.coe_singleton,
            Set.image_singleton]
        exact eq_of_scheme_sheaf_lem_221 hU _ (c.aux_sym_271 aux_sym_3336) h_step_30888 (h_step_25796 aux_sym_3336 hb)
    · intro j hj
      have hj' : (γ i).bind (fun aux_sym_3336 => if aux_sym_3336 ∈ aux_sym_9380 then none else some aux_sym_3336) = some j := hj
      obtain ⟨hg, hb⟩ := eq_of_option_lem_82 (fun aux_sym_7167 => aux_sym_7167 ∈ aux_sym_9380) hj'
      exact eq_of_sheaf_finset_lem_3 hle c _ _ (hB j hg)
  · intro i i' hi hi' j hj hj'
    have h_step_6138 : (γ i).bind (fun aux_sym_3336 => if aux_sym_3336 ∈ aux_sym_9380 then none else some aux_sym_3336) = some j := hj
    have h_step_13812 : (γ i').bind (fun aux_sym_3336 => if aux_sym_3336 ∈ aux_sym_9380 then none else some aux_sym_3336) = some j := hj'
    exact hinj i i' hi hi' j (eq_of_option_lem_82 (fun aux_sym_7167 => aux_sym_7167 ∈ aux_sym_9380) h_step_6138).1
      (eq_of_option_lem_82 (fun aux_sym_7167 => aux_sym_7167 ∈ aux_sym_9380) h_step_13812).1
  · intro i hi j hj
    obtain ⟨_, hB⟩ := hdesc i hi
    have hj' : (γ i).bind (fun aux_sym_3336 => if aux_sym_3336 ∈ aux_sym_9380 then none else some aux_sym_3336) = some j := hj
    obtain ⟨hg, hb⟩ := eq_of_option_lem_82 (fun aux_sym_7167 => aux_sym_7167 ∈ aux_sym_9380) hj'
    have h_step_7877 : c.aux_sym_271 j ∈ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
      by_contra hcon
      exact hb ((h_step_54407 j).mpr hcon)
    have h_step_6939 : (F[i]'hi).ideal ⟨U, hU⟩ = Ideal.span {c.aux_sym_271 j} := by
      rw [c.ideal_eq_of_sheaf_finset_lem hU _ _ (hB j hg), Finset.coe_singleton, Set.image_singleton]
    have h_step_10029 : y ∉ X.basicOpen (c.aux_sym_271 j) := fun hc =>
      (iff_of_scheme_lem_15 hU (c.aux_sym_271 j) ⟨y, hyU⟩).mp hc h_step_7877
    have h_step_44668 : y ∈ (F[i]'hi).support :=
      mem_of_scheme_sheaf_lem_38 _ hU hyU (c.aux_sym_271 j) h_step_6939 h_step_10029
    have h_step_32059 : (F[i]'hi).ideal ⟨X.basicOpen t, hUt⟩
        = Ideal.span {(c.aux_decl_105 hle).aux_sym_271 j} := by
      rw [(c.aux_decl_105 hle).ideal_eq_of_sheaf_finset_lem hUt _ _
        (eq_of_sheaf_finset_lem_3 hle c _ _ (hB j hg)), Finset.coe_singleton,
        Set.image_singleton]
    exact mem_of_scheme_sheaf_lem_39 _ hUt hy' _ h_step_32059 h_step_44668

end Normalize

section h_step_40463

variable {W : Scheme.{u}} {k : Type u} [Field k]

theorem option_comap_lt_of_scheme_lem (q : W ⟶ Spec (CommRingCat.of k))
    (E : List W.IdealSheafData) (Z : W.IdealSheafData) (aux_sym_5944 : AuxNs3933 q Z E)
    (T : Z.subscheme.Opens)
    (hcomp : ∀ D ∈ E, ∀ C ∈ irreducibleComponents ↥T.toScheme,
      ¬ ((T.ι ≫ Z.subschemeι).base '' C ⊆ (D.support : Set ↥W)))
    (y : ↥T.toScheme) :
    ∃ (U : T.toScheme.Opens) (_ : IsAffineOpen U) (_ : y ∈ U) (n : ℕ)
      (c : AuxNs4495 (T.ι ≫ (Z.subschemeι ≫ q)) U n) (γ : ℕ → Option (Fin n)),
      (∀ i, ∀ hi : i < E.length,
        (γ i = none → schemeSheafComapDef_13 ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = ⊤) ∧
          ∀ j, γ i = some j →
            schemeSheafComapDef_13 ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = c.finsetDef_119 {j}) ∧
      (∀ i i', i < E.length → i' < E.length → ∀ j, γ i = some j → γ i' = some j → i = i') := by
  classical
  have hbase : ∀ z : ↥T.toScheme,
      (T.ι ≫ Z.subschemeι).base z = Z.subschemeι.base (T.ι.base z) := fun _ => rfl
  have hcont : Continuous fun z : ↥T.toScheme => (T.ι ≫ Z.subschemeι).base z :=
    (T.ι ≫ Z.subschemeι).base.hom.continuous
  have hw : Z.subschemeι.base (T.ι.base y) ∈ Z.support := mem_of_scheme_sheaf_lem_42 Z _
  obtain ⟨U, h_step_34755, m, c, a, S, hainj, h_step_12369, h_step_10605, hZU⟩ := aux_sym_5944.aux_lem_7012 hw
  obtain ⟨U₀, h_step_4124, h_step_20855, h_step_32993⟩ := exists_isAffineOpen_mem_and_subset h_step_34755
  have h_step_43691 : schemeSheafComapDef_13 Z U₀ = (c.aux_decl_105 h_step_32993).finsetDef_119 S :=
    eq_of_sheaf_finset_lem_3 h_step_32993 c Z S hZU
  have h_step_9201 : ∀ (i : ℕ) (hi : i < E.length), a i = none →
      schemeSheafComapDef_13 (E[i]'hi) U₀ = ⊤ := fun i hi h =>
    eq_of_scheme_sheaf_lem_278 _ h_step_32993 (h_step_12369 i hi h)
  have h_step_47342 : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t →
      schemeSheafComapDef_13 (E[i]'hi) U₀ = (c.aux_decl_105 h_step_32993).finsetDef_119 {t} := fun i hi t h =>
    eq_of_sheaf_finset_lem_3 h_step_32993 c _ _ (h_step_10605 i hi t h)
  have h_step_18143 : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t → t ∉ S := by
    intro i hi t hat htS
    have h_step_29637 : (E[i]'hi).ideal ⟨U₀, h_step_4124⟩ ≤ Z.ideal ⟨U₀, h_step_4124⟩ := by
      rw [(c.aux_decl_105 h_step_32993).ideal_eq_of_sheaf_finset_lem h_step_4124 _ _ (h_step_47342 i hi t hat),
        (c.aux_decl_105 h_step_32993).ideal_eq_of_sheaf_finset_lem h_step_4124 _ _ h_step_43691,
        Finset.coe_singleton, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨t, Finset.mem_coe.mpr htS, rfl⟩
    refine hcomp (E[i]'hi) (List.getElem_mem hi) (irreducibleComponent y)
      (irreducibleComponent_mem_irreducibleComponents y) ?_
    refine subset_of_continuous_lem_2 isIrreducible_irreducibleComponent
      (U₀.2.preimage hcont) ⟨y, mem_irreducibleComponent, ?_⟩ hcont
      (E[i]'hi).support.2 ?_
    · show (T.ι ≫ Z.subschemeι).base y ∈ (U₀ : Set ↥W)
      rw [hbase y]
      exact h_step_20855
    · rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
      have h_step_776 : (T.ι ≫ Z.subschemeι).base z ∈ U₀ := hz
      have h_step_1294 : (T.ι ≫ Z.subschemeι).base z ∈ Z.support := by
        rw [hbase z]
        exact mem_of_scheme_sheaf_lem_42 Z _
      exact (iff_of_scheme_sheaf_lem_20 _ h_step_4124 h_step_776).mpr
        (fun f hf => (iff_of_scheme_sheaf_lem_20 Z h_step_4124 h_step_776).mp h_step_1294 f (h_step_29637 hf))
  have hyV : y ∈ T.ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U₀) := h_step_20855
  obtain ⟨U₁, h_step_20288, h_step_13539, h_step_29737⟩ := exists_isAffineOpen_mem_and_subset hyV
  set d := (c.aux_decl_105 h_step_32993).sheafFinsetCardDef_2 h_step_4124 Z S h_step_43691 with hd
  set d' := d.schemeDef_62 T.ι with hd'
  refine ⟨U₁, h_step_20288, h_step_13539, m - S.card, d'.aux_decl_105 h_step_29737,
    fun i => (a i).bind (finsetCardOptionDef_2 m S), ?_, ?_⟩
  · intro i hi
    constructor
    · intro hnone
      have h_step_41922 : (a i).bind (finsetCardOptionDef_2 m S) = none := hnone
      have ha : a i = none :=
        eq_of_finset_option_lem m S (a i) (fun t ht => h_step_18143 i hi t ht) h_step_41922
      have h1 := h_step_9201 i hi ha
      have h2 : schemeSheafComapDef_13 ((E[i]'hi).comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U₀) = ⊤ :=
        comap_eq_of_scheme_sheaf_lem_105 Z U₀ _ h1
      have h3 : schemeSheafComapDef_13 (((E[i]'hi).comap Z.subschemeι).comap T.ι)
          (T.ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U₀)) = ⊤ :=
        comap_eq_of_scheme_sheaf_lem_114 T.ι _ _ h2
      have h4 := eq_of_scheme_sheaf_lem_278 _ h_step_29737 h3
      rw [Scheme.IdealSheafData.comap_comp]
      exact h4
    · intro j hj
      have hj' : (a i).bind (finsetCardOptionDef_2 m S) = some j := hj
      have ha : a i = some (finsetCardDef_60 m S j) := eq_of_finset_card_lem_3 m S (a i) j hj'
      have h1 := h_step_47342 i hi _ ha
      have h2 : schemeSheafComapDef_13 ((E[i]'hi).comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U₀)
          = d.finsetDef_119 {j} :=
        (c.aux_decl_105 h_step_32993).comap_of_sheaf_finset_lem_2 h_step_4124 Z S h_step_43691 j _ h1
      have h3 : schemeSheafComapDef_13 (((E[i]'hi).comap Z.subschemeι).comap T.ι)
          (T.ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U₀)) = d'.finsetDef_119 {j} :=
        comap_eq_of_scheme_sheaf_lem_132 d T.ι _ _ h2
      have h4 := eq_of_sheaf_finset_lem_3 h_step_29737 d' _ _ h3
      rw [Scheme.IdealSheafData.comap_comp]
      exact h4
  · intro i i' hi hi' j hj hj'
    have h_step_6138 : (a i).bind (finsetCardOptionDef_2 m S) = some j := hj
    have h_step_13812 : (a i').bind (finsetCardOptionDef_2 m S) = some j := hj'
    exact hainj i hi i' hi' (finsetCardDef_60 m S j) (eq_of_finset_card_lem_3 m S (a i) j h_step_6138)
      (eq_of_finset_card_lem_3 m S (a i') j h_step_13812)

theorem option_comap_lt_of_scheme_lem_3 (q : W ⟶ Spec (CommRingCat.of k)) [Smooth q]
    (E : List W.IdealSheafData) (h_step_45093 : AuxNs918 q E) (Z : W.IdealSheafData)
    (aux_sym_5944 : AuxNs3933 q Z E) (T : Z.subscheme.Opens)
    (h_step_28941 : IsClosed (T : Set ↥Z.subscheme))
    (hcomp : ∀ D ∈ E, ∀ C ∈ irreducibleComponents ↥T.toScheme,
      ¬ ((T.ι ≫ Z.subschemeι).base '' C ⊆ (D.support : Set ↥W)))
    (y : ↥T.toScheme) :
    ∃ (U : T.toScheme.Opens) (hU : IsAffineOpen U) (hy : y ∈ U) (n : ℕ)
      (c : AuxNs4495 (T.ι ≫ (Z.subschemeι ≫ q)) U n) (γ : ℕ → Option (Fin n)),
      (∀ i, ∀ hi : i < E.length,
        (γ i = none → schemeSheafComapDef_13 ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = ⊤) ∧
          ∀ j, γ i = some j →
            schemeSheafComapDef_13 ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = c.finsetDef_119 {j}) ∧
      (∀ i i', i < E.length → i' < E.length → ∀ j, γ i = some j → γ i' = some j → i = i') ∧
      (∀ i, i < E.length → ∀ j, γ i = some j → c.aux_sym_271 j ∈ (hU.primeIdealOf ⟨y, hy⟩).asIdeal) := by
  classical
  obtain ⟨U, hU, hy, n, c, γ, hdesc, hinj⟩ :=
    option_comap_lt_of_scheme_lem q E Z aux_sym_5944 T hcomp y
  have hlen : (E.map fun D : W.IdealSheafData => D.comap (T.ι ≫ Z.subschemeι)).length
      = E.length := by
    simp
  have h_step_18479 : ∀ i, ∀ hi : i < (E.map fun D : W.IdealSheafData =>
        D.comap (T.ι ≫ Z.subschemeι)).length,
      (γ i = none → schemeSheafComapDef_13 ((E.map fun D : W.IdealSheafData =>
          D.comap (T.ι ≫ Z.subschemeι))[i]'hi) U = ⊤) ∧
        ∀ j, γ i = some j → schemeSheafComapDef_13 ((E.map fun D : W.IdealSheafData =>
          D.comap (T.ι ≫ Z.subschemeι))[i]'hi) U = c.finsetDef_119 {j} := by
    intro i hi
    have hi' : i < E.length := by rwa [hlen] at hi
    obtain ⟨hA, hB⟩ := hdesc i hi'
    simp only [List.getElem_map]
    exact ⟨hA, hB⟩
  have h_step_21209 : ∀ i i', i < (E.map fun D : W.IdealSheafData =>
      D.comap (T.ι ≫ Z.subschemeι)).length →
      i' < (E.map fun D : W.IdealSheafData => D.comap (T.ι ≫ Z.subschemeι)).length →
      ∀ j, γ i = some j → γ i' = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    rw [hlen] at hi hi'
    exact hinj i i' hi hi' j h1 h2
  obtain ⟨U', hU', hy', n', c', γ', h1, h2, h3⟩ :=
    option_lt_of_sheaf_list_lem
      (E.map fun D : W.IdealSheafData => D.comap (T.ι ≫ Z.subschemeι)) y U hU hy c γ
      h_step_18479 h_step_21209
  refine ⟨U', hU', hy', n', c', γ', ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < (E.map fun D : W.IdealSheafData =>
        D.comap (T.ι ≫ Z.subschemeι)).length := by
      rw [hlen]; exact hi
    obtain ⟨hA, hB⟩ := h1 i hi'
    simp only [List.getElem_map] at hA hB
    exact ⟨hA, hB⟩
  · intro i i' hi hi' j hj hj'
    exact h2 i i' (by rw [hlen]; exact hi) (by rw [hlen]; exact hi') j hj hj'
  · intro i hi j hj
    exact h3 i (by rw [hlen]; exact hi) j hj

end h_step_40463

end AuxNs6572
