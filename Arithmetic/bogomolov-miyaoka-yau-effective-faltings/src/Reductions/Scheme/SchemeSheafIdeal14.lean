import Mathlib
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationSubset
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafDerivationEq
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafOptionLe
import Reductions.Scheme.SchemeSheafRingHomDefs
import Reductions.Scheme.SchemeSheafComapLe7
import Reductions.Scheme.SchemeSheafIdealIff2
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafListEq27
import Reductions.Scheme.SchemeSheafIdealEq15
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafList6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList57
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeMod12
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

section complexDistDef_7

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {N : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

def AuxNs4161.sheafComapDef_7 (s : AuxNs4161 p N μ E) (M : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (s.auxDef_136 i).IdealSheafData
  | 0 => M.comap s.isoZero.hom
  | i + 1 =>
      (AuxNs4161.sheafComapDef_7 s M m i).comap (s.aux_sym_1013 i) * s.aux_decl_737 i ^ (μ - m)

@[simp]
theorem AuxNs4161.comap_eq_of_sheaf_lem_17 (s : AuxNs4161 p N μ E) (M : X.IdealSheafData)
    (m : ℕ) : AuxNs4161.sheafComapDef_7 s M m 0 = M.comap s.isoZero.hom :=
  rfl

@[simp]
theorem AuxNs4161.comap_of_sheaf_lem_20 (s : AuxNs4161 p N μ E) (M : X.IdealSheafData)
    (m i : ℕ) :
    AuxNs4161.sheafComapDef_7 s M m (i + 1) =
      (AuxNs4161.sheafComapDef_7 s M m i).comap (s.aux_sym_1013 i) * s.aux_decl_737 i ^ (μ - m) :=
  rfl

def AuxNs4161.sheafComapDef_9 (s : AuxNs4161 p N μ E) (I : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (s.auxDef_136 i).IdealSheafData
  | 0 => I.comap s.isoZero.hom
  | i + 1 =>
      aux_decl_96 ((AuxNs4161.sheafComapDef_9 s I m i).comap (s.aux_sym_1013 i)) (s.aux_decl_737 i) m

@[simp]
theorem AuxNs4161.comap_eq_of_sheaf_lem_16 (s : AuxNs4161 p N μ E) (I : X.IdealSheafData)
    (m : ℕ) : AuxNs4161.sheafComapDef_9 s I m 0 = I.comap s.isoZero.hom :=
  rfl

@[simp]
theorem AuxNs4161.comap_of_sheaf_lem_12 (s : AuxNs4161 p N μ E) (I : X.IdealSheafData)
    (m i : ℕ) :
    AuxNs4161.sheafComapDef_9 s I m (i + 1) =
      aux_decl_96 ((AuxNs4161.sheafComapDef_9 s I m i).comap (s.aux_sym_1013 i)) (s.aux_decl_737 i) m :=
  rfl

end complexDistDef_7

section Transport

variable {A B : Scheme.{u}}

private theorem comap_eq_of_scheme_sheaf_lem_141 {A' B' : Scheme.{u}} (f : A' ⟶ B') (I : B'.IdealSheafData) :
    (↑(I.comap f).support : Set ↥A') = ⇑f.base ⁻¹' (↑I.support : Set ↥B') := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
  rfl

private theorem sheaf_comap_eq_of_scheme_lem_3 {A' B' : Scheme.{u}} (f : A' ⟶ B') :
    (1 : B'.IdealSheafData).comap f = 1 := by
  simp

private theorem aux_sym_222 {Y : Scheme.{u}} (P Q : Y.IdealSheafData) :
    (↑(P * Q).support : Set ↥Y) ⊆ (↑P.support : Set ↥Y) ∪ (↑Q.support : Set ↥Y) := by
  rw [Scheme.IdealSheafData.support_mul]
  exact Set.Subset.rfl

private theorem subset_of_scheme_sheaf_lem_7 {Y : Scheme.{u}} (P : Y.IdealSheafData) (n : ℕ) :
    (↑(P ^ n).support : Set ↥Y) ⊆ (↑P.support : Set ↥Y) := by
  rcases eq_or_ne n 0 with rfl | hn
  · intro x hx
    have h1 : sheafIdealDef (P ^ 0) x = ⊤ := by
      rw [eq_of_sheaf_lem_35, pow_zero, ← Ideal.one_eq_top]
    exact absurd h1 ((iff_of_sheaf_lem_13 (P ^ 0) x).1 hx)
  · rw [Scheme.IdealSheafData.support_pow]
    exact hn

private theorem subset_of_scheme_sheaf_lem_10 {Y : Scheme.{u}} (P Q : Y.IdealSheafData) :
    (↑Q.support : Set ↥Y) ⊆ (↑(P * Q).support : Set ↥Y) := by
  rw [Scheme.IdealSheafData.support_mul]
  exact Set.subset_union_right

private theorem of_scheme_lem_445 {Y : Scheme.{u}} {C S : Set ↥Y} (h1 : IsIrreducible C)
    (h2 : C ⊆ S) (h3 : ∀ C', IsIrreducible C' → C' ⊆ S → C ⊆ C' → C' ⊆ C) :
    AuxNs1347 C S := by
  unfold AuxNs1347
  exact ⟨h1, h2, fun C' hC' h_step_23800 h_step_25089 => Set.Subset.antisymm (h3 C' hC' h_step_25089 h_step_23800) h_step_23800⟩

private theorem subset_of_scheme_lem {Y : Scheme.{u}} {C S : Set ↥Y} (h : AuxNs1347 C S) :
    IsIrreducible C ∧ C ⊆ S ∧ ∀ C', IsIrreducible C' → C' ⊆ S → C ⊆ C' → C' ⊆ C := by
  unfold AuxNs1347 at h
  exact ⟨h.1, h.2.1, fun C' hC' h_step_25089 h_step_23800 => (h.2.2 C' hC' h_step_23800 h_step_25089).subset⟩

private theorem comap_eq_of_scheme_sheaf_lem_57 {Y : Scheme.{u}} {U V : Y.Opens} (h : U ≤ V)
    (D : Y.IdealSheafData) : (D.comap V.ι).comap (Y.homOfLE h) = D.comap U.ι := by
  rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]

private theorem sheaf_submonoid_mem_of_scheme_lem_2 {Y : Scheme.{u}} {E : List Y.IdealSheafData}
    {U V : Y.Opens} (h : U ≤ V) :
    ∀ y ∈ Submonoid.closure ((fun D : Y.IdealSheafData => D.comap V.ι) '' {D | D ∈ E}),
      y.comap (Y.homOfLE h) ∈
        Submonoid.closure ((fun D : Y.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  intro y hy
  induction hy using Submonoid.closure_induction with
  | mem D hD =>
      obtain ⟨D₀, h_step_19176, rfl⟩ := hD
      rw [comap_eq_of_scheme_sheaf_lem_57]
      exact Submonoid.subset_closure ⟨D₀, h_step_19176, rfl⟩
  | one =>
      rw [sheaf_comap_eq_of_scheme_lem_3]
      exact one_mem _
  | mul a b _ _ iha ihb =>
      rw [Scheme.IdealSheafData.aux_sym_10190]
      exact mul_mem iha ihb

private theorem of_scheme_sheaf_lem_270 {Y : Scheme.{u}} {E : List Y.IdealSheafData}
    {D : Y.IdealSheafData} (hD : D ∈ E) : AuxNs6090 E D := by
  rw [sheaf_submonoid_iff_of_list_lem_2]
  intro x
  refine ⟨⊤, trivial, ?_⟩
  exact Submonoid.subset_closure ⟨D, hD, rfl⟩

private theorem of_scheme_sheaf_lem_50 {Y : Scheme.{u}} (E : List Y.IdealSheafData)
    {P Q : Y.IdealSheafData} (hP : AuxNs6090 E P) (hQ : AuxNs6090 E Q) :
    AuxNs6090 E (P * Q) := by
  rw [sheaf_submonoid_iff_of_list_lem_2] at hP hQ ⊢
  intro x
  obtain ⟨aux_sym_4540, hx1, h1⟩ := hP x
  obtain ⟨aux_sym_9513, hx2, h2⟩ := hQ x
  refine ⟨aux_sym_4540 ⊓ aux_sym_9513, ⟨hx1, hx2⟩, ?_⟩
  have aux_sym_5336 := sheaf_submonoid_mem_of_scheme_lem_2 (E := E) (inf_le_left : aux_sym_4540 ⊓ aux_sym_9513 ≤ aux_sym_4540) _ h1
  have aux_sym_5555 := sheaf_submonoid_mem_of_scheme_lem_2 (E := E) (inf_le_right : aux_sym_4540 ⊓ aux_sym_9513 ≤ aux_sym_9513) _ h2
  rw [comap_eq_of_scheme_sheaf_lem_57] at aux_sym_5336 aux_sym_5555
  rw [Scheme.IdealSheafData.aux_sym_10190]
  exact mul_mem aux_sym_5336 aux_sym_5555

private theorem of_scheme_sheaf_lem_235 {Y : Scheme.{u}} (E : List Y.IdealSheafData)
    {P : Y.IdealSheafData} (hP : AuxNs6090 E P) (n : ℕ) : AuxNs6090 E (P ^ n) := by
  rw [sheaf_submonoid_iff_of_list_lem_2] at hP ⊢
  intro x
  obtain ⟨U, hxU, h⟩ := hP x
  refine ⟨U, hxU, ?_⟩
  rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2]
  exact pow_mem h n

private theorem sheaf_submonoid_mem_of_scheme_lem {Y : Scheme.{u}} (L2 : List Y.IdealSheafData) :
    ∀ (L : List Y.IdealSheafData), (∀ D ∈ L, AuxNs6090 L2 D) → ∀ x : ↥Y,
      ∃ V : Y.Opens, x ∈ V ∧ ∀ D ∈ L, D.comap V.ι ∈
        Submonoid.closure ((fun D' : Y.IdealSheafData => D'.comap V.ι) '' {D' | D' ∈ L2}) := by
  intro L
  induction L with
  | nil =>
      intro _ x
      refine ⟨⊤, trivial, ?_⟩
      intro D hD
      exact absurd hD (by simp)
  | cons aux_sym_1531 L ih =>
      intro aux_sym_3246 x
      obtain ⟨aux_sym_9435, h_step_9728, hV1⟩ := ih (fun D hD => aux_sym_3246 D (by simp [hD])) x
      obtain ⟨aux_sym_5670, h_step_45616, hV2⟩ :=
        (sheaf_submonoid_iff_of_list_lem_2 L2 aux_sym_1531).1 (aux_sym_3246 aux_sym_1531 (by simp)) x
      refine ⟨aux_sym_9435 ⊓ aux_sym_5670, ⟨h_step_9728, h_step_45616⟩, ?_⟩
      intro D hD
      rcases List.mem_cons.1 hD with rfl | hD'
      · have hk := sheaf_submonoid_mem_of_scheme_lem_2 (E := L2) (inf_le_right : aux_sym_9435 ⊓ aux_sym_5670 ≤ aux_sym_5670) _ hV2
        rwa [comap_eq_of_scheme_sheaf_lem_57] at hk
      · have hk := sheaf_submonoid_mem_of_scheme_lem_2 (E := L2) (inf_le_left : aux_sym_9435 ⊓ aux_sym_5670 ≤ aux_sym_9435) _ (hV1 D hD')
        rwa [comap_eq_of_scheme_sheaf_lem_57] at hk

private theorem of_scheme_sheaf_lem_105 {Y : Scheme.{u}} {L1 L2 : List Y.IdealSheafData}
    (h : ∀ D ∈ L1, AuxNs6090 L2 D) {P : Y.IdealSheafData} (hP : AuxNs6090 L1 P) :
    AuxNs6090 L2 P := by
  rw [sheaf_submonoid_iff_of_list_lem_2] at hP ⊢
  intro x
  obtain ⟨U, hxU, hU⟩ := hP x
  obtain ⟨aux_sym_1489, h_step_30127, hV0⟩ := sheaf_submonoid_mem_of_scheme_lem L2 L1 h x
  refine ⟨U ⊓ aux_sym_1489, ⟨hxU, h_step_30127⟩, ?_⟩
  have h1 := sheaf_submonoid_mem_of_scheme_lem_2 (E := L1) (inf_le_left : U ⊓ aux_sym_1489 ≤ U) _ hU
  rw [comap_eq_of_scheme_sheaf_lem_57] at h1
  refine Submonoid.closure_le.2 ?_ h1
  rintro y ⟨D, hD, rfl⟩
  have h2 := sheaf_submonoid_mem_of_scheme_lem_2 (E := L2) (inf_le_right : U ⊓ aux_sym_1489 ≤ aux_sym_1489) _ (hV0 D hD)
  rwa [comap_eq_of_scheme_sheaf_lem_57] at h2

private theorem aux_sym_10756 {Y : Scheme.{u}} (D' A' B' : Y.IdealSheafData)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (ε : ℕ), x ∈ U ∧
      D'.comap U.ι = A'.comap U.ι * B'.comap U.ι ^ ε) :
    (↑D'.support : Set ↥Y) ⊆ (↑A'.support : Set ↥Y) ∪ (↑B'.support : Set ↥Y) := by
  intro x hx
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hA, hB⟩ := hcon
  obtain ⟨U, ε, hxU, heq⟩ := h x
  have h_step_37854 : aux_sym_9990 A' x = 0 := (iff_of_sheaf_lem_6 A' x).2 hA
  have hB0 : aux_sym_9990 B' x = 0 := (iff_of_sheaf_lem_6 B' x).2 hB
  have h_step_43492 : aux_sym_9990 (A'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    rw [comap_eq_of_scheme_sheaf_lem_133 U.ι A' (⟨x, hxU⟩ : ↥U)]
    exact h_step_37854
  have h_step_19676 : aux_sym_9990 (B'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    rw [comap_eq_of_scheme_sheaf_lem_133 U.ι B' (⟨x, hxU⟩ : ↥U)]
    exact hB0
  have hnA := (iff_of_sheaf_lem_6 (A'.comap U.ι) (⟨x, hxU⟩ : ↥U)).1 h_step_43492
  have hnB := (iff_of_sheaf_lem_6 (B'.comap U.ι) (⟨x, hxU⟩ : ↥U)).1 h_step_19676
  have h_step_12033 : aux_sym_9990 (D'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    refine (iff_of_sheaf_lem_6 (D'.comap U.ι) (⟨x, hxU⟩ : ↥U)).2 ?_
    rw [heq]
    intro hmem
    rcases aux_sym_222 (A'.comap U.ι) (B'.comap U.ι ^ ε) hmem with h1 | h2
    · exact hnA h1
    · exact hnB (subset_of_scheme_sheaf_lem_7 (B'.comap U.ι) ε h2)
  rw [comap_eq_of_scheme_sheaf_lem_133 U.ι D' (⟨x, hxU⟩ : ↥U)] at h_step_12033
  exact (iff_of_sheaf_lem_6 D' x).1 h_step_12033 hx

private theorem of_scheme_sheaf_lem_314 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (D' A' B' : Y.IdealSheafData) (hA : A' ∈ L) (hB : B' ∈ L)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (ε : ℕ), x ∈ U ∧
      D'.comap U.ι = A'.comap U.ι * B'.comap U.ι ^ ε) :
    AuxNs6090 L D' := by
  rw [sheaf_submonoid_iff_of_list_lem_2]
  intro x
  obtain ⟨U, ε, hxU, heq⟩ := h x
  refine ⟨U, hxU, ?_⟩
  have hA2 : A'.comap U.ι ∈
      Submonoid.closure ((fun aux_sym_1531 : Y.IdealSheafData => aux_sym_1531.comap U.ι) '' {aux_sym_1531 | aux_sym_1531 ∈ L}) :=
    Submonoid.subset_closure ⟨A', hA, rfl⟩
  have aux_sym_4104 : B'.comap U.ι ∈
      Submonoid.closure ((fun aux_sym_1531 : Y.IdealSheafData => aux_sym_1531.comap U.ι) '' {aux_sym_1531 | aux_sym_1531 ∈ L}) :=
    Submonoid.subset_closure ⟨B', hB, rfl⟩
  rw [heq]
  exact mul_mem hA2 (pow_mem aux_sym_4104 ε)

theorem AuxNs6090.aux_decl_549 (f : A ⟶ B) {E : List B.IdealSheafData} {M : B.IdealSheafData}
    (h : AuxNs6090 E M) :
    AuxNs6090 (List.map (fun D : B.IdealSheafData => D.comap f) E) (M.comap f) := by
  rw [sheaf_submonoid_iff_of_list_lem_2] at h ⊢
  intro x
  obtain ⟨U, hxU, hmem⟩ := h (f.base x)
  refine ⟨f ⁻¹ᵁ U, hxU, ?_⟩
  have hcomp : f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f :=
    Scheme.Hom.resLE_comp_ι f le_rfl
  have key : ∀ J : B.IdealSheafData,
      (J.comap f).comap (f ⁻¹ᵁ U).ι = (J.comap U.ι).comap (f.resLE U (f ⁻¹ᵁ U) le_rfl) := by
    intro J
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcomp]
  have main : ∀ y ∈ Submonoid.closure ((fun D : B.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}),
      y.comap (f.resLE U (f ⁻¹ᵁ U) le_rfl) ∈
        Submonoid.closure ((fun D : A.IdealSheafData => D.comap (f ⁻¹ᵁ U).ι) ''
          {D | D ∈ List.map (fun D : B.IdealSheafData => D.comap f) E}) := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem D hD =>
        obtain ⟨D₀, h_step_19176, rfl⟩ := hD
        rw [← key D₀]
        exact Submonoid.subset_closure ⟨D₀.comap f, List.mem_map.2 ⟨D₀, h_step_19176, rfl⟩, rfl⟩
    | one =>
        rw [sheaf_comap_eq_of_scheme_lem_3]
        exact one_mem _
    | mul a b _ _ iha ihb =>
        rw [Scheme.IdealSheafData.aux_sym_10190]
        exact mul_mem iha ihb
  rw [key M]
  exact main _ hmem

theorem AuxNs6137.sheaf_list_lem (e : A ≅ B) {E : List B.IdealSheafData}
    {I M N : B.IdealSheafData} (h : AuxNs6137 E I M N) :
    AuxNs6137 (List.map (fun D : B.IdealSheafData => D.comap e.hom) E) (I.comap e.hom)
      (M.comap e.hom) (N.comap e.hom) := by
  have hAB : ∀ x : ↥A, (e.inv).base ((e.hom).base x) = x := by
    intro x
    simp
  have hBA : ∀ y : ↥B, (e.hom).base ((e.inv).base y) = y := by
    intro y
    simp
  have hcont : Continuous (⇑e.hom.base) := (Scheme.homeoOfIso e).continuous
  have hcont' : Continuous (⇑e.inv.base) := (Scheme.homeoOfIso e).symm.continuous
  refine ⟨?_, ?_, h.monomial.aux_decl_549 e.hom, ?_⟩
  · rw [h.eq_mul, Scheme.IdealSheafData.aux_sym_10190]
  · intro x hx
    rw [comap_eq_of_scheme_sheaf_lem_141] at hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (h.i_union_fld_2 hx)
    refine Set.mem_iUnion₂.2 ⟨D.comap e.hom, List.mem_map.2 ⟨D, hD, rfl⟩, ?_⟩
    rw [comap_eq_of_scheme_sheaf_lem_141]
    exact hxD
  · rintro D hD C h_step_40295 hCD h_step_20122 h_step_12645
    obtain ⟨D₀, h_step_19176, rfl⟩ := List.mem_map.1 hD
    rw [comap_eq_of_scheme_sheaf_lem_141] at hCD
    rw [comap_eq_of_scheme_sheaf_lem_141] at h_step_12645
    refine h.fld_2157 D₀ h_step_19176 (⇑e.hom.base '' C) (h_step_40295.image _ hcont.continuousOn)
      (Set.image_subset_iff.2 hCD) ?_ (Set.image_subset_iff.2 h_step_12645)
    intro C' h_step_21357 h_step_18071 h_step_23800
    have hsub : ⇑e.inv.base '' C' ⊆ (↑((D₀.comap e.hom)).support : Set ↥A) := by
      rw [comap_eq_of_scheme_sheaf_lem_141]
      rintro x ⟨y, hy, rfl⟩
      simp only [Set.mem_preimage, hBA]
      exact h_step_18071 hy
    have h_step_30178 : C ⊆ ⇑e.inv.base '' C' := by
      intro x hx
      exact ⟨(e.hom).base x, h_step_23800 ⟨x, hx, rfl⟩, hAB x⟩
    have hfin := h_step_20122 (⇑e.inv.base '' C') (h_step_21357.image _ hcont'.continuousOn) hsub h_step_30178
    intro y hy
    exact ⟨(e.inv).base y, hfin ⟨y, hy, rfl⟩, hBA y⟩

end Transport

section h_step_53718

def AuxNs6492.sheaf_aux_2 (T : AuxNs6492.{u}) (N : T.scheme.IdealSheafData) (μ : ℕ) :
    AuxNs6492.{u} :=
  { base := T.base
    instField := T.instField
    scheme := T.scheme
    aux_sym_535 := T.aux_sym_535
    ideal := N
    mult := μ
    boundary := T.boundary }

@[simp]
theorem AuxNs6492.eq_of_sheaf_lem_7 (T : AuxNs6492.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.sheaf_aux_2 N μ).base = T.base :=
  rfl

@[simp]
theorem AuxNs6492.eq_of_sheaf_lem_40 (T : AuxNs6492.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.sheaf_aux_2 N μ).scheme = T.scheme :=
  rfl

@[simp]
theorem AuxNs6492.eq_of_sheaf_lem_24 (T : AuxNs6492.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.sheaf_aux_2 N μ).aux_sym_535 = T.aux_sym_535 :=
  rfl

@[simp]
theorem AuxNs6492.eq_of_sheaf_lem_58 (T : AuxNs6492.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.sheaf_aux_2 N μ).ideal = N :=
  rfl

@[simp]
theorem AuxNs6492.eq_of_sheaf_lem_18 (T : AuxNs6492.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.sheaf_aux_2 N μ).mult = μ :=
  rfl

@[simp]
theorem AuxNs6492.eq_of_sheaf_lem_32 (T : AuxNs6492.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.sheaf_aux_2 N μ).boundary = T.boundary :=
  rfl

theorem AuxNs6492.AuxNs91.sheaf_aux_2 {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    {M N : T.scheme.IdealSheafData} (hsplit : AuxNs6137 T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) :
    (T.sheaf_aux_2 N μ).AuxNs91 :=
  { charZero := hT.charZero
    fld_2769 := hT.fld_2769
    fld_1223 := hsplit.aux_lem_12699 hT.fld_1223
    one_le_mult := le_trans hT.one_le_mult hμ
    fld_16 := hT.fld_16
    smooth := hT.smooth
    aux_sym_2968 := hT.aux_sym_2968 }

end h_step_53718

section Helpers

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {N : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

private theorem aux_eq_lem_5673 (s : AuxNs4161 p N μ E) (i : ℕ) :
    s.aux_decl_737 i = schemeSheafComapDef_21 (s.aux_sym_1013 i) (s.center i) := by
  rw [AuxNs4161.comap_eq_lem_22, comap_eq_of_scheme_sheaf_lem_77]

private theorem aux_lem_12178 (s : AuxNs4161 p N μ E) (i : ℕ)
    (hi : i < s.length) : AuxNs5008 (s.aux_decl_737 i) := by
  rw [aux_eq_lem_5673]
  exact of_scheme_sheaf_lem_269 (s.aux_lem_28122 i hi)

private theorem subset_of_scheme_sheaf_lem_23 {Y : Scheme.{u}} (Mi aux_sym_6224 aux_sym_1212 : Y.IdealSheafData)
    (h : aux_sym_1212 = Mi * aux_sym_6224) (m : ℕ) (S : Set ↥Y) (hS : S ⊆ aux_sym_2398 aux_sym_6224 m) :
    S ⊆ aux_sym_2398 aux_sym_1212 m := by
  intro x hx
  have h1 : (m : ℕ∞) ≤ aux_sym_9990 aux_sym_6224 x := (iff_of_sheaf_lem_16 _ _ _).1 (hS hx)
  have h2 := le_of_sheaf_lem_30 Mi aux_sym_6224 x
  rw [← h] at h2
  exact (iff_of_sheaf_lem_16 _ _ _).2 (le_trans h1 (le_trans le_add_self h2))

private theorem aux_eq_lem_790 (s : AuxNs4161 p N μ E) (m : ℕ) (hm : m ≤ μ)
    (i : ℕ) (hi : i < s.length) (aux_sym_1212 Mi : (s.auxDef_136 i).IdealSheafData)
    (h : aux_sym_1212 = Mi * s.ideal i) :
    s.aux_decl_737 i ^ m *
        (Mi.comap (s.aux_sym_1013 i) * s.aux_decl_737 i ^ (μ - m) * s.ideal (i + 1))
      = aux_sym_1212.comap (s.aux_sym_1013 i) := by
  have aux_sym_8526 : s.aux_decl_737 i ^ μ * s.ideal (i + 1) = (s.ideal i).comap (s.aux_sym_1013 i) := by
    rw [aux_eq_lem_5673]
    exact s.fld_2193 i hi
  have hF : s.aux_decl_737 i ^ m * s.aux_decl_737 i ^ (μ - m) = s.aux_decl_737 i ^ μ := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  calc s.aux_decl_737 i ^ m *
          (Mi.comap (s.aux_sym_1013 i) * s.aux_decl_737 i ^ (μ - m) * s.ideal (i + 1))
      = Mi.comap (s.aux_sym_1013 i) *
          ((s.aux_decl_737 i ^ m * s.aux_decl_737 i ^ (μ - m)) * s.ideal (i + 1)) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = Mi.comap (s.aux_sym_1013 i) * ((s.ideal i).comap (s.aux_sym_1013 i)) := by rw [hF, aux_sym_8526]
    _ = aux_sym_1212.comap (s.aux_sym_1013 i) := by rw [h, Scheme.IdealSheafData.aux_sym_10190]

private theorem eq_of_sheaf_lem_62 (s : AuxNs4161 p N μ E)
    (I : X.IdealSheafData) (m i : ℕ) :
    AuxNs4161.sheafComapDef_9 s I m i
      = ((AuxNs3839.aux_decl_829 s).toAuxStruct155).schemeSheafComapDef_4 I m i := by
  induction i with
  | zero =>
      exact (AuxStruct155.comap_eq_of_scheme_sheaf_lem_220 ((AuxNs3839.aux_decl_829 s).toAuxStruct155) I m).symm
  | succ n ih =>
      have h2 := AuxStruct155.comap_of_scheme_sheaf_lem_99 ((AuxNs3839.aux_decl_829 s).toAuxStruct155) I m n
      refine Eq.trans ?_ h2.symm
      exact congrArg
        (fun J : (s.auxDef_136 n).IdealSheafData =>
          aux_decl_96 (J.comap (s.aux_sym_1013 n)) (s.aux_decl_737 n) m) ih

private theorem comap_eq_of_sheaf_lem_24 (s : AuxNs4161 p N μ E)
    (I : X.IdealSheafData) (m i : ℕ) :
    (AuxNs4161.sheafComapDef_9 s I m i).comap (s.aux_sym_1013 i)
      = (((AuxNs3839.aux_decl_829 s).toAuxStruct155).schemeSheafComapDef_4 I m i).comap
          (((AuxNs3839.aux_decl_829 s).toAuxStruct155).map i) :=
  congrArg (fun J : (s.auxDef_136 i).IdealSheafData => J.comap (s.aux_sym_1013 i))
    (eq_of_sheaf_lem_62 s I m i)

private theorem comap_eq_of_sheaf_lem_3 (s : AuxNs4161 p N μ E)
    (I : X.IdealSheafData) (m i : ℕ)
    (h : ∃ aux_sym_5701, s.aux_decl_737 i ^ m * aux_sym_5701
        = (AuxNs4161.sheafComapDef_9 s I m i).comap (s.aux_sym_1013 i)) :
    s.aux_decl_737 i ^ m * AuxNs4161.sheafComapDef_9 s I m (i + 1)
      = (AuxNs4161.sheafComapDef_9 s I m i).comap (s.aux_sym_1013 i) := by
  obtain ⟨aux_sym_5701, h_step_14542⟩ := h
  have hd := AuxStruct155.comap_of_scheme_sheaf_lem_29 ((AuxNs3839.aux_decl_829 s).toAuxStruct155)
    I m i ⟨aux_sym_5701, h_step_14542.trans (comap_eq_of_sheaf_lem_24 s I m i)⟩
  exact (congrArg (fun J : (s.auxDef_136 (i + 1)).IdealSheafData => s.aux_decl_737 i ^ m * J)
      (eq_of_sheaf_lem_62 s I m (i + 1))).trans
    (hd.trans (comap_eq_of_sheaf_lem_24 s I m i).symm)

private theorem aux_eq_lem_4847 (s : AuxNs4161 p N μ E) (i : ℕ) (hi : i ≤ s.length) :
    ((AuxNs3839.aux_decl_829 s).toAuxStruct155).aux_sym_5934 E i = s.boundary i :=
  (AuxNs3839.eq_of_scheme_sheaf_lem_253 (AuxNs3839.aux_decl_829 s) i hi).trans
    (AuxNs3839.aux_eq_lem_6208 s i)

private theorem aux_eq_lem_14384 (s : AuxNs4161 p N μ E)
    (h_step_26621 : ∀ i ≤ s.length, ∀ x : ↥(s.auxDef_136 i), aux_sym_9990 (s.ideal i) x ≤ (μ : ℕ∞))
    (i : ℕ) (hi : i < s.length) (x : ↥(s.auxDef_136 i)) (hx : x ∈ (s.center i).support) :
    aux_sym_9990 (s.ideal i) x = (μ : ℕ∞) :=
  le_antisymm (h_step_26621 i (le_of_lt hi) x) ((iff_of_sheaf_lem_16 _ _ _).1 (s.fld_1330 i hi hx))

end Helpers

section h_step_38842

theorem sheaf_comap_lt_lem_2 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    {M N : T.scheme.IdealSheafData} (hsplit : AuxNs6137 T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : AuxNs4161 T.aux_sym_535 N μ T.boundary)
    (h_step_26621 : ∀ i ≤ s.length, ∀ x : ↥(s.auxDef_136 i), aux_sym_9990 (s.ideal i) x ≤ (μ : ℕ∞))
    (i : ℕ) (hi : i ≤ s.length) :
    AuxNs6137 (s.boundary i) (AuxNs4161.sheafComapDef_9 s T.ideal T.mult i)
        (AuxNs4161.sheafComapDef_7 s M T.mult i) (s.ideal i) ∧
      (i < s.length →
        (∀ x ∈ (s.center i).support, aux_sym_9990 (s.ideal i) x = (μ : ℕ∞)) ∧
        (↑(s.center i).support : Set ↥(s.auxDef_136 i)) ⊆
          aux_sym_2398 (AuxNs4161.sheafComapDef_9 s T.ideal T.mult i) T.mult ∧
        ∃ aux_sym_5701 : (s.auxDef_136 (i + 1)).IdealSheafData,
          s.aux_decl_737 i ^ T.mult * aux_sym_5701 =
            (AuxNs4161.sheafComapDef_9 s T.ideal T.mult i).comap (s.aux_sym_1013 i)) := by
  have h_step_24737 : schemeSheafDef_80.{u} := aux_lem_22218
  have h_step_37502 : (T.sheaf_aux_2 N μ).AuxNs91 := hT.sheaf_aux_2 hsplit hμ
  have h_step_8247 : ∀ j, j ≤ s.length →
      AuxNs6137 (s.boundary j) (AuxNs4161.sheafComapDef_9 s T.ideal T.mult j)
        (AuxNs4161.sheafComapDef_7 s M T.mult j) (s.ideal j) := by
    intro j
    induction j with
    | zero =>
        intro _
        rw [s.boundary_zero, s.aux_sym_3230]
        exact hsplit.sheaf_list_lem s.isoZero
    | succ n ih =>
        intro hn
        have hn' : n < s.length := hn
        have aux_sym_2720 := ih (le_of_lt hn')
        have aux_sym_2075 : s.aux_decl_737 n ^ T.mult *
            ((AuxNs4161.sheafComapDef_7 s M T.mult n).comap (s.aux_sym_1013 n)
              * s.aux_decl_737 n ^ (μ - T.mult) * s.ideal (n + 1))
            = (AuxNs4161.sheafComapDef_9 s T.ideal T.mult n).comap (s.aux_sym_1013 n) :=
          aux_eq_lem_790 s T.mult hμ n hn' _ _ aux_sym_2720.eq_mul
        have h_step_50472 := comap_eq_of_sheaf_lem_3 s T.ideal T.mult n ⟨_, aux_sym_2075⟩
        have heq : AuxNs4161.sheafComapDef_9 s T.ideal T.mult (n + 1)
            = AuxNs4161.sheafComapDef_7 s M T.mult (n + 1) * s.ideal (n + 1) := by
          refine eq_of_scheme_sheaf_lem_365 (aux_lem_12178 s n hn')
            T.mult ?_
          rw [h_step_50472, ← aux_sym_2075]
          simp only [AuxNs4161.comap_of_sheaf_lem_20, mul_comm, mul_left_comm]
        have h_step_30236 := AuxNs6492.AuxNs91.aux_sym_217 h_step_24737 h_step_37502 s n (le_of_lt hn')
        have aux_sym_4595 : AlgebraicGeometry.Smooth ((s.center n).subschemeι ≫ s.schemeDef_142 n) := by
          rw [AuxNs4161.aux_eq_lem_10800]
          exact s.aux_sym_4760 n hn'
        have h_step_52795 : AuxNs3933 (s.schemeDef_142 n) (s.center n) (s.boundary n) := by
          rw [AuxNs4161.aux_eq_lem_10800]
          exact s.aux_sym_2162 n hn'
        have hbl : AuxNs5124 (s.aux_sym_1013 n) (s.center n) := s.aux_lem_28122 n hn'
        have h_step_9040 : s.boundary (n + 1) =
            List.map (schemeSheafDef_9 (s.aux_sym_1013 n) (s.center n)) (s.boundary n) ++
              [schemeSheafComapDef_21 (s.aux_sym_1013 n) (s.center n)] := s.fld_44 n hn'
        have h_step_45339 : schemeSheafComapDef_21 (s.aux_sym_1013 n) (s.center n) ∈ s.boundary (n + 1) := by
          rw [h_step_9040]
          simp
        have h_step_24333 : s.aux_decl_737 n ∈ s.boundary (n + 1) := by
          rw [aux_eq_lem_5673]
          exact h_step_45339
        have h_step_51940 : ∀ D₀ ∈ s.boundary n,
            schemeSheafDef_9 (s.aux_sym_1013 n) (s.center n) D₀ ∈ s.boundary (n + 1) := by
          intro D₀ h_step_19176
          rw [h_step_9040]
          exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, h_step_19176, rfl⟩)
        have hfac : ∀ D₀ ∈ s.boundary n, ∀ x' : ↥(s.auxDef_136 (n + 1)),
            ∃ (U : (s.auxDef_136 (n + 1)).Opens) (ε : ℕ), x' ∈ U ∧
              (D₀.comap (s.aux_sym_1013 n)).comap U.ι =
                (schemeSheafDef_9 (s.aux_sym_1013 n) (s.center n) D₀).comap U.ι *
                  (schemeSheafComapDef_21 (s.aux_sym_1013 n) (s.center n)).comap U.ι ^ ε := by
          intro D₀ h_step_19176 x'
          obtain ⟨U, ε, hxU, _, _, h_step_12015⟩ :=
            hG.fld_1983.fld_1704 _ h_step_30236 (s.center n) aux_sym_4595 h_step_52795 _
              (s.aux_sym_1013 n) hbl D₀ h_step_19176 x'
          exact ⟨U, ε, hxU, h_step_12015⟩
        have h_step_90 : ∀ D₀ ∈ s.boundary n,
            AuxNs6090 (s.boundary (n + 1)) (D₀.comap (s.aux_sym_1013 n)) := by
          intro D₀ h_step_19176
          exact of_scheme_sheaf_lem_314 _ _ _ _ (h_step_51940 D₀ h_step_19176) h_step_45339 (hfac D₀ h_step_19176)
        have h_step_22533 : AuxNs6090 (s.boundary (n + 1))
            ((AuxNs4161.sheafComapDef_7 s M T.mult n).comap (s.aux_sym_1013 n)) := by
          refine of_scheme_sheaf_lem_105 ?_ (aux_sym_2720.monomial.aux_decl_549 (s.aux_sym_1013 n))
          intro D hD
          obtain ⟨D₀, h_step_19176, rfl⟩ := List.mem_map.1 hD
          exact h_step_90 D₀ h_step_19176
        refine ⟨heq, ?_, ?_, ?_⟩
        · intro x hx
          rw [AuxNs4161.comap_of_sheaf_lem_20] at hx
          rcases aux_sym_222 _ _ hx with hx1 | hx2
          · rw [comap_eq_of_scheme_sheaf_lem_141] at hx1
            obtain ⟨D₀, h_step_19176, hxD⟩ := Set.mem_iUnion₂.1 (aux_sym_2720.i_union_fld_2 hx1)
            have hx' : x ∈ (↑((D₀.comap (s.aux_sym_1013 n))).support : Set ↥(s.auxDef_136 (n + 1))) := by
              rw [comap_eq_of_scheme_sheaf_lem_141]
              exact hxD
            rcases aux_sym_10756 _ _ _ (hfac D₀ h_step_19176) hx' with h1 | h2
            · exact Set.mem_iUnion₂.2 ⟨_, h_step_51940 D₀ h_step_19176, h1⟩
            · exact Set.mem_iUnion₂.2 ⟨_, h_step_45339, h2⟩
          · exact Set.mem_iUnion₂.2 ⟨_, h_step_24333, subset_of_scheme_sheaf_lem_7 _ _ hx2⟩
        · rw [AuxNs4161.comap_of_sheaf_lem_20]
          exact of_scheme_sheaf_lem_50 _ h_step_22533 (of_scheme_sheaf_lem_235 _ (of_scheme_sheaf_lem_270 h_step_24333) _)
        · intro D hD C h_step_40295 hCD h_step_20122 h_step_30178
          rw [h_step_9040] at hD
          rcases List.mem_append.1 hD with hD' | hD'
          · obtain ⟨D₀, h_step_19176, rfl⟩ := List.mem_map.1 hD'
            obtain ⟨η', C0, h_step_44749, _, h_step_18118, _, h_step_14790⟩ :=
              hG.fld_621 _ h_step_30236 (s.center n) aux_sym_4595 h_step_52795 _ (s.aux_sym_1013 n) hbl
                D₀ h_step_19176 C (of_scheme_lem_445 h_step_40295 hCD h_step_20122)
            obtain ⟨hc1, aux_sym_514, hc3⟩ := subset_of_scheme_lem h_step_18118
            have h_step_31853 : η' ∈ C := by
              rw [h_step_44749]
              exact subset_closure (Set.mem_singleton η')
            have h2 : η' ∈
                (↑((s.ideal n).comap (s.aux_sym_1013 n)).support : Set ↥(s.auxDef_136 (n + 1))) := by
              rw [← s.fld_2193 n hn']
              exact subset_of_scheme_sheaf_lem_10 _ _ (h_step_30178 h_step_31853)
            rw [comap_eq_of_scheme_sheaf_lem_141] at h2
            have h_step_24335 : C0 ⊆ (↑(s.ideal n).support : Set ↥(s.auxDef_136 n)) := by
              rw [h_step_14790]
              exact closure_minimal (Set.singleton_subset_iff.2 h2) (s.ideal n).support.2
            exact aux_sym_2720.fld_2157 D₀ h_step_19176 C0 hc1 aux_sym_514 hc3 h_step_24335
          · rw [List.mem_singleton] at hD'
            subst hD'
            exact hG.fld_1045 _ h_step_30236 (s.center n) aux_sym_4595 h_step_52795 _
              (s.aux_sym_1013 n) hbl (s.ideal n) μ (aux_eq_lem_14384 s h_step_26621 n hn')
              (s.ideal (n + 1)) (s.fld_2193 n hn') C (of_scheme_lem_445 h_step_40295 hCD h_step_20122) h_step_30178
  refine ⟨h_step_8247 i hi, ?_⟩
  intro hilt
  refine ⟨fun x hx => aux_eq_lem_14384 s h_step_26621 i hilt x hx, ?_, ?_⟩
  · refine subset_of_scheme_sheaf_lem_23 _ _ _ (h_step_8247 i hi).eq_mul T.mult _ ?_
    intro x hx
    exact subset_of_sheaf_lem_2 (s.ideal i) hμ (s.fld_1330 i hilt hx)
  · exact ⟨_, aux_eq_lem_790 s T.mult hμ i hilt _ _ (h_step_8247 i hi).eq_mul⟩

theorem of_sheaf_lem_25 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}}
    (hT : T.AuxNs91) {M N : T.scheme.IdealSheafData}
    (hsplit : AuxNs6137 T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : AuxNs4161 T.aux_sym_535 N μ T.boundary)
    (h_step_26621 : ∀ i ≤ s.length, ∀ x : ↥(s.auxDef_136 i), aux_sym_9990 (s.ideal i) x ≤ (μ : ℕ∞)) :
    (AuxNs3839.aux_decl_829 s).toAuxStruct155.AuxNs5738 T.aux_sym_535 T.ideal T.mult
      T.boundary := by
  have aux_sym_6294 := (AuxNs3839.aux_decl_829 s).of_scheme_sheaf_lem_259
  refine ⟨?_, ?_, aux_sym_6294.aux_sym_4760, aux_sym_6294.aux_sym_2162⟩
  · intro i hi
    have hi' : i < s.length := hi
    obtain ⟨aux_sym_5701, h_step_14542⟩ := ((sheaf_comap_lt_lem_2 hG hT hsplit hμ s h_step_26621 i (le_of_lt hi')).2 hi').2.2
    exact ⟨aux_sym_5701, h_step_14542.trans (comap_eq_of_sheaf_lem_24 s T.ideal T.mult i)⟩
  · intro i hi
    have hi' : i < s.length := hi
    have hsub := ((sheaf_comap_lt_lem_2 hG hT hsplit hμ s h_step_26621 i (le_of_lt hi')).2 hi').2.1
    intro x hx
    have h1 : (T.mult : ℕ∞) ≤ aux_sym_9990 (AuxNs4161.sheafComapDef_9 s T.ideal T.mult i) x :=
      (iff_of_sheaf_lem_16 _ _ _).1 (hsub hx)
    have he : aux_sym_9990 (AuxNs4161.sheafComapDef_9 s T.ideal T.mult i) x
        = aux_sym_9990 (((AuxNs3839.aux_decl_829 s).toAuxStruct155).schemeSheafComapDef_4 T.ideal T.mult i) x :=
      congrArg (fun J : (s.auxDef_136 i).IdealSheafData => aux_sym_9990 J x)
        (eq_of_sheaf_lem_62 s T.ideal T.mult i)
    exact (iff_of_sheaf_lem_16 _ _ _).2 (he ▸ h1)

theorem of_sheaf_lem_7 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    {M N : T.scheme.IdealSheafData} (hsplit : AuxNs6137 T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : AuxNs4161 T.aux_sym_535 N μ T.boundary)
    (h_step_26621 : ∀ i ≤ s.length, ∀ x : ↥(s.auxDef_136 i), aux_sym_9990 (s.ideal i) x ≤ (μ : ℕ∞))
    (h_step_35614 : ∀ i < s.length,
      AuxNs1066 (s.auxDef_136 i) (s.schemeDef_142 i) (s.ideal i) μ (s.iUnionDef_4 i) (s.center i))
    (i : ℕ) (hi : i < s.length) :
    AuxNs3813 (s.auxDef_136 i) (s.schemeDef_142 i) (AuxNs4161.sheafComapDef_9 s T.ideal T.mult i) T.mult
      (s.iUnionDef_4 i) (s.center i) := by
  have aux_sym_2720 := (sheaf_comap_lt_lem_2 hG hT hsplit hμ s h_step_26621 i (le_of_lt hi)).1
  have h_step_26113 : (↑(AuxNs4161.sheafComapDef_7 s M T.mult i).support : Set ↥(s.auxDef_136 i)) ⊆
      s.iUnionDef_4 i := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (aux_sym_2720.i_union_fld_2 hx)
    exact (AuxNs4161.aux_iff_lem_1651 s i x).2 ⟨D, hD, hxD⟩
  exact AuxNs3813.ctorSchemeSheaf_2 (AuxNs4161.sheafComapDef_7 s M T.mult i) (s.ideal i) μ aux_sym_2720.eq_mul
    h_step_26113 hμ (s.fld_1330 i hi) (h_step_35614 i hi)

theorem eq_of_sheaf_lem_28 (hG : AuxNs4678.{u})
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) {M N : T.scheme.IdealSheafData}
    (hsplit : AuxNs6137 T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : AuxNs4161 T.aux_sym_535 N μ T.boundary)
    (h_step_26621 : ∀ i ≤ s.length, ∀ x : ↥(s.auxDef_136 i), aux_sym_9990 (s.ideal i) x ≤ (μ : ℕ∞))
    (hTop : (T.subst (s.auxDef_136 s.length) (s.schemeDef_142 s.length)
      (AuxNs4161.sheafComapDef_9 s T.ideal T.mult s.length) (s.boundary s.length)).AuxNs91) :
    sheafListDef_9 (s.boundary s.length)
        (AuxNs4161.sheafComapDef_9 s T.ideal T.mult s.length) = s.ideal s.length ∧
      sheafListDef_10 (s.boundary s.length)
        (AuxNs4161.sheafComapDef_9 s T.ideal T.mult s.length) =
          AuxNs4161.sheafComapDef_7 s M T.mult s.length := by
  have h_step_42239 := (sheaf_comap_lt_lem_2 hG hT hsplit hμ s h_step_26621 s.length le_rfl).1
  exact ⟨hG.eq_of_sheaf_lem_54 _ hTop _ _ h_step_42239, hG.eq_of_sheaf_lem_49 _ hTop _ _ h_step_42239⟩

theorem lt_of_scheme_sheaf_lem_8 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {N : X.IdealSheafData} {μ : ℕ}
    {E : List X.IdealSheafData} (s : AuxNs4161 p N μ E)
    (h_step_26621 : ∀ i ≤ s.length, ∀ x : ↥(s.auxDef_136 i), aux_sym_9990 (s.ideal i) x ≤ (μ : ℕ∞))
    (hempty : aux_sym_2398 (s.ideal s.length) μ = ∅) (hμ : 1 ≤ μ) :
    sheafDef_11 (s.ideal s.length) < μ :=
  lt_of_sheaf_lem_3 (s.ideal s.length) (h_step_26621 s.length le_rfl) hμ hempty

end h_step_38842

section h_step_24432

private theorem aux_le_lem_1180 {a : ℕ∞} {m s : ℕ}
    (h : (m : ℕ∞) ≤ a + (s : ℕ∞)) : ((m - s : ℕ) : ℕ∞) ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | aux_sym_8036
  · exact le_top
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp aux_sym_8036
    have h' : m ≤ n + s := by exact_mod_cast h
    have h'' : m - s ≤ n := by omega
    exact_mod_cast h''

theorem sheaf_comap_eq_of_scheme_lem (h_step_21739 : AuxNs4678.{u}) (T : AuxNs6492.{u})
    (hT : T.AuxNs91) (Z : T.scheme.IdealSheafData)
    (h_step_12129 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.aux_sym_535))
    (h_step_52795 : AuxNs3933 T.aux_sym_535 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : AuxNs5124 π Z)
    (aux_sym_5701 Mon aux_sym_7833 : T.scheme.IdealSheafData) (m aux_sym_5901 : ℕ)
    (hsplit : AuxNs6137 T.boundary aux_sym_5701 Mon aux_sym_7833)
    (h_step_50309 : (↑Z.support : Set ↥T.scheme) ⊆ aux_sym_2398 aux_sym_5701 m)
    (h_step_15717 : ∀ x ∈ Z.support, aux_sym_9990 aux_sym_7833 x = (aux_sym_5901 : ℕ∞))
    (B' : X'.IdealSheafData) (h_step_39388 : schemeSheafComapDef_21 π Z ^ m * B' = aux_sym_5701.comap π)
    (A' : X'.IdealSheafData) (h_step_866 : schemeSheafComapDef_21 π Z ^ aux_sym_5901 * A' = aux_sym_7833.comap π) :
    ∃ C : X'.IdealSheafData,
      schemeSheafComapDef_21 π Z ^ m * C = Mon.comap π * schemeSheafComapDef_21 π Z ^ aux_sym_5901 := by
  rcases Nat.lt_or_ge aux_sym_5901 m with hms | hms
  · have := hT.charZero
    have := hT.smooth
    have : AlgebraicGeometry.IsNoetherian T.scheme := hT.aux_lem_606
    have : AlgebraicGeometry.IsNoetherian X' := of_scheme_sheaf_lem_34 hbl
    have hsub : (↑Z.support : Set ↥T.scheme) ⊆ aux_sym_2398 Mon (m - aux_sym_5901) := by
      intro x hx
      refine (iff_of_sheaf_lem_16 Mon (m - aux_sym_5901) x).2 ?_
      have h1 : (m : ℕ∞) ≤ aux_sym_9990 aux_sym_5701 x := (iff_of_sheaf_lem_16 aux_sym_5701 m x).1 (h_step_50309 hx)
      rw [hsplit.eq_of_scheme_sheaf_lem_7 T.aux_sym_535 x, h_step_15717 x hx] at h1
      exact aux_le_lem_1180 h1
    have hle : Mon ≤ Z ^ (m - aux_sym_5901) :=
      le_of_scheme_sheaf_lem_56 T.aux_sym_535 Z Mon T.boundary h_step_52795 (m - aux_sym_5901) hsub
    obtain ⟨C, hC, -⟩ := sheaf_comap_eq_lem_2 π Z Mon (m - aux_sym_5901) hbl hle
    refine ⟨C, ?_⟩
    have h_step_47482 : m - aux_sym_5901 + aux_sym_5901 = m := Nat.sub_add_cancel hms.le
    calc schemeSheafComapDef_21 π Z ^ m * C
        = schemeSheafComapDef_21 π Z ^ (m - aux_sym_5901) * schemeSheafComapDef_21 π Z ^ aux_sym_5901 * C := by
          rw [← pow_add, h_step_47482]
      _ = schemeSheafComapDef_21 π Z ^ (m - aux_sym_5901) * C * schemeSheafComapDef_21 π Z ^ aux_sym_5901 := by
          simp only [mul_comm, mul_left_comm]
      _ = Mon.comap π * schemeSheafComapDef_21 π Z ^ aux_sym_5901 := by rw [hC]
  · refine ⟨Mon.comap π * schemeSheafComapDef_21 π Z ^ (aux_sym_5901 - m), ?_⟩
    have aux_sym_5406 : schemeSheafComapDef_21 π Z ^ m * schemeSheafComapDef_21 π Z ^ (aux_sym_5901 - m)
        = schemeSheafComapDef_21 π Z ^ aux_sym_5901 := by
      rw [← pow_add, Nat.add_sub_cancel' hms]
    calc schemeSheafComapDef_21 π Z ^ m * (Mon.comap π * schemeSheafComapDef_21 π Z ^ (aux_sym_5901 - m))
        = Mon.comap π * (schemeSheafComapDef_21 π Z ^ m * schemeSheafComapDef_21 π Z ^ (aux_sym_5901 - m)) := by
          simp only [mul_assoc, mul_comm]
      _ = Mon.comap π * schemeSheafComapDef_21 π Z ^ aux_sym_5901 := by rw [aux_sym_5406]

private theorem iff_of_scheme_lem_11 {Y : Scheme.{u}} (S : TopologicalSpace.Closeds ↥Y)
    (x : ↥Y) : x ∈ S.compl ↔ x ∉ S := Iff.rfl

private theorem comap_eq_of_scheme_sheaf_lem_143 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.Opens) (h : ∀ x : ↥Y, x ∈ U → x ∉ (↑I.support : Set ↥Y)) : I.comap U.ι = 1 := by
  rw [Scheme.IdealSheafData.one_eq_top]
  exact comap_eq_of_scheme_sheaf_lem_177 U.ι I (fun y => h y.1 y.2)

private theorem comap_eq_of_scheme_sheaf_lem_178 {Y : Scheme.{u}} (U : Y.Opens) (I : Y.IdealSheafData)
    (x : ↥Y) (hx : x ∈ U) : aux_sym_9990 (I.comap U.ι) ⟨x, hx⟩ = aux_sym_9990 I x := by
  have h := comap_eq_of_scheme_sheaf_lem_133 U.ι I ⟨x, hx⟩
  simpa using h

private theorem sheaf_list_eq_of_scheme_lem_3 {A B : Scheme.{u}} (f : A ⟶ B) :
    ∀ L : List B.IdealSheafData,
      (L.prod).comap f = (L.map (fun D : B.IdealSheafData => D.comap f)).prod := by
  intro L
  induction L with
  | nil =>
      rw [List.prod_nil, List.map_nil, List.prod_nil]
      exact sheaf_comap_eq_of_scheme_lem_3 f
  | cons D L ih =>
      rw [List.prod_cons, Scheme.IdealSheafData.aux_sym_10190, ih, List.map_cons, List.prod_cons]

private theorem sheaf_list_eq_of_scheme_lem_9 {A B : Scheme.{u}} (f : A ⟶ B)
    (E : List B.IdealSheafData) {y : A.IdealSheafData}
    (hy : y ∈ Submonoid.closure ((fun D : B.IdealSheafData => D.comap f) '' {D | D ∈ E})) :
    ∃ L : List B.IdealSheafData, (∀ D ∈ L, D ∈ E) ∧
      y = (L.map (fun D : B.IdealSheafData => D.comap f)).prod := by
  induction hy using Submonoid.closure_induction with
  | mem a ha =>
      obtain ⟨D, hD, rfl⟩ := ha
      refine ⟨[D], ?_, ?_⟩
      · intro D' hD'
        rw [List.mem_singleton.1 hD']
        exact hD
      · simp
  | one => exact ⟨[], by simp, by simp⟩
  | mul a b _ _ iha ihb =>
      obtain ⟨L1, h1, e1⟩ := iha
      obtain ⟨L2, h2, e2⟩ := ihb
      refine ⟨L1 ++ L2, ?_, ?_⟩
      · intro D hD
        rcases List.mem_append.1 hD with h | h
        · exact h1 D h
        · exact h2 D h
      · rw [e1, e2, List.map_append, List.prod_append]

private theorem aux_lem_22279 {α : Type u} [TopologicalSpace α] {S O : Set α}
    (hS : IsIrreducible S) (hO : IsOpen O) (aux_sym_8036 : (S ∩ O).Nonempty) :
    IsIrreducible (S ∩ O) := by
  refine ⟨aux_sym_8036, ?_⟩
  intro u v hu aux_sym_6589 aux_sym_10045 aux_sym_4750
  obtain ⟨a, ha, hau⟩ := aux_sym_10045
  obtain ⟨b, hb, hbv⟩ := aux_sym_4750
  obtain ⟨c, h_step_13127, hc⟩ :=
    hS.2 (u ∩ O) (v ∩ O) (hu.inter hO) (aux_sym_6589.inter hO) ⟨a, ha.1, hau, ha.2⟩ ⟨b, hb.1, hbv, hb.2⟩
  exact ⟨c, ⟨h_step_13127, hc.1.2⟩, hc.1.1, hc.2.1⟩

private theorem eq_of_scheme_lem_449 (X : Scheme.{u}) {S : Set ↥X}
    (hS : IsIrreducible S) : ∃ η : ↥X, closure ({η} : Set ↥X) = closure S := by
  obtain ⟨η, hη⟩ := QuasiSober.sober hS.closure isClosed_closure
  exact ⟨η, hη⟩

private theorem aux_mem_lem_1968 {α : Type u} [TopologicalSpace α] {S : Set α}
    {η : α} (hη : closure ({η} : Set α) = closure S) {O : Set α} (hO : IsOpen O)
    (aux_sym_8036 : (S ∩ O).Nonempty) : η ∈ O := by
  by_contra hx
  have h1 : closure ({η} : Set α) ⊆ Oᶜ :=
    closure_minimal (Set.singleton_subset_iff.2 hx) hO.isClosed_compl
  rw [hη] at h1
  obtain ⟨a, haS, h_step_15612⟩ := aux_sym_8036
  exact (h1 (subset_closure haS)) h_step_15612

private theorem aux_subset_lem_106 {α : Type u} [TopologicalSpace α]
    {S : Set α} {η : α} (hη : closure ({η} : Set α) = closure S) {F : Set α} (hF : IsClosed F)
    (hmem : η ∈ F) : S ⊆ F := by
  have h1 : closure ({η} : Set α) ⊆ F := closure_minimal (Set.singleton_subset_iff.2 hmem) hF
  rw [hη] at h1
  exact fun a ha => h1 (subset_closure ha)

private theorem scheme_lem_109 (k : Type u) [Field k] :
    AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) := by
  rw [AlgebraicGeometry.isNoetherian_Spec]
  infer_instance

private theorem of_sheaf_lem_12 (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (Z : T.scheme.IdealSheafData)
    (aux_sym_4595 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.aux_sym_535)) :
    AlgebraicGeometry.IsNoetherian Z.subscheme := by
  have := aux_sym_4595
  have := hT.fld_16
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) :=
    scheme_lem_109 T.base
  have : AlgebraicGeometry.LocallyOfFiniteType (Z.subschemeι ≫ T.aux_sym_535) := inferInstance
  have : AlgebraicGeometry.QuasiCompact (Z.subschemeι ≫ T.aux_sym_535) := inferInstance
  exact of_scheme_lem_429 (Z.subschemeι ≫ T.aux_sym_535)

private theorem mem_of_sheaf_lem_8 (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (Z : T.scheme.IdealSheafData)
    (aux_sym_4595 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.aux_sym_535))
    (y : ↥T.scheme) (hy : y ∈ (↑Z.support : Set ↥T.scheme)) :
    ∃ V : T.scheme.Opens, y ∈ V ∧
      IsIrreducible ((↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme)) := by
  have := hT.charZero
  have := hT.smooth
  have : AlgebraicGeometry.IsNoetherian Z.subscheme := of_sheaf_lem_12 T hT Z aux_sym_4595
  have : TopologicalSpace.NoetherianSpace ↥Z.subscheme := inferInstance
  have h_step_13798 : Topology.IsClosedEmbedding (⇑(Z.subschemeι).base) :=
    AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding Z.subschemeι
  have hrange : Set.range (⇑(Z.subschemeι).base) = (↑Z.support : Set ↥T.scheme) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  obtain ⟨y', hy'⟩ : ∃ y' : ↥Z.subscheme, (Z.subschemeι).base y' = y := by
    have h1 : y ∈ Set.range (⇑(Z.subschemeι).base) := by rw [hrange]; exact hy
    exact h1
  have hfin : (irreducibleComponents ↥Z.subscheme).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hC₁ : irreducibleComponent y' ∈ irreducibleComponents ↥Z.subscheme :=
    irreducibleComponent_mem_irreducibleComponents y'
  have h_step_26387 : y' ∈ irreducibleComponent y' := mem_irreducibleComponent
  have h_step_49452 : IsClosed
      (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
        C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C) := by
    refine Set.Finite.isClosed_biUnion (hfin.subset (fun C hC => hC.1)) ?_
    intro C hC
    exact h_step_13798.isClosedMap _ (isClosed_of_mem_irreducibleComponents C hC.1)
  have hyR : y ∉ (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
      C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C) := by
    intro hmem
    obtain ⟨C, hC, h_step_32025⟩ := Set.mem_iUnion₂.1 hmem
    obtain ⟨c, h_step_43568, h_step_12045⟩ := h_step_32025
    have h_step_52055 : c = y' := h_step_13798.injective (by rw [h_step_12045, hy'])
    have hdisj := aux_lem_20295 T.base Z.subscheme (Z.subschemeι ≫ T.aux_sym_535) aux_sym_4595
      C hC.1 (irreducibleComponent y') hC₁ hC.2
    exact (Set.disjoint_left.mp hdisj (h_step_52055 ▸ h_step_43568)) h_step_26387
  have h_step_52900 : (↑Z.support : Set ↥T.scheme) ∩
        (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
          C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ
      = ((⇑(Z.subschemeι).base) '' (irreducibleComponent y')) ∩
        (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
          C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro a ⟨haS, h_step_19706⟩
      rw [← hrange] at haS
      obtain ⟨c, rfl⟩ := haS
      refine ⟨⟨c, ?_, rfl⟩, h_step_19706⟩
      by_contra hcc
      have aux_sym_8036 : irreducibleComponent c ≠ irreducibleComponent y' := by
        intro h_step_12015
        exact hcc (h_step_12015 ▸ mem_irreducibleComponent)
      exact h_step_19706 (Set.mem_iUnion₂.2 ⟨irreducibleComponent c,
        ⟨irreducibleComponent_mem_irreducibleComponents c, aux_sym_8036⟩,
        ⟨c, mem_irreducibleComponent, rfl⟩⟩)
    · rintro a ⟨h_step_38161, h_step_19706⟩
      refine ⟨?_, h_step_19706⟩
      rw [← hrange]
      exact Set.image_subset_range _ _ h_step_38161
  have h_step_26588 : IsIrreducible ((↑Z.support : Set ↥T.scheme) ∩
      (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
        C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ) := by
    rw [h_step_52900]
    exact aux_lem_22279
      (isIrreducible_irreducibleComponent.image _ h_step_13798.continuous.continuousOn)
      h_step_49452.isOpen_compl ⟨y, ⟨y', h_step_26387, hy'⟩, hyR⟩
  exact ⟨⟨_, h_step_49452.isOpen_compl⟩, hyR, h_step_26588⟩

private theorem list_comap_of_scheme_lem_3 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u})
    (hT : T.AuxNs91) (Z : T.scheme.IdealSheafData)
    (aux_sym_4595 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.aux_sym_535))
    (h_step_52795 : AuxNs3933 T.aux_sym_535 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : AuxNs5124 π Z)
    (Mon : T.scheme.IdealSheafData) (h_step_46071 : AuxNs6090 T.boundary Mon) :
    AuxNs6090 (List.map (schemeSheafDef_9 π Z) T.boundary ++ [schemeSheafComapDef_21 π Z])
      (Mon.comap π) := by
  have h_step_45339 : schemeSheafComapDef_21 π Z ∈
      List.map (schemeSheafDef_9 π Z) T.boundary ++ [schemeSheafComapDef_21 π Z] := by simp
  have h_step_51940 : ∀ D₀ ∈ T.boundary, schemeSheafDef_9 π Z D₀ ∈
      List.map (schemeSheafDef_9 π Z) T.boundary ++ [schemeSheafComapDef_21 π Z] := by
    intro D₀ h_step_19176
    exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, h_step_19176, rfl⟩)
  have hfac : ∀ D₀ ∈ T.boundary, ∀ x' : ↥X',
      ∃ (U : X'.Opens) (ε : ℕ), x' ∈ U ∧
        (D₀.comap π).comap U.ι =
          (schemeSheafDef_9 π Z D₀).comap U.ι * (schemeSheafComapDef_21 π Z).comap U.ι ^ ε := by
    intro D₀ h_step_19176 x'
    obtain ⟨U, ε, hxU, _, _, h_step_12015⟩ :=
      hG.fld_1983.fld_1704 T hT Z aux_sym_4595 h_step_52795 X' π hbl D₀ h_step_19176 x'
    exact ⟨U, ε, hxU, h_step_12015⟩
  have h_step_90 : ∀ D₀ ∈ T.boundary,
      AuxNs6090 (List.map (schemeSheafDef_9 π Z) T.boundary ++ [schemeSheafComapDef_21 π Z])
        (D₀.comap π) := fun D₀ h_step_19176 =>
    of_scheme_sheaf_lem_314 _ _ _ _ (h_step_51940 D₀ h_step_19176) h_step_45339 (hfac D₀ h_step_19176)
  refine of_scheme_sheaf_lem_105 ?_ (h_step_46071.aux_decl_549 π)
  intro D hD
  obtain ⟨D₀, h_step_19176, rfl⟩ := List.mem_map.1 hD
  exact h_step_90 D₀ h_step_19176

private theorem sheaf_submonoid_eq_of_scheme_lem (hG : AuxNs4678.{u}) (T : AuxNs6492.{u})
    (hT : T.AuxNs91) (Z : T.scheme.IdealSheafData)
    (aux_sym_4595 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.aux_sym_535))
    (h_step_52795 : AuxNs3933 T.aux_sym_535 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : AuxNs5124 π Z)
    (x' : ↥X') (z : ↥T.scheme)
    (aux_sym_10234 : ∀ D ∈ T.boundary,
      (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
      z ∈ D.support)
    (h_step_18726 : ∀ D ∈ T.boundary,
      ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
      z ∉ D.support) :
    ∀ L : List T.scheme.IdealSheafData, (∀ D ∈ L, D ∈ T.boundary) →
      ∃ (U : X'.Opens) (m : U.toScheme.IdealSheafData) (s : ℕ), x' ∈ U ∧
        m ∈ Submonoid.closure ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (schemeSheafDef_9 π Z) T.boundary}) ∧
        ((L.prod).comap π).comap U.ι = m * ((schemeSheafComapDef_21 π Z).comap U.ι) ^ s ∧
        aux_sym_9990 (L.prod) z = (s : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  intro L
  induction L with
  | nil =>
      intro _
      refine ⟨⊤, 1, 0, trivial, one_mem _, ?_, ?_⟩
      · rw [List.prod_nil, sheaf_comap_eq_of_scheme_lem_3, sheaf_comap_eq_of_scheme_lem_3, pow_zero, mul_one]
      · rw [List.prod_nil, Scheme.IdealSheafData.one_eq_top, sheaf_eq_zero_lem]
        simp
  | cons D L ih =>
      intro aux_sym_3246
      have hD : D ∈ T.boundary := aux_sym_3246 D List.mem_cons_self
      obtain ⟨U₁, m₁, s₁, hx1, hm1, heq1, h_step_3624⟩ :=
        ih (fun D' hD' => aux_sym_3246 D' (List.mem_cons_of_mem _ hD'))
      obtain ⟨U₂, ε, hx2, h_step_39562, h_step_21890, heq2⟩ :=
        hG.fld_1983.fld_1704 T hT Z aux_sym_4595 h_step_52795 X' π hbl D hD x'
      have h_step_22825 : (D.comap π).comap (U₁ ⊓ U₂).ι
          = (schemeSheafDef_9 π Z D).comap (U₁ ⊓ U₂).ι
            * ((schemeSheafComapDef_21 π Z).comap (U₁ ⊓ U₂).ι) ^ ε := by
        have h : ((D.comap π).comap U₂.ι).comap
              (X'.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
            = ((schemeSheafDef_9 π Z D).comap U₂.ι
              * ((schemeSheafComapDef_21 π Z).comap U₂.ι) ^ ε).comap
                (X'.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) := by
          rw [heq2]
        simp only [Scheme.IdealSheafData.aux_sym_10190, Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2,
          comap_eq_of_scheme_sheaf_lem_57] at h
        exact h
      have h_step_5667 : ((L.prod).comap π).comap (U₁ ⊓ U₂).ι
          = (m₁.comap (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)))
            * ((schemeSheafComapDef_21 π Z).comap (U₁ ⊓ U₂).ι) ^ s₁ := by
        have h : (((L.prod).comap π).comap U₁.ι).comap
              (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
            = (m₁ * ((schemeSheafComapDef_21 π Z).comap U₁.ι) ^ s₁).comap
                (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) := by
          rw [heq1]
        simp only [Scheme.IdealSheafData.aux_sym_10190, Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2,
          comap_eq_of_scheme_sheaf_lem_57] at h
        exact h
      have h_step_11850 : aux_sym_9990 D z = (ε : ℕ∞) := by
        rcases h_step_39562 with h0 | h1
        · have h_step_54481 : ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
              (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme)
                ⊆ (↑D.support : Set ↥T.scheme)) := by
            intro hex
            have h_step_48525 : ε = 1 := h_step_21890.2 hex
            rw [h0] at h_step_48525
            simp at h_step_48525
          have h_step_45960 := h_step_18726 D hD h_step_54481
          rw [h0, (iff_of_sheaf_lem_6 D z).2 h_step_45960]
          simp
        · have h_step_9658 := aux_sym_10234 D hD (h_step_21890.1 h1)
          rw [h1, SchemeSheafNs8.aux_sym_8383 T hT D hD z h_step_9658]
          simp
      refine ⟨U₁ ⊓ U₂, (schemeSheafDef_9 π Z D).comap (U₁ ⊓ U₂).ι
        * (m₁.comap (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))), ε + s₁, ⟨hx1, hx2⟩, ?_, ?_, ?_⟩
      · refine mul_mem (Submonoid.subset_closure ⟨schemeSheafDef_9 π Z D, ?_, rfl⟩) ?_
        · exact List.mem_map.2 ⟨D, hD, rfl⟩
        · exact sheaf_submonoid_mem_of_scheme_lem_2
            (E := List.map (schemeSheafDef_9 π Z) T.boundary) inf_le_left m₁ hm1
      · rw [List.prod_cons, Scheme.IdealSheafData.aux_sym_10190, Scheme.IdealSheafData.aux_sym_10190,
          h_step_22825, h_step_5667, pow_add, mul_mul_mul_comm]
      · rw [List.prod_cons, eq_of_scheme_sheaf_lem_206 T.base T.aux_sym_535 D L.prod z, h_step_11850, h_step_3624,
          Nat.cast_add]

theorem list_of_scheme_sheaf_lem (hG : AuxNs4678.{u}) (T : AuxNs6492.{u})
    (hT : T.AuxNs91) (Z : T.scheme.IdealSheafData)
    (aux_sym_4595 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.aux_sym_535))
    (h_step_52795 : AuxNs3933 T.aux_sym_535 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : AuxNs5124 π Z)
    (Mon : T.scheme.IdealSheafData) (h_step_46071 : AuxNs6090 T.boundary Mon)
    (d : ℕ) (hd : Mon ≤ Z ^ d)
    (C : X'.IdealSheafData) (hC : schemeSheafComapDef_21 π Z ^ d * C = Mon.comap π) :
    AuxNs6090 (List.map (schemeSheafDef_9 π Z) T.boundary ++ [schemeSheafComapDef_21 π Z]) C := by
  have := hT.charZero
  have := hT.smooth
  have h_step_20001 : AuxNs5008 (schemeSheafComapDef_21 π Z) := of_scheme_sheaf_lem_269 hbl
  have h_step_45339 : schemeSheafComapDef_21 π Z ∈
      List.map (schemeSheafDef_9 π Z) T.boundary ++ [schemeSheafComapDef_21 π Z] := by simp
  have h_step_50688 := list_comap_of_scheme_lem_3 hG T hT Z aux_sym_4595 h_step_52795 X' π hbl Mon h_step_46071
  have h_step_18700 : ∀ U : X'.Opens,
      ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (schemeSheafDef_9 π Z) T.boundary})
        ⊆ ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (schemeSheafDef_9 π Z) T.boundary ++ [schemeSheafComapDef_21 π Z]}) := by
    intro U
    exact Set.image_mono (fun D hD => List.mem_append_left _ hD)
  rw [sheaf_submonoid_iff_of_list_lem_2]
  intro x'
  by_cases h_step_45099 : x' ∈ (schemeSheafComapDef_21 π Z).support
  · have h_step_38787 : (π.base x') ∈ (↑Z.support : Set ↥T.scheme) := by
      have h0 : (↑(schemeSheafComapDef_21 π Z).support : Set ↥X')
          = ⇑π.base ⁻¹' (↑Z.support : Set ↥T.scheme) := by
        rw [comap_eq_of_scheme_sheaf_lem_77, comap_eq_of_scheme_sheaf_lem_141]
      have h1 : x' ∈ (↑(schemeSheafComapDef_21 π Z).support : Set ↥X') := h_step_45099
      rw [h0] at h1
      exact h1
    obtain ⟨V₀, h_step_32542, h_step_38054⟩ :=
      mem_of_sheaf_lem_8 T hT Z aux_sym_4595 (π.base x') h_step_38787
    obtain ⟨W, h_step_4077, h_step_676⟩ :=
      (sheaf_submonoid_iff_of_list_lem_2 T.boundary Mon).1 h_step_46071 (π.base x')
    obtain ⟨L, h_step_30852, h_step_5667⟩ := sheaf_list_eq_of_scheme_lem_9 W.ι T.boundary h_step_676
    have h_step_34266 : Mon.comap W.ι = (L.prod).comap W.ι := by
      rw [sheaf_list_eq_of_scheme_lem_3 W.ι L]
      exact h_step_5667
    have h_step_1350 : π.base x' ∈ ((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
        ∩ (↑W : Set ↥T.scheme) := ⟨⟨h_step_38787, h_step_32542⟩, h_step_4077⟩
    have hirr : IsIrreducible (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
        ∩ (↑W : Set ↥T.scheme)) := aux_lem_22279 h_step_38054 W.2 ⟨_, h_step_1350⟩
    obtain ⟨η, hη⟩ := eq_of_scheme_lem_449 T.scheme hirr
    have h_step_569 : η ∈ (↑Z.support : Set ↥T.scheme) := by
      have h1 : closure (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
          ∩ (↑W : Set ↥T.scheme)) ⊆ (↑Z.support : Set ↥T.scheme) :=
        closure_minimal (fun a ha => ha.1.1) (Z.support).2
      have h2 : η ∈ closure (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
          ∩ (↑W : Set ↥T.scheme)) := by
        rw [← hη]
        exact subset_closure rfl
      exact h1 h2
    have h_step_980 : η ∈ W := aux_mem_lem_1968 hη W.2 ⟨_, h_step_1350, h_step_4077⟩
    have aux_sym_10234 : ∀ D ∈ T.boundary, (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
        η ∈ D.support := by
      rintro D hD ⟨V, hyV, hsub⟩
      have h_step_24977 : η ∈ V := aux_mem_lem_1968 hη V.2 ⟨_, h_step_1350, hyV⟩
      exact hsub ⟨h_step_569, h_step_24977⟩
    have h_step_18726 : ∀ D ∈ T.boundary, ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
        η ∉ D.support := by
      intro D _ hnot hmem
      refine hnot ⟨V₀ ⊓ W, ⟨h_step_32542, h_step_4077⟩, ?_⟩
      have hsub := aux_subset_lem_106 hη (D.support).2 hmem
      intro a ha
      have aux_sym_4153 : a ∈ (↑Z.support : Set ↥T.scheme) := ha.1
      have aux_sym_2090 : a ∈ (↑(V₀ ⊓ W) : Set ↥T.scheme) := ha.2
      rw [TopologicalSpace.Opens.coe_inf] at aux_sym_2090
      exact hsub ⟨⟨aux_sym_4153, aux_sym_2090.1⟩, aux_sym_2090.2⟩
    obtain ⟨U₂, m, s, hx2, h_step_20993, h_step_21540, h_step_27976⟩ :=
      sheaf_submonoid_eq_of_scheme_lem hG T hT Z aux_sym_4595 h_step_52795 X' π hbl x' η aux_sym_10234 h_step_18726 L h_step_30852
    have h_step_14190 : ((d : ℕ) : ℕ∞) ≤ aux_sym_9990 Mon η := by
      have h1 : η ∈ aux_sym_2398 Z 1 := (iff_of_sheaf_lem_5 Z η).2 h_step_569
      have h2 : η ∈ aux_sym_2398 (Z ^ d) (d * 1) := subset_of_sheaf_lem_4 Z d 1 h1
      rw [mul_one] at h2
      have h3 : ((d : ℕ) : ℕ∞) ≤ aux_sym_9990 (Z ^ d) η := (iff_of_sheaf_lem_16 _ _ _).1 h2
      exact le_trans h3 (le_of_sheaf_lem_17 hd η)
    have h_step_19669 : aux_sym_9990 Mon η = aux_sym_9990 (L.prod) η := by
      rw [← comap_eq_of_scheme_sheaf_lem_178 W Mon η h_step_980, ← comap_eq_of_scheme_sheaf_lem_178 W (L.prod) η h_step_980, h_step_34266]
    have hds : d ≤ s := by
      rw [h_step_19669, h_step_27976] at h_step_14190
      exact_mod_cast h_step_14190
    refine ⟨U₂ ⊓ π ⁻¹ᵁ W, ⟨hx2, h_step_4077⟩, ?_⟩
    have h_step_2030 : ∀ J : T.scheme.IdealSheafData,
        (J.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          = (J.comap W.ι).comap (π.resLE W (U₂ ⊓ π ⁻¹ᵁ W) inf_le_right) := by
      intro J
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Scheme.Hom.resLE_comp_ι]
    have h_step_7670 : (Mon.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
        = ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by
      rw [h_step_2030 Mon, h_step_2030 (L.prod), h_step_34266]
    have h_step_34820 : ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
        = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
          * ((schemeSheafComapDef_21 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ s := by
      have h : (((L.prod).comap π).comap U₂.ι).comap
            (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂))
          = (m * ((schemeSheafComapDef_21 π Z).comap U₂.ι) ^ s).comap
              (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)) := by
        rw [h_step_21540]
      simp only [Scheme.IdealSheafData.aux_sym_10190, Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2,
        comap_eq_of_scheme_sheaf_lem_57] at h
      exact h
    have hm' : (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂))) ∈
        Submonoid.closure ((fun D : X'.IdealSheafData => D.comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ''
          {D | D ∈ List.map (schemeSheafDef_9 π Z) T.boundary}) :=
      sheaf_submonoid_mem_of_scheme_lem_2 (E := List.map (schemeSheafDef_9 π Z) T.boundary)
        inf_le_left m h_step_20993
    have aux_sym_4200 : d + (s - d) = s := Nat.add_sub_cancel' hds
    have h_step_10181 : ((schemeSheafComapDef_21 π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          * (C.comap (U₂ ⊓ π ⁻¹ᵁ W).ι)
        = ((schemeSheafComapDef_21 π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
            * ((schemeSheafComapDef_21 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
      calc ((schemeSheafComapDef_21 π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
              * (C.comap (U₂ ⊓ π ⁻¹ᵁ W).ι)
          = (((schemeSheafComapDef_21 π Z) ^ d) * C).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by
            rw [Scheme.IdealSheafData.aux_sym_10190]
        _ = (Mon.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by rw [hC]
        _ = ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := h_step_7670
        _ = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
              * ((schemeSheafComapDef_21 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ s := h_step_34820
        _ = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
              * ((schemeSheafComapDef_21 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (d + (s - d)) := by
            rw [aux_sym_4200]
        _ = ((schemeSheafComapDef_21 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ d
              * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
                * ((schemeSheafComapDef_21 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
            rw [pow_add]
            exact mul_left_comm _ _ _
        _ = ((schemeSheafComapDef_21 π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
              * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
                * ((schemeSheafComapDef_21 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
            rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2]
    have h_step_44749 := (h_step_20001.pow d).eq_of_sheaf_comap_lem_5 (U₂ ⊓ π ⁻¹ᵁ W) h_step_10181
    rw [h_step_44749]
    have h_step_31513 : (schemeSheafComapDef_21 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι ∈
        ((fun D : X'.IdealSheafData => D.comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ''
          {D | D ∈ List.map (schemeSheafDef_9 π Z) T.boundary ++ [schemeSheafComapDef_21 π Z]}) :=
      ⟨schemeSheafComapDef_21 π Z, h_step_45339, rfl⟩
    refine mul_mem (Submonoid.closure_mono (h_step_18700 (U₂ ⊓ π ⁻¹ᵁ W)) hm') ?_
    exact pow_mem (Submonoid.subset_closure h_step_31513) (s - d)
  · obtain ⟨U₀, hx0, h_step_55783⟩ :=
      (sheaf_submonoid_iff_of_list_lem_2 _ _).1 h_step_50688 x'
    have h_step_37504 : x' ∈ (schemeSheafComapDef_21 π Z).support.compl :=
      (iff_of_scheme_lem_11 _ _).2 h_step_45099
    refine ⟨U₀ ⊓ (schemeSheafComapDef_21 π Z).support.compl, ⟨hx0, h_step_37504⟩, ?_⟩
    have aux_sym_4735 : (schemeSheafComapDef_21 π Z).comap (U₀ ⊓ (schemeSheafComapDef_21 π Z).support.compl).ι = 1 := by
      refine comap_eq_of_scheme_sheaf_lem_143 _ _ ?_
      intro x hx
      exact (iff_of_scheme_lem_11 _ _).1 hx.2
    have h_step_43362 : C.comap (U₀ ⊓ (schemeSheafComapDef_21 π Z).support.compl).ι
        = (Mon.comap π).comap (U₀ ⊓ (schemeSheafComapDef_21 π Z).support.compl).ι := by
      calc C.comap (U₀ ⊓ (schemeSheafComapDef_21 π Z).support.compl).ι
          = (1 : (U₀ ⊓ (schemeSheafComapDef_21 π Z).support.compl).toScheme.IdealSheafData) ^ d
              * C.comap (U₀ ⊓ (schemeSheafComapDef_21 π Z).support.compl).ι := by
            rw [one_pow, one_mul]
        _ = ((schemeSheafComapDef_21 π Z).comap (U₀ ⊓ (schemeSheafComapDef_21 π Z).support.compl).ι) ^ d
              * C.comap (U₀ ⊓ (schemeSheafComapDef_21 π Z).support.compl).ι := by rw [aux_sym_4735]
        _ = (((schemeSheafComapDef_21 π Z) ^ d) * C).comap
              (U₀ ⊓ (schemeSheafComapDef_21 π Z).support.compl).ι := by
            rw [Scheme.IdealSheafData.aux_sym_10190, Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2]
        _ = (Mon.comap π).comap (U₀ ⊓ (schemeSheafComapDef_21 π Z).support.compl).ι := by rw [hC]
    rw [h_step_43362]
    have hfin := sheaf_submonoid_mem_of_scheme_lem_2
      (E := List.map (schemeSheafDef_9 π Z) T.boundary ++ [schemeSheafComapDef_21 π Z])
      (inf_le_left : U₀ ⊓ (schemeSheafComapDef_21 π Z).support.compl ≤ U₀) _ h_step_55783
    rwa [comap_eq_of_scheme_sheaf_lem_57] at hfin

theorem list_of_scheme_sheaf_lem_2 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u})
    (hT : T.AuxNs91) (Z : T.scheme.IdealSheafData)
    (aux_sym_4595 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.aux_sym_535))
    (h_step_52795 : AuxNs3933 T.aux_sym_535 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : AuxNs5124 π Z)
    (aux_sym_5701 Mon aux_sym_7833 : T.scheme.IdealSheafData) (m aux_sym_5901 : ℕ)
    (hsplit : AuxNs6137 T.boundary aux_sym_5701 Mon aux_sym_7833)
    (h_step_50309 : (↑Z.support : Set ↥T.scheme) ⊆ aux_sym_2398 aux_sym_5701 m)
    (h_step_15717 : ∀ x ∈ Z.support, aux_sym_9990 aux_sym_7833 x = (aux_sym_5901 : ℕ∞))
    (B' : X'.IdealSheafData) (hB' : schemeSheafComapDef_21 π Z ^ m * B' = aux_sym_5701.comap π)
    (A' : X'.IdealSheafData) (hA' : schemeSheafComapDef_21 π Z ^ aux_sym_5901 * A' = aux_sym_7833.comap π)
    (C : X'.IdealSheafData)
    (hC : schemeSheafComapDef_21 π Z ^ m * C = Mon.comap π * schemeSheafComapDef_21 π Z ^ aux_sym_5901) :
    AuxNs6137
      (List.map (schemeSheafDef_9 π Z) T.boundary ++ [schemeSheafComapDef_21 π Z]) B' C A' := by
  have := hT.charZero
  have := hT.smooth
  have h_step_20001 : AuxNs5008 (schemeSheafComapDef_21 π Z) := of_scheme_sheaf_lem_269 hbl
  have h_step_45339 : schemeSheafComapDef_21 π Z ∈
      List.map (schemeSheafDef_9 π Z) T.boundary ++ [schemeSheafComapDef_21 π Z] := by
    simp
  have h_step_51940 : ∀ D₀ ∈ T.boundary, schemeSheafDef_9 π Z D₀ ∈
      List.map (schemeSheafDef_9 π Z) T.boundary ++ [schemeSheafComapDef_21 π Z] := by
    intro D₀ h_step_19176
    exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, h_step_19176, rfl⟩)
  have hfac : ∀ D₀ ∈ T.boundary, ∀ x' : ↥X',
      ∃ (U : X'.Opens) (ε : ℕ), x' ∈ U ∧
        (D₀.comap π).comap U.ι =
          (schemeSheafDef_9 π Z D₀).comap U.ι * (schemeSheafComapDef_21 π Z).comap U.ι ^ ε := by
    intro D₀ h_step_19176 x'
    obtain ⟨U, ε, hxU, _, _, h_step_12015⟩ :=
      hG.fld_1983.fld_1704 T hT Z aux_sym_4595 h_step_52795 X' π hbl D₀ h_step_19176 x'
    exact ⟨U, ε, hxU, h_step_12015⟩
  have h_step_90 : ∀ D₀ ∈ T.boundary,
      AuxNs6090 (List.map (schemeSheafDef_9 π Z) T.boundary ++ [schemeSheafComapDef_21 π Z])
        (D₀.comap π) := by
    intro D₀ h_step_19176
    exact of_scheme_sheaf_lem_314 _ _ _ _ (h_step_51940 D₀ h_step_19176) h_step_45339 (hfac D₀ h_step_19176)
  have h_step_2802 : AuxNs6090 (List.map (schemeSheafDef_9 π Z) T.boundary ++ [schemeSheafComapDef_21 π Z])
      (Mon.comap π) := by
    refine of_scheme_sheaf_lem_105 ?_ (hsplit.monomial.aux_decl_549 π)
    intro D hD
    obtain ⟨D₀, h_step_19176, rfl⟩ := List.mem_map.1 hD
    exact h_step_90 D₀ h_step_19176
  have key : schemeSheafComapDef_21 π Z ^ m * B' = schemeSheafComapDef_21 π Z ^ m * (C * A') := by
    rw [← mul_assoc (schemeSheafComapDef_21 π Z ^ m) C A', hC, hB', hsplit.eq_mul,
      Scheme.IdealSheafData.aux_sym_10190,
      mul_assoc (Mon.comap π) (schemeSheafComapDef_21 π Z ^ aux_sym_5901) A', hA']
  refine ⟨(h_step_20001.pow m).aux_eq_lem_5972 key, ?_, ?_, ?_⟩
  · intro x hx
    have hx1 : x ∈ (↑(schemeSheafComapDef_21 π Z ^ m * C).support : Set ↥X') :=
      subset_of_scheme_sheaf_lem_10 _ C hx
    rw [hC] at hx1
    rcases aux_sym_222 _ _ hx1 with h1 | h2
    · rw [comap_eq_of_scheme_sheaf_lem_141] at h1
      obtain ⟨D₀, h_step_19176, hxD⟩ := Set.mem_iUnion₂.1 (hsplit.i_union_fld_2 h1)
      have hx' : x ∈ (↑((D₀.comap π)).support : Set ↥X') := by
        rw [comap_eq_of_scheme_sheaf_lem_141]
        exact hxD
      rcases aux_sym_10756 _ _ _ (hfac D₀ h_step_19176) hx' with h3 | h4
      · exact Set.mem_iUnion₂.2 ⟨_, h_step_51940 D₀ h_step_19176, h3⟩
      · exact Set.mem_iUnion₂.2 ⟨_, h_step_45339, h4⟩
    · exact Set.mem_iUnion₂.2 ⟨_, h_step_45339, subset_of_scheme_sheaf_lem_7 _ _ h2⟩
  · rcases Nat.lt_or_ge aux_sym_5901 m with hms | hms
    · have hsub : (↑Z.support : Set ↥T.scheme) ⊆ aux_sym_2398 Mon (m - aux_sym_5901) := by
        intro x hx
        refine (iff_of_sheaf_lem_16 Mon (m - aux_sym_5901) x).2 ?_
        have h1 : (m : ℕ∞) ≤ aux_sym_9990 aux_sym_5701 x := (iff_of_sheaf_lem_16 aux_sym_5701 m x).1 (h_step_50309 hx)
        rw [hsplit.eq_of_scheme_sheaf_lem_7 T.aux_sym_535 x, h_step_15717 x hx] at h1
        exact aux_le_lem_1180 h1
      have hle : Mon ≤ Z ^ (m - aux_sym_5901) :=
        le_of_scheme_sheaf_lem_56 T.aux_sym_535 Z Mon T.boundary h_step_52795 (m - aux_sym_5901) hsub
      have aux_sym_2752 : schemeSheafComapDef_21 π Z ^ (m - aux_sym_5901) * C = Mon.comap π := by
        refine (h_step_20001.pow aux_sym_5901).aux_eq_lem_5972 ?_
        rw [← mul_assoc (schemeSheafComapDef_21 π Z ^ aux_sym_5901) (schemeSheafComapDef_21 π Z ^ (m - aux_sym_5901)) C,
          ← pow_add, Nat.add_sub_cancel' hms.le, hC,
          mul_comm (Mon.comap π) (schemeSheafComapDef_21 π Z ^ aux_sym_5901)]
      exact list_of_scheme_sheaf_lem hG T hT Z aux_sym_4595 h_step_52795 X' π hbl Mon
        hsplit.monomial (m - aux_sym_5901) hle C aux_sym_2752
    · have aux_sym_2909 : C = Mon.comap π * schemeSheafComapDef_21 π Z ^ (aux_sym_5901 - m) := by
        refine (h_step_20001.pow m).aux_eq_lem_5972 ?_
        rw [hC,
          ← mul_assoc (schemeSheafComapDef_21 π Z ^ m) (Mon.comap π)
            (schemeSheafComapDef_21 π Z ^ (aux_sym_5901 - m)),
          mul_comm (schemeSheafComapDef_21 π Z ^ m) (Mon.comap π),
          mul_assoc (Mon.comap π) (schemeSheafComapDef_21 π Z ^ m)
            (schemeSheafComapDef_21 π Z ^ (aux_sym_5901 - m)),
          ← pow_add, Nat.add_sub_cancel' hms]
      rw [aux_sym_2909]
      exact of_scheme_sheaf_lem_50 _ h_step_2802 (of_scheme_sheaf_lem_235 _ (of_scheme_sheaf_lem_270 h_step_45339) _)
  · rintro D hD aux_sym_8737 h_step_40295 hCD h_step_20122 hCA
    rcases List.mem_append.1 hD with hD' | hD'
    · obtain ⟨D₀, h_step_19176, rfl⟩ := List.mem_map.1 hD'
      obtain ⟨η', C0, h_step_44749, _, h_step_18118, _, h_step_14790⟩ :=
        hG.fld_621 T hT Z aux_sym_4595 h_step_52795 X' π hbl D₀ h_step_19176 aux_sym_8737
          (of_scheme_lem_445 h_step_40295 hCD h_step_20122)
      obtain ⟨hc1, aux_sym_514, hc3⟩ := subset_of_scheme_lem h_step_18118
      have h_step_31853 : η' ∈ aux_sym_8737 := by
        rw [h_step_44749]
        exact subset_closure (Set.mem_singleton η')
      have h2 : η' ∈ (↑(aux_sym_7833.comap π).support : Set ↥X') := by
        rw [← hA']
        exact subset_of_scheme_sheaf_lem_10 _ _ (hCA h_step_31853)
      rw [comap_eq_of_scheme_sheaf_lem_141] at h2
      have h_step_24335 : C0 ⊆ (↑aux_sym_7833.support : Set ↥T.scheme) := by
        rw [h_step_14790]
        exact closure_minimal (Set.singleton_subset_iff.2 h2) aux_sym_7833.support.2
      exact hsplit.fld_2157 D₀ h_step_19176 C0 hc1 aux_sym_514 hc3 h_step_24335
    · rw [List.mem_singleton] at hD'
      subst hD'
      exact hG.fld_1045 T hT Z aux_sym_4595 h_step_52795 X' π hbl aux_sym_7833 aux_sym_5901 h_step_15717 A' hA'
        aux_sym_8737 (of_scheme_lem_445 h_step_40295 hCD h_step_20122) hCA

end h_step_24432

end AuxNs6572

end
