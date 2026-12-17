import Mathlib
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdealEq
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafDerivationEq
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafRingHomDefs
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafList6
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

variable {X : Scheme.{u}}

private theorem submonoid_prod_iff_of_list_lem {α : Type*} {N : Type*} [CommMonoid N]
    (E : List α) (f : α → N) (y : N) :
    y ∈ Submonoid.closure (f '' {D | D ∈ E}) ↔
      ∃ a : Fin E.length → ℕ, y = ∏ i, f (E.get i) ^ a i := by
  constructor
  · intro hy
    induction hy using Submonoid.closure_induction with
    | mem z hz =>
        obtain ⟨D, hD, rfl⟩ := hz
        have hD' : D ∈ E := hD
        obtain ⟨i, hi⟩ := List.get_of_mem hD'
        refine ⟨fun j => if j = i then 1 else 0, ?_⟩
        have h1 : (∏ j, f (E.get j) ^ (if j = i then 1 else 0))
            = f (E.get i) ^ (if i = i then 1 else 0) :=
          Finset.prod_eq_single i (fun j _ hj => by simp [hj])
            (fun h => absurd (Finset.mem_univ i) h)
        rw [h1, hi]
        simp
    | one => exact ⟨fun _ => 0, by simp⟩
    | mul z w hz hw ihz h_step_43178 =>
        obtain ⟨a, rfl⟩ := ihz
        obtain ⟨b, rfl⟩ := h_step_43178
        refine ⟨a + b, ?_⟩
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]
  · rintro ⟨a, rfl⟩
    apply Submonoid.prod_mem
    intro i _
    exact pow_mem (Submonoid.subset_closure (Set.mem_image_of_mem f (by simp))) _

theorem sheaf_submonoid_iff_of_list_lem_2 (E : List X.IdealSheafData)
    (M : X.IdealSheafData) :
    AuxNs6090 E M ↔ ∀ x : ↥X, ∃ U : X.Opens, x ∈ U ∧
      M.comap U.ι ∈
        Submonoid.closure ((fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  unfold AuxNs6090
  refine forall_congr' fun x => exists_congr fun U => and_congr_right fun _ => ?_
  exact (submonoid_prod_iff_of_list_lem E (fun D : X.IdealSheafData => D.comap U.ι)
    (M.comap U.ι)).symm

theorem of_sheaf_list_lem_3 {E E' : List X.IdealSheafData}
    (h : ∀ D ∈ E, D ≠ ⊤ → D ∈ E') {M : X.IdealSheafData} (hM : AuxNs6090 E M) :
    AuxNs6090 E' M := by
  rw [sheaf_submonoid_iff_of_list_lem_2] at hM ⊢
  intro x
  obtain ⟨U, hxU, hMU⟩ := hM x
  refine ⟨U, hxU, Submonoid.mem_closure.mp hMU _ ?_⟩
  rintro y ⟨D, hD, rfl⟩
  by_cases h_step_720 : D = ⊤
  · have h1 : D.comap U.ι = 1 := by
      rw [h_step_720]
      simp
    show D.comap U.ι ∈ _
    rw [h1]
    exact Submonoid.one_mem _
  · exact Submonoid.subset_closure ⟨D, h D hD h_step_720, rfl⟩

theorem of_sheaf_list_lem_29 {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {M : X.IdealSheafData} (hM : AuxNs6090 E M) :
    AuxNs6090 E' M := by
  refine of_sheaf_list_lem_3 (fun D hD h_step_720 => ?_) hM
  have hmem : D ∈ {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} := ⟨hD, h_step_720⟩
  rw [h] at hmem
  obtain ⟨h_step_54603, -⟩ := hmem
  exact h_step_54603

theorem of_sheaf_list_lem_15 {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {I M N : X.IdealSheafData} (hs : AuxNs6137 E I M N) :
    AuxNs6137 E' I M N := by
  refine ⟨hs.eq_mul, ?_, of_sheaf_list_lem_29 h hs.monomial, ?_⟩
  · intro x hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (hs.i_union_fld_2 hx)
    have h_step_720 : D ≠ ⊤ := by
      intro h_step_21322
      have hempty : (↑D.support : Set ↥X) = ∅ :=
        (AlgebraicGeometry.Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 D).1 h_step_21322
      rw [hempty] at hxD
      simp at hxD
    have hmem : D ∈ {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} := ⟨hD, h_step_720⟩
    rw [h] at hmem
    obtain ⟨h_step_54603, -⟩ := hmem
    exact Set.mem_iUnion₂.2 ⟨D, h_step_54603, hxD⟩
  · intro D hD C hC hCD h_step_20122
    by_cases h_step_720 : D = ⊤
    · exfalso
      have hempty : (↑D.support : Set ↥X) = ∅ :=
        (AlgebraicGeometry.Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 D).1 h_step_720
      obtain ⟨y, hy⟩ := hC.nonempty
      have hy' := hCD hy
      rw [hempty] at hy'
      simp at hy'
    · have hmem : D ∈ {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤} := ⟨hD, h_step_720⟩
      rw [← h] at hmem
      obtain ⟨h_step_54603, -⟩ := hmem
      exact hs.fld_2157 D h_step_54603 C hC hCD h_step_20122

private theorem iff_of_sheaf_list_lem_3 (E : List X.IdealSheafData)
    (D : X.IdealSheafData) :
    D ∈ AuxNs6492.schemeSheafListDef_7 E ↔ D ∈ E ∧ D ≠ ⊤ := by
  classical
  simp [AuxNs6492.schemeSheafListDef_7, List.mem_filter]

theorem AuxNs6492.AuxNs1775.sheaf_ne_of_list_lem {E E' : List X.IdealSheafData}
    (h : AuxNs6492.AuxNs1775 E E') :
    {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤} := by
  have hE : AuxNs6492.schemeSheafListDef_7 E = AuxNs6492.schemeSheafListDef_7 E' :=
    (AuxNs6492.iff_of_scheme_sheaf_lem_17 E E').1 h
  ext D
  constructor
  · intro hD
    have hD' := (iff_of_sheaf_list_lem_3 E D).2 hD
    rw [hE] at hD'
    exact (iff_of_sheaf_list_lem_3 E' D).1 hD'
  · intro hD
    have hD' := (iff_of_sheaf_list_lem_3 E' D).2 hD
    rw [← hE] at hD'
    exact (iff_of_sheaf_list_lem_3 E D).1 hD'

theorem iff_of_sheaf_list_lem_2 {E E' : List X.IdealSheafData}
    (h : AuxNs6492.AuxNs1775 E E') (M : X.IdealSheafData) :
    AuxNs6090 E M ↔ AuxNs6090 E' M :=
  ⟨fun hM => of_sheaf_list_lem_29 h.sheaf_ne_of_list_lem hM,
    fun hM => of_sheaf_list_lem_29 h.symm.sheaf_ne_of_list_lem hM⟩

theorem iff_of_sheaf_list_lem {E E' : List X.IdealSheafData}
    (h : AuxNs6492.AuxNs1775 E E') (I M N : X.IdealSheafData) :
    AuxNs6137 E I M N ↔ AuxNs6137 E' I M N :=
  ⟨fun hs => of_sheaf_list_lem_15 h.sheaf_ne_of_list_lem hs,
    fun hs => of_sheaf_list_lem_15 h.symm.sheaf_ne_of_list_lem hs⟩

private theorem sheaf_eq_of_scheme_lem_13 {X : Scheme.{u}} :
    ((⊤ : X.IdealSheafData).support : Set ↥X) = ∅ :=
  (AlgebraicGeometry.Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10
    (⊤ : X.IdealSheafData)).1 rfl

theorem sheaf_list_lem_3 (I : X.IdealSheafData) :
    AuxNs6137 ([] : List X.IdealSheafData) I ⊤ I := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Scheme.IdealSheafData.one_eq_top, one_mul]
  · rw [sheaf_eq_of_scheme_lem_13]
    exact Set.empty_subset _
  · intro x
    refine ⟨⊤, by simp, fun _ => 0, ?_⟩
    rw [Scheme.IdealSheafData.comap_top, ← Scheme.IdealSheafData.one_eq_top]
    exact (Fin.prod_univ_zero _).symm
  · intro D hD
    exact absurd hD (by simp)

namespace AuxNs6137

variable {E : List X.IdealSheafData} {I M N : X.IdealSheafData}

theorem aux_le_lem_10696 (h : AuxNs6137 E I M N) : I ≤ N := by
  rw [h.eq_mul, Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_right

theorem aux_le_lem_174 (h : AuxNs6137 E I M N) : I ≤ M := by
  rw [h.eq_mul, Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_left

theorem aux_subset_lem_175 (h : AuxNs6137 E I M N) :
    (↑N.support : Set ↥X) ⊆ (↑I.support : Set ↥X) := by
  intro x hx
  have h_step_14239 : x ∈ N.support := hx
  have hIN : I ≤ N := h.aux_le_lem_10696
  have h1 : sheafIdealDef N x ≠ ⊤ := (iff_of_sheaf_lem_13 N x).1 h_step_14239
  have h2 : sheafIdealDef I x ≠ ⊤ := by
    intro hI
    apply h1
    have hle := le_of_sheaf_lem_7 hIN x
    rw [hI] at hle
    exact top_le_iff.1 hle
  exact (iff_of_sheaf_lem_13 I x).2 h2

theorem aux_subset_lem_2 (h : AuxNs6137 E I M N) :
    (↑M.support : Set ↥X) ⊆ (↑I.support : Set ↥X) := by
  intro x hx
  have h_step_42628 : x ∈ M.support := hx
  have hIM : I ≤ M := h.aux_le_lem_174
  have h1 : sheafIdealDef M x ≠ ⊤ := (iff_of_sheaf_lem_13 M x).1 h_step_42628
  have h2 : sheafIdealDef I x ≠ ⊤ := by
    intro hI
    apply h1
    have hle := le_of_sheaf_lem_7 hIM x
    rw [hI] at hle
    exact top_le_iff.1 hle
  exact (iff_of_sheaf_lem_13 I x).2 h2

theorem aux_lem_12699 (h : AuxNs6137 E I M N)
    (hI : AuxNs2963 I) : AuxNs2963 N := by
  rw [iff_of_scheme_sheaf_lem] at hI ⊢
  intro T hT h_step_37502
  exact hI T hT (h_step_37502.trans h.aux_subset_lem_175)

theorem aux_lem_20637 (h : AuxNs6137 E I M N)
    (hI : AuxNs2963 I) : AuxNs2963 M := by
  rw [iff_of_scheme_sheaf_lem] at hI ⊢
  intro T hT hsub
  refine hI T hT (fun x hx => ?_)
  have h_step_42628 : x ∈ M.support := hsub hx
  have hIM : I ≤ M := h.aux_le_lem_174
  have h1 : sheafIdealDef M x ≠ ⊤ := (iff_of_sheaf_lem_13 M x).1 h_step_42628
  have h2 : sheafIdealDef I x ≠ ⊤ := by
    intro h_step_55217
    apply h1
    have hle := le_of_sheaf_lem_7 hIM x
    rw [h_step_55217] at hle
    exact top_le_iff.1 hle
  exact (iff_of_sheaf_lem_13 I x).2 h2

theorem aux_subset_lem_104 (h : AuxNs6137 E I M N) (c : ℕ) :
    aux_sym_2398 N c ⊆ aux_sym_2398 I c :=
  subset_of_sheaf_lem_3 h.aux_le_lem_10696 c

theorem aux_subset_lem_187 (h : AuxNs6137 E I M N) (c : ℕ) :
    aux_sym_2398 M c ⊆ aux_sym_2398 I c :=
  subset_of_sheaf_lem_3 h.aux_le_lem_174 c

theorem eq_of_scheme_sheaf_lem_7 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    {E : List Y.IdealSheafData} {I M N : Y.IdealSheafData}
    (h : AuxNs6137 E I M N) (x : ↥Y) :
    aux_sym_9990 I x = aux_sym_9990 M x + aux_sym_9990 N x := by
  rw [h.eq_mul]
  exact eq_of_scheme_sheaf_lem_206 k p M N x

private theorem comap_prod_eq_lem {Z W : Scheme.{u}} (f : W ⟶ Z) {κ : Type*}
    (s : Finset κ) (J : κ → Z.IdealSheafData) :
    (∏ i ∈ s, J i).comap f = ∏ i ∈ s, (J i).comap f := by
  induction s using Finset.cons_induction
  · rw [Finset.prod_empty, Finset.prod_empty, Scheme.IdealSheafData.one_eq_top,
      Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.one_eq_top]
  · rename_i b t hb ih
    rw [Finset.prod_cons, Finset.prod_cons, Scheme.IdealSheafData.aux_sym_10190, ih]

theorem comap_prod_eq_lem_2 (h : AuxNs6137 E I M N) {x : ↥X}
    (hx : aux_sym_9990 N x = 0) :
    ∃ (U : X.Opens) (e : Fin E.length → ℕ), x ∈ U ∧
      I.comap U.ι = ∏ i : Fin E.length, ((E.get i).comap U.ι) ^ e i := by
  have h_step_16576 : ∀ y : ↥X, ∃ V : X.Opens, y ∈ V ∧ ∃ c : Fin E.length → ℕ,
      M.comap V.ι = ∏ i : Fin E.length, ((E.get i).comap V.ι) ^ c i := h.monomial
  obtain ⟨U, hxU, a, haM⟩ := h_step_16576 x
  have h_step_14239 : x ∉ N.support := (iff_of_sheaf_lem_6 N x).1 hx
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : X.Opens, (U₀ : Set ↥X) = ((N.support : Set ↥X))ᶜ :=
    ⟨⟨((N.support : Set ↥X))ᶜ, N.support.2.isOpen_compl⟩, rfl⟩
  have hx0 : x ∈ (U₀ : Set ↥X) := by
    rw [hU₀]
    exact h_step_14239
  have hxV : x ∈ U ⊓ U₀ := by
    have hmem : x ∈ ((U ⊓ U₀ : X.Opens) : Set ↥X) := by
      rw [TopologicalSpace.Opens.coe_inf]
      exact ⟨hxU, hx0⟩
    exact hmem
  have hle : U ⊓ U₀ ≤ U := inf_le_left
  have hcomp : X.homOfLE hle ≫ U.ι = (U ⊓ U₀).ι := by simp
  have restr : ∀ J : X.IdealSheafData,
      (J.comap U.ι).comap (X.homOfLE hle) = J.comap (U ⊓ U₀).ι := by
    intro J
    rw [← hcomp, Scheme.IdealSheafData.comap_comp]
  have h_step_20634 : N.comap (U ⊓ U₀).ι = ⊤ := by
    refine comap_eq_of_scheme_sheaf_lem_177 _ N ?_
    intro y hy
    have hy1 : ((U ⊓ U₀).ι y) ∈ ((U ⊓ U₀ : X.Opens) : Set ↥X) := y.2
    rw [TopologicalSpace.Opens.coe_inf, hU₀] at hy1
    exact hy1.2 hy
  have hM : M.comap (U ⊓ U₀).ι
      = ∏ i : Fin E.length, ((E.get i).comap (U ⊓ U₀).ι) ^ a i := by
    rw [← restr M, haM, comap_prod_eq_lem]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2, restr]
  refine ⟨U ⊓ U₀, a, hxV, ?_⟩
  rw [h.eq_mul, Scheme.IdealSheafData.aux_sym_10190, h_step_20634,
    ← Scheme.IdealSheafData.one_eq_top, mul_one, hM]

end AuxNs6137

namespace AuxNs4678

theorem aux_lem_25654 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u}) (hT : T.AuxNs91) :
    AuxNs6137 T.boundary T.ideal (sheafListDef_10 T.boundary T.ideal)
      (sheafListDef_9 T.boundary T.ideal) := by
  obtain ⟨M, N, h⟩ := hG.fld_1749 T hT
  exact of_sheaf_list_lem_14 T.boundary T.ideal ⟨(M, N), h⟩

theorem eq_of_sheaf_lem_49 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (M N : T.scheme.IdealSheafData) (h : AuxNs6137 T.boundary T.ideal M N) :
    sheafListDef_10 T.boundary T.ideal = M :=
  (hG.fld_909 T hT _ _ M N (hG.aux_lem_25654 T hT) h).1

theorem eq_of_sheaf_lem_54 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (M N : T.scheme.IdealSheafData) (h : AuxNs6137 T.boundary T.ideal M N) :
    sheafListDef_9 T.boundary T.ideal = N :=
  (hG.fld_909 T hT _ _ M N (hG.aux_lem_25654 T hT) h).2

theorem aux_eq_lem_8674 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u})
    (hT : T.AuxNs91) :
    T.ideal = sheafListDef_10 T.boundary T.ideal * sheafListDef_9 T.boundary T.ideal :=
  (hG.aux_lem_25654 T hT).eq_mul

theorem aux_eq_lem_611 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u})
    (hT : T.AuxNs91) (hE : T.boundary = []) :
    sheafListDef_9 T.boundary T.ideal = T.ideal := by
  have h : AuxNs6137 T.boundary T.ideal ⊤ T.ideal := by
    rw [hE]
    exact sheaf_list_lem_3 T.ideal
  exact eq_of_sheaf_lem_54 hG T hT ⊤ T.ideal h

theorem aux_eq_lem_7564 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u})
    (hT : T.AuxNs91) (hE : T.boundary = []) :
    sheafListDef_10 T.boundary T.ideal = ⊤ := by
  have h : AuxNs6137 T.boundary T.ideal ⊤ T.ideal := by
    rw [hE]
    exact sheaf_list_lem_3 T.ideal
  exact hG.eq_of_sheaf_lem_49 T hT ⊤ T.ideal h

theorem eq_of_sheaf_list_lem_22 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (E' : List T.scheme.IdealSheafData) (hE : AuxNs6492.AuxNs1775 T.boundary E')
    (hT' : (T.aux_sym_5079 E').AuxNs91) :
    sheafListDef_9 E' T.ideal = sheafListDef_9 T.boundary T.ideal := by
  have h0 : AuxNs6137 E' T.ideal (sheafListDef_10 E' T.ideal)
      (sheafListDef_9 E' T.ideal) :=
    hG.aux_lem_25654 (T.aux_sym_5079 E') hT'
  have h1 : AuxNs6137 T.boundary T.ideal (sheafListDef_10 E' T.ideal)
      (sheafListDef_9 E' T.ideal) :=
    (iff_of_sheaf_list_lem hE T.ideal (sheafListDef_10 E' T.ideal)
      (sheafListDef_9 E' T.ideal)).mpr h0
  exact (eq_of_sheaf_lem_54 hG T hT _ _ h1).symm

theorem eq_of_sheaf_list_lem_10 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (E' : List T.scheme.IdealSheafData) (hE : AuxNs6492.AuxNs1775 T.boundary E')
    (hT' : (T.aux_sym_5079 E').AuxNs91) :
    sheafListDef_10 E' T.ideal = sheafListDef_10 T.boundary T.ideal := by
  have h := hG.aux_lem_25654 T hT
  have h' : AuxNs6137 E' T.ideal (sheafListDef_10 T.boundary T.ideal)
      (sheafListDef_9 T.boundary T.ideal) :=
    (iff_of_sheaf_list_lem hE T.ideal (sheafListDef_10 T.boundary T.ideal)
      (sheafListDef_9 T.boundary T.ideal)).1 h
  exact hG.eq_of_sheaf_lem_49 (T.aux_sym_5079 E') hT'
    (sheafListDef_10 T.boundary T.ideal) (sheafListDef_9 T.boundary T.ideal) h'

theorem comap_of_scheme_lem_3 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.aux_sym_535 = q)
    (hT' : (T.aux_sym_1880 Y q h).AuxNs91) :
    sheafListDef_9 (T.aux_sym_1880 Y q h).boundary (T.aux_sym_1880 Y q h).ideal =
      (sheafListDef_9 T.boundary T.ideal).comap h := by
  have hsplit : AuxNs6137 T.boundary T.ideal (sheafListDef_10 T.boundary T.ideal)
      (sheafListDef_9 T.boundary T.ideal) := hG.aux_lem_25654 T hT
  have aux_sym_3375 : AuxNs6137 (T.aux_sym_1880 Y q h).boundary (T.aux_sym_1880 Y q h).ideal
      ((sheafListDef_10 T.boundary T.ideal).comap h)
      ((sheafListDef_9 T.boundary T.ideal).comap h) :=
    hG.fld_1250 T hT Y q h hq hT' (sheafListDef_10 T.boundary T.ideal)
      (sheafListDef_9 T.boundary T.ideal) hsplit
  exact eq_of_sheaf_lem_54 hG (T.aux_sym_1880 Y q h) hT'
    ((sheafListDef_10 T.boundary T.ideal).comap h)
    ((sheafListDef_9 T.boundary T.ideal).comap h) aux_sym_3375

theorem comap_of_scheme_lem_8 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.aux_sym_535 = q)
    (hT' : (T.aux_sym_1880 Y q h).AuxNs91) :
    sheafListDef_10 (T.aux_sym_1880 Y q h).boundary (T.aux_sym_1880 Y q h).ideal =
      (sheafListDef_10 T.boundary T.ideal).comap h := by
  have h0 : AuxNs6137 T.boundary T.ideal (sheafListDef_10 T.boundary T.ideal)
      (sheafListDef_9 T.boundary T.ideal) :=
    hG.aux_lem_25654 T hT
  have h1 : AuxNs6137 (T.aux_sym_1880 Y q h).boundary (T.aux_sym_1880 Y q h).ideal
      ((sheafListDef_10 T.boundary T.ideal).comap h)
      ((sheafListDef_9 T.boundary T.ideal).comap h) :=
    hG.fld_1250 T hT Y q h hq hT'
      (sheafListDef_10 T.boundary T.ideal) (sheafListDef_9 T.boundary T.ideal) h0
  exact hG.eq_of_sheaf_lem_49 (T.aux_sym_1880 Y q h) hT'
    ((sheafListDef_10 T.boundary T.ideal).comap h)
    ((sheafListDef_9 T.boundary T.ideal).comap h) h1

theorem comap_eq_of_scheme_sheaf_lem_204 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u})
    (hT : T.AuxNs91) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.aux_sym_535 = q)
    (hT' : (T.aux_sym_1880 Y q h).AuxNs91) (E' : List Y.IdealSheafData)
    (hE : AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E')
    (hT'' : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91) :
    sheafListDef_9 E' (T.ideal.comap h) = (sheafListDef_9 T.boundary T.ideal).comap h := by
  have h0 : AuxNs6137 T.boundary T.ideal (sheafListDef_10 T.boundary T.ideal)
      (sheafListDef_9 T.boundary T.ideal) :=
    hG.aux_lem_25654 T hT
  have h1 : AuxNs6137 (T.aux_sym_1880 Y q h).boundary (T.aux_sym_1880 Y q h).ideal
      ((sheafListDef_10 T.boundary T.ideal).comap h)
      ((sheafListDef_9 T.boundary T.ideal).comap h) :=
    hG.fld_1250 T hT Y q h hq hT'
      (sheafListDef_10 T.boundary T.ideal) (sheafListDef_9 T.boundary T.ideal) h0
  have h2 : sheafListDef_9 (T.aux_sym_1880 Y q h).boundary (T.aux_sym_1880 Y q h).ideal
      = (sheafListDef_9 T.boundary T.ideal).comap h :=
    eq_of_sheaf_lem_54 hG (T.aux_sym_1880 Y q h) hT'
      ((sheafListDef_10 T.boundary T.ideal).comap h)
      ((sheafListDef_9 T.boundary T.ideal).comap h) h1
  have h3 : sheafListDef_9 E' (T.ideal.comap h)
      = sheafListDef_9 (T.aux_sym_1880 Y q h).boundary (T.aux_sym_1880 Y q h).ideal :=
    eq_of_sheaf_list_lem_22 hG (T.aux_sym_1880 Y q h) hT' E' hE hT''
  exact h3.trans h2

theorem comap_eq_of_scheme_sheaf_lem_72 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u})
    (hT : T.AuxNs91) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.aux_sym_535 = q)
    (hT' : (T.aux_sym_1880 Y q h).AuxNs91) (E' : List Y.IdealSheafData)
    (hE : AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E')
    (hT'' : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91) :
    sheafListDef_10 E' (T.ideal.comap h) = (sheafListDef_10 T.boundary T.ideal).comap h := by
  have h1 := hG.eq_of_sheaf_list_lem_10 (T.aux_sym_1880 Y q h) hT' E' hE hT''
  have h2 := hG.comap_of_scheme_lem_8 T hT Y q h hq hT'
  exact h1.trans h2

theorem comap_of_ring_hom_lem_8 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.aux_sym_125 L f).AuxNs91) :
    sheafListDef_9 (T.aux_sym_125 L f).boundary (T.aux_sym_125 L f).ideal =
      (sheafListDef_9 T.boundary T.ideal).comap
        (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) := by
  have hsplit : AuxNs6137 T.boundary T.ideal (sheafListDef_10 T.boundary T.ideal)
      (sheafListDef_9 T.boundary T.ideal) := hG.aux_lem_25654 T hT
  have hbc := hG.fld_1603 T hT L f hT' (sheafListDef_10 T.boundary T.ideal)
    (sheafListDef_9 T.boundary T.ideal) hsplit
  exact eq_of_sheaf_lem_54 hG (T.aux_sym_125 L f) hT' _ _ hbc

theorem comap_of_ring_hom_lem_2 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.aux_sym_125 L f).AuxNs91) :
    sheafListDef_10 (T.aux_sym_125 L f).boundary (T.aux_sym_125 L f).ideal =
      (sheafListDef_10 T.boundary T.ideal).comap
        (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) := by
  have h0 : AuxNs6137 T.boundary T.ideal (sheafListDef_10 T.boundary T.ideal)
      (sheafListDef_9 T.boundary T.ideal) :=
    hG.aux_lem_25654 T hT
  have h1 : AuxNs6137 (T.aux_sym_125 L f).boundary (T.aux_sym_125 L f).ideal
      ((sheafListDef_10 T.boundary T.ideal).comap
        (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)))
      ((sheafListDef_9 T.boundary T.ideal).comap
        (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))) :=
    hG.fld_1603 T hT L f hT' (sheafListDef_10 T.boundary T.ideal)
      (sheafListDef_9 T.boundary T.ideal) h0
  exact hG.eq_of_sheaf_lem_49 (T.aux_sym_125 L f) hT'
    ((sheafListDef_10 T.boundary T.ideal).comap
      (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)))
    ((sheafListDef_9 T.boundary T.ideal).comap
      (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))) h1

theorem comap_of_sheaf_ring_hom_lem_4 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u})
    (hT : T.AuxNs91) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.aux_sym_125 L f).AuxNs91)
    (E' : List (T.aux_sym_125 L f).scheme.IdealSheafData)
    (hE : AuxNs6492.AuxNs1775 (T.aux_sym_125 L f).boundary E')
    (hT'' : ((T.aux_sym_125 L f).aux_sym_5079 E').AuxNs91) :
    sheafListDef_9 E'
        (T.ideal.comap (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))) =
      (sheafListDef_9 T.boundary T.ideal).comap
        (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) := by
  have h1 := hG.eq_of_sheaf_list_lem_22 (T.aux_sym_125 L f) hT' E' hE hT''
  have h2 := hG.comap_of_ring_hom_lem_8 T hT L f hT'
  exact h1.trans h2

theorem comap_of_sheaf_ring_hom_lem_3 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u})
    (hT : T.AuxNs91) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.aux_sym_125 L f).AuxNs91)
    (E' : List (T.aux_sym_125 L f).scheme.IdealSheafData)
    (hE : AuxNs6492.AuxNs1775 (T.aux_sym_125 L f).boundary E')
    (hT'' : ((T.aux_sym_125 L f).aux_sym_5079 E').AuxNs91) :
    sheafListDef_10 E'
        (T.ideal.comap (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))) =
      (sheafListDef_10 T.boundary T.ideal).comap
        (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) := by
  have h1 := hG.eq_of_sheaf_list_lem_10 (T.aux_sym_125 L f) hT' E' hE hT''
  have h2 := hG.comap_of_ring_hom_lem_2 T hT L f hT'
  exact h1.trans h2

end AuxNs4678

end AuxNs6572

end
