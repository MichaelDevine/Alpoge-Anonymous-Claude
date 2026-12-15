import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart18
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs656
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransport
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

variable {X : Scheme.{u}}

private theorem prod_eq_of_abs_lem_4 {α : Type*} {N : Type*} [CommMonoid N]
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
    | mul z w hz hw ihz h_step_hyp_48786 =>
        obtain ⟨a, rfl⟩ := ihz
        obtain ⟨b, rfl⟩ := h_step_hyp_48786
        refine ⟨a + b, ?_⟩
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]
  · rintro ⟨a, rfl⟩
    apply Submonoid.prod_mem
    intro i _
    exact pow_mem (Submonoid.subset_closure (Set.mem_image_of_mem f (by simp))) _

theorem ideal_abs_mem_lem_10 (E : List X.IdealSheafData)
    (M : X.IdealSheafData) :
    SchemesCurvesTransportNs2 E M ↔ ∀ x : ↥X, ∃ U : X.Opens, x ∈ U ∧
      M.comap U.ι ∈
        Submonoid.closure ((fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  unfold SchemesCurvesTransportNs2
  refine forall_congr' fun x => exists_congr fun U => and_congr_right fun _ => ?_
  exact (prod_eq_of_abs_lem_4 E (fun D : X.IdealSheafData => D.comap U.ι)
    (M.comap U.ι)).symm

theorem schemes_curves_prop_of_ideal_lem_8 {E E' : List X.IdealSheafData}
    (h : ∀ D ∈ E, D ≠ ⊤ → D ∈ E') {M : X.IdealSheafData} (hM : SchemesCurvesTransportNs2 E M) :
    SchemesCurvesTransportNs2 E' M := by
  rw [ideal_abs_mem_lem_10] at hM ⊢
  intro x
  obtain ⟨U, hxU, hMU⟩ := hM x
  refine ⟨U, hxU, Submonoid.mem_closure.mp hMU _ ?_⟩
  rintro y ⟨D, hD, rfl⟩
  by_cases h_step_hyp_874 : D = ⊤
  · have h1 : D.comap U.ι = 1 := by
      rw [h_step_hyp_874]
      simp
    show D.comap U.ι ∈ _
    rw [h1]
    exact Submonoid.one_mem _
  · exact Submonoid.subset_closure ⟨D, h D hD h_step_hyp_874, rfl⟩

theorem schemes_curves_prop_of_ideal_abs_lem_4 {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {M : X.IdealSheafData} (hM : SchemesCurvesTransportNs2 E M) :
    SchemesCurvesTransportNs2 E' M := by
  refine schemes_curves_prop_of_ideal_lem_8 (fun D hD h_step_hyp_874 => ?_) hM
  have hmem : D ∈ {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} := ⟨hD, h_step_hyp_874⟩
  rw [h] at hmem
  obtain ⟨h_mem_hyp_4242, -⟩ := hmem
  exact h_mem_hyp_4242

theorem schemes_curves_prop_of_ideal_abs_lem {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {I M N : X.IdealSheafData} (hs : SchemesCurvesNs874 E I M N) :
    SchemesCurvesNs874 E' I M N := by
  refine ⟨hs.eq_mul, ?_, schemes_curves_prop_of_ideal_abs_lem_4 h hs.monomial, ?_⟩
  · intro x hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (hs.val_fld_3816 hx)
    have h_step_hyp_874 : D ≠ ⊤ := by
      intro h_step_hyp_24056
      have hempty : (↑D.support : Set ↥X) = ∅ :=
        (AlgebraicGeometry.Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 D).1 h_step_hyp_24056
      rw [hempty] at hxD
      simp at hxD
    have hmem : D ∈ {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} := ⟨hD, h_step_hyp_874⟩
    rw [h] at hmem
    obtain ⟨h_mem_hyp_4242, -⟩ := hmem
    exact Set.mem_iUnion₂.2 ⟨D, h_mem_hyp_4242, hxD⟩
  · intro D hD C hC hCD h_step_hyp_22746
    by_cases h_step_hyp_874 : D = ⊤
    · exfalso
      have hempty : (↑D.support : Set ↥X) = ∅ :=
        (AlgebraicGeometry.Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 D).1 h_step_hyp_874
      obtain ⟨y, hy⟩ := hC.nonempty
      have hy' := hCD hy
      rw [hempty] at hy'
      simp at hy'
    · have hmem : D ∈ {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤} := ⟨hD, h_step_hyp_874⟩
      rw [← h] at hmem
      obtain ⟨h_mem_hyp_4242, -⟩ := hmem
      exact hs.val_fld_4900 D h_mem_hyp_4242 C hC hCD h_step_hyp_22746

private theorem schemes_curves_iff_of_ideal_lem_22 (E : List X.IdealSheafData)
    (D : X.IdealSheafData) :
    D ∈ SchemesCurvesNs932.idealSchemeIdealDef E ↔ D ∈ E ∧ D ≠ ⊤ := by
  classical
  simp [SchemesCurvesNs932.idealSchemeIdealDef, List.mem_filter]

theorem SchemesCurvesNs932.SchemesCurvesNs256.ideal_abs_ne_lem {E E' : List X.IdealSheafData}
    (h : SchemesCurvesNs932.SchemesCurvesNs256 E E') :
    {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤} := by
  have hE : SchemesCurvesNs932.idealSchemeIdealDef E = SchemesCurvesNs932.idealSchemeIdealDef E' :=
    (SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14 E E').1 h
  ext D
  constructor
  · intro hD
    have hD' := (schemes_curves_iff_of_ideal_lem_22 E D).2 hD
    rw [hE] at hD'
    exact (schemes_curves_iff_of_ideal_lem_22 E' D).1 hD'
  · intro hD
    have hD' := (schemes_curves_iff_of_ideal_lem_22 E' D).2 hD
    rw [← hE] at hD'
    exact (schemes_curves_iff_of_ideal_lem_22 E D).1 hD'

theorem schemes_curves_iff_of_ideal_lem_12 {E E' : List X.IdealSheafData}
    (h : SchemesCurvesNs932.SchemesCurvesNs256 E E') (M : X.IdealSheafData) :
    SchemesCurvesTransportNs2 E M ↔ SchemesCurvesTransportNs2 E' M :=
  ⟨fun hM => schemes_curves_prop_of_ideal_abs_lem_4 h.ideal_abs_ne_lem hM,
    fun hM => schemes_curves_prop_of_ideal_abs_lem_4 h.symm.ideal_abs_ne_lem hM⟩

theorem schemes_curves_iff_of_ideal_lem_4 {E E' : List X.IdealSheafData}
    (h : SchemesCurvesNs932.SchemesCurvesNs256 E E') (I M N : X.IdealSheafData) :
    SchemesCurvesNs874 E I M N ↔ SchemesCurvesNs874 E' I M N :=
  ⟨fun hs => schemes_curves_prop_of_ideal_abs_lem h.ideal_abs_ne_lem hs,
    fun hs => schemes_curves_prop_of_ideal_abs_lem h.symm.ideal_abs_ne_lem hs⟩

private theorem ideal_supp_eq_of_scheme_lem_2 {X : Scheme.{u}} :
    ((⊤ : X.IdealSheafData).support : Set ↥X) = ∅ :=
  (AlgebraicGeometry.Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10
    (⊤ : X.IdealSheafData)).1 rfl

theorem ideal_prop_lem_40 (I : X.IdealSheafData) :
    SchemesCurvesNs874 ([] : List X.IdealSheafData) I ⊤ I := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Scheme.IdealSheafData.one_eq_top, one_mul]
  · rw [ideal_supp_eq_of_scheme_lem_2]
    exact Set.empty_subset _
  · intro x
    refine ⟨⊤, by simp, fun _ => 0, ?_⟩
    rw [Scheme.IdealSheafData.comap_top, ← Scheme.IdealSheafData.one_eq_top]
    exact (Fin.prod_univ_zero _).symm
  · intro D hD
    exact absurd hD (by simp)

namespace SchemesCurvesNs874

variable {E : List X.IdealSheafData} {I M N : X.IdealSheafData}

theorem ideal_scheme_le_lem_10 (h : SchemesCurvesNs874 E I M N) : I ≤ N := by
  rw [h.eq_mul, Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_right

theorem ideal_supp_scheme_le_lem (h : SchemesCurvesNs874 E I M N) : I ≤ M := by
  rw [h.eq_mul, Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_left

theorem supp_subset_lem_66 (h : SchemesCurvesNs874 E I M N) :
    (↑N.support : Set ↥X) ⊆ (↑I.support : Set ↥X) := by
  intro x hx
  have h_step_hyp_16150 : x ∈ N.support := hx
  have hIN : I ≤ N := h.ideal_scheme_le_lem_10
  have h1 : IsIdealPrimeAbsExistsPred4 N x ≠ ⊤ := (supp_iff_of_ideal_lem_14 N x).1 h_step_hyp_16150
  have h2 : IsIdealPrimeAbsExistsPred4 I x ≠ ⊤ := by
    intro hI
    apply h1
    have hle := schemes_curves_le_of_ideal_lem_36 hIN x
    rw [hI] at hle
    exact top_le_iff.1 hle
  exact (supp_iff_of_ideal_lem_14 I x).2 h2

theorem supp_subset_lem_2 (h : SchemesCurvesNs874 E I M N) :
    (↑M.support : Set ↥X) ⊆ (↑I.support : Set ↥X) := by
  intro x hx
  have h_step_hyp_48178 : x ∈ M.support := hx
  have hIM : I ≤ M := h.ideal_supp_scheme_le_lem
  have h1 : IsIdealPrimeAbsExistsPred4 M x ≠ ⊤ := (supp_iff_of_ideal_lem_14 M x).1 h_step_hyp_48178
  have h2 : IsIdealPrimeAbsExistsPred4 I x ≠ ⊤ := by
    intro hI
    apply h1
    have hle := schemes_curves_le_of_ideal_lem_36 hIM x
    rw [hI] at hle
    exact top_le_iff.1 hle
  exact (supp_iff_of_ideal_lem_14 I x).2 h2

theorem schemes_curves_prop_lem_614 (h : SchemesCurvesNs874 E I M N)
    (hI : SchemesCurvesNs420 I) : SchemesCurvesNs420 N := by
  rw [supp_iff_of_ideal_scheme_lem] at hI ⊢
  intro T hT h_le_hyp_10528
  exact hI T hT (h_le_hyp_10528.trans h.supp_subset_lem_66)

theorem schemes_curves_prop_lem_1008 (h : SchemesCurvesNs874 E I M N)
    (hI : SchemesCurvesNs420 I) : SchemesCurvesNs420 M := by
  rw [supp_iff_of_ideal_scheme_lem] at hI ⊢
  intro T hT hsub
  refine hI T hT (fun x hx => ?_)
  have h_step_hyp_48178 : x ∈ M.support := hsub hx
  have hIM : I ≤ M := h.ideal_supp_scheme_le_lem
  have h1 : IsIdealPrimeAbsExistsPred4 M x ≠ ⊤ := (supp_iff_of_ideal_lem_14 M x).1 h_step_hyp_48178
  have h2 : IsIdealPrimeAbsExistsPred4 I x ≠ ⊤ := by
    intro h_le_hyp_15188
    apply h1
    have hle := schemes_curves_le_of_ideal_lem_36 hIM x
    rw [h_le_hyp_15188] at hle
    exact top_le_iff.1 hle
  exact (supp_iff_of_ideal_lem_14 I x).2 h2

theorem schemes_curves_subset_lem_12 (h : SchemesCurvesNs874 E I M N) (c : ℕ) :
    IsIdealAbsIdealIffPred2 N c ⊆ IsIdealAbsIdealIffPred2 I c :=
  schemes_curves_subset_of_ideal_lem_2 h.ideal_scheme_le_lem_10 c

theorem schemes_curves_subset_lem_20 (h : SchemesCurvesNs874 E I M N) (c : ℕ) :
    IsIdealAbsIdealIffPred2 M c ⊆ IsIdealAbsIdealIffPred2 I c :=
  schemes_curves_subset_of_ideal_lem_2 h.ideal_supp_scheme_le_lem c

theorem schemes_curves_eq_of_ideal_scheme_lem_16 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    {E : List Y.IdealSheafData} {I M N : Y.IdealSheafData}
    (h : SchemesCurvesNs874 E I M N) (x : ↥Y) :
    idealIdealDef_62 I x = idealIdealDef_62 M x + idealIdealDef_62 N x := by
  rw [h.eq_mul]
  exact schemes_curves_eq_of_ideal_scheme_lem_602 k p M N x

private theorem prod_mem_of_ideal_scheme_lem_2 {Z W : Scheme.{u}} (f : W ⟶ Z) {κ : Type*}
    (s : Finset κ) (J : κ → Z.IdealSheafData) :
    (∏ i ∈ s, J i).comap f = ∏ i ∈ s, (J i).comap f := by
  induction s using Finset.cons_induction
  · rw [Finset.prod_empty, Finset.prod_empty, Scheme.IdealSheafData.one_eq_top,
      Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.one_eq_top]
  · rename_i b t hb ih
    rw [Finset.prod_cons, Finset.prod_cons, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, ih]

theorem schemes_curves_prop_of_prod_lem (h : SchemesCurvesNs874 E I M N) {x : ↥X}
    (hx : idealIdealDef_62 N x = 0) :
    ∃ (U : X.Opens) (e : Fin E.length → ℕ), x ∈ U ∧
      I.comap U.ι = ∏ i : Fin E.length, ((E.get i).comap U.ι) ^ e i := by
  have h_step_hyp_18768 : ∀ y : ↥X, ∃ V : X.Opens, y ∈ V ∧ ∃ c : Fin E.length → ℕ,
      M.comap V.ι = ∏ i : Fin E.length, ((E.get i).comap V.ι) ^ c i := h.monomial
  obtain ⟨U, hxU, a, haM⟩ := h_step_hyp_18768 x
  have h_step_hyp_16150 : x ∉ N.support := (supp_iff_of_ideal_lem_4 N x).1 hx
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : X.Opens, (U₀ : Set ↥X) = ((N.support : Set ↥X))ᶜ :=
    ⟨⟨((N.support : Set ↥X))ᶜ, N.support.2.isOpen_compl⟩, rfl⟩
  have hx0 : x ∈ (U₀ : Set ↥X) := by
    rw [hU₀]
    exact h_step_hyp_16150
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
  have h_tendsto_hyp_50 : N.comap (U ⊓ U₀).ι = ⊤ := by
    refine schemes_curves_eq_of_ideal_supp_lem_40 _ N ?_
    intro y hy
    have hy1 : ((U ⊓ U₀).ι y) ∈ ((U ⊓ U₀ : X.Opens) : Set ↥X) := y.2
    rw [TopologicalSpace.Opens.coe_inf, hU₀] at hy1
    exact hy1.2 hy
  have hM : M.comap (U ⊓ U₀).ι
      = ∏ i : Fin E.length, ((E.get i).comap (U ⊓ U₀).ι) ^ a i := by
    rw [← restr M, haM, prod_mem_of_ideal_scheme_lem_2]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36, restr]
  refine ⟨U ⊓ U₀, a, hxV, ?_⟩
  rw [h.eq_mul, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, h_tendsto_hyp_50,
    ← Scheme.IdealSheafData.one_eq_top, mul_one, hM]

end SchemesCurvesNs874

namespace SchemesCurvesNs656

theorem schemes_curves_prop_lem_1276 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs) :
    SchemesCurvesNs874 T.boundary T.ideal (idealIdealDef_36 T.boundary T.ideal)
      (IsIdealIdealExistsPred6 T.boundary T.ideal) := by
  obtain ⟨M, N, h⟩ := hG.prop_fld_1374 T hT
  exact schemes_curves_prop_of_ideal_lem_60 T.boundary T.ideal ⟨(M, N), h⟩

theorem schemes_curves_eq_of_ideal_lem_428 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (M N : T.scheme.IdealSheafData) (h : SchemesCurvesNs874 T.boundary T.ideal M N) :
    idealIdealDef_36 T.boundary T.ideal = M :=
  (hG.prop_fld_678 T hT _ _ M N (hG.schemes_curves_prop_lem_1276 T hT) h).1

theorem schemes_curves_eq_of_ideal_scheme_lem_978 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (M N : T.scheme.IdealSheafData) (h : SchemesCurvesNs874 T.boundary T.ideal M N) :
    IsIdealIdealExistsPred6 T.boundary T.ideal = N :=
  (hG.prop_fld_678 T hT _ _ M N (hG.schemes_curves_prop_lem_1276 T hT) h).2

theorem schemes_curves_eq_lem_2160 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u})
    (hT : T.CoreArithmeticModelNs) :
    T.ideal = idealIdealDef_36 T.boundary T.ideal * IsIdealIdealExistsPred6 T.boundary T.ideal :=
  (hG.schemes_curves_prop_lem_1276 T hT).eq_mul

theorem schemes_curves_eq_lem_116 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u})
    (hT : T.CoreArithmeticModelNs) (hE : T.boundary = []) :
    IsIdealIdealExistsPred6 T.boundary T.ideal = T.ideal := by
  have h : SchemesCurvesNs874 T.boundary T.ideal ⊤ T.ideal := by
    rw [hE]
    exact ideal_prop_lem_40 T.ideal
  exact schemes_curves_eq_of_ideal_scheme_lem_978 hG T hT ⊤ T.ideal h

theorem schemes_curves_eq_lem_1872 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u})
    (hT : T.CoreArithmeticModelNs) (hE : T.boundary = []) :
    idealIdealDef_36 T.boundary T.ideal = ⊤ := by
  have h : SchemesCurvesNs874 T.boundary T.ideal ⊤ T.ideal := by
    rw [hE]
    exact ideal_prop_lem_40 T.ideal
  exact hG.schemes_curves_eq_of_ideal_lem_428 T hT ⊤ T.ideal h

theorem schemes_curves_eq_of_ideal_lem_330 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (E' : List T.scheme.IdealSheafData) (hE : SchemesCurvesNs932.SchemesCurvesNs256 T.boundary E')
    (hT' : (T.idealDef_138 E').CoreArithmeticModelNs) :
    IsIdealIdealExistsPred6 E' T.ideal = IsIdealIdealExistsPred6 T.boundary T.ideal := by
  have h0 : SchemesCurvesNs874 E' T.ideal (idealIdealDef_36 E' T.ideal)
      (IsIdealIdealExistsPred6 E' T.ideal) :=
    hG.schemes_curves_prop_lem_1276 (T.idealDef_138 E') hT'
  have h1 : SchemesCurvesNs874 T.boundary T.ideal (idealIdealDef_36 E' T.ideal)
      (IsIdealIdealExistsPred6 E' T.ideal) :=
    (schemes_curves_iff_of_ideal_lem_4 hE T.ideal (idealIdealDef_36 E' T.ideal)
      (IsIdealIdealExistsPred6 E' T.ideal)).mpr h0
  exact (schemes_curves_eq_of_ideal_scheme_lem_978 hG T hT _ _ h1).symm

theorem schemes_curves_eq_of_ideal_lem_114 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (E' : List T.scheme.IdealSheafData) (hE : SchemesCurvesNs932.SchemesCurvesNs256 T.boundary E')
    (hT' : (T.idealDef_138 E').CoreArithmeticModelNs) :
    idealIdealDef_36 E' T.ideal = idealIdealDef_36 T.boundary T.ideal := by
  have h := hG.schemes_curves_prop_lem_1276 T hT
  have h' : SchemesCurvesNs874 E' T.ideal (idealIdealDef_36 T.boundary T.ideal)
      (IsIdealIdealExistsPred6 T.boundary T.ideal) :=
    (schemes_curves_iff_of_ideal_lem_4 hE T.ideal (idealIdealDef_36 T.boundary T.ideal)
      (IsIdealIdealExistsPred6 T.boundary T.ideal)).1 h
  exact hG.schemes_curves_eq_of_ideal_lem_428 (T.idealDef_138 E') hT'
    (idealIdealDef_36 T.boundary T.ideal) (IsIdealIdealExistsPred6 T.boundary T.ideal) h'

theorem schemes_curves_eq_of_scheme_lem_790 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.schemesCurvesDef_52 = q)
    (hT' : (T.schemeDef_36 Y q h).CoreArithmeticModelNs) :
    IsIdealIdealExistsPred6 (T.schemeDef_36 Y q h).boundary (T.schemeDef_36 Y q h).ideal =
      (IsIdealIdealExistsPred6 T.boundary T.ideal).comap h := by
  have hsplit : SchemesCurvesNs874 T.boundary T.ideal (idealIdealDef_36 T.boundary T.ideal)
      (IsIdealIdealExistsPred6 T.boundary T.ideal) := hG.schemes_curves_prop_lem_1276 T hT
  have analyticMatrixDef : SchemesCurvesNs874 (T.schemeDef_36 Y q h).boundary (T.schemeDef_36 Y q h).ideal
      ((idealIdealDef_36 T.boundary T.ideal).comap h)
      ((IsIdealIdealExistsPred6 T.boundary T.ideal).comap h) :=
    hG.prop_fld_970 T hT Y q h hq hT' (idealIdealDef_36 T.boundary T.ideal)
      (IsIdealIdealExistsPred6 T.boundary T.ideal) hsplit
  exact schemes_curves_eq_of_ideal_scheme_lem_978 hG (T.schemeDef_36 Y q h) hT'
    ((idealIdealDef_36 T.boundary T.ideal).comap h)
    ((IsIdealIdealExistsPred6 T.boundary T.ideal).comap h) analyticMatrixDef

theorem schemes_curves_eq_of_scheme_lem_1164 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.schemesCurvesDef_52 = q)
    (hT' : (T.schemeDef_36 Y q h).CoreArithmeticModelNs) :
    idealIdealDef_36 (T.schemeDef_36 Y q h).boundary (T.schemeDef_36 Y q h).ideal =
      (idealIdealDef_36 T.boundary T.ideal).comap h := by
  have h0 : SchemesCurvesNs874 T.boundary T.ideal (idealIdealDef_36 T.boundary T.ideal)
      (IsIdealIdealExistsPred6 T.boundary T.ideal) :=
    hG.schemes_curves_prop_lem_1276 T hT
  have h1 : SchemesCurvesNs874 (T.schemeDef_36 Y q h).boundary (T.schemeDef_36 Y q h).ideal
      ((idealIdealDef_36 T.boundary T.ideal).comap h)
      ((IsIdealIdealExistsPred6 T.boundary T.ideal).comap h) :=
    hG.prop_fld_970 T hT Y q h hq hT'
      (idealIdealDef_36 T.boundary T.ideal) (IsIdealIdealExistsPred6 T.boundary T.ideal) h0
  exact hG.schemes_curves_eq_of_ideal_lem_428 (T.schemeDef_36 Y q h) hT'
    ((idealIdealDef_36 T.boundary T.ideal).comap h)
    ((IsIdealIdealExistsPred6 T.boundary T.ideal).comap h) h1

theorem schemes_curves_eq_of_ideal_scheme_lem_1022 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u})
    (hT : T.CoreArithmeticModelNs) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.schemesCurvesDef_52 = q)
    (hT' : (T.schemeDef_36 Y q h).CoreArithmeticModelNs) (E' : List Y.IdealSheafData)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E')
    (hT'' : ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs) :
    IsIdealIdealExistsPred6 E' (T.ideal.comap h) = (IsIdealIdealExistsPred6 T.boundary T.ideal).comap h := by
  have h0 : SchemesCurvesNs874 T.boundary T.ideal (idealIdealDef_36 T.boundary T.ideal)
      (IsIdealIdealExistsPred6 T.boundary T.ideal) :=
    hG.schemes_curves_prop_lem_1276 T hT
  have h1 : SchemesCurvesNs874 (T.schemeDef_36 Y q h).boundary (T.schemeDef_36 Y q h).ideal
      ((idealIdealDef_36 T.boundary T.ideal).comap h)
      ((IsIdealIdealExistsPred6 T.boundary T.ideal).comap h) :=
    hG.prop_fld_970 T hT Y q h hq hT'
      (idealIdealDef_36 T.boundary T.ideal) (IsIdealIdealExistsPred6 T.boundary T.ideal) h0
  have h2 : IsIdealIdealExistsPred6 (T.schemeDef_36 Y q h).boundary (T.schemeDef_36 Y q h).ideal
      = (IsIdealIdealExistsPred6 T.boundary T.ideal).comap h :=
    schemes_curves_eq_of_ideal_scheme_lem_978 hG (T.schemeDef_36 Y q h) hT'
      ((idealIdealDef_36 T.boundary T.ideal).comap h)
      ((IsIdealIdealExistsPred6 T.boundary T.ideal).comap h) h1
  have h3 : IsIdealIdealExistsPred6 E' (T.ideal.comap h)
      = IsIdealIdealExistsPred6 (T.schemeDef_36 Y q h).boundary (T.schemeDef_36 Y q h).ideal :=
    schemes_curves_eq_of_ideal_lem_330 hG (T.schemeDef_36 Y q h) hT' E' hE hT''
  exact h3.trans h2

theorem schemes_curves_eq_of_ideal_scheme_lem_378 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u})
    (hT : T.CoreArithmeticModelNs) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.schemesCurvesDef_52 = q)
    (hT' : (T.schemeDef_36 Y q h).CoreArithmeticModelNs) (E' : List Y.IdealSheafData)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E')
    (hT'' : ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs) :
    idealIdealDef_36 E' (T.ideal.comap h) = (idealIdealDef_36 T.boundary T.ideal).comap h := by
  have h1 := hG.schemes_curves_eq_of_ideal_lem_114 (T.schemeDef_36 Y q h) hT' E' hE hT''
  have h2 := hG.schemes_curves_eq_of_scheme_lem_1164 T hT Y q h hq hT'
  exact h1.trans h2

theorem schemes_curves_eq_lem_1398 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.injDef L f).CoreArithmeticModelNs) :
    IsIdealIdealExistsPred6 (T.injDef L f).boundary (T.injDef L f).ideal =
      (IsIdealIdealExistsPred6 T.boundary T.ideal).comap
        (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) := by
  have hsplit : SchemesCurvesNs874 T.boundary T.ideal (idealIdealDef_36 T.boundary T.ideal)
      (IsIdealIdealExistsPred6 T.boundary T.ideal) := hG.schemes_curves_prop_lem_1276 T hT
  have hbc := hG.prop_fld_1248 T hT L f hT' (idealIdealDef_36 T.boundary T.ideal)
    (IsIdealIdealExistsPred6 T.boundary T.ideal) hsplit
  exact schemes_curves_eq_of_ideal_scheme_lem_978 hG (T.injDef L f) hT' _ _ hbc

theorem schemes_curves_eq_lem_326 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.injDef L f).CoreArithmeticModelNs) :
    idealIdealDef_36 (T.injDef L f).boundary (T.injDef L f).ideal =
      (idealIdealDef_36 T.boundary T.ideal).comap
        (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) := by
  have h0 : SchemesCurvesNs874 T.boundary T.ideal (idealIdealDef_36 T.boundary T.ideal)
      (IsIdealIdealExistsPred6 T.boundary T.ideal) :=
    hG.schemes_curves_prop_lem_1276 T hT
  have h1 : SchemesCurvesNs874 (T.injDef L f).boundary (T.injDef L f).ideal
      ((idealIdealDef_36 T.boundary T.ideal).comap
        (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)))
      ((IsIdealIdealExistsPred6 T.boundary T.ideal).comap
        (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))) :=
    hG.prop_fld_1248 T hT L f hT' (idealIdealDef_36 T.boundary T.ideal)
      (IsIdealIdealExistsPred6 T.boundary T.ideal) h0
  exact hG.schemes_curves_eq_of_ideal_lem_428 (T.injDef L f) hT'
    ((idealIdealDef_36 T.boundary T.ideal).comap
      (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)))
    ((IsIdealIdealExistsPred6 T.boundary T.ideal).comap
      (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))) h1

theorem schemes_curves_eq_of_ideal_lem_198 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u})
    (hT : T.CoreArithmeticModelNs) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.injDef L f).CoreArithmeticModelNs)
    (E' : List (T.injDef L f).scheme.IdealSheafData)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef L f).boundary E')
    (hT'' : ((T.injDef L f).idealDef_138 E').CoreArithmeticModelNs) :
    IsIdealIdealExistsPred6 E'
        (T.ideal.comap (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))) =
      (IsIdealIdealExistsPred6 T.boundary T.ideal).comap
        (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) := by
  have h1 := hG.schemes_curves_eq_of_ideal_lem_330 (T.injDef L f) hT' E' hE hT''
  have h2 := hG.schemes_curves_eq_lem_1398 T hT L f hT'
  exact h1.trans h2

theorem schemes_curves_eq_of_ideal_lem_162 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u})
    (hT : T.CoreArithmeticModelNs) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.injDef L f).CoreArithmeticModelNs)
    (E' : List (T.injDef L f).scheme.IdealSheafData)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef L f).boundary E')
    (hT'' : ((T.injDef L f).idealDef_138 E').CoreArithmeticModelNs) :
    idealIdealDef_36 E'
        (T.ideal.comap (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))) =
      (idealIdealDef_36 T.boundary T.ideal).comap
        (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) := by
  have h1 := hG.schemes_curves_eq_of_ideal_lem_114 (T.injDef L f) hT' E' hE hT''
  have h2 := hG.schemes_curves_eq_lem_326 T hT L f hT'
  exact h1.trans h2

end SchemesCurvesNs656

end SchemesCurvesNs936

end
