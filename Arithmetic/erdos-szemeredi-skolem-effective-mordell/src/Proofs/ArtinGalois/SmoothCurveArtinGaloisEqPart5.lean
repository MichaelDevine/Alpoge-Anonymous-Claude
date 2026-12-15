import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace ArtinGaloisNs418

open CategoryTheory AlgebraicGeometry Topology IntermediateField

variable {F : Type} [Field F] (C : SmoothCurve F)

lemma artin_galois_eq_lem_7100 (h_finrank_le_hyp_168 : IdealStruct20) (h_det_le_hyp : SchemesCurvesStruct192) (h_step_hyp_22614 : SchemesCurvesNs632) (x : C.X) :
    ∃ (U : C.X.Opens) (B : Subalgebra F C.field) (z : C.field), x ∈ U ∧
      (B : Set C.field) = submoduleDef_2 U ∧ IsDedekindDomain B ∧ IsFractionRing B C.field ∧
      Transcendental F z ∧ FiniteDimensional F⟮z⟯ C.field := by
  obtain ⟨U, B, z, hx, -, hB, hc⟩ :=
    h_step_hyp_22614 F C.field C.X C.hom (RingEquiv.refl _) (fun _ => rfl) x
  have h_eq_hyp_4964 := h_det_le_hyp F C.field B z hc
  obtain ⟨hfr, hz, het⟩ := hc
  have h_sum_eq_hyp_18 : IsFractionRing B.val.range C.field := by rw [Subalgebra.range_val]; exact hfr
  obtain ⟨h_step_hyp_45892, hsep, hfin, -⟩ := h_finrank_le_hyp_168 F B C.field ⟨z, hz⟩ B.val het h_eq_hyp_4964.2.2.2 h_sum_eq_hyp_18
  have h_eq_hyp_6606 := h_step_hyp_45892.val_fld_3698
  rw [Subalgebra.range_val] at h_eq_hyp_6606
  refine ⟨U, B, z, hx, ?_, h_eq_hyp_6606, hfr, hsep.1, hfin⟩
  rw [hB]
  ext f
  simp

lemma combinatorics_graph_subset_of_ideal_prime_lem {x y : C.X} (h : x ⤳ y) : localRing y ≤ localRing x := by
  rintro f ⟨a, rfl⟩
  refine ⟨(C.X.presheaf.stalkSpecializes h).hom a, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra]
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]

lemma schemes_curves_exists_lem_254 : localRing (genericPoint C.X) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  refine ⟨f, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra, TopCat.Presheaf.stalkSpecializes_refl]
  rfl

lemma artin_galois_ne_lem_98 (hO : ValAbsStruct8) (h_finrank_le_hyp_168 : IdealStruct20) (h_det_le_hyp : SchemesCurvesStruct192) (hS : IsWeightedHomogPrimeTotDegExistsPred)
    (h_step_hyp_22614 : SchemesCurvesNs632) (x : C.X) (W : ValuationSubring C.field) (hW : Dominates W (localRing x)) :
    W.toSubring = localRing x ∧ (W ≠ ⊤ → IsCoatom W) := by
  obtain ⟨U, B, z, hx, hB, h_eq_hyp_6606, hfr, -, -⟩ := artin_galois_eq_lem_7100 C h_finrank_le_hyp_168 h_det_le_hyp h_step_hyp_22614 x
  have hgen : genericPoint C.X ∈ U :=
    ((genericPoint_spec C.X).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩
  have h_ne_zero_hyp_872 : ∀ f ∈ B, f ∈ localRing x := fun f hf =>
    ((hS F C.X C.hom U hgen).2.1 f).1 (hB ▸ hf) x hx
  have h_step_hyp_63208 : IsDedekindDomain B.toSubring := h_eq_hyp_6606
  have h_sum_eq_hyp_18 : IsFractionRing B.toSubring C.field := hfr
  have h_mem_hyp_3230 : ((B.toSubring : Subring C.field) : Set C.field) ⊆ W := fun f hf => hW.1 (h_ne_zero_hyp_872 f hf)
  obtain ⟨hunit, h_step_hyp_56872⟩ := (hO C.field B.toSubring h_step_hyp_63208 h_sum_eq_hyp_18).2.2 W h_mem_hyp_3230
  refine ⟨?_, fun coeff_ne_zero_of_val_lem => (h_step_hyp_56872 coeff_ne_zero_of_val_lem).2⟩
  ext f
  constructor
  · intro hf
    obtain ⟨s, hs, core_arithmetic_eq_lem_15176, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := hunit f hf
    have hs0 : s ≠ 0 := by rintro rfl; simp at core_arithmetic_eq_lem_15176
    have hinv : s⁻¹ ∈ localRing x := hW.2 s (h_ne_zero_hyp_872 s hs) core_arithmetic_eq_lem_15176
    have : f = s⁻¹ * (s * f) := by field_simp
    rw [this]
    exact (localRing x).mul_mem hinv (h_ne_zero_hyp_872 _ polynomial_rings_eq_of_mvpoly_poly_lem_1140)
  · intro hf
    exact hW.1 hf

lemma card_exists_lem_54 (hS : IsWeightedHomogPrimeTotDegExistsPred) (x : C.X) :
    ∃ W : ValuationSubring C.field, Dominates W (localRing x) ∧ Over F W := by
  obtain ⟨W, hle, hloc⟩ :=
    (LocalSubring.range (algebraMap (C.X.presheaf.stalk x) C.field)).exists_le_valuationSubring
  have hdom : Dominates W (localRing x) := by
    refine ⟨fun f hf => hle hf, fun f hf core_arithmetic_eq_lem_15176 => ?_⟩
    have hu : IsUnit (Subring.inclusion hle ⟨f, hf⟩) :=
      (ValuationSubring.valuation_eq_one_iff W _).mpr core_arithmetic_eq_lem_15176
    obtain ⟨b, hb⟩ := (hloc.map_nonunit _ hu).exists_right_inv
    have hb' : f * (b : C.field) = 1 := congrArg Subtype.val hb
    rw [← eq_inv_of_mul_eq_one_right hb']
    exact b.2
  refine ⟨W, hdom, fun c => hdom.1 ?_⟩
  have h1 := (hS F C.X C.hom ⊤ trivial).1 c
  exact ((hS F C.X C.hom ⊤ trivial).2.1 _).1 h1 x trivial

end ArtinGaloisNs418

theorem artin_galois_eq_lem_3920 : IsCoreArithmeticEqPred2910 := by
  intro hO h_finrank_le_hyp_168 h_det_le_hyp hCe hS h_step_hyp_22614 F _ C
  refine ⟨?_, ?_⟩
  · obtain ⟨-, -, z, -, -, -, -, hz, hfin⟩ :=
      ArtinGaloisNs418.artin_galois_eq_lem_7100 C h_finrank_le_hyp_168 h_det_le_hyp h_step_hyp_22614 (genericPoint C.X)
    exact ⟨z, hz, hfin⟩
  choose h_step_hyp_30114 hWx val_fld_1804 using ArtinGaloisNs418.card_exists_lem_54 C hS
  have heq : ∀ x, (h_step_hyp_30114 x).toSubring = localRing x := fun x =>
    (ArtinGaloisNs418.artin_galois_ne_lem_98 C hO h_finrank_le_hyp_168 h_det_le_hyp hS h_step_hyp_22614 x (h_step_hyp_30114 x) (hWx x)).1
  let g : C.X → {W : ValuationSubring C.field // Over F W} := fun x => ⟨h_step_hyp_30114 x, val_fld_1804 x⟩
  have hinj : Function.Injective g := by
    intro x y hxy
    have h_step_hyp_896 : h_step_hyp_30114 x = h_step_hyp_30114 y := congrArg Subtype.val hxy
    refine (hCe F C.X C.hom (h_step_hyp_30114 x) (val_fld_1804 x)).unique (hWx x) ?_
    rw [h_step_hyp_896]
    exact hWx y
  have hsurj : Function.Surjective g := by
    rintro ⟨W, hW⟩
    obtain ⟨x, hx, -⟩ := hCe F C.X C.hom W hW
    refine ⟨x, Subtype.ext (ValuationSubring.toSubring_injective ?_)⟩
    rw [heq, (ArtinGaloisNs418.artin_galois_ne_lem_98 C hO h_finrank_le_hyp_168 h_det_le_hyp hS h_step_hyp_22614 x W hx).1]
  refine ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, fun x => ⟨heq x, fun coeff_ne_zero_of_val_lem => ?_⟩⟩
  change h_step_hyp_30114 x ≠ ⊤ at coeff_ne_zero_of_val_lem
  refine ⟨?_, ?_⟩
  · rw [← closure_subset_iff_isClosed]
    intro y hy
    rw [← specializes_iff_mem_closure] at hy
    have hle : h_step_hyp_30114 y ≤ h_step_hyp_30114 x := by
      intro f hf
      have hf' : f ∈ localRing y := by rw [← heq]; exact hf
      have := ArtinGaloisNs418.combinatorics_graph_subset_of_ideal_prime_lem C hy hf'
      rw [← heq] at this
      exact this
    have h_mem_hyp_4048 : h_step_hyp_30114 y ≠ ⊤ := fun h => coeff_ne_zero_of_val_lem (top_le_iff.mp (h ▸ hle))
    have h_step_hyp_10690 := (ArtinGaloisNs418.artin_galois_ne_lem_98 C hO h_finrank_le_hyp_168 h_det_le_hyp hS h_step_hyp_22614 y (h_step_hyp_30114 y) (hWx y)).2 h_mem_hyp_4048
    have : h_step_hyp_30114 y = h_step_hyp_30114 x := by
      rcases hle.lt_or_eq with hlt | h
      · exact absurd (h_step_hyp_10690.2 _ hlt) coeff_ne_zero_of_val_lem
      · exact h
    exact hinj (Subtype.ext this)
  · rintro rfl
    apply coeff_ne_zero_of_val_lem
    apply ValuationSubring.toSubring_injective
    rw [heq, ArtinGaloisNs418.schemes_curves_exists_lem_254]
    rfl

end Arithmetic2.SmoothCurve
