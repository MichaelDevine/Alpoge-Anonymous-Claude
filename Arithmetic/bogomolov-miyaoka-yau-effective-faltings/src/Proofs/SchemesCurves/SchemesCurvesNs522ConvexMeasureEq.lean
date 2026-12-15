import Proofs.SchemesCurves.SchemesCurvesNs522MatrixLinearEq

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12
open SchemesCurvesNs916

namespace SchemesCurvesNs468

theorem convex_measure_eq_of_measurable_lem {X : Scheme.{0}} (b : X ⟶ Spec (.of ℚ)) [LocallyOfFiniteType b] (O : X.Opens) (h : IsAffineOpen O)
    {L : Type} [Field L] (ρ : Γ(X, O) →+* L) : ∃ s : Finset Γ(X, O), ∀ C : Subring L, (∀ q : ℚ, (q : L) ∈ C) →
      (∀ x ∈ s, ρ x ∈ C) → ∀ x, ρ x ∈ C := by
  have f : (b.appLE ⊤ O le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType b inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨O, h⟩ le_top
  let _ := (b.appLE ⊤ O le_top).hom.toAlgebra
  obtain ⟨s, hs⟩ := f.out
  refine ⟨s, fun C hq hC x => ?_⟩
  have hx : x ∈ Algebra.adjoin Γ(Spec (.of ℚ), ⊤) (s : Set Γ(X, O)) := hs.ge trivial
  induction hx using Algebra.adjoin_induction with
  | mem x m => exact hC x m
  | algebraMap r =>
    obtain ⟨q, rfl⟩ := (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv.surjective r
    have := eq_ratCast ((ρ.comp (algebraMap Γ(Spec (.of ℚ), ⊤) Γ(X, O))).comp
      (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv.toRingHom) q
    exact (show ρ _ = _ from this) ▸ hq q
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | mul x y _ _ p q => rw [map_mul]; exact mul_mem p q

def card_eq_lem_12 {K L : Type} [Field K] [Field L] [Algebra K L] (d : Derivation K L L) : Subring L where
  carrier := {x | d x = 0}
  mul_mem' p q := by simp_all
  one_mem' := by simp
  add_mem' p q := by simp_all
  zero_mem' := by simp
  neg_mem' p := by simp_all

end SchemesCurvesNs468

theorem schemes_curves_prop_of_scheme_lem_234 (h : SchemesCurvesStruct144) : IsMvpolyPolyFinrankExistsPred102 := by
  classical
  intro K L _ _ _ _ Φ d S U hU
  obtain ⟨γ, g⟩ := h.val_fld_5252 K L Φ d S
  obtain ⟨y, n⟩ := polynomial_rings_prop_lem_22 S hU
  obtain ⟨T, matrix_linear_ne_zero_lem_350, h_step_hyp_38604⟩ := (g y n.1).2.2.2
  have co := (witt_subspace_eq_of_mvpoly_poly_lem_350 Φ.toAbelianHeightsNs544).2.1
  have ul := core_arithmetic_eq_lem_13762.val_fld_3774 Φ.X
  have ev : ∀ᶠ z in nhds y, IsUnitAt z (Φ.log_eq_lem_2 y / Φ.log_eq_lem_2 z) ∧ ∀ f ∈ T, f ∈ localRing z :=
    (co y).and ((eventually_all_finset T).2 fun f m => (ul.1 f).1.mem_nhds (matrix_linear_ne_zero_lem_350 f m))
  obtain ⟨_, ⟨O, mvpolyPolyIdealDef_66, rfl⟩, polynomial_rings_eq_lem_7340, sub⟩ := Φ.X.isBasis_affineOpens.mem_nhds_iff.1 ev
  have core_arithmetic_eq_lem_11810 : genericPoint Φ.X ∈ O := ((genericPoint_spec Φ.X).specializes (Set.mem_univ _)).mem_open O.2 polynomial_rings_eq_lem_7340
  have val_mem_fld := n.1.mem_open O.2 polynomial_rings_eq_lem_7340
  obtain ⟨ρ, hρ⟩ := hom O core_arithmetic_eq_lem_11810 val_mem_fld
  obtain ⟨s, hs⟩ := SchemesCurvesNs468.convex_measure_eq_of_measurable_lem (Φ.π ≫ Φ.b) O mvpolyPolyIdealDef_66 ρ
  obtain ⟨-, sec, fr⟩ := core_arithmetic_eq_lem_13762.sections' ℚ Φ.X (Φ.π ≫ Φ.b) O core_arithmetic_eq_lem_11810
  have reg := fun a z m => (ul.2.2 O core_arithmetic_eq_lem_11810 a z m).1
  refine ⟨s.image ρ, γ y, ?_, ?_, fun U' r m => ?_⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨a, -, rfl⟩
    exact coeff_mem_of_mvpoly_poly_lem (n.2 _ (reg a y polynomial_rings_eq_lem_7340)) (hρ a)
  · by_contra! z
    have all : ∀ a, d (ρ a) = 0 := hs (SchemesCurvesNs468.card_eq_lem_12 d) (fun q => by
      rw [← map_ratCast (algebraMap K L)]; exact d.map_algebraMap _) fun x m => z _ (Finset.mem_image_of_mem _ m)
    obtain ⟨f, supp_coeff_eq_lem_2, e, sl, val_exists_lem_42⟩ := schemes_curves_exists_lem S
    obtain ⟨f', hf⟩ := ex supp_coeff_eq_lem_2
    obtain ⟨e', he⟩ := ex val_exists_lem_42.2.1
    obtain ⟨_, ⟨_, a, rfl⟩, a0, polynomial_rings_eq_lem_3548, _, b, artin_galois_le_lem_2990⟩ := (fr mvpolyPolyIdealDef_66).1 _ val_mem_fld f supp_coeff_eq_lem_2
    have h_ne_zero_hyp_606 := (mvpoly_poly_iff_lem (hρ a)).2 ⟨a0, reg a _ val_mem_fld, polynomial_rings_eq_lem_3548⟩
    have := all b
    rw [matrix_linear_eq_of_mvpoly_poly_lem_8 (hρ b) (artin_galois_le_lem_2990 ▸ mul (hρ a) hf), d.leibniz, all, smul_zero, add_zero, smul_eq_mul] at this
    have k := (g _ specializes_rfl).2.2.1 f e f' e' sl hf he
    rw [(mul_eq_zero.1 this).resolve_left h_ne_zero_hyp_606, zero_pow Φ.pos.ne'] at k
    exact pow_ne_zero _ (mul_ne_zero ((mvpoly_poly_iff_lem he).2 val_exists_lem_42) (g _ specializes_rfl).1) k.symm
  · have val : ∀ f, (∀ z ∈ O, f ∈ localRing z) → ∃ w ∈ U', Value2 S.q f w := fun f hf => by
      obtain ⟨_, a, rfl⟩ := (sec f).2 hf
      exact ⟨ρ a, hs U'.toSubring r (fun x IsMatrixLinearLePred76 => m _ (Finset.mem_image_of_mem _ IsMatrixLinearLePred76)) a, hρ a⟩
    refine ⟨h_step_hyp_38604 U' fun f supp_coeff_eq_lem_2 => val f fun z witt_subspace_eq_lem_2366 => (sub witt_subspace_eq_lem_2366).2 f supp_coeff_eq_lem_2, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨a, -, rfl⟩
    have sl : ∀ z ∈ O, ∃ e ∈ localRing z, Φ.WittSubspaceWeightsNs (Φ.log_eq_lem_2 y) (Φ.X.presheaf.germ O _ core_arithmetic_eq_lem_11810 a) e := fun z witt_subspace_eq_lem_2366 => by
      obtain ⟨e, polynomial_rings_mem_lem_312, polynomial_rings_eq_lem_2330⟩ := (core_arithmetic_eq_lem_13762.val_fld_5828 Φ.toSchemesCurvesNs914 z).2.2.2 _ (reg a z witt_subspace_eq_lem_2366)
      refine ⟨_, mul_mem (mul_mem polynomial_rings_mem_lem_312 ((witt_subspace_eq_of_mvpoly_poly_lem_350 Φ.toAbelianHeightsNs544).2.2 z).1) (sub witt_subspace_eq_lem_2366).1.2.2, polynomial_rings_eq_lem_2330.trans ?_⟩
      rw [inv_div, mul_assoc, div_mul_cancel₀ _ (val_ne_zero_lem_28 co y), AbelianHeightsNs544.log_eq_lem_2, mul_assoc,
        mul_div_cancel₀ _ (val_ne_zero_lem_28 (witt_subspace_eq_of_mvpoly_poly_lem_350 _).1 z)]
    obtain ⟨e, -, polynomial_rings_eq_lem_2330⟩ := sl y polynomial_rings_eq_lem_7340
    obtain ⟨w, submodule_eq_lem_196, hw⟩ := val e fun z witt_subspace_eq_lem_2366 => by
      obtain ⟨e', polynomial_rings_mem_lem_312, h_step_hyp_27682⟩ := sl z witt_subspace_eq_lem_2366
      rwa [mul_right_cancel₀ (val_ne_zero_lem_28 co y) (smul_left_injective Φ.K Φ.ne (polynomial_rings_eq_lem_2330.symm.trans h_step_hyp_27682))]
    rw [MatrixLinearNs108 g n.1 polynomial_rings_eq_lem_2330 (hρ a) hw U']
    exact mul_le_of_le_one_left' ((U'.valuation_le_one_iff _).2 submodule_eq_lem_196)

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
