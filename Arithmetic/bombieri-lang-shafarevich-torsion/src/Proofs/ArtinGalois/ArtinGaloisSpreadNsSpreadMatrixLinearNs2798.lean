import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart3
import Proofs.ArtinGalois.HyperbolicArtinGalois982
import Proofs.PolynomialRings.PolynomialRingsNs2182PolynomialRingsEq

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.Log2.ArtinGaloisSpreadNs

section Spread

variable {σ τ : Type} (ι : τ → σ)

def MatrixLinearNs2798 {L : Type} [Zero L] (y : τ → L) : σ → L := Function.extend ι y 0

def mvpolyPolyInjDef {R : Type} [CommRing R] (P : MvPolynomial σ R) : MvPolynomial τ R :=
  aeval (MatrixLinearNs2798 ι X) P

variable {ι}

theorem witt_subspace_eq_zero_of_inj_lem {L : Type} [Zero L] (hι : Function.Injective ι) (y : τ → L) (j : τ) :
    MatrixLinearNs2798 ι y (ι j) = y j :=
  hι.extend_apply y 0 j

theorem witt_subspace_eq_zero_lem_202 {L : Type} [Zero L] (y : τ → L) {i : σ}
    (hi : i ∉ Set.range ι) :
    MatrixLinearNs2798 ι y i = 0 := by
  rw [MatrixLinearNs2798, Function.extend_apply' _ _ _ hi, Pi.zero_apply]

theorem artin_galois_eq_of_inj_lem_20 {L : Type} [Zero L] (hι : Function.Injective ι) (x : σ → L)
    (hx : ∀ i ∉ Set.range ι, x i = 0) : MatrixLinearNs2798 ι (x ∘ ι) = x := by
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    exact witt_subspace_eq_zero_of_inj_lem hι _ j
  · rw [witt_subspace_eq_zero_lem_202 _ hi, hx i hi]

theorem convex_measure_eq_lem_1178 {L : Type} [MulZeroClass L] (hι : Function.Injective ι) (c : L)
    (y : τ → L) :
    MatrixLinearNs2798 ι (c • y) = c • MatrixLinearNs2798 ι y := by
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    simp only [Pi.smul_apply, witt_subspace_eq_zero_of_inj_lem hι]
  · simp only [Pi.smul_apply, witt_subspace_eq_zero_lem_202 _ hi, smul_zero]

theorem inj_prop_lem_170 {L : Type} [Zero L] (hι : Function.Injective ι) :
    Function.Injective (MatrixLinearNs2798 (L := L) ι) := by
  intro y y' h
  funext j
  rw [← witt_subspace_eq_zero_of_inj_lem hι y j, ← witt_subspace_eq_zero_of_inj_lem hι y' j, h]

theorem artin_galois_eq_of_mvpoly_poly_lem_334 {R L : Type} [CommRing R] [CommRing L] [Algebra R L]
    (hι : Function.Injective ι) (y : τ → L) (P : MvPolynomial σ R) :
    aeval y (mvpolyPolyInjDef ι P) = aeval (MatrixLinearNs2798 ι y) P := by
  change aeval y (bind₁ (MatrixLinearNs2798 ι X) P) = _
  rw [aeval_bind₁]
  congr 2
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    rw [witt_subspace_eq_zero_of_inj_lem hι, witt_subspace_eq_zero_of_inj_lem hι, aeval_X]
  · rw [witt_subspace_eq_zero_lem_202 _ hi, witt_subspace_eq_zero_lem_202 _ hi, map_zero]

theorem artin_galois_prop_of_mvpoly_poly_lem_276 {R : Type} [CommRing R] (hι : Function.Injective ι)
    {P : MvPolynomial σ R} {e : ℕ} (hP : P.IsHomogeneous e) :
    (mvpolyPolyInjDef ι P).IsHomogeneous e := by
  have h := hP.aeval (MatrixLinearNs2798 ι X) (n := 1) fun i => by
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      rw [witt_subspace_eq_zero_of_inj_lem hι]
      exact isHomogeneous_X R j
    · rw [witt_subspace_eq_zero_lem_202 _ hi]
      exact isHomogeneous_zero _ _ _
  simpa [mvpolyPolyInjDef] using h

theorem artin_galois_eq_of_mvpoly_poly_lem_308 {R : Type} [CommRing R] (hι : Function.Injective ι)
    (G : MvPolynomial τ R) :
    mvpolyPolyInjDef ι (rename ι G) = G := by
  rw [mvpolyPolyInjDef, aeval_rename]
  have : (MatrixLinearNs2798 ι X ∘ ι : τ → MvPolynomial τ R) = X := funext fun j => witt_subspace_eq_zero_of_inj_lem hι _ j
  rw [this, aeval_X_left_apply]

end Spread

section Model

variable {F : Type} [Field F] (V : PolynomialRingsNs1224 F)

theorem mvpoly_poly_ideal_iff_lem_10 (i : Fin (V.M + 1)) : V.artinGaloisDef_50 i = 0 ↔ X i ∈ V.ideal := by
  rw [PolynomialRingsNs1224.artinGaloisDef_50, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem]

theorem mvpoly_poly_mem_lem_88 (P : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.artinGaloisDef_50 P = algebraMap _ V.MvpolyPolyStruct28 (Ideal.Quotient.mk V.ideal P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply F (MvPolynomial (Fin (V.M + 1)) F ⧸ V.ideal)
      V.MvpolyPolyStruct28]
    rfl
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add]
  | mul_X p i hp => rw [map_mul, hp, aeval_X, PolynomialRingsNs1224.artinGaloisDef_50, map_mul, map_mul]

theorem artin_galois_iff_of_mvpoly_poly_lem_34 (P : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.artinGaloisDef_50 P = 0 ↔ P ∈ V.ideal := by
  rw [mvpoly_poly_mem_lem_88, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

variable {m : ℕ} {ι : Fin (m + 1) → Fin (V.M + 1)}

variable (ι) in
def artin_galois_eq_lem_56 : Fin (V.M + 1) → V.MvpolyPolyStruct28 := fun i => V.artinGaloisDef_50 i / V.artinGaloisDef_50 (ι 0)

variable (hS : ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι)
include hS

theorem artin_galois_ne_zero_lem_596 (j : Fin (m + 1)) : V.artinGaloisDef_50 (ι j) ≠ 0 := fun h =>
  (hS (ι j)).2 ⟨j, rfl⟩ ((mvpoly_poly_ideal_iff_lem_10 V _).1 h)

theorem mvpoly_poly_iff_lem_140 {i : Fin (V.M + 1)} (hi : i ∉ Set.range ι) : V.artinGaloisDef_50 i = 0 :=
  (mvpoly_poly_ideal_iff_lem_10 V i).2 (not_not.1 fun h => hi ((hS i).1 h))

theorem artin_galois_iff_of_mvpoly_poly_lem_20 {P : MvPolynomial (Fin (V.M + 1)) F} {e : ℕ}
    (hP : P.IsHomogeneous e) :
    aeval (artin_galois_eq_lem_56 V ι) P = 0 ↔ P ∈ V.ideal := by
  have hr : artin_galois_eq_lem_56 V ι = (V.artinGaloisDef_50 (ι 0))⁻¹ • V.artinGaloisDef_50 := funext fun i => by
    simp [artin_galois_eq_lem_56, div_eq_inv_mul]
  rw [hr, PolynomialRingsNs2182.polynomial_rings_eq_of_mvpoly_poly_lem_662 hP, mul_eq_zero, artin_galois_iff_of_mvpoly_poly_lem_34]
  simp [artin_galois_ne_zero_lem_596 V hS 0]

def artinGaloisDef_150 : Fin (m + 1) → V.SchemesCurvesStruct8 := fun j =>
  ⟨artin_galois_eq_lem_56 V ι (ι j),
    IntermediateField.subset_adjoin F _ ⟨ι j, ι 0, (hS (ι 0)).2 ⟨0, rfl⟩, rfl⟩⟩

theorem artin_galois_eq_lem_7638 (j : Fin (m + 1)) : (artinGaloisDef_150 V hS j : V.MvpolyPolyStruct28) = artin_galois_eq_lem_56 V ι (ι j) := rfl

theorem artin_galois_eq_lem_7704 : IntermediateField.adjoin F (Set.range (artinGaloisDef_150 V hS)) = ⊤ := by
  set A := IntermediateField.adjoin F (Set.range (artinGaloisDef_150 V hS)) with hA
  have hle : V.SchemesCurvesStruct8 ≤ A.map V.SchemesCurvesStruct8.val := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨i, j, hj, rfl⟩
    obtain ⟨b, rfl⟩ := (hS j).1 hj
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hi
      refine (IntermediateField.mem_map _).2 ⟨artinGaloisDef_150 V hS a / artinGaloisDef_150 V hS b,
        A.div_mem (IntermediateField.subset_adjoin F _ ⟨a, rfl⟩)
          (IntermediateField.subset_adjoin F _ ⟨b, rfl⟩), ?_⟩
      have h0 := artin_galois_ne_zero_lem_596 V hS 0
      have hb := artin_galois_ne_zero_lem_596 V hS b
      rw [map_div₀]
      change artin_galois_eq_lem_56 V ι (ι a) / artin_galois_eq_lem_56 V ι (ι b) = _
      simp only [artin_galois_eq_lem_56]
      field_simp
    · rw [mvpoly_poly_iff_lem_140 V hS hi, zero_div]
      exact zero_mem _
  rw [eq_top_iff]
  intro y _
  obtain ⟨y', hy', h_step_hyp_19990⟩ := (IntermediateField.mem_map _).1 (hle y.2)
  rwa [show y' = y from Subtype.ext h_step_hyp_19990] at hy'

abbrev convexMeasureDef_26 : ArtinGaloisNs80 F V.SchemesCurvesStruct8 where
  M := m
  x := artinGaloisDef_150 V hS
  x_zero := by
    apply Subtype.ext
    rw [artin_galois_eq_lem_7638]
    simp [artin_galois_eq_lem_56, artin_galois_ne_zero_lem_596 V hS 0]
  x_ne b h := by
    have h' := congrArg Subtype.val h
    rw [artin_galois_eq_lem_7638, ZeroMemClass.coe_zero] at h'
    exact div_ne_zero (artin_galois_ne_zero_lem_596 V hS b) (artin_galois_ne_zero_lem_596 V hS 0) h'
  adjoin_x := artin_galois_eq_lem_7704 V hS

theorem artin_galois_eq_of_mvpoly_poly_lem_302 (hι : Function.Injective ι) (P : MvPolynomial (Fin (V.M + 1)) F) :
    ((aeval (convexMeasureDef_26 V hS).x (mvpolyPolyInjDef ι P) : V.SchemesCurvesStruct8) : V.MvpolyPolyStruct28) =
      aeval (artin_galois_eq_lem_56 V ι) P := by
  have h := congrArg (fun f => f (mvpolyPolyInjDef ι P))
    (MvPolynomial.comp_aeval (f := (convexMeasureDef_26 V hS).x) V.SchemesCurvesStruct8.val)
  simp only [AlgHom.comp_apply] at h
  refine h.trans ?_
  change aeval (artin_galois_eq_lem_56 V ι ∘ ι) (mvpolyPolyInjDef ι P) = _
  rw [artin_galois_eq_of_mvpoly_poly_lem_334 hι, artin_galois_eq_of_inj_lem_20 hι]
  intro i hi
  simp [artin_galois_eq_lem_56, mvpoly_poly_iff_lem_140 V hS hi]

theorem artin_galois_iff_of_mvpoly_poly_lem_48 (hι : Function.Injective ι)
    {P : MvPolynomial (Fin (V.M + 1)) F} {e : ℕ} (hP : P.IsHomogeneous e) :
    aeval (convexMeasureDef_26 V hS).x (mvpolyPolyInjDef ι P) = 0 ↔ P ∈ V.ideal := by
  rw [← artin_galois_iff_of_mvpoly_poly_lem_20 V hS hP, ← artin_galois_eq_of_mvpoly_poly_lem_302 V hS hι P]
  simp

theorem artin_galois_iff_of_mvpoly_poly_lem_74 (hι : Function.Injective ι) {G : MvPolynomial (Fin (m + 1)) F}
    {e : ℕ}
    (hG : G.IsHomogeneous e) : aeval (convexMeasureDef_26 V hS).x G = 0 ↔ rename ι G ∈ V.ideal := by
  rw [← artin_galois_iff_of_mvpoly_poly_lem_48 V hS hι hG.rename_isHomogeneous,
    artin_galois_eq_of_mvpoly_poly_lem_308 hι]

variable {L : Type} [Field L] [Algebra F L]

omit hS in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_132 {x : Fin (V.M + 1) → L} (hx : x ≠ 0)
    (h : ∀ (P : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), P.IsHomogeneous e → P ∈ V.ideal →
      aeval x P = 0) : V.IsWittSubspacePropPred52 x := by
  refine ⟨hx, fun p hp => ?_⟩
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    h _ i (homogeneousComponent_isHomogeneous i p) (V.homogeneous p hp i)

theorem artin_galois_eq_zero_lem_130 {x : Fin (V.M + 1) → L} (hx : V.IsWittSubspacePropPred52 x) {i : Fin (V.M + 1)}
    (hi : i ∉ Set.range ι) : x i = 0 := by
  have h := hx.2 (X i) (not_not.1 fun h => hi ((hS i).1 h))
  rwa [aeval_X] at h

theorem artin_galois_prop_of_inj_lem_28 (hι : Function.Injective ι) {y : Fin (m + 1) → L}
    (hy : WittSubspaceNs904.IsArtinGaloisPropPred76 (convexMeasureDef_26 V hS) y) : V.IsWittSubspacePropPred52 (MatrixLinearNs2798 ι y) := by
  refine polynomial_rings_prop_of_mvpoly_poly_lem_132 V (fun h => hy.1 ?_) fun P e hP h_mem_hyp_3946 => ?_
  · funext j
    rw [← witt_subspace_eq_zero_of_inj_lem hι y j, h]
    rfl
  · rw [← artin_galois_eq_of_mvpoly_poly_lem_334 hι]
    exact hy.2 _ e (artin_galois_prop_of_mvpoly_poly_lem_276 hι hP)
      ((artin_galois_iff_of_mvpoly_poly_lem_48 V hS hι hP).2 h_mem_hyp_3946)

theorem artin_galois_eq_of_inj_lem_24 (hι : Function.Injective ι) {x : Fin (V.M + 1) → L}
    (hx : V.IsWittSubspacePropPred52 x) :
    MatrixLinearNs2798 ι (x ∘ ι) = x :=
  artin_galois_eq_of_inj_lem_20 hι x fun _ hi => artin_galois_eq_zero_lem_130 V hS hx hi

theorem artin_galois_prop_of_inj_lem_8 (hι : Function.Injective ι) {x : Fin (V.M + 1) → L} (hx : V.IsWittSubspacePropPred52 x) :
    WittSubspaceNs904.IsArtinGaloisPropPred76 (convexMeasureDef_26 V hS) (x ∘ ι) := by
  refine ⟨fun h => hx.1 ?_, fun G e hG h_ne_zero_hyp_1812 => ?_⟩
  · rw [← artin_galois_eq_of_inj_lem_24 V hS hι hx, h]
    funext i
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      exact witt_subspace_eq_zero_of_inj_lem hι _ j
    · exact witt_subspace_eq_zero_lem_202 _ hi
  · rw [← aeval_rename]
    exact hx.2 _ ((artin_galois_iff_of_mvpoly_poly_lem_74 V hS hι hG).1 h_ne_zero_hyp_1812)

end Model

end Arithmetic2.Hyperbolic.Log2.ArtinGaloisSpreadNs
