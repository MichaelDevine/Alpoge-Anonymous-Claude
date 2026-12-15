module
public import Proofs.AbelianHeights.AbelianHeightsNs52DerivSurjIff

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52

open AbcStatement Polynomial WeierstrassCurve

namespace ArtinGaloisNs2672

theorem artin_galois_eq_lem_8334 {S : Type} [Field S] [Algebra ℚ S] [Algebra S ℂ]
    [IsScalarTower ℚ S ℂ] [Algebra.IsAlgebraic ℚ S] {z : ℂ} (hz : IsIntegral S z) :
    ∃ z' : Algebraic2, (z' : ℂ) = z :=
  ⟨⟨z, mem_algebraicClosure_iff.2 (hz.trans_isAlgebraic (R := ℚ))⟩, rfl⟩

theorem artin_galois_eq_lem_6046 (W : WeierstrassCurve Algebraic2) (x y : ℂ) (h)
    (h2 : 2 • (.some x y h : (W.map (algebraMap Algebraic2 ℂ)).toAffine.Point) = 0) :
    (∃ x' : Algebraic2, (x' : ℂ) = x) ∧ ∃ y' : Algebraic2, (y' : ℂ) = y := by
  have hneg := eq_neg_of_add_eq_zero_left (by rwa [two_smul] at h2)
  rw [Affine.Point.neg_some, Affine.Point.some.injEq] at hneg
  have hy : 2 * y + algebraMap Algebraic2 ℂ W.a₁ * x + algebraMap Algebraic2 ℂ W.a₃ = 0 := by
    have := hneg.2
    simp only [Affine.negY, map_a₁, map_a₃] at this
    linear_combination this
  have heq := (Affine.equation_iff _ _).1 h.1
  simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at heq
  set q : Algebraic2[X] := C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆ with hq
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
    intro h0
    have := congrArg (coeff · 3) h0
    simp [hq] at this
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval x q = 0 := by
    simp only [hq, map_add, map_mul, aeval_C, aeval_X, map_pow, b₂, b₄, b₆, map_ofNat]
    linear_combination (-4 : ℂ) * heq +
      (2 * y + algebraMap Algebraic2 ℂ W.a₁ * x + algebraMap Algebraic2 ℂ W.a₃) * hy
  obtain ⟨x', hx'⟩ := artin_galois_eq_lem_8334 (S := Algebraic2)
    (isAlgebraic_iff_isIntegral.1 ⟨q, polynomial_rings_eq_lem_1442, witt_subspace_prop_of_mvpoly_poly_lem_138⟩)
  refine ⟨⟨x', hx'⟩, -(W.a₁ * x' + W.a₃) / 2, ?_⟩
  simp only [IntermediateField.algebraMap_apply] at hy
  have h_step_hyp_60864 : ((2 : Algebraic2) : ℂ) = 2 := map_ofNat (algebraMap Algebraic2 ℂ) 2
  push_cast
  rw [hx', h_step_hyp_60864]
  linear_combination -hy / 2


theorem zmod_eq_zero_lem_40 (hU : IsAbelianHeightsExistsPred252) (hA : IsSurjIffPred2) (W : WeierstrassCurve ℂ)
    (hΔ : W.Δ ≠ 0) (p : ℕ) [NeZero p] :
    ∃ g : ZMod p × ZMod p → W.toAffine.Point, ∀ T, p • T = 0 → T ∈ Set.range g := by
  obtain ⟨L, hL⟩ := hU W hΔ
  obtain ⟨φ, hsurj, det_exists_lem_30, -⟩ := hA W L hL
  refine ⟨fun matrixLinearDef_184 => φ ((matrixLinearDef_184.1.val * L.ω₁ + matrixLinearDef_184.2.val * L.ω₂) / p), fun T hT => ?_⟩
  obtain ⟨z, rfl⟩ := hsurj T
  rw [← map_nsmul, det_exists_lem_30, PeriodPair.mem_lattice] at hT
  obtain ⟨a, b, hab⟩ := hT
  refine ⟨((a : ZMod p), (b : ZMod p)), ?_⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  rw [eq_comm, ← sub_eq_zero, ← map_sub, det_exists_lem_30, PeriodPair.mem_lattice]
  refine ⟨a / p, b / p, ?_⟩
  have ha : (((a : ZMod p).val : ℤ) : ℂ) = ((a % p : ℤ) : ℂ) := by rw [ZMod.val_intCast]
  have hb : (((b : ZMod p).val : ℤ) : ℂ) = ((b % p : ℤ) : ℂ) := by rw [ZMod.val_intCast]
  have ha' : ((a : ℤ) : ℂ) = p * ((a / p : ℤ) : ℂ) + ((a % p : ℤ) : ℂ) := by
    exact_mod_cast (Int.mul_ediv_add_emod a p).symm
  have hb' : ((b : ℤ) : ℂ) = p * ((b / p : ℤ) : ℂ) + ((b % p : ℤ) : ℂ) := by
    exact_mod_cast (Int.mul_ediv_add_emod b p).symm
  push_cast at ha hb
  rw [nsmul_eq_mul] at hab
  rw [ha, hb]
  field_simp
  linear_combination hab - L.ω₁ * ha' - L.ω₂ * hb'

theorem artin_galois_mem_of_card_lem_2 (hU : IsAbelianHeightsExistsPred252) (hA : IsSurjIffPred2) (W : WeierstrassCurve ℂ)
    (hΔ : W.Δ ≠ 0) (p : ℕ) [NeZero p] (S : Finset W.toAffine.Point) (hcard : p ^ 2 ≤ S.card)
    (hS : ∀ T ∈ S, p • T = 0) (T : W.toAffine.Point) (hT : p • T = 0) : T ∈ S := by
  classical
  obtain ⟨g, hg⟩ := zmod_eq_zero_lem_40 hU hA W hΔ p
  have hsub : S ⊆ Finset.univ.image g := fun T' hT' => by
    obtain ⟨matrixLinearDef_184, rfl⟩ := hg T' (hS T' hT')
    exact Finset.mem_image_of_mem g (Finset.mem_univ _)
  have hle : (Finset.univ.image g).card ≤ S.card := by
    refine Finset.card_image_le.trans (le_trans ?_ hcard)
    simp [ZMod.card, sq]
  rw [Finset.eq_of_subset_of_card_le hsub hle]
  obtain ⟨matrixLinearDef_184, rfl⟩ := hg T hT
  exact Finset.mem_image_of_mem g (Finset.mem_univ _)

noncomputable def artinGaloisDef_564 (W : WeierstrassCurve Algebraic2) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {(W.a₁ : ℂ), (W.a₂ : ℂ), (W.a₃ : ℂ), (W.a₄ : ℂ), (W.a₆ : ℂ)}

instance (W : WeierstrassCurve Algebraic2) : FiniteDimensional ℚ (artinGaloisDef_564 W) := by
  refine IntermediateField.finiteDimensional_adjoin fun z hz => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact mem_algebraicClosure_iff'.1 (Subtype.prop _)

instance (W : WeierstrassCurve Algebraic2) : NumberField (artinGaloisDef_564 W) where

noncomputable def artinGaloisDef_1440 (W : WeierstrassCurve Algebraic2) : WeierstrassCurve (artinGaloisDef_564 W) where
  a₁ := ⟨W.a₁, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₂ := ⟨W.a₂, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₃ := ⟨W.a₃, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₄ := ⟨W.a₄, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₆ := ⟨W.a₆, IntermediateField.subset_adjoin _ _ (by simp)⟩

theorem artin_galois_eq_lem_1264 (W : WeierstrassCurve Algebraic2) :
    (artinGaloisDef_1440 W).baseChange ℂ = W.map (algebraMap Algebraic2 ℂ) :=
  rfl

theorem artin_galois_eq_of_prime_lem_70 (hU : IsAbelianHeightsExistsPred252) (hA : IsSurjIffPred2) (hB : PrimeProdZmodStruct)
    (W : WeierstrassCurve Algebraic2) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (hΔ : W.Δ ≠ 0) (x y : ℂ)
    (h : ((artinGaloisDef_1440 W).baseChange ℂ).toAffine.Nonsingular x y)
    (hP : p • (.some x y h : ((artinGaloisDef_1440 W).baseChange ℂ).toAffine.Point) = 0) :
    (∃ x' : Algebraic2, (x' : ℂ) = x) ∧ ∃ y' : Algebraic2, (y' : ℂ) = y := by
  classical
  have h_step_hyp_55418 : ((artinGaloisDef_1440 W).baseChange ℂ).Δ ≠ 0 := by
    rw [artin_galois_eq_lem_1264, map_Δ]
    exact (_root_.map_ne_zero _).2 hΔ
  have h_ne_zero_hyp_644 : (artinGaloisDef_1440 W).Δ ≠ 0 := by
    intro h0
    apply h_step_hyp_55418
    rw [baseChange, map_Δ, h0, map_zero]
  obtain ⟨e, ⟨he, -⟩, -⟩ := hB (artinGaloisDef_564 W) (artinGaloisDef_1440 W) p h_ne_zero_hyp_644 hp
  let ι : AlgebraicClosure (artinGaloisDef_564 W) →ₐ[artinGaloisDef_564 W] ℂ := IsAlgClosed.lift
  let S : Finset ((artinGaloisDef_1440 W).baseChange ℂ).toAffine.Point :=
    Finset.univ.image fun v => Affine.Point.map ι (e v)
  have hcard : p ^ 2 ≤ S.card := by
    rw [Finset.card_image_of_injective (f := fun v => Affine.Point.map ι (e v)) _
      ((Affine.Point.map_injective ι).comp he)]
    simp [ZMod.card]
  have hS : ∀ T ∈ S, p • T = 0 := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨v, rfl⟩
    rw [← map_nsmul, ← map_nsmul, show p • v = 0 by ext i; simp, map_zero, map_zero]
  have hmem := artin_galois_mem_of_card_lem_2 hU hA _ h_step_hyp_55418 p S hcard hS (.some x y h) hP
  simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hmem
  rcases matrix_linear_eq_of_mvpoly_poly_lem_12 : e v with _ | ⟨x₀, y₀, h₀⟩
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_12] at core_arithmetic_eq_lem_15176
    cases core_arithmetic_eq_lem_15176
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_12, Affine.Point.map_some, Affine.Point.some.injEq] at core_arithmetic_eq_lem_15176
    obtain ⟨rfl, rfl⟩ := core_arithmetic_eq_lem_15176
    exact ⟨artin_galois_eq_lem_8334 ((Algebra.IsIntegral.isIntegral (R := artinGaloisDef_564 W) x₀).map ι),
      artin_galois_eq_lem_8334 ((Algebra.IsIntegral.isIntegral (R := artinGaloisDef_564 W) y₀).map ι)⟩

end ArtinGaloisNs2672

open ArtinGaloisNs2672 in
theorem artin_galois_eq_lem_632 : ArtinGaloisNs2672 := by
  intro hU hA hB W p x y h hΔ hp hP
  have := Fact.mk hp
  rcases hp.two_le.eq_or_lt with rfl | h3
  · exact artin_galois_eq_lem_6046 W x y h hP
  · exact artin_galois_eq_of_prime_lem_70 hU hA hB W p h3 hΔ x y h hP


end Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52
