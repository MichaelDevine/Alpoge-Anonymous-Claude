module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField10

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs791

open aux_sym_4157 Polynomial WeierstrassCurve

namespace AuxNs5825

theorem complex_eq_lem_598 {S : Type} [Field S] [Algebra ℚ S] [Algebra S ℂ]
    [IsScalarTower ℚ S ℂ] [Algebra.IsAlgebraic ℚ S] {z : ℂ} (hz : IsIntegral S z) :
    ∃ z' : aux_sym_335, (z' : ℂ) = z :=
  ⟨⟨z, mem_algebraicClosure_iff.2 (hz.trans_isAlgebraic (R := ℚ))⟩, rfl⟩

theorem complex_eq_of_weierstrass_alg_hom_lem (W : WeierstrassCurve aux_sym_335) (x y : ℂ) (h)
    (h2 : 2 • (.some x y h : (W.map (algebraMap aux_sym_335 ℂ)).toAffine.Point) = 0) :
    (∃ x' : aux_sym_335, (x' : ℂ) = x) ∧ ∃ y' : aux_sym_335, (y' : ℂ) = y := by
  have hneg := eq_neg_of_add_eq_zero_left (by rwa [two_smul] at h2)
  rw [Affine.Point.neg_some, Affine.Point.some.injEq] at hneg
  have hy : 2 * y + algebraMap aux_sym_335 ℂ W.a₁ * x + algebraMap aux_sym_335 ℂ W.a₃ = 0 := by
    have := hneg.2
    simp only [Affine.negY, map_a₁, map_a₃] at this
    linear_combination this
  have heq := (Affine.equation_iff _ _).1 h.1
  simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at heq
  set q : aux_sym_335[X] := C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆ with hq
  have aux_sym_2439 : q ≠ 0 := by
    intro h0
    have := congrArg (coeff · 3) h0
    simp [hq] at this
  have aux_sym_5102 : aeval x q = 0 := by
    simp only [hq, map_add, map_mul, aeval_C, aeval_X, map_pow, b₂, b₄, b₆, map_ofNat]
    linear_combination (-4 : ℂ) * heq +
      (2 * y + algebraMap aux_sym_335 ℂ W.a₁ * x + algebraMap aux_sym_335 ℂ W.a₃) * hy
  obtain ⟨x', hx'⟩ := complex_eq_lem_598 (S := aux_sym_335)
    (isAlgebraic_iff_isIntegral.1 ⟨q, aux_sym_2439, aux_sym_5102⟩)
  refine ⟨⟨x', hx'⟩, -(W.a₁ * x' + W.a₃) / 2, ?_⟩
  simp only [IntermediateField.algebraMap_apply] at hy
  have h_step_53852 : ((2 : aux_sym_335) : ℂ) = 2 := map_ofNat (algebraMap aux_sym_335 ℂ) 2
  push_cast
  rw [hx', h_step_53852]
  linear_combination -hy / 2


theorem zmod_eq_zero_of_weierstrass_complex_lem (hU : weierstrassComplexDef_31) (hA : weierstrassComplexDef_6) (W : WeierstrassCurve ℂ)
    (hΔ : W.Δ ≠ 0) (p : ℕ) [NeZero p] :
    ∃ g : ZMod p × ZMod p → W.toAffine.Point, ∀ T, p • T = 0 → T ∈ Set.range g := by
  obtain ⟨L, hL⟩ := hU W hΔ
  obtain ⟨φ, hsurj, aux_sym_5181, -⟩ := hA W L hL
  refine ⟨fun aux_sym_1303 => φ ((aux_sym_1303.1.val * L.ω₁ + aux_sym_1303.2.val * L.ω₂) / p), fun T hT => ?_⟩
  obtain ⟨z, rfl⟩ := hsurj T
  rw [← map_nsmul, aux_sym_5181, PeriodPair.mem_lattice] at hT
  obtain ⟨a, b, hab⟩ := hT
  refine ⟨((a : ZMod p), (b : ZMod p)), ?_⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  rw [eq_comm, ← sub_eq_zero, ← map_sub, aux_sym_5181, PeriodPair.mem_lattice]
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

theorem mem_of_weierstrass_complex_lem (hU : weierstrassComplexDef_31) (hA : weierstrassComplexDef_6) (W : WeierstrassCurve ℂ)
    (hΔ : W.Δ ≠ 0) (p : ℕ) [NeZero p] (S : Finset W.toAffine.Point) (hcard : p ^ 2 ≤ S.card)
    (hS : ∀ T ∈ S, p • T = 0) (T : W.toAffine.Point) (hT : p • T = 0) : T ∈ S := by
  classical
  obtain ⟨g, hg⟩ := zmod_eq_zero_of_weierstrass_complex_lem hU hA W hΔ p
  have hsub : S ⊆ Finset.univ.image g := fun T' hT' => by
    obtain ⟨aux_sym_1303, rfl⟩ := hg T' (hS T' hT')
    exact Finset.mem_image_of_mem g (Finset.mem_univ _)
  have hle : (Finset.univ.image g).card ≤ S.card := by
    refine Finset.card_image_le.trans (le_trans ?_ hcard)
    simp [ZMod.card, sq]
  rw [Finset.eq_of_subset_of_card_le hsub hle]
  obtain ⟨aux_sym_1303, rfl⟩ := hg T hT
  exact Finset.mem_image_of_mem g (Finset.mem_univ _)

noncomputable def weierstrassIntermediateFieldComplexDef (W : WeierstrassCurve aux_sym_335) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {(W.a₁ : ℂ), (W.a₂ : ℂ), (W.a₃ : ℂ), (W.a₄ : ℂ), (W.a₆ : ℂ)}

instance (W : WeierstrassCurve aux_sym_335) : FiniteDimensional ℚ (weierstrassIntermediateFieldComplexDef W) := by
  refine IntermediateField.finiteDimensional_adjoin fun z hz => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact mem_algebraicClosure_iff'.1 (Subtype.prop _)

instance (W : WeierstrassCurve aux_sym_335) : NumberField (weierstrassIntermediateFieldComplexDef W) where

noncomputable def weierstrassIntermediateFieldDef_4 (W : WeierstrassCurve aux_sym_335) : WeierstrassCurve (weierstrassIntermediateFieldComplexDef W) where
  a₁ := ⟨W.a₁, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₂ := ⟨W.a₂, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₃ := ⟨W.a₃, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₄ := ⟨W.a₄, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₆ := ⟨W.a₆, IntermediateField.subset_adjoin _ _ (by simp)⟩

theorem alg_hom_complex_eq_of_weierstrass_lem (W : WeierstrassCurve aux_sym_335) :
    (weierstrassIntermediateFieldDef_4 W).baseChange ℂ = W.map (algebraMap aux_sym_335 ℂ) :=
  rfl

theorem complex_eq_of_weierstrass_prime_lem (hU : weierstrassComplexDef_31) (hA : weierstrassComplexDef_6) (hB : weierstrassNumberFieldZmodDef)
    (W : WeierstrassCurve aux_sym_335) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (hΔ : W.Δ ≠ 0) (x y : ℂ)
    (h : ((weierstrassIntermediateFieldDef_4 W).baseChange ℂ).toAffine.Nonsingular x y)
    (hP : p • (.some x y h : ((weierstrassIntermediateFieldDef_4 W).baseChange ℂ).toAffine.Point) = 0) :
    (∃ x' : aux_sym_335, (x' : ℂ) = x) ∧ ∃ y' : aux_sym_335, (y' : ℂ) = y := by
  classical
  have h_step_49070 : ((weierstrassIntermediateFieldDef_4 W).baseChange ℂ).Δ ≠ 0 := by
    rw [alg_hom_complex_eq_of_weierstrass_lem, map_Δ]
    exact (_root_.map_ne_zero _).2 hΔ
  have h_step_18818 : (weierstrassIntermediateFieldDef_4 W).Δ ≠ 0 := by
    intro h0
    apply h_step_49070
    rw [baseChange, map_Δ, h0, map_zero]
  obtain ⟨e, ⟨he, -⟩, -⟩ := hB (weierstrassIntermediateFieldComplexDef W) (weierstrassIntermediateFieldDef_4 W) p h_step_18818 hp
  let ι : AlgebraicClosure (weierstrassIntermediateFieldComplexDef W) →ₐ[weierstrassIntermediateFieldComplexDef W] ℂ := IsAlgClosed.lift
  let S : Finset ((weierstrassIntermediateFieldDef_4 W).baseChange ℂ).toAffine.Point :=
    Finset.univ.image fun v => Affine.Point.map ι (e v)
  have hcard : p ^ 2 ≤ S.card := by
    rw [Finset.card_image_of_injective (f := fun v => Affine.Point.map ι (e v)) _
      ((Affine.Point.map_injective ι).comp he)]
    simp [ZMod.card]
  have hS : ∀ T ∈ S, p • T = 0 := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨v, rfl⟩
    rw [← map_nsmul, ← map_nsmul, show p • v = 0 by ext i; simp, map_zero, map_zero]
  have hmem := mem_of_weierstrass_complex_lem hU hA _ h_step_49070 p S hcard hS (.some x y h) hP
  simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  obtain ⟨v, aux_sym_6589⟩ := hmem
  rcases aux_sym_398 : e v with _ | ⟨x₀, y₀, h₀⟩
  · rw [aux_sym_398] at aux_sym_6589
    cases aux_sym_6589
  · rw [aux_sym_398, Affine.Point.map_some, Affine.Point.some.injEq] at aux_sym_6589
    obtain ⟨rfl, rfl⟩ := aux_sym_6589
    exact ⟨complex_eq_lem_598 ((Algebra.IsIntegral.isIntegral (R := weierstrassIntermediateFieldComplexDef W) x₀).map ι),
      complex_eq_lem_598 ((Algebra.IsIntegral.isIntegral (R := weierstrassIntermediateFieldComplexDef W) y₀).map ι)⟩

end AuxNs5825

open AuxNs5825 in
theorem aux_lem_2129 : AuxNs5825 := by
  intro hU hA hB W p x y h hΔ hp hP
  have := Fact.mk hp
  rcases hp.two_le.eq_or_lt with rfl | h3
  · exact complex_eq_of_weierstrass_alg_hom_lem W x y h hP
  · exact complex_eq_of_weierstrass_prime_lem hU hA hB W p h3 hΔ x y h hP


end AuxNs3019.AuxNs6114.AuxNs791
