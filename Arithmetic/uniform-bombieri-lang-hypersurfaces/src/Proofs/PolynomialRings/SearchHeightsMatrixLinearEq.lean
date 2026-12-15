import Proofs.PolynomialRings.SearchHeightsMatrixDetDeriv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial Arithmetic2.V.SchemeSetting Arithmetic2.Hyperbolic

namespace PolynomialRingsNs866

theorem matrix_linear_eq_of_mono_lem {N : ℕ} {S S' : Set (Space2 N)} (h : S ⊆ S') {L : ℝ} {p q : Space2 N}
    (hc : Chain2 S L p q) : Chain2 S' L p q := by
  induction hc with
  | refl p c hc0 => exact .refl p c hc0
  | step L p X a c hX h_mem_hyp_1612 ha hc0 _ ih =>
    exact .step L p X a c hX (fun z hz => h (h_mem_hyp_1612 z hz)) ha hc0 ih

theorem polynomial_rings_prop_lem_264 {N : ℕ} {S S' Δ Δ' : Set (Space2 N)} (hS : S' ⊆ S) (hΔ : Δ ⊆ Δ')
    (h : IsPolynomialRingsExistsPred476 S Δ) : IsPolynomialRingsExistsPred476 S' Δ' := by
  intro p hp q hq hpq
  rcases h p (hS hp) q (hS hq) fun ε hε =>
      (hpq ε hε).imp fun L hL => ⟨hL.1, matrix_linear_eq_of_mono_lem hS hL.2⟩ with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hΔ h.1, hΔ h.2⟩

variable (k : IntermediateField ℚ ℂ) {M : ℕ} (y : Fin (M + 1) → ℂ)

def cone_2 : MvPolynomial (Fin (M + 1)) k →ₐ[k] Polynomial ℂ :=
  aeval fun i => Polynomial.C (y i) * Polynomial.X

theorem poly_eq_of_mvpoly_lem_56 {q : MvPolynomial (Fin (M + 1)) k} {d : ℕ} (hq : q.IsHomogeneous d) :
    cone_2 k y q = Polynomial.C (aeval y q) * Polynomial.X ^ d := by
  conv_lhs => rw [q.as_sum]
  conv_rhs => rw [q.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ v.support, v i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hq (mem_support_iff.mp core_arithmetic_eq_lem_15176)
  simp only [cone_2, aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6, map_mul, map_prod, map_pow, Polynomial.algebraMap_apply]
  ring

theorem poly_eq_of_mvpoly_lem_66 (p : MvPolynomial (Fin (M + 1)) k) (i : ℕ) :
    cone_2 k y (homogeneousComponent i p) =
      Polynomial.C (aeval y (homogeneousComponent i p)) * Polynomial.X ^ i :=
  poly_eq_of_mvpoly_lem_56 k y (homogeneousComponent_isHomogeneous i p)

theorem coeff_eq_of_mvpoly_poly_lem_128 (p : MvPolynomial (Fin (M + 1)) k) (d : ℕ) :
    (cone_2 k y p).coeff d = aeval y (homogeneousComponent d p) := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp only [poly_eq_of_mvpoly_lem_66, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range] at h; omega), map_zero]

theorem polynomial_rings_mem_of_mvpoly_poly_lem_256 {f : MvPolynomial (Fin (M + 1)) k} {a : ℕ} (hf : f.IsHomogeneous a)
    (hy : aeval y f = 0) : f ∈ RingHom.ker (cone_2 k y) := by
  rw [RingHom.mem_ker, poly_eq_of_mvpoly_lem_56 k y hf, hy, map_zero, zero_mul]

theorem polynomial_rings_mem_of_mvpoly_poly_lem_232 {p : MvPolynomial (Fin (M + 1)) k}
    (hp : p ∈ RingHom.ker (cone_2 k y)) (d : ℕ) : homogeneousComponent d p ∈ RingHom.ker (cone_2 k y) := by
  refine polynomial_rings_mem_of_mvpoly_poly_lem_256 k y (homogeneousComponent_isHomogeneous d p) ?_
  rw [← coeff_eq_of_mvpoly_poly_lem_128, RingHom.mem_ker.mp hp, Polynomial.coeff_zero]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_184 {f : MvPolynomial (Fin (M + 1)) k} {a : ℕ} (hf : f.IsHomogeneous a)
    (hy : aeval y f ≠ 0) : f ∉ RingHom.ker (cone_2 k y) := by
  rw [RingHom.mem_ker, poly_eq_of_mvpoly_lem_56 k y hf]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr hy) (pow_ne_zero _ Polynomial.X_ne_zero)

variable {y} {b : Fin (M + 1)}

theorem polynomial_rings_eq_lem_602 (hb : y b = 1) : X b ∉ RingHom.ker (cone_2 k y) :=
  polynomial_rings_prop_of_mvpoly_poly_lem_184 k y (isHomogeneous_X k b) (by simp [hb])

def core_arithmetic_prop_lem_162 (hb : y b = 1) : PolynomialRingsNs1224 k where
  M := M
  ideal := RingHom.ker (cone_2 k y)
  isPrime := RingHom.ker_isPrime _
  homogeneous _ hp d := polynomial_rings_mem_of_mvpoly_poly_lem_232 k y hp d
  relevant := ⟨b, polynomial_rings_eq_lem_602 k hb⟩


abbrev MvpolyPolyStruct150 : Type := FractionRing (Polynomial ℂ)

variable {k}

def wittSubspaceDef_798 (hb : y b = 1) :
    MvPolynomial (Fin ((core_arithmetic_prop_lem_162 k hb).M + 1)) k ⧸ (core_arithmetic_prop_lem_162 k hb).ideal →ₐ[k] MvpolyPolyStruct150 :=
  (IsScalarTower.toAlgHom k (Polynomial ℂ) MvpolyPolyStruct150).comp (Ideal.kerLiftAlg (cone_2 k y))

theorem inj_eq_zero_lem_26 (hb : y b = 1) : Function.Injective (wittSubspaceDef_798 (k := k) hb) :=
  (IsFractionRing.injective (Polynomial ℂ) MvpolyPolyStruct150).comp (Ideal.kerLiftAlg_injective _)

def lift (hb : y b = 1) : (core_arithmetic_prop_lem_162 k hb).MvpolyPolyStruct28 →ₐ[k] MvpolyPolyStruct150 :=
  IsFractionRing.liftAlgHom (inj_eq_zero_lem_26 (k := k) hb)

variable (k) in
def IsValIffPred12 : ℂ →ₐ[k] MvpolyPolyStruct150 :=
  (IsScalarTower.toAlgHom k (Polynomial ℂ) MvpolyPolyStruct150).comp (Polynomial.CAlgHom)

theorem poly_eq_lem_248 (z : ℂ) : IsValIffPred12 k z = algebraMap (Polynomial ℂ) MvpolyPolyStruct150 (Polynomial.C z) := rfl

theorem matrix_linear_eq_zero_lem_1514 (hb : y b = 1) (i : Fin (M + 1)) : lift hb ((core_arithmetic_prop_lem_162 k hb).artinGaloisDef_50 i) =
    algebraMap (Polynomial ℂ) MvpolyPolyStruct150 (Polynomial.C (y i) * Polynomial.X) := by
  unfold lift PolynomialRingsNs1224.artinGaloisDef_50
  refine (IsFractionRing.lift_algebraMap (g := (wittSubspaceDef_798 (k := k) hb).toRingHom)
    (inj_eq_zero_lem_26 (k := k) hb) _).trans ?_
  change algebraMap (Polynomial ℂ) MvpolyPolyStruct150
    (Ideal.kerLiftAlg (cone_2 k y) (Ideal.Quotient.mk (RingHom.ker (cone_2 k y)) (X i))) = _
  rw [Ideal.kerLiftAlg_mk]
  simp [cone_2]

theorem polynomial_rings_eq_lem_5242 (hb : y b = 1) (i j : Fin (M + 1)) :
    lift hb ((core_arithmetic_prop_lem_162 k hb).artinGaloisDef_50 i / (core_arithmetic_prop_lem_162 k hb).artinGaloisDef_50 j) = IsValIffPred12 k (y i) / IsValIffPred12 k (y j) := by
  have hX : algebraMap (Polynomial ℂ) MvpolyPolyStruct150 Polynomial.X ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact Polynomial.X_ne_zero
  rw [map_div₀, matrix_linear_eq_zero_lem_1514, matrix_linear_eq_zero_lem_1514, poly_eq_lem_248, poly_eq_lem_248, map_mul, map_mul,
    mul_div_mul_right _ _ hX]

theorem polynomial_rings_eq_lem_836 (hb : y b = 1) : (core_arithmetic_prop_lem_162 k hb).SchemesCurvesStruct8.map (lift hb) =
    (IntermediateField.adjoin k (Set.range y)).map (IsValIffPred12 k) := by
  rw [PolynomialRingsNs1224.SchemesCurvesStruct8, IntermediateField.adjoin_map, IntermediateField.adjoin_map]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, j, -, rfl⟩, rfl⟩
    erw [polynomial_rings_eq_lem_5242]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨y i, ⟨i, rfl⟩, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨y j, ⟨j, rfl⟩, rfl⟩)
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine IntermediateField.subset_adjoin _ _ ⟨_, ⟨i, b, polynomial_rings_eq_lem_602 k hb, rfl⟩, ?_⟩
    erw [polynomial_rings_eq_lem_5242]
    rw [hb, map_one, div_one]

def absDef_28 (hb : y b = 1) : (core_arithmetic_prop_lem_162 k hb).SchemesCurvesStruct8 ≃ₐ[k] IntermediateField.adjoin k (Set.range y) :=
  ((IntermediateField.equivMap _ (lift hb)).trans
    (IntermediateField.equivOfEq (polynomial_rings_eq_lem_836 hb))).trans
    (IntermediateField.equivMap _ (IsValIffPred12 k)).symm

open scoped IntermediateField.algebraAdjoinAdjoin in
variable (k y) in
theorem polynomial_rings_exists_lem_840 : ∃ n, HasTrdeg k (IntermediateField.adjoin k (Set.range y)) n := by
  have : Algebra.FiniteType k (Algebra.adjoin k (Set.range y)) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, Set.finite_range y, rfl⟩)
  have : FaithfulSMul k (Algebra.adjoin k (Set.range y)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k _).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (Algebra.adjoin k (Set.range y))
  have hfin : Finite s := Cardinal.lt_aleph0_iff_finite.mp
    (hs.cardinalMk_eq_trdeg ▸ trdeg_lt_aleph0_of_finiteType)
  exact ⟨Nat.card s, _,
    (hs.algebraMap_comp (A := IntermediateField.adjoin k (Set.range y))).comp_equiv
      (Finite.equivFin s).symm⟩

end PolynomialRingsNs866

theorem polynomial_rings_exists_lem_698 : PolynomialRingsNs866 := by
  intro hMod h_eq_hyp_746 k _ N S Δ y b e h h_step_hyp_3106 hb hS hh hΔ hyh
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := b.pos; omega⟩
  open PolynomialRingsNs866 in
  obtain ⟨n, s, hs⟩ := polynomial_rings_exists_lem_840 k y
  have hV : HasTrdeg k (PolynomialRingsNs866.core_arithmetic_prop_lem_162 k hb).SchemesCurvesStruct8 n :=
    ⟨_, (PolynomialRingsNs866.absDef_28 hb).symm.isTranscendenceBasis hs⟩
  have : CharZero (PolynomialRingsNs866.core_arithmetic_prop_lem_162 k hb).SchemesCurvesStruct8 :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  have hG : 0 < n → IsSchemesCurvesExistsPred108 k (PolynomialRingsNs866.core_arithmetic_prop_lem_162 k hb).SchemesCurvesStruct8 n :=
    fun core_arithmetic_le_lem_1142 => hMod k (PolynomialRingsNs866.core_arithmetic_prop_lem_162 k hb) n e h core_arithmetic_le_lem_1142 hV hh
      (PolynomialRingsNs866.polynomial_rings_prop_of_mvpoly_poly_lem_184 k y hh hyh)
      (PolynomialRingsNs866.polynomial_rings_prop_lem_264
        (fun x hx => hS x hx.1 fun _ f hf hfy => hx.2 f (PolynomialRingsNs866.polynomial_rings_mem_of_mvpoly_poly_lem_256 k y hf hfy))
        (fun x hx => hΔ x hx) h_step_hyp_3106)
  exact h_eq_hyp_746.2 _ _ (PolynomialRingsNs866.absDef_28 hb).toRingEquiv (h_eq_hyp_746.1 k _ n hV hG)

end Arithmetic2.SearchHeights
