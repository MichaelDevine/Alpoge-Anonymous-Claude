import Proofs.MatrixLinear.MatrixLinearNs2412PolynomialRingsNs1660
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs2412
open MatrixLinearNs2160.MatrixLinearNs718 hiding PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 ArtinGaloisStruct8 IsArtinGaloisEqPred2076 IsSubmoduleIffPred48 IsFinrankEventuallyPred2 IsMatrixLinearEventuallyPred32 CoreArithmeticNs3170 CoreArithmeticNs1746 IsPolynomialRingsEqPred1216 IsNcardExistsPred28 IsFinrankLogAbsExistsPred PolynomialRingsNs1500 MatrixLinearNs84 IsMatrixLinearExistsPred196 IsMatrixLinearEqPred730 IsMatrixLinearEqPred1170
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open IntermediateField Filter Submodule IsLocalRing
noncomputable section
namespace MatrixLinearNs2844
section
variable {K K' : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'} {a b : K}
def matrixLinearDef_284 (W : ValuationSubring K) : W →+* PolynomialRingsNs1156 W := residue W
theorem matrix_linear_eq_lem_8380 (h : a ∈ W) : matrixLinearDef_666 W a = matrixLinearDef_284 W ⟨a, h⟩ := dif_pos h
theorem matrix_linear_eq_zero_lem_258 (a : W) : matrixLinearDef_666 W a = matrixLinearDef_284 W a := dif_pos a.2
theorem matrix_linear_eq_zero_lem_1604 (h : a ∉ W) : matrixLinearDef_666 W a = 0 := dif_neg h
theorem matrix_linear_eq_zero_lem_638 : matrixLinearDef_666 W 0 = 0 := (matrix_linear_eq_zero_lem_258 0).trans (map_zero _)
theorem matrix_linear_mem_lem_1402 : matrixLinearDef_666 W 1 = 1 := (matrix_linear_eq_zero_lem_258 1).trans (map_one _)
theorem matrix_linear_mem_lem_1624 (h : a ∈ W) (k : b ∈ W) : matrixLinearDef_666 W (a + b) = matrixLinearDef_666 W a + matrixLinearDef_666 W b :=
  (matrix_linear_eq_zero_lem_258 ((⟨a, h⟩ : W) + ⟨b, k⟩)).trans (by rw [map_add, matrix_linear_eq_lem_8380 h, matrix_linear_eq_lem_8380 k])
theorem matrix_linear_mem_lem_964 (h : a ∈ W) (k : b ∈ W) : matrixLinearDef_666 W (a - b) = matrixLinearDef_666 W a - matrixLinearDef_666 W b :=
  (matrix_linear_eq_zero_lem_258 ((⟨a, h⟩ : W) - ⟨b, k⟩)).trans (by rw [map_sub, matrix_linear_eq_lem_8380 h, matrix_linear_eq_lem_8380 k])
theorem matrix_linear_mem_lem_1366 (h : a ∈ W) (k : b ∈ W) : matrixLinearDef_666 W (a * b) = matrixLinearDef_666 W a * matrixLinearDef_666 W b :=
  (matrix_linear_eq_zero_lem_258 ((⟨a, h⟩ : W) * ⟨b, k⟩)).trans (by rw [map_mul, matrix_linear_eq_lem_8380 h, matrix_linear_eq_lem_8380 k])
theorem sum_mem_lem_1288 (h : a ∈ W) (n : ℕ) : matrixLinearDef_666 W (a ^ n) = matrixLinearDef_666 W a ^ n := (matrix_linear_eq_zero_lem_258 ((⟨a, h⟩ : W) ^ n)).trans (by rw [map_pow, matrix_linear_eq_lem_8380 h])
theorem abs_sum_prod_mem_lem_14 {ι : Type} (s : Finset ι) {f : ι → K} (h : ∀ i, f i ∈ W) : matrixLinearDef_666 W (∑ i ∈ s, f i) = ∑ i ∈ s, matrixLinearDef_666 W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact matrix_linear_eq_zero_lem_638
  | insert a s n ih => rw [Finset.sum_insert n, Finset.sum_insert n, matrix_linear_mem_lem_1624 (h a) (sum_mem fun i _ => h i), ih]
theorem abs_prod_exists_lem {ι : Type} (s : Finset ι) {f : ι → K} (h : ∀ i, f i ∈ W) : matrixLinearDef_666 W (∏ i ∈ s, f i) = ∏ i ∈ s, matrixLinearDef_666 W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact matrix_linear_mem_lem_1402
  | insert a s n ih => rw [Finset.prod_insert n, Finset.prod_insert n, matrix_linear_mem_lem_1366 (h a) (prod_mem fun i _ => h i), ih]
theorem val_iff_lem_400 (x : PolynomialRingsNs1156 W) : ∃ a ∈ W, matrixLinearDef_666 W a = x := let ⟨a, e⟩ := residue_surjective (R := W) x; ⟨a, a.2, (matrix_linear_eq_zero_lem_258 a).trans e⟩
theorem val_iff_lem_218 (h : a ∈ W) : matrixLinearDef_666 W a = 0 ↔ W.valuation a < 1 := by
  rw [matrix_linear_eq_lem_8380 h]; exact (residue_eq_zero_iff _).trans (W.valuation_lt_one_iff ⟨a, h⟩)
theorem matrix_linear_iff_lem_860 (h : a ∈ W) : matrixLinearDef_666 W a = 0 ↔ a = 0 ∨ a⁻¹ ∉ W := (val_iff_lem_218 h).trans (W.mem_nonunits_iff.symm.trans W.mem_nonunits_iff_or)
theorem matrix_linear_exists_lem_1198 (a : K) : matrixLinearDef_666 W a⁻¹ = (matrixLinearDef_666 W a)⁻¹ := by
  by_cases z : a = 0
  · simp [z, matrix_linear_eq_zero_lem_638]
  by_cases h : a ∈ W <;> by_cases k : a⁻¹ ∈ W
  · exact eq_inv_of_mul_eq_one_left (by rw [← matrix_linear_mem_lem_1366 k h, inv_mul_cancel₀ z, matrix_linear_mem_lem_1402])
  · rw [matrix_linear_eq_zero_lem_1604 k, (matrix_linear_iff_lem_860 h).2 (.inr k), inv_zero]
  · rw [matrix_linear_eq_zero_lem_1604 h, (matrix_linear_iff_lem_860 k).2 (.inr (by rwa [inv_inv])), inv_zero]
  · exact ((W.mem_or_inv_mem a).elim h k).elim
theorem abs_eq_lem_542 {W : ValuationSubring 𝕜} {p : ℕ} [hp : Fact p.Prime] [CharP (PolynomialRingsNs1156 W) p] : PerfectField (PolynomialRingsNs1156 W) := by
  let := ZMod.algebra (PolynomialRingsNs1156 W) p
  have : Algebra.IsAlgebraic (ZMod p) (PolynomialRingsNs1156 W) := ⟨fun x => by
    obtain ⟨a, h, rfl⟩ := val_iff_lem_400 x
    obtain ⟨f, n, e⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ 𝕜).2 (Algebra.IsAlgebraic.isAlgebraic a)
    refine ⟨f.primPart.map (Int.castRingHom _), fun z => (Nat.prime_iff_prime_int.1 hp.1).not_unit (f.isPrimitive_primPart _
      ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
        (by simpa using congrArg (·.coeff i) z))), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, matrix_linear_eq_lem_8380 h, RingHom.ext_int (RingHom.comp _ _) ((matrixLinearDef_284 W).comp (Int.castRingHom W)),
      ← Polynomial.hom_eval₂, W.subtype_injective (a₂ := 0) ((Polynomial.hom_eval₂ _ _ W.subtype _).trans (by
        rw [RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ 𝕜)]; exact Polynomial.aeval_primPart_eq_zero n e)), map_zero]⟩
  exact Algebra.IsAlgebraic.perfectField (ZMod p)
theorem ideal_exists_lem_36 {α : K →+* K'} (e : W'.comap α = W) : ∃ β, MatrixLinearNs540 W W' α β := by
  subst e
  refine ⟨Ideal.Quotient.lift _ ((matrixLinearDef_284 W').comp ((α.comp (W'.comap α).subtype).codRestrict W' fun a => a.2)) fun a h =>
    (matrix_linear_eq_lem_8380 (W := W') (a := α a) a.2).symm.trans ((matrix_linear_iff_lem_860 (W := W') (a := α a) a.2).2 (((matrix_linear_iff_lem_860 a.2).1 ((matrix_linear_eq_zero_lem_258 a).trans ((residue_eq_zero_iff a).2 h))).imp
      (fun z => by rw [z, map_zero]) fun z t => z (show α _ ∈ W' by rwa [map_inv₀]))), rfl, fun a => ?_⟩
  by_cases h : a ∈ W'.comap α
  · rw [matrix_linear_eq_lem_8380 h, matrix_linear_eq_lem_8380 (show α a ∈ W' from h)]; rfl
  · rw [matrix_linear_eq_zero_lem_1604 h, matrix_linear_eq_zero_lem_1604 (show α a ∉ W' from h)]; exact RingHom.map_zero _
variable [Algebra K K'] [o : ArtinGaloisNs2824 W W'] {g : K'} {U : Submodule K K'}
theorem matrix_linear_iff_lem_712 : algebraMap K K' a ∈ W' ↔ a ∈ W := by rw [← o.mvpoly_poly_le_lem_86.1]; rfl
theorem matrix_linear_mem_lem_840 (a : K) : matrixLinearDef_666 W' (algebraMap K K' a) = algebraMap (PolynomialRingsNs1156 W) (PolynomialRingsNs1156 W') (matrixLinearDef_666 W a) := (o.mvpoly_poly_le_lem_86.2 a).symm
theorem matrix_linear_mem_lem_698 (h : a ∈ W) (k : g ∈ W') : a • g ∈ W' := (Algebra.smul_def a g).symm ▸ mul_mem (matrix_linear_iff_lem_712.2 h) k
theorem matrix_linear_eq_lem_12660 (h : a ∈ W) (k : g ∈ W') : matrixLinearDef_666 W' (a • g) = matrixLinearDef_666 W a • matrixLinearDef_666 W' g := by
  rw [Algebra.smul_def, Algebra.smul_def, matrix_linear_mem_lem_1366 (matrix_linear_iff_lem_712.2 h) k, matrix_linear_mem_lem_840 (W := W)]
theorem abs_iff_lem_128 {x : PolynomialRingsNs1156 W'} : x ∈ IsPolynomialRingsExistsPred102 W W' U ↔ ∃ g ∈ U, g ∈ W' ∧ matrixLinearDef_666 W' g = x := by
  refine ⟨fun h => ?_, fun ⟨g, a, _, e⟩ => subset_span ⟨g, a, e⟩⟩
  induction h using span_induction with
  | mem x h =>
    obtain ⟨g, a, rfl⟩ := h
    by_cases k : g ∈ W'
    exacts [⟨g, a, k, rfl⟩, ⟨0, zero_mem _, zero_mem _, matrix_linear_eq_zero_lem_638.trans (matrix_linear_eq_zero_lem_1604 k).symm⟩]
  | zero => exact ⟨0, zero_mem _, zero_mem _, matrix_linear_eq_zero_lem_638⟩
  | add x y _ _ a b =>
    obtain ⟨g, a, c, rfl⟩ := a
    obtain ⟨g', b, d, rfl⟩ := b
    exact ⟨_, add_mem a b, add_mem c d, matrix_linear_mem_lem_1624 c d⟩
  | smul c x _ a =>
    obtain ⟨g, a, b, rfl⟩ := a
    obtain ⟨t, d, rfl⟩ := val_iff_lem_400 c
    exact ⟨_, U.smul_mem t a, matrix_linear_mem_lem_698 d b, matrix_linear_eq_lem_12660 d b⟩
variable {ι : Type} {f : ι → K'}
theorem sum_mem_lem_872 (s : Finset ι) (h : ∀ i, f i ∈ W') {c : ι → K} (k : ∀ i, c i ∈ W) :
    ∑ i ∈ s, c i • f i ∈ W' ∧ matrixLinearDef_666 W' (∑ i ∈ s, c i • f i) = ∑ i ∈ s, matrixLinearDef_666 W (c i) • matrixLinearDef_666 W' (f i) :=
  ⟨sum_mem fun i _ => matrix_linear_mem_lem_698 (k i) (h i), (abs_sum_prod_mem_lem_14 s fun i => matrix_linear_mem_lem_698 (k i) (h i)).trans
    (Finset.sum_congr rfl fun i _ => matrix_linear_eq_lem_12660 (k i) (h i))⟩
theorem sum_exists_of_lin_indep_lem [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (PolynomialRingsNs1156 W) (matrixLinearDef_666 W' ∘ f)) (c : ι → K) (z : c ≠ 0) :
    ∃ j, c j ≠ 0 ∧ (∀ i, (c j)⁻¹ * c i ∈ W) ∧ matrixLinearDef_666 W' (∑ i, ((c j)⁻¹ * c i) • f i) ≠ 0 := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 z
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, m⟩ := Finite.exists_max fun i => W.valuation (c i)
  have ideal_zmod_eventually_lem : c j ≠ 0 := fun e => n (by simpa [e] using m i)
  have k : ∀ i, (c j)⁻¹ * c i ∈ W := fun i => (W.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (m i) zero_le)
  refine ⟨j, ideal_zmod_eventually_lem, k, fun e => ?_⟩
  have := Fintype.linearIndependent_iff.1 l _ ((sum_mem_lem_872 _ h k).2.symm.trans e) j
  rw [inv_mul_cancel₀ ideal_zmod_eventually_lem, matrix_linear_mem_lem_1402] at this
  exact one_ne_zero this
theorem co [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (PolynomialRingsNs1156 W) (matrixLinearDef_666 W' ∘ f)) {c : ι → K} (k : ∑ i, c i • f i ∈ W') :
    (∀ i, c i ∈ W) ∧ (matrixLinearDef_666 W' (∑ i, c i • f i) = 0 → ∀ i, matrixLinearDef_666 W (c i) = 0) := by
  suffices t : ∀ i, c i ∈ W from ⟨t, fun e => Fintype.linearIndependent_iff.1 l _ ((sum_mem_lem_872 _ h t).2.symm.trans e)⟩
  by_cases z : c = 0
  · simp [z]
  obtain ⟨j, ideal_zmod_eventually_lem, a, b⟩ := sum_exists_of_lin_indep_lem h l c z
  have : c j ∈ W := by_contra fun n => b (by
    simp only [mul_smul, ← Finset.smul_sum]
    rw [matrix_linear_eq_lem_12660 ((W.mem_or_inv_mem _).resolve_left n) k, matrix_linear_exists_lem_1198, matrix_linear_eq_zero_lem_1604 n, inv_zero, zero_smul])
  exact fun i => mul_inv_cancel_left₀ ideal_zmod_eventually_lem (c i) ▸ mul_mem this (a i)
theorem matrix_linear_le_of_lin_indep_lem_4 [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (PolynomialRingsNs1156 W) (matrixLinearDef_666 W' ∘ f)) :
    IsPolynomialRingsExistsPred102 W W' (span K (Set.range f)) ≤ span _ (Set.range (matrixLinearDef_666 W' ∘ f)) := fun x k => by
  obtain ⟨g, a, b, rfl⟩ := abs_iff_lem_128.1 k
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 a
  rw [(sum_mem_lem_872 _ h (co h l b).1).2]
  exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
theorem matrix_linear_mem_lem_1406 (h : ∀ i, f i ∈ W') (l : AlgebraicIndependent (PolynomialRingsNs1156 W) (matrixLinearDef_666 W' ∘ f)) (k : g ∈ adjoin K (Set.range f)) :
    matrixLinearDef_666 W' g ∈ adjoin (PolynomialRingsNs1156 W) (Set.range (matrixLinearDef_666 W' ∘ f)) := by
  have m : ∀ μ : ι →₀ ℕ, (μ.prod fun i n => f i ^ n) ∈ W' ∧ matrixLinearDef_666 W' (μ.prod fun i n => f i ^ n) = μ.prod fun i n => matrixLinearDef_666 W' (f i) ^ n := fun μ =>
    ⟨prod_mem fun i _ => pow_mem (h i) _, (abs_prod_exists_lem _ fun i => pow_mem (h i) _).trans (Finset.prod_congr rfl fun i _ => sum_mem_lem_1288 (h i) _)⟩
  have t : ∀ P : MvPolynomial ι K, ∃ c : K, ∃ u ∈ W', matrixLinearDef_666 W' u ≠ 0 ∧ matrixLinearDef_666 W' u ∈ adjoin (PolynomialRingsNs1156 W) (Set.range (matrixLinearDef_666 W' ∘ f)) ∧
      MvPolynomial.aeval f P = algebraMap K K' c * u := fun P => by
    by_cases z : P = 0
    · exact ⟨0, 1, one_mem _, matrix_linear_mem_lem_1402 (W := W') ▸ one_ne_zero, matrix_linear_mem_lem_1402 (W := W') ▸ one_mem _, by simp [z]⟩
    obtain ⟨μ, n⟩ := MvPolynomial.support_nonempty.2 z
    obtain ⟨j, ideal_zmod_eventually_lem, a, b⟩ := sum_exists_of_lin_indep_lem (W := W) (fun μ : P.support => (m μ.1).1) (by
      convert ((MvPolynomial.basisMonomials ι (PolynomialRingsNs1156 W)).linearIndependent.map' (MvPolynomial.aeval (matrixLinearDef_666 W' ∘ f)).toLinearMap
        (LinearMap.ker_eq_bot.2 l)).comp _ (Subtype.val_injective (p := (· ∈ P.support))) using 1
      exact funext fun μ => by simp [(m μ.1).2, MvPolynomial.aeval_monomial]) (fun μ => P.coeff μ.1)
      (Function.ne_iff.2 ⟨⟨μ, n⟩, MvPolynomial.mem_support_iff.1 n⟩)
    have := sum_mem_lem_872 Finset.univ (fun μ : P.support => (m μ.1).1) a
    refine ⟨P.coeff j.1, _, this.1, b, this.2 ▸ sum_mem fun μ _ => IntermediateField.smul_mem _ ((m μ.1).2 ▸ prod_mem fun i _ =>
      pow_mem (subset_adjoin _ _ (Set.mem_range_self i)) _), ?_⟩
    rw [← Algebra.smul_def, Finset.smul_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun μ _ => by rw [smul_smul, mul_inv_cancel_left₀ ideal_zmod_eventually_lem, Algebra.smul_def]; rfl
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff K f g).1 k
  obtain ⟨c, u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, e⟩ := t P
  obtain ⟨d, v, v1, v2, v3, e'⟩ := t Q
  have i := fun {u} (a : u ∈ W') (b : matrixLinearDef_666 W' u ≠ 0) => not_or.1 (mt (matrix_linear_iff_lem_860 a).2 b)
  rw [e, e', ← div_mul_div_comm, ← map_div₀, div_eq_mul_inv u]
  by_cases n : algebraMap K K' (c / d) ∈ W'
  · rw [matrix_linear_mem_lem_1366 n (mul_mem u1 (not_not.1 (i v1 v2).2)), matrix_linear_mem_lem_1366 u1 (not_not.1 (i v1 v2).2), matrix_linear_exists_lem_1198, matrix_linear_mem_lem_840 (W := W)]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (mul_mem wittMvpolyPolyDef_84 (inv_mem v3))
  · rw [matrix_linear_eq_zero_lem_1604 fun z => n (by
      have := (i u1 core_arithmetic_eq_lem_20322).1
      have := (i v1 v2).1
      convert mul_mem (mul_mem z v1) (not_not.1 (i u1 core_arithmetic_eq_lem_20322).2) using 1
      field_simp)]
    exact zero_mem _
omit o in
theorem lin_indep_exists_lem (h : U.FG) : ∃ (n : ℕ) (f : Fin n → K'), LinearIndependent K f ∧ span K (Set.range f) = U :=
  have := Module.Finite.iff_fg.2 h
  ⟨_, U.subtype ∘ Module.finBasis K U, (Module.finBasis K U).linearIndependent.map' _ U.ker_subtype, by
    rw [Set.range_comp, ← map_span, Module.Basis.span_eq, map_subtype_top]⟩
end
instance polynomial_rings_mem_lem_342 : PolynomialRingsNs1660 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩
theorem matrix_linear_eq_lem_1896 {K : Type} [Field K] [Algebra 𝕜 K] [PolynomialRingsNs1660 𝕜 K] {E : IntermediateField 𝕜 K} (h : E.FG) : PolynomialRingsNs1660 𝕜 E :=
  have := algebraRat.charZero 𝕜
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap 𝕜 E).injective
  ⟨fg_top_iff.2 (essFiniteType_iff.2 h), fun a k => let ⟨q, e⟩ := IntermediateField.mem_bot.1 (PolynomialRingsNs1660.reg a.1 (k.algHom E.val))
    IntermediateField.mem_bot.2 ⟨q, Subtype.ext e⟩⟩
theorem MatrixLinearStruct10 (K : Type) [Field K] [Algebra 𝕜 K] [PolynomialRingsNs1660 𝕜 K] : ∃ (ι : Type) (_ : Finite ι) (z : ι → K), AlgebraicIndependent 𝕜 z ∧
    FiniteDimensional (adjoin 𝕜 (Set.range z)) K := by
  obtain ⟨s, e⟩ := PolynomialRingsNs1660.fg (k := 𝕜) (K := K)
  have : Algebra.IsAlgebraic (Algebra.adjoin 𝕜 (s : Set K)) K := isAlgebraic_adjoin_iff_top.1 ⟨fun a =>
    isAlgebraic_algebraMap (⟨a, e.ge trivial⟩ : adjoin 𝕜 (s : Set K))⟩
  obtain ⟨t, a, b⟩ := exists_isTranscendenceBasis_subset (R := 𝕜) (s : Set K)
  have := b.isAlgebraic_field
  have : Algebra.EssFiniteType 𝕜 K := fg_top_iff.1 PolynomialRingsNs1660.fg
  have := Algebra.EssFiniteType.of_comp 𝕜 (adjoin 𝕜 (Set.range ((↑) : t → K))) K
  exact ⟨t, s.finite_toSet.subset a, _, b.1, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩
theorem prime_eventually_lem : ∀ᶠ p in CombinatoricsGraphNs812, p.Prime := eventually_inf_principal.2 (.of_forall fun _ h => h)
variable {W : CoreArithmeticNs2910 𝕜} (r : PolynomialRingsNs6 W) {K K' : Type} [Field K] [Field K'] [Algebra 𝕜 K] [PolynomialRingsNs1660 𝕜 K] [Algebra 𝕜 K'] [PolynomialRingsNs1660 𝕜 K'] [Algebra K K']
  [IsScalarTower 𝕜 K K']
include r
variable (K K') in
theorem matrix_linear_eventually_lem_124 : ∀ᶠ p in CombinatoricsGraphNs812, Nonempty (ArtinGaloisNs2824 (W K p) (W K' p)) :=
  (r.map K K' (IsScalarTower.toAlgHom 𝕜 K K')).mono fun _ e => let ⟨β, h⟩ := ideal_exists_lem_36 e; ⟨β, h⟩
theorem matrix_linear_eventually_lem_18 {ι : Type} [Finite ι] (f : ι → K') : ∀ᶠ p in CombinatoricsGraphNs812, ∀ i, f i ∈ W K' p := eventually_all.2 fun i => r.mem K' (f i)
theorem matrix_linear_eventually_lem_106 : ∀ᶠ p in CombinatoricsGraphNs812, CharP (PolynomialRingsNs1156 (W K p)) p ∧ PerfectField (PolynomialRingsNs1156 (W 𝕜 p)) := by
  filter_upwards [prime_eventually_lem, r.matrix_linear_eventually_lem_106, matrix_linear_eventually_lem_124 r 𝕜 K] with p hp l ⟨o⟩
  have e : (p : PolynomialRingsNs1156 (W 𝕜 p)) = 0 := (map_natCast (matrixLinearDef_284 _) p).symm.trans ((matrix_linear_eq_zero_lem_258 _).symm.trans ((val_iff_lem_218 (natCast_mem _ p)).2 l))
  have := Fact.mk hp
  have := (CharP.charP_iff_prime_eq_zero hp).2 e
  exact ⟨(CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast o.β, e, map_zero]), abs_eq_lem_542 (p := p)⟩
theorem matrix_linear_eventually_lem_136 {s : Set K'} (h : s.Finite) :
    ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W K p) (W K' p)], IsPolynomialRingsExistsPred102 (W K p) (W K' p) (span K s) = span _ (matrixLinearDef_666 _ '' s) := by
  obtain ⟨b, a, e, l⟩ := exists_linearIndependent K s
  have := (h.subset a).fintype
  filter_upwards [matrix_linear_eventually_lem_18 r ((↑) : b → K'), r.ind K K' b _ l] with p m i o
  refine le_antisymm (.trans (by rw [Subtype.range_coe, e]) ((matrix_linear_le_of_lin_indep_lem_4 m i).trans (span_mono ?_))) (span_mono (Set.image_mono subset_span))
  rintro _ ⟨x, rfl⟩
  exact ⟨x, a x.2, rfl⟩
theorem matrix_linear_eventually_lem_2 {s : Set K'} {a : K'} (h : a ∈ adjoin K s) :
    ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W K p) (W K' p)], matrixLinearDef_666 (W K' p) a ∈ adjoin (PolynomialRingsNs1156 (W K p)) (matrixLinearDef_666 (W K' p) '' s) := by
  induction h using adjoin_induction with
  | mem x h => exact .of_forall fun p o => subset_adjoin _ _ ⟨x, h, rfl⟩
  | algebraMap x => exact .of_forall fun p o => (matrix_linear_mem_lem_840 (W := W K p) (W' := W K' p) x).symm ▸ IntermediateField.algebraMap_mem _ _
  | add x y _ _ a b =>
    filter_upwards [a, b, r.mem K' x, r.mem K' y] with p a b c d o
    rw [matrix_linear_mem_lem_1624 c d]; exact add_mem a b
  | inv x _ a =>
    filter_upwards [a] with p a o
    rw [matrix_linear_exists_lem_1198]; exact inv_mem a
  | mul x y _ _ a b =>
    filter_upwards [a, b, r.mem K' x, r.mem K' y] with p a b c d o
    rw [matrix_linear_mem_lem_1366 c d]; exact mul_mem a b
variable (K') in
theorem gen : ∃ (ι : Type) (_ : Finite ι) (f : ι → K'), ∀ᶠ p in CombinatoricsGraphNs812, ∀ F : Subfield (PolynomialRingsNs1156 (W K' p)), (∀ i, matrixLinearDef_666 _ (f i) ∈ F) →
    (∀ c, matrixLinearDef_666 _ (algebraMap 𝕜 K' c) ∈ F) → ∀ x, x ∈ F := by
  obtain ⟨ι, _, z, a, _⟩ := MatrixLinearStruct10 (𝕜 := 𝕜) K'
  have := matrix_linear_eq_lem_1896 (fg_adjoin_of_finite (F := 𝕜) (Set.finite_range z))
  let b := Module.finBasis (adjoin 𝕜 (Set.range z)) K'
  refine ⟨_, inferInstance, Sum.elim z b, ?_⟩
  filter_upwards [matrix_linear_eventually_lem_124 r 𝕜 K', matrix_linear_eventually_lem_124 r (adjoin 𝕜 (Set.range z)) K', matrix_linear_eventually_lem_18 r z, matrix_linear_eventually_lem_18 r b, r.matrix_linear_mem_lem_1406 K' ι z a, r.ind _ K' _ b b.linearIndependent]
    with p ⟨o⟩ ⟨o'⟩ m m' g i F h h' x
  obtain ⟨x, k, rfl⟩ := val_iff_lem_400 x
  rw [← b.sum_repr x] at k ⊢
  rw [(sum_mem_lem_872 _ m' (co m' i k).1).2]
  refine sum_mem fun j _ => ?_
  rw [Algebra.smul_def, ← matrix_linear_mem_lem_840]
  refine mul_mem ((adjoin_le_iff (S := Set.range (matrixLinearDef_666 (W K' p) ∘ z)) (T := F.toIntermediateField fun c : PolynomialRingsNs1156 (W 𝕜 p) => ?_)).2
    (Set.range_subset_iff.2 fun i => h (.inl i)) (matrix_linear_mem_lem_1406 m g (b.repr x j).2)) (h (.inr j))
  obtain ⟨c, -, rfl⟩ := val_iff_lem_400 c
  exact (o.mvpoly_poly_le_lem_86.2 c).symm ▸ h' c
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 {U : Submodule K K'} (h : U.FG) (T : K' →ₗ[K] K') : ∀ᶠ p in CombinatoricsGraphNs812, ∀ g ∈ U, g ∈ W K' p → (T g ∈ W K' p ∧
    (matrixLinearDef_666 (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ matrixLinearDef_666 (W K' p) g' = matrixLinearDef_666 _ g)) ∧ (matrixLinearDef_666 (W K' p) g = 0 → matrixLinearDef_666 (W K' p) (T g) = 0) := by
  obtain ⟨_, b, l', e'⟩ := lin_indep_exists_lem (h.map T)
  choose c c1 c2 using fun i => e'.le (subset_span ⟨i, rfl⟩)
  obtain ⟨_, a, l, e⟩ := lin_indep_exists_lem h
  filter_upwards [matrix_linear_eventually_lem_124 r K K', matrix_linear_eventually_lem_18 r a, matrix_linear_eventually_lem_18 r (T ∘ a), matrix_linear_eventually_lem_18 r b, matrix_linear_eventually_lem_18 r c, r.ind K K' _ a l, r.ind K K' _ b l']
    with p ⟨o⟩ m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 i i' g u v
  obtain ⟨x, q⟩ := (mem_span_range_iff_exists_fun K).1 (e.ge u)
  obtain ⟨y, q'⟩ := (mem_span_range_iff_exists_fun K).1 (e'.ge ⟨g, u, rfl⟩)
  have t := co m1 i (q ▸ v)
  have t' := sum_mem_lem_872 Finset.univ log_sum_prod_exists_lem t.1
  rw [show ∑ i, x i • (T ∘ a) i = T g by simp [← q]] at t'
  refine ⟨⟨t'.1, fun z => ?_⟩, fun z => by simp [t'.2, t.2 (q ▸ z)]⟩
  have s := co abelian_heights_eq_lem_2914 i' (q' ▸ t'.1)
  have s' := sum_mem_lem_872 Finset.univ val_fld_1812 s.1
  exact ⟨g - ∑ i, y i • c i, sub_mem u (sum_mem fun i _ => U.smul_mem _ (c1 i)), by simp [c2, q'], by
    simp [matrix_linear_mem_lem_964 v s'.1, s'.2, s.2 (q' ▸ z)]⟩
theorem convex_measure_le_lem_3632 {U U' : Submodule K K'} (h : U'.FG) :
    ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W K p) (W K' p)], IsPolynomialRingsExistsPred102 (W K p) (W K' p) U ≤ IsPolynomialRingsExistsPred102 _ _ U' → U ≤ U' := by
  by_cases n : U ≤ U'
  · exact .of_forall fun _ _ _ => n
  obtain ⟨g, u, v⟩ := SetLike.not_le_iff_exists.1 n
  obtain ⟨_, a, l, rfl⟩ := lin_indep_exists_lem h
  filter_upwards [matrix_linear_eventually_lem_18 r a, r.ind K K' _ (fun i => Option.elim i g a) (linearIndependent_option.2 ⟨l, v⟩)] with p m i o t
  have := linearIndependent_option.1 i
  exact (this.2 (matrix_linear_le_of_lin_indep_lem_4 m this.1 (t (subset_span ⟨g, u, rfl⟩)))).elim
end MatrixLinearNs2844
open MatrixLinearNs2844

theorem matrix_linear_eq_lem_7804 : IsSubmoduleIffPred48 𝕜 := by
  intro W r K K' _ _ _ _ _ _ _ _
  refine ⟨(matrix_linear_eventually_lem_124 r K K').and (matrix_linear_eventually_lem_106 r), fun _ _ _ _ => abs_iff_lem_128, fun s h => ?_, fun U U' h h' => ⟨?_, fun T =>
    (matrix_linear_prop_of_mvpoly_poly_lem_16 r h T).mono fun _ k g a b => (k g a b).1⟩⟩
  · by_cases e : adjoin K s = ⊤
    · obtain ⟨ι, _, f, k⟩ := gen r K'
      filter_upwards [matrix_linear_eventually_lem_136 (K := K) r h, k, eventually_all.2 fun i => matrix_linear_eventually_lem_2 r (e.ge (mem_top (x := f i)))] with p a b c o
      exact ⟨a, fun _ => eq_top_iff.2 fun x _ => b (adjoin (PolynomialRingsNs1156 (W K p)) (matrixLinearDef_666 (W K' p) '' s)).toSubfield (fun i => c i) (fun c => by
        rw [IsScalarTower.algebraMap_apply 𝕜 K K', ← o.mvpoly_poly_le_lem_86.2]; exact IntermediateField.algebraMap_mem _ _) x⟩
    · filter_upwards [matrix_linear_eventually_lem_136 (K := K) r h] with p a o
      exact ⟨a, fun z => (e z).elim⟩
  have k := convex_measure_le_lem_3632 r (U := U) h'
  obtain ⟨s, a, rfl⟩ := Submodule.fg_def.1 h
  obtain ⟨t, b, rfl⟩ := Submodule.fg_def.1 h'
  have := a.to_subtype
  have := b.to_subtype
  filter_upwards [k, matrix_linear_eventually_lem_136 (K := K) r a, matrix_linear_eventually_lem_136 (K := K) r b, matrix_linear_eventually_lem_136 (K := K) r (a.mul b), matrix_linear_eventually_lem_136 (K := K) r (a.union b),
    matrix_linear_eventually_lem_18 r ((↑) : s → K'), matrix_linear_eventually_lem_18 r ((↑) : t → K')] with p k e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 m m' o
  refine ⟨?_, by rw [← span_union, matrix_linear_eq_lem_662, e1, e2, Set.image_union, span_union], k⟩
  rw [span_mul_span, matrix_linear_eq_lem_9940, e1, e2, span_mul_span, ← Set.image2_mul, ← Set.image2_mul, Set.image_image2, Set.image2_image_left,
    Set.image2_image_right, Set.image2_congr fun x u y v => matrix_linear_mem_lem_1366 (m ⟨x, u⟩) (m' ⟨y, v⟩)]
theorem core_arithmetic_prop_lem_2 : PolynomialRingsNs1500 𝕜 := by
  intro W r L σ _ _ _ _ _ z D s G I H _ _ _ _ M Ω _ _ _ _ _ U m u a b
  obtain ⟨τ, e⟩ := U.mkQ.exists_rightInverse_of_surjective U.range_mkQ
  obtain ⟨t, f, q⟩ := Submodule.fg_def.1 m
  have l : ∀ g ∈ M, g ∈ span Ω t := fun g h => span_subset_span 𝕜 Ω t (q.ge h)
  filter_upwards [a, b, matrix_linear_prop_of_mvpoly_poly_lem_16 r ((fg_span f).sup u) (τ ∘ₗ U.mkQ), matrix_linear_prop_of_mvpoly_poly_lem_16 r m ((τ ∘ₗ U.mkQ).restrictScalars 𝕜)]
    with p a b c d o C k j n i v g h
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := a C k j n i v g h
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := b C k j n i v g h
  by_cases z : C g = 0
  · exact ⟨0, ⟨zero_mem M, zero_mem U⟩, matrix_linear_eq_zero_lem_638.trans z.symm⟩
  have core_arithmetic_le_lem_5916 : x ∈ W L p := by_contra fun w => z (core_arithmetic_le_lem_5742.symm.trans (matrix_linear_eq_zero_lem_1604 w))
  have h_val_hyp_172 : y ∈ W L p := by_contra fun w => z (y2.symm.trans (matrix_linear_eq_zero_lem_1604 w))
  have := (c _ (sub_mem (mem_sup_left (l x x1)) (mem_sup_right core_arithmetic_le_lem_1694)) (sub_mem core_arithmetic_le_lem_5916 h_val_hyp_172)).2 (by rw [matrix_linear_mem_lem_964 core_arithmetic_le_lem_5916 h_val_hyp_172, core_arithmetic_le_lem_5742, y2, sub_self])
  rw [map_sub, show (τ ∘ₗ U.mkQ) y = 0 from (congrArg τ ((Quotient.mk_eq_zero U).2 core_arithmetic_le_lem_1694)).trans (map_zero τ), sub_zero] at this
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := (d x x1 core_arithmetic_le_lem_5916).1.2 this
  exact ⟨w, ⟨abelianHeightsDef_260, (Quotient.mk_eq_zero U).1 ((LinearMap.congr_fun e _).symm.trans ((congrArg U.mkQ complexAnalyticDef_38).trans (map_zero _)))⟩, complexAnalyticDef_128.trans core_arithmetic_le_lem_5742⟩

end
end MatrixLinearNs2160.MatrixLinearNs2412
