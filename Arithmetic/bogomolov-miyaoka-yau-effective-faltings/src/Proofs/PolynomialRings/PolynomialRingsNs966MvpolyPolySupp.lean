import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.PolynomialRings.PolynomialRingsNs966ConvexMeasureNs2086

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem mvpoly_poly_supp_exists_lem_8 {σ : Type} (c : MvPolynomial σ ℤ) : ∃ h, Bounded2 h c := by
  refine ⟨c.totalDegree + ∑ a ∈ c.support, (c.coeff a).natAbs, ?_⟩
  unfold Bounded2
  refine ⟨by omega, le_trans ?_ Nat.lt_two_pow_self.le⟩
  omega

theorem mvpoly_poly_exists_lem_118 {σ : Type} (P : MvPolynomial σ ℚ) :
    ∃ (c : MvPolynomial σ ℤ) (b : ℤ), b ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom ℚ) c = C (b : ℚ) * P := by
  classical
  obtain ⟨b, hb⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ) (P.support.image P.coeff)
  have h : ∀ a, ∃ z : ℤ, (z : ℚ) = ((b : ℤ) : ℚ) * P.coeff a := fun a => by
    by_cases ha : a ∈ P.support
    · obtain ⟨z, hz⟩ := hb _ (Finset.mem_image_of_mem _ ha)
      exact ⟨z, by simpa [zsmul_eq_mul] using hz⟩
    · exact ⟨0, by simp [MvPolynomial.notMem_support_iff.mp ha]⟩
  choose f hf using h
  refine ⟨∑ a ∈ P.support, monomial a (f a), b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_monomial, C_mul_monomial, eq_intCast, hf a]

theorem polynomial_rings_mem_of_mvpoly_poly_lem_114 {K : Type} [Field K] {σ : Type} (O : ValuationSubring K)
    (z : σ → K) (hz : ∀ j, z j ∈ O) (p : MvPolynomial σ ℤ) : aeval z p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz i)

theorem deriv_sum_eq_of_mvpoly_poly_lem_82 {K : Type} [Field K] [CharZero K] {σ : Type} [Fintype σ]
    [DecidableEq σ] (D : Derivation ℚ K K) (z : σ → K) (p : MvPolynomial σ ℤ) :
    D (aeval z p) = ∑ j, aeval z (pderiv j p) * D (z j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have e : ∀ j, aeval z (pderiv j (p * X i)) * D (z j) =
        aeval z p * (if i = j then D (z j) else 0) + z i * (aeval z (pderiv j p) * D (z j)) := by
      intro j
      by_cases h : i = j
      · subst h
        simp only [Derivation.leibniz, pderiv_X, Pi.single_eq_same, smul_eq_mul, map_add,
          map_mul, aeval_X, map_one, ↓reduceIte]
        ring
      · simp only [Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne h, smul_eq_mul, map_add,
          map_mul, aeval_X, map_zero, h, ↓reduceIte]
        ring
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, D.leibniz, hp, smul_eq_mul, smul_eq_mul]

theorem polynomial_rings_not_of_val_lem {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (E : Derivation ℚ K K) (hE : ∀ z ∈ O, E z ∈ O) (x y : K) (hy0 : y ≠ 0)
    (hy : O.valuation y < 1) (hxy : O.valuation x ≤ O.valuation y) (h_step_hyp_35504 : E y = 0)
    (h_step_hyp_10822 : O.valuation (E x) = 1) : False := by
  have core_arithmetic_eq_lem_15176 : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  have hmem : x / y ∈ O := by
    apply O.mem_of_valuation_le_one
    rw [map_div₀]
    exact div_le_one_of_le₀ hxy zero_le
  have hx : x = (x / y) * y := (div_mul_cancel₀ x hy0).symm
  have h : E x = y * E (x / y) := by
    conv_lhs => rw [hx]
    rw [E.leibniz, h_step_hyp_35504, smul_zero, zero_add, smul_eq_mul]
  have h1 : O.valuation (E x) ≤ O.valuation y := by
    rw [h, map_mul]
    exact mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).2 (hE _ hmem))
  rw [h_step_hyp_10822] at h1
  exact absurd hy (not_lt.2 h1)

theorem val_ne_zero_lem_6 : IsPolynomialRingsEqPred1430 := by
  intro h_mem_hyp_232 K _ _ O n u D h_step_hyp_33014 h_sum_hyp_218 hO hD
  classical
  have polynomial_rings_eq_lem_774 : ∀ q : ℚ, q ≠ 0 → O.valuation (q : K) = 1 := by
    intro q hq
    have h1 := (O.valuation_le_one_iff (q : K)).2 (hO.1 q)
    have h2 := (O.valuation_le_one_iff ((q⁻¹ : ℚ) : K)).2 (hO.1 q⁻¹)
    refine le_antisymm h1 ?_
    calc (1 : O.ValueGroup) = O.valuation ((q : K) * ((q⁻¹ : ℚ) : K)) := by
          rw [← Rat.cast_mul, mul_inv_cancel₀ hq, Rat.cast_one, map_one]
      _ = O.valuation (q : K) * O.valuation ((q⁻¹ : ℚ) : K) := map_mul _ _ _
      _ ≤ O.valuation (q : K) := mul_le_of_le_one_right zero_le h2
  have hconv : ∀ {m : ℕ} (z : Fin m → K) (c : MvPolynomial (Fin m) ℤ) (b : ℤ)
      (P : MvPolynomial (Fin m) ℚ), b ≠ 0 →
      MvPolynomial.map (Int.castRingHom ℚ) c = C (b : ℚ) * P →
      O.valuation (aeval z c) = O.valuation (aeval z P) := by
    intro m z c b P hb hc
    rw [← MvPolynomial.aeval_map_algebraMap ℚ z c, algebraMap_int_eq, hc, map_mul, aeval_C,
      map_mul]
    have : O.valuation (algebraMap ℚ K (b : ℚ)) = 1 := polynomial_rings_eq_lem_774 _ (by exact_mod_cast hb)
    rw [this, one_mul]
  have hc0 : ∀ {m : ℕ} (c : MvPolynomial (Fin m) ℤ) (b : ℤ) (P : MvPolynomial (Fin m) ℚ),
      b ≠ 0 → MvPolynomial.map (Int.castRingHom ℚ) c = C (b : ℚ) * P → P ≠ 0 → c ≠ 0 := by
    intro m c b P hb hc hP h0
    rw [h0, map_zero, eq_comm, mul_eq_zero, C_eq_zero] at hc
    rcases hc with hc | hc
    · exact hb (by exact_mod_cast hc)
    · exact hP hc
  by_cases core_arithmetic_eq_lem_7230 : ∀ c : MvPolynomial (Fin n) ℤ, c ≠ 0 → O.valuation (aeval u c) = 1
  · refine ⟨Fin.castLE (Nat.sub_le n 1), fun P hP => ?_⟩
    obtain ⟨c, b, hb, hc⟩ := mvpoly_poly_exists_lem_118 P
    have h := core_arithmetic_eq_lem_7230 (rename (Fin.castLE (Nat.sub_le n 1)) c) (by
      rw [Ne, ← map_zero (rename (Fin.castLE (Nat.sub_le n 1)) (R := ℤ)),
        (rename_injective _ (Fin.castLE_injective _)).eq_iff]
      exact hc0 c b P hb hc hP)
    rw [aeval_rename, hconv _ c b P hb hc] at h
    exact h
  push Not at core_arithmetic_eq_lem_7230
  obtain ⟨c, h_ne_zero_hyp_144, hc1⟩ := core_arithmetic_eq_lem_7230
  have h_val_hyp_50 : O.valuation (aeval u c) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (polynomial_rings_mem_of_mvpoly_poly_lem_114 O u hO.2 c)) hc1
  obtain ⟨h, hh⟩ := mvpoly_poly_supp_exists_lem_8 c
  obtain ⟨p, i, -, -, hp, hpi⟩ := h_mem_hyp_232 K O n h u c hO h_ne_zero_hyp_144 hh h_val_hyp_50
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  rw [Nat.add_sub_cancel]
  refine ⟨i.succAbove, fun P hP => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  set z : Fin m → K := u ∘ i.succAbove with hz
  have h_mem_hyp_2126 : SchemesCurvesSchemeNs O z := ⟨hO.1, fun j => hO.2 _⟩
  obtain ⟨c', b', hb', hc'⟩ := mvpoly_poly_exists_lem_118 P
  have hle : O.valuation (aeval z c') ≤ 1 :=
    (O.valuation_le_one_iff _).2 (polynomial_rings_mem_of_mvpoly_poly_lem_114 O z h_mem_hyp_2126.2 c')
  have h_val_hyp_112 : O.valuation (aeval z c') < 1 :=
    lt_of_le_of_ne hle (by rw [hconv z c' b' P hb' hc']; exact coeff_ne_zero_of_val_lem)
  obtain ⟨h', hh'⟩ := mvpoly_poly_supp_exists_lem_8 c'
  obtain ⟨q, k, -, -, hq, h_step_hyp_58130⟩ := h_mem_hyp_232 K O m h' z c' h_mem_hyp_2126 (hc0 c' b' P hb' hc' hP) hh' h_val_hyp_112
  have h_step_hyp_7068 : ∀ a b, D a (u b) = if a = b then 1 else 0 := h_sum_hyp_218
  have h_step_hyp_63094 : D i (aeval u p) = aeval u (pderiv i p) := by
    rw [deriv_sum_eq_of_mvpoly_poly_lem_82]
    simp [h_step_hyp_7068]
  have h_step_hyp_39264 : D i (aeval z q) = 0 := by
    rw [deriv_sum_eq_of_mvpoly_poly_lem_82]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hz, h_step_hyp_7068, (Fin.succAbove_ne i j).symm]
  have h_step_hyp_23550 : D (i.succAbove k) (aeval z q) = aeval z (pderiv k q) := by
    rw [deriv_sum_eq_of_mvpoly_poly_lem_82]
    simp [hz, h_step_hyp_7068, Fin.succAbove_right_injective.eq_iff]
  have h_step_hyp_20604 : D i (aeval u p) ≠ 0 := by
    intro h0
    rw [← h_step_hyp_63094, h0, map_zero] at hpi
    exact zero_ne_one hpi
  have hx0 : aeval u p ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_step_hyp_20604
    exact h_step_hyp_20604 rfl
  have hy0 : aeval z q ≠ 0 := by
    intro h0
    rw [← h_step_hyp_23550, h0, map_zero, map_zero] at h_step_hyp_58130
    exact zero_ne_one h_step_hyp_58130
  rcases le_total (O.valuation (aeval u p)) (O.valuation (aeval z q)) with hxy | hyx
  · exact polynomial_rings_not_of_val_lem O (D i) (hD i) _ _ hy0 hq hxy h_step_hyp_39264 (by rw [h_step_hyp_63094]; exact hpi)
  · set r := D (i.succAbove k) (aeval u p) / D i (aeval u p) with h_step_hyp_7974
    have hr : r ∈ O := by
      apply O.mem_of_valuation_le_one
      rw [h_step_hyp_7974, map_div₀, h_step_hyp_63094, hpi, div_one]
      exact (O.valuation_le_one_iff _).2 (hD _ _ (polynomial_rings_mem_of_mvpoly_poly_lem_114 O u hO.2 p))
    refine polynomial_rings_not_of_val_lem O (D (i.succAbove k) - r • D i) ?_ _ _ hx0 hp hyx ?_ ?_
    · intro w hw
      simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      exact sub_mem (hD _ _ hw) (mul_mem hr (hD _ _ hw))
    · simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      rw [h_step_hyp_7974, div_mul_cancel₀ _ h_step_hyp_20604, sub_self]
    · simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      rw [h_step_hyp_39264, mul_zero, sub_zero, h_step_hyp_23550]
      exact h_step_hyp_58130

end Arithmetic2.MilnorWood.PolynomialRingsNs966
