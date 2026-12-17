import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.Derivation.DerivationMvpolySubmoduleDefs

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

theorem exists_of_mvpoly_lem_4 {σ : Type} (c : MvPolynomial σ ℤ) : ∃ h, aux_sym_388 h c := by
  refine ⟨c.totalDegree + ∑ a ∈ c.support, (c.coeff a).natAbs, ?_⟩
  unfold aux_sym_388
  refine ⟨by omega, le_trans ?_ Nat.lt_two_pow_self.le⟩
  omega

theorem mvpoly_ne_zero_lem_13 {σ : Type} (P : MvPolynomial σ ℚ) :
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

theorem aeval_mem_of_mvpoly_lem_30 {K : Type} [Field K] {σ : Type} (O : ValuationSubring K)
    (z : σ → K) (hz : ∀ j, z j ∈ O) (p : MvPolynomial σ ℤ) : aeval z p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz i)

theorem mvpoly_aeval_eq_of_derivation_lem_14 {K : Type} [Field K] [CharZero K] {σ : Type} [Fintype σ]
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

theorem of_derivation_lem_2 {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (E : Derivation ℚ K K) (hE : ∀ z ∈ O, E z ∈ O) (x y : K) (hy0 : y ≠ 0)
    (hy : O.valuation y < 1) (hxy : O.valuation x ≤ O.valuation y) (h_step_31300 : E y = 0)
    (h_step_9502 : O.valuation (E x) = 1) : False := by
  have aux_sym_6589 : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  have hmem : x / y ∈ O := by
    apply O.mem_of_valuation_le_one
    rw [map_div₀]
    exact div_le_one_of_le₀ hxy zero_le
  have hx : x = (x / y) * y := (div_mul_cancel₀ x hy0).symm
  have h : E x = y * E (x / y) := by
    conv_lhs => rw [hx]
    rw [E.leibniz, h_step_31300, smul_zero, zero_add, smul_eq_mul]
  have h1 : O.valuation (E x) ≤ O.valuation y := by
    rw [h, map_mul]
    exact mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).2 (hE _ hmem))
  rw [h_step_9502] at h1
  exact absurd hy (not_lt.2 h1)

theorem aux_lem_2641 : auxDef_12010 := by
  intro h_step_2522 K _ _ O n u D h_step_29101 h_step_35907 hO hD
  classical
  have aux_sym_1386 : ∀ q : ℚ, q ≠ 0 → O.valuation (q : K) = 1 := by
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
    have : O.valuation (algebraMap ℚ K (b : ℚ)) = 1 := aux_sym_1386 _ (by exact_mod_cast hb)
    rw [this, one_mul]
  have hc0 : ∀ {m : ℕ} (c : MvPolynomial (Fin m) ℤ) (b : ℤ) (P : MvPolynomial (Fin m) ℚ),
      b ≠ 0 → MvPolynomial.map (Int.castRingHom ℚ) c = C (b : ℚ) * P → P ≠ 0 → c ≠ 0 := by
    intro m c b P hb hc hP h0
    rw [h0, map_zero, eq_comm, mul_eq_zero, C_eq_zero] at hc
    rcases hc with hc | hc
    · exact hb (by exact_mod_cast hc)
    · exact hP hc
  by_cases aux_sym_3246 : ∀ c : MvPolynomial (Fin n) ℤ, c ≠ 0 → O.valuation (aeval u c) = 1
  · refine ⟨Fin.castLE (Nat.sub_le n 1), fun P hP => ?_⟩
    obtain ⟨c, b, hb, hc⟩ := mvpoly_ne_zero_lem_13 P
    have h := aux_sym_3246 (rename (Fin.castLE (Nat.sub_le n 1)) c) (by
      rw [Ne, ← map_zero (rename (Fin.castLE (Nat.sub_le n 1)) (R := ℤ)),
        (rename_injective _ (Fin.castLE_injective _)).eq_iff]
      exact hc0 c b P hb hc hP)
    rw [aeval_rename, hconv _ c b P hb hc] at h
    exact h
  push Not at aux_sym_3246
  obtain ⟨c, h_step_4310, hc1⟩ := aux_sym_3246
  have h_step_8484 : O.valuation (aeval u c) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (aeval_mem_of_mvpoly_lem_30 O u hO.2 c)) hc1
  obtain ⟨h, hh⟩ := exists_of_mvpoly_lem_4 c
  obtain ⟨p, i, -, -, hp, hpi⟩ := h_step_2522 K O n h u c hO h_step_4310 hh h_step_8484
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  rw [Nat.add_sub_cancel]
  refine ⟨i.succAbove, fun P hP => ?_⟩
  by_contra aux_sym_8036
  set z : Fin m → K := u ∘ i.succAbove with hz
  have h_step_27609 : AuxNs711 O z := ⟨hO.1, fun j => hO.2 _⟩
  obtain ⟨c', b', hb', hc'⟩ := mvpoly_ne_zero_lem_13 P
  have hle : O.valuation (aeval z c') ≤ 1 :=
    (O.valuation_le_one_iff _).2 (aeval_mem_of_mvpoly_lem_30 O z h_step_27609.2 c')
  have h_step_19178 : O.valuation (aeval z c') < 1 :=
    lt_of_le_of_ne hle (by rw [hconv z c' b' P hb' hc']; exact aux_sym_8036)
  obtain ⟨h', hh'⟩ := exists_of_mvpoly_lem_4 c'
  obtain ⟨q, k, -, -, hq, h_step_51432⟩ := h_step_2522 K O m h' z c' h_step_27609 (hc0 c' b' P hb' hc' hP) hh' h_step_19178
  have h_step_6190 : ∀ a b, D a (u b) = if a = b then 1 else 0 := h_step_35907
  have h_step_55874 : D i (aeval u p) = aeval u (pderiv i p) := by
    rw [mvpoly_aeval_eq_of_derivation_lem_14]
    simp [h_step_6190]
  have h_step_34702 : D i (aeval z q) = 0 := by
    rw [mvpoly_aeval_eq_of_derivation_lem_14]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hz, h_step_6190, (Fin.succAbove_ne i j).symm]
  have h_step_20866 : D (i.succAbove k) (aeval z q) = aeval z (pderiv k q) := by
    rw [mvpoly_aeval_eq_of_derivation_lem_14]
    simp [hz, h_step_6190, Fin.succAbove_right_injective.eq_iff]
  have h_step_18223 : D i (aeval u p) ≠ 0 := by
    intro h0
    rw [← h_step_55874, h0, map_zero] at hpi
    exact zero_ne_one hpi
  have hx0 : aeval u p ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_step_18223
    exact h_step_18223 rfl
  have hy0 : aeval z q ≠ 0 := by
    intro h0
    rw [← h_step_20866, h0, map_zero, map_zero] at h_step_51432
    exact zero_ne_one h_step_51432
  rcases le_total (O.valuation (aeval u p)) (O.valuation (aeval z q)) with hxy | hyx
  · exact of_derivation_lem_2 O (D i) (hD i) _ _ hy0 hq hxy h_step_34702 (by rw [h_step_55874]; exact hpi)
  · set r := D (i.succAbove k) (aeval u p) / D i (aeval u p) with h_step_7004
    have hr : r ∈ O := by
      apply O.mem_of_valuation_le_one
      rw [h_step_7004, map_div₀, h_step_55874, hpi, div_one]
      exact (O.valuation_le_one_iff _).2 (hD _ _ (aeval_mem_of_mvpoly_lem_30 O u hO.2 p))
    refine of_derivation_lem_2 O (D (i.succAbove k) - r • D i) ?_ _ _ hx0 hp hyx ?_ ?_
    · intro w hw
      simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      exact sub_mem (hD _ _ hw) (mul_mem hr (hD _ _ hw))
    · simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      rw [h_step_7004, div_mul_cancel₀ _ h_step_18223, sub_self]
    · simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      rw [h_step_34702, mul_zero, sub_zero, h_step_20866]
      exact h_step_51432

end aux_sym_5167.aux_sym_7962.AuxNs2938
