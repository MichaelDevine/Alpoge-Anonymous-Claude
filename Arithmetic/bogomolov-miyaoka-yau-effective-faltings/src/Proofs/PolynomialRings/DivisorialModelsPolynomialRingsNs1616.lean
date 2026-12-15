module
public import Proofs.PolynomialRings.DivisorialModelsRing
public import Proofs.SchemesCurves.CoreArithmeticNs2054SchemesCurvesEq
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.CompleteVarieties

namespace PolynomialRingsNs1320

variable {K : Type} [Field K] [CharZero K]

def PolynomialRingsNs1616 (O : ValuationSubring K) {n : ℕ} (z : Fin n → K) (D : Fin n → Derivation ℚ K K) (i : Fin n)
    (g : K) : Prop :=
  g ≠ 0 ∧ (∃ k : ℤ, O.valuation g = O.valuation (z i) ^ k ∧ O.valuation (z i * D i g / g - k) < 1) ∧
    ∀ j, j ≠ i → O.valuation (D j g / g) ≤ 1

variable {O : ValuationSubring K} {n : ℕ} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

theorem polynomial_rings_eq_lem_98 (δ : Derivation ℚ K K) {g h : K} (hg : g ≠ 0) (hh : h ≠ 0) :
    δ (g * h) / (g * h) = δ g / g + δ h / h := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem witt_subspace_eq_lem_46 (δ : Derivation ℚ K K) {g : K} (hg : g ≠ 0) : δ g⁻¹ / g⁻¹ = -(δ g / g) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem polynomial_rings_eq_zero_lem_118 {a : O.ValueGroup} (h0 : 0 < a) (h1 : a < 1) {k : ℤ} (h : a ^ k = 1) :
    k = 0 := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · exact absurd h (one_lt_zpow_of_neg₀ h0 h1 hk).ne'
  · exact hk
  · exact absurd h (zpow_lt_one₀ h0 h1 hk).ne

theorem PolynomialRingsNs1616.mvpoly_poly_eq_lem : PolynomialRingsNs1616 O z D i 1 := by
  refine ⟨one_ne_zero, ⟨0, by simp, by simp⟩, fun j _ => by simp⟩

theorem PolynomialRingsNs1616.mul (hz : z i ≠ 0) {g h : K} (hg : PolynomialRingsNs1616 O z D i g) (hh : PolynomialRingsNs1616 O z D i h) :
    PolynomialRingsNs1616 O z D i (g * h) := by
  obtain ⟨hg0, ⟨k, hk, hk'⟩, h_ne_zero_hyp_298⟩ := hg
  obtain ⟨infPlaceFinPlaceDiscrDef, ⟨l, hl, hl'⟩, h_step_hyp_12132⟩ := hh
  have core_arithmetic_eq_lem_15176 : O.valuation (z i) ≠ 0 := (Valuation.ne_zero_iff _).2 hz
  refine ⟨mul_ne_zero hg0 infPlaceFinPlaceDiscrDef, ⟨k + l, ?_, ?_⟩, fun j hj => ?_⟩
  · rw [map_mul, hk, hl, zpow_add₀ core_arithmetic_eq_lem_15176]
  · have e : z i * D i (g * h) / (g * h) - ((k + l : ℤ) : K) =
        (z i * D i g / g - k) + (z i * D i h / h - l) := by
      rw [mul_div_assoc, polynomial_rings_eq_lem_98 _ hg0 infPlaceFinPlaceDiscrDef]
      push_cast
      ring
    rw [e]
    exact Valuation.map_add_lt _ hk' hl'
  · rw [polynomial_rings_eq_lem_98 _ hg0 infPlaceFinPlaceDiscrDef]
    exact Valuation.map_add_le _ (h_ne_zero_hyp_298 j hj) (h_step_hyp_12132 j hj)

theorem PolynomialRingsNs1616.core_arithmetic_eq_lem_90 {g : K} (hg : PolynomialRingsNs1616 O z D i g) : PolynomialRingsNs1616 O z D i g⁻¹ := by
  obtain ⟨hg0, ⟨k, hk, hk'⟩, h_ne_zero_hyp_298⟩ := hg
  refine ⟨inv_ne_zero hg0, ⟨-k, ?_, ?_⟩, fun j hj => ?_⟩
  · rw [map_inv₀, hk, zpow_neg]
  · have e : z i * D i g⁻¹ / g⁻¹ - ((-k : ℤ) : K) = -(z i * D i g / g - k) := by
      rw [mul_div_assoc, witt_subspace_eq_lem_46 _ hg0]
      push_cast
      ring
    rw [e, Valuation.map_neg]
    exact hk'
  · rw [witt_subspace_eq_lem_46 _ hg0, Valuation.map_neg]
    exact h_ne_zero_hyp_298 j hj

theorem PolynomialRingsNs1616.pow (hz : z i ≠ 0) {g : K} (hg : PolynomialRingsNs1616 O z D i g) (m : ℕ) :
    PolynomialRingsNs1616 O z D i (g ^ m) := by
  induction m with
  | zero => simpa using PolynomialRingsNs1616.mvpoly_poly_eq_lem
  | succ m ih => rw [pow_succ]; exact ih.mul hz hg

theorem polynomial_rings_ne_zero_lem_156 (hQ : ∀ q : ℚ, (q : K) ∈ O) {q : ℚ} (hq : q ≠ 0) : PolynomialRingsNs1616 O z D i q := by
  have hq' : (q : K) ≠ 0 := Rat.cast_ne_zero.2 hq
  have hD : ∀ j, D j (q : K) = 0 := fun j => by
    rw [← eq_ratCast (algebraMap ℚ K) q, Derivation.map_algebraMap]
  have core_arithmetic_eq_lem_15176 : O.valuation (q : K) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (hQ q)) ?_
    rw [Valuation.one_le_val_iff _ hq', ← Rat.cast_inv]
    exact (O.valuation_le_one_iff _).2 (hQ q⁻¹)
  refine ⟨hq', ⟨0, by simp [core_arithmetic_eq_lem_15176], by simp [hD]⟩, fun j _ => by simp [hD]⟩

theorem mvpoly_poly_mem_lem_82 (hD : IsPolynomialRingsEqPred858 D z) (hz : z i ≠ 0) : PolynomialRingsNs1616 O z D i (z i) := by
  refine ⟨hz, ⟨1, by simp, ?_⟩, fun j hj => ?_⟩
  · rw [hD i i, if_pos rfl, mul_one, div_self hz]
    simp
  · rw [hD j i, if_neg hj, zero_div, map_zero]
    exact zero_le'

theorem artin_galois_mem_of_mvpoly_poly_lem_90 (hD : IsPolynomialRingsEqPred858 D z) (hc : SchemesCurvesSchemeNs O z) (q : MvPolynomial (Fin n) ℤ) :
    aeval z q ∈ O ∧ ∀ j, D j (aeval z q) ∈ O := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact ⟨by simpa using hc.1 a, fun j => by rw [Derivation.map_intCast]; exact O.zero_mem⟩
  | add p q hp hq =>
    rw [map_add]
    exact ⟨add_mem hp.1 hq.1, fun j => by rw [map_add]; exact add_mem (hp.2 j) (hq.2 j)⟩
  | mul_X p k hp =>
    rw [map_mul, aeval_X]
    refine ⟨mul_mem hp.1 (hc.2 k), fun j => ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD j k]
    refine add_mem (mul_mem hp.1 ?_) (mul_mem (hc.2 k) (hp.2 j))
    split_ifs
    · exact O.one_mem
    · exact O.zero_mem

theorem polynomial_rings_exists_of_mvpoly_poly_lem_54 (q : MvPolynomial (Fin n) ℤ) : ∃ h, Bounded2 h q := by
  refine ⟨q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs, by omega, ?_⟩
  exact (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le

theorem polynomial_rings_prop_of_mvpoly_poly_lem_610 (hD : IsPolynomialRingsEqPred858 D z) (h_step_hyp_58906 : IsMvpolyPolyEqPred2 O z i) {q : MvPolynomial (Fin n) ℤ}
    (hq : ¬ X i ∣ q) : PolynomialRingsNs1616 O z D i (aeval z q) := by
  obtain ⟨h, hb⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_54 q
  obtain ⟨hc, h_step_hyp_30824, hunit⟩ := h_step_hyp_58906 h
  have hu : O.valuation (aeval z q) = 1 := hunit q hb hq
  have hu0 : aeval z q ≠ 0 := fun h0 => by simp [h0] at hu
  have hmem := artin_galois_mem_of_mvpoly_poly_lem_90 hD hc q
  refine ⟨hu0, ⟨0, by simp [hu], ?_⟩, fun j _ => ?_⟩
  · rw [Int.cast_zero, sub_zero, map_div₀, map_mul, hu, div_one]
    exact mul_lt_of_lt_of_le_one h_step_hyp_30824 ((O.valuation_le_one_iff _).2 (hmem.2 i))
  · rw [map_div₀, hu, div_one]
    exact (O.valuation_le_one_iff _).2 (hmem.2 j)

theorem mvpoly_poly_tot_deg_exists_lem_34 (i : Fin n) (d : ℕ) : ∀ p : MvPolynomial (Fin n) ℤ, p ≠ 0 → p.totalDegree ≤ d →
    ∃ (a : ℕ) (q : MvPolynomial (Fin n) ℤ), p = X i ^ a * q ∧ ¬ X i ∣ q := by
  induction d with
  | zero =>
    intro p hp hd
    refine ⟨0, p, by simp, ?_⟩
    rintro ⟨r, rfl⟩
    have hr : r ≠ 0 := by rintro rfl; simp at hp
    rw [totalDegree_mul_of_isDomain (X_ne_zero i) hr, totalDegree_X] at hd
    omega
  | succ d ih =>
    intro p hp hd
    by_cases h : X i ∣ p
    · obtain ⟨r, rfl⟩ := h
      have hr : r ≠ 0 := by rintro rfl; simp at hp
      rw [totalDegree_mul_of_isDomain (X_ne_zero i) hr, totalDegree_X] at hd
      obtain ⟨a, q, rfl, hq⟩ := ih r hr (by omega)
      exact ⟨a + 1, q, by ring, hq⟩
    · exact ⟨0, p, by simp, h⟩

theorem mvpoly_poly_eq_lem_488 (p : MvPolynomial (Fin n) ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ p' : MvPolynomial (Fin n) ℤ, map (Int.castRingHom ℚ) p' = C (N : ℚ) * p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, a.den_nz, C a.num, ?_⟩
    rw [map_C, ← C_mul, eq_intCast, mul_comm, Rat.mul_den_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, hN₁, p₁, h₁⟩ := hp
    obtain ⟨N₂, hN₂, p₂, h₂⟩ := hq
    refine ⟨N₁ * N₂, mul_ne_zero hN₁ hN₂, C (N₂ : ℤ) * p₁ + C (N₁ : ℤ) * p₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_C, map_C, h₁, h₂]
    simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, C_mul]
    ring
  | mul_X p k hp =>
    obtain ⟨N, hN, p', h⟩ := hp
    exact ⟨N, hN, p' * X k, by rw [map_mul, map_X, h, mul_assoc]⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_510 (hz : IsTranscendenceBasis ℚ z) (hD : IsPolynomialRingsEqPred858 D z) (h_step_hyp_58906 : IsMvpolyPolyEqPred2 O z i)
    {r : MvPolynomial (Fin n) ℚ} (hr : aeval z r ≠ 0) : PolynomialRingsNs1616 O z D i (aeval z r) := by
  have hc := (h_step_hyp_58906 0).1
  have hzi : z i ≠ 0 := hz.1.ne_zero i
  obtain ⟨N, hN, p, hp⟩ := mvpoly_poly_eq_lem_488 r
  have zmodDef_48 : aeval z p = (N : K) * aeval z r := by
    rw [← aeval_map_algebraMap ℚ, algebraMap_int_eq, hp, map_mul, aeval_C, map_natCast]
  have hN' : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at zmodDef_48
    exact mul_ne_zero hN' hr zmodDef_48.symm
  obtain ⟨a, q, rfl, hq⟩ := mvpoly_poly_tot_deg_exists_lem_34 i _ p hp0 le_rfl
  have e : aeval z r = ((N : ℚ) : K)⁻¹ * (z i ^ a * aeval z q) := by
    rw [map_mul, map_pow, aeval_X] at zmodDef_48
    rw [Rat.cast_natCast, zmodDef_48]
    field_simp
  rw [e]
  exact (polynomial_rings_ne_zero_lem_156 hc.1 (Nat.cast_ne_zero.2 hN)).core_arithmetic_eq_lem_90.mul hzi
    (((mvpoly_poly_mem_lem_82 hD hzi).pow hzi a).mul hzi (polynomial_rings_prop_of_mvpoly_poly_lem_610 hD h_step_hyp_58906 hq))

theorem polynomial_rings_ne_lem_30 (hz : IsTranscendenceBasis ℚ z) (hD : IsPolynomialRingsEqPred858 D z) (h_step_hyp_58906 : IsMvpolyPolyEqPred2 O z i) {g : K}
    (hg : g ∈ gen z) :
    CoreArithmeticNs144.IsValLePred10 O True (z i • D i) g ∧ ∀ j, j ≠ i → CoreArithmeticNs144.IsValLePred10 O False (D j) g := by
  by_cases hg0 : g = 0
  · subst hg0
    simp [CoreArithmeticNs144.IsValLePred10]
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff ℚ z g).1 hg
  have hr : aeval z r ≠ 0 := fun h => hg0 (by rw [h, zero_div])
  have hs : aeval z s ≠ 0 := fun h => hg0 (by rw [h, div_zero])
  have hc := (h_step_hyp_58906 0).1
  have h_step_hyp_30824 := (h_step_hyp_58906 0).2.1
  have hzi : z i ≠ 0 := hz.1.ne_zero i
  obtain ⟨-, ⟨k, hk, hk'⟩, hj⟩ : PolynomialRingsNs1616 O z D i (aeval z r / aeval z s) := by
    rw [div_eq_mul_inv]
    exact (polynomial_rings_prop_of_mvpoly_poly_lem_510 hz hD h_step_hyp_58906 hr).mul hzi (polynomial_rings_prop_of_mvpoly_poly_lem_510 hz hD h_step_hyp_58906 hs).core_arithmetic_eq_lem_90
  set g := aeval z r / aeval z s
  have h_step_hyp_16402 : O.valuation (k : K) ≤ 1 := (O.valuation_le_one_iff _).2 (by simpa using hc.1 k)
  have e : (z i • D i) g / g = (z i * D i g / g - k) + k := by
    rw [Derivation.smul_apply, smul_eq_mul]
    ring
  refine ⟨⟨?_, fun _ h1 => ?_⟩, fun j hji => ⟨hj j hji, fun h => h.elim⟩⟩
  · rw [e]
    exact Valuation.map_add_le _ hk'.le h_step_hyp_16402
  · rw [h1] at hk
    have h0 : 0 < O.valuation (z i) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hzi)
    have core_arithmetic_exists_lem_758 := polynomial_rings_eq_zero_lem_118 h0 h_step_hyp_30824 hk.symm
    subst core_arithmetic_exists_lem_758
    rw [e]
    simpa using hk'

theorem polynomial_rings_iff_lem_320 {O' : ValuationSubring (AlgebraicClosure K)}
    (hO : ∀ a : K, algebraMap K _ a ∈ O' ↔ a ∈ O) {δ : Derivation ℚ K K}
    {δ' : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K)}
    (hδ : ∀ a : K, δ' (algebraMap K _ a) = algebraMap K _ (δ a)) (s : Prop) (a : K) :
    CoreArithmeticNs144.IsValLePred10 O' s δ' (algebraMap K _ a) ↔ CoreArithmeticNs144.IsValLePred10 O s δ a := by
  have hle : ∀ b : K, O'.valuation (algebraMap K _ b) ≤ 1 ↔ O.valuation b ≤ 1 := fun b => by
    rw [O'.valuation_le_one_iff, O.valuation_le_one_iff, hO]
  have heq : ∀ b : K, O'.valuation (algebraMap K _ b) = 1 ↔ O.valuation b = 1 := fun b => by
    refine ⟨fun h => ?_, PolynomialRingsNs858.CoreArithmeticNs2054.val_eq_of_prime_spectrum_lem_48 hO⟩
    have hb : b ≠ 0 := by rintro rfl; simp at h
    refine le_antisymm ((hle b).1 h.le) ?_
    rw [Valuation.one_le_val_iff _ hb, ← hle, map_inv₀, map_inv₀, h, inv_one]
  have hlt : ∀ b : K, O'.valuation (algebraMap K _ b) < 1 ↔ O.valuation b < 1 := fun b => by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hle, ne_eq, ne_eq, heq]
  have h : δ' (algebraMap K _ a) / algebraMap K _ a = algebraMap K _ (δ a / a) := by rw [hδ, map_div₀]
  simp only [CoreArithmeticNs144.IsValLePred10, h, hle, heq, hlt]

end PolynomialRingsNs1320

open PolynomialRingsNs1320 in
theorem polynomial_rings_eq_lem_6558 : PolynomialRingsNs1320 := by
  intro halg hlift K _ _ O n z D i hz hD h_step_hyp_58906 x
  have hc : SchemesCurvesSchemeNs O z := (h_step_hyp_58906 0).1
  obtain ⟨O', h_eq_hyp_4800⟩ := PolynomialRingsNs858.CoreArithmeticNs2054.tensor_liouville_iff_lem_76 O
  let φ := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  let K₀ := (gen z).map φ
  have hQ : ∀ q : ℚ, (q : AlgebraicClosure K) ∈ O' := fun q => by
    rw [← map_ratCast (algebraMap K (AlgebraicClosure K)) q, h_eq_hyp_4800]
    exact hc.1 q
  have hx : IsAlgebraic K₀ (algebraMap K (AlgebraicClosure K) x) := by
    have : Algebra.IsAlgebraic (gen z) K := hz.isAlgebraic_field
    have hxi : IsIntegral (gen z) x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    let ψ : gen z →+* K₀ := (φ.toRingHom.comp (gen z).val.toRingHom).codRestrict K₀
      fun a => (IntermediateField.mem_map _).2 ⟨a, a.2, rfl⟩
    exact (IsIntegral.map_of_comp_eq ψ (algebraMap K (AlgebraicClosure K)) (RingHom.ext fun _ => rfl)
      hxi).isAlgebraic
  have key : ∀ (s : Prop) (δ : Derivation ℚ K K), (∀ a ∈ gen z, CoreArithmeticNs144.IsValLePred10 O s δ a) →
      CoreArithmeticNs144.IsValLePred10 O s δ x := by
    intro s δ hδ
    obtain ⟨δ', prop_fld_1140⟩ := hlift K δ
    obtain ⟨Ξ, h_step_hyp_60028, hbound⟩ := halg (AlgebraicClosure K) O' hQ K₀ _ hx
    rw [← polynomial_rings_iff_lem_320 h_eq_hyp_4800 prop_fld_1140]
    refine hbound s δ' fun g hg => ?_
    obtain ⟨a, ha, rfl⟩ := (IntermediateField.mem_map _).1 (h_step_hyp_60028 g hg)
    exact (polynomial_rings_iff_lem_320 h_eq_hyp_4800 prop_fld_1140 s a).2 (hδ a ha)
  exact ⟨key True _ fun a ha => (polynomial_rings_ne_lem_30 hz hD h_step_hyp_58906 ha).1,
    fun j hj => key False _ fun a ha => (polynomial_rings_ne_lem_30 hz hD h_step_hyp_58906 ha).2 j hj⟩

end Arithmetic2.DivisorialModels
