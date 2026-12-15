module
public import Proofs.WittSubspace.IsValidWittAuxiliaryPolyWittSubspaceNs514
public import Foundations.TensorSpectrum.WittJetPolynomialsFinPlaceLogPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
open scoped ENNReal

theorem core_arithmetic_eq_lem_7702 (p : ℕ) {s m : ℕ} (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (wittMvpolyPolyDef_78 p) (Finsupp.equivFunOnFinite.symm a) = p * WittJetPolynomials.CombinatoricsGraphNs4.wt (WittJetPolynomials.wittSubspaceDef_598 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • wittMvpolyPolyDef_78 p v) (fun _ => zero_smul ℕ _), WittJetPolynomials.CombinatoricsGraphNs4.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, wittMvpolyPolyDef_78, WittJetPolynomials.wittSubspaceDef_598, pow_succ]
  ring

theorem core_arithmetic_eq_lem_11882 (p : ℕ) {s m : ℕ} (i : Fin s) (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (wittSubspaceDef_192 p i) (Finsupp.equivFunOnFinite.symm a) = p * WittJetPolynomials.CombinatoricsGraphNs4.wt (WittJetPolynomials.wittSubspaceDef_654 p i) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • wittSubspaceDef_192 p i v) (fun _ => zero_smul ℕ _), WittJetPolynomials.CombinatoricsGraphNs4.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, wittSubspaceDef_192, WittJetPolynomials.wittSubspaceDef_654]
  split_ifs <;> ring

theorem core_arithmetic_prop_of_prime_lem_70 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin (m + 1) →₀ ℕ) → Prop) :
    sumDef_180 p (m := m + 1) x A =
      WittJetPolynomials.mass_2 (n := s) (m := m) (x ^ p) (WittJetPolynomials.wittSubspaceDef_598 p) (fun a => A (Finsupp.equivFunOnFinite.symm a)) := by
  unfold sumDef_180 WittJetPolynomials.mass_2
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin (m + 1)) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  by_cases h : A (Finsupp.equivFunOnFinite.symm a)
  · simp only [h, ↓reduceIte, core_arithmetic_eq_lem_7702, pow_mul]
  · simp only [h, ↓reduceIte]

theorem core_arithmetic_prop_of_prime_lem_86 (p : ℕ) [Fact p.Prime] {s m h u K : ℕ} (hh : m + 1 ≤ 4 ^ h)
    {z : ℝ≥0∞} (hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹) (i : Fin s) (hK : 2 * u * p ^ (m + 1) ≤ K) :
    2 ^ u * sumDef_180 p (m := m + 1) (z ^ 2) (fun b => K < Finsupp.weight (wittSubspaceDef_192 p i) b) ≤
      2 * 2 ^ h * sumDef_180 p (s := s) (m := m + 1) (z ^ 2) (fun _ => True) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hz' : (z ^ p) ^ (2 * p ^ m) = 2⁻¹ := by
    rw [← pow_mul, ← hz]; congr 1; ring
  rw [core_arithmetic_prop_of_prime_lem_70, core_arithmetic_prop_of_prime_lem_70, ← pow_mul, mul_comm 2 p, pow_mul]
  calc 2 ^ u * WittJetPolynomials.mass_2 ((z ^ p) ^ 2) (WittJetPolynomials.wittSubspaceDef_598 p)
        (fun a => K < Finsupp.weight (wittSubspaceDef_192 p i) (Finsupp.equivFunOnFinite.symm a))
      ≤ 2 ^ u * WittJetPolynomials.mass_2 ((z ^ p) ^ 2) (WittJetPolynomials.wittSubspaceDef_598 p) (fun a => 2 * u * p ^ m < a.wt (WittJetPolynomials.wittSubspaceDef_654 p i)) := by
        gcongr
        refine WittJetPolynomials.Count2.fin_place_log_sum_exists_lem_2 _ _ fun a ha => ?_
        rw [core_arithmetic_eq_lem_11882] at ha
        refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
        calc p * (2 * u * p ^ m) = 2 * u * p ^ (m + 1) := by ring
          _ ≤ K := hK
          _ < _ := ha
    _ ≤ _ := WittJetPolynomials.convex_measure_eq_of_zmod_lem_256 hp hz' hh i

theorem core_arithmetic_prop_of_prime_lem_12 (p : ℕ) [Fact p.Prime] {s m l y : ℕ} (hm : m ≠ 0)
    (hh : m ≤ 4 ^ ((l + 1) / 2)) {x : ℝ≥0∞} (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ (y / 2) * sumDef_180 p (m := m) x (fun b => (l + y) * p ^ m < Finsupp.weight (wittSubspaceDef_192 p i) b) ≤
      4 * sumDef_180 p (s := s) (m := m) x (fun _ => True) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set z : ℝ≥0∞ := x ^ ((2 : ℝ)⁻¹) with h_step_hyp_5108
  have hz2 : z ^ 2 = x := by
    rw [h_step_hyp_5108, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹ := by rw [pow_mul, hz2, hx]
  have key := core_arithmetic_prop_of_prime_lem_86 p (s := s) (u := (l + y) / 2) (K := (l + y) * p ^ (m + 1))
    hh hz i (Nat.mul_le_mul_right _ (by omega))
  rw [hz2] at key
  set A := sumDef_180 p (m := m + 1) x (fun b => (l + y) * p ^ (m + 1) < Finsupp.weight (wittSubspaceDef_192 p i) b)
  set Z := sumDef_180 p (s := s) (m := m + 1) x (fun _ => True)
  have h2 : ((2 : ℝ≥0∞) ^ ((l + 1) / 2)) * 2 ^ (y / 2) ≤ 2 * 2 ^ ((l + y) / 2) := by
    rw [← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have coeff_ne_zero_of_val_lem : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnt : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine (ENNReal.mul_le_mul_iff_right coeff_ne_zero_of_val_lem hnt).1 ?_
  calc 2 ^ ((l + 1) / 2) * (2 ^ (y / 2) * A) = (2 ^ ((l + 1) / 2) * 2 ^ (y / 2)) * A := by ring
    _ ≤ (2 * 2 ^ ((l + y) / 2)) * A := by gcongr
    _ = 2 * (2 ^ ((l + y) / 2) * A) := by ring
    _ ≤ 2 * (2 * 2 ^ ((l + 1) / 2) * Z) := by gcongr
    _ = 2 ^ ((l + 1) / 2) * (4 * Z) := by ring

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

theorem Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.prime_eq_lem_100 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.IsWittSubspaceLePred82 p := by
  intro p _ s l x _ _ _ hx i y
  refine Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.core_arithmetic_prop_of_prime_lem_12 p (pow_ne_zero _ two_ne_zero) ?_ hx i
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
