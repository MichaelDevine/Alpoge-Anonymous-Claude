module
public import Proofs.PolynomialRings.CoreArithmeticNs2430CombinatoricsGraphNs722

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
open Polynomial

private lemma core_arithmetic_prop_lem_1850 {G : ℚ[X][X]} {r s : ℕ} (hrs : r ≤ s) (hG : IsCoeffEqZeroPred2 G r) :
    IsCoeffEqZeroPred2 G s :=
  fun i j h => hG i j (by omega)

private lemma sum_mem_lem_2026 {ι : Type*} {s : Finset ι} {f : ι → ℚ[X][X]} {r : ℕ}
    (hf : ∀ k ∈ s, IsCoeffEqZeroPred2 (f k) r) : IsCoeffEqZeroPred2 (∑ k ∈ s, f k) r := by
  intro i j h
  rw [finsetSum_coeff, finsetSum_coeff]
  exact Finset.sum_eq_zero fun k hk => hf k hk i j h

private lemma core_arithmetic_prop_lem_2722 {G H : ℚ[X][X]} {r : ℕ} (hG : IsCoeffEqZeroPred2 G r) (hH : IsCoeffEqZeroPred2 H r) :
    IsCoeffEqZeroPred2 (G + H) r := by
  intro i j h
  rw [coeff_add, coeff_add, hG i j h, hH i j h, add_zero]

private lemma core_arithmetic_prop_lem_1924 {G H : ℚ[X][X]} {r s : ℕ} (hG : IsCoeffEqZeroPred2 G r) (hH : IsCoeffEqZeroPred2 H s) :
    IsCoeffEqZeroPred2 (G * H) (r + s) := by
  intro i j h
  rw [coeff_mul, finsetSum_coeff]
  refine Finset.sum_eq_zero fun kl artin_galois_exists_lem_838 => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun mvpolyPolySumDef_62 hmn => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at artin_galois_exists_lem_838 hmn
  by_cases h1 : r < kl.1 + mvpolyPolySumDef_62.1
  · rw [hG _ _ h1, zero_mul]
  · rw [hH kl.2 mvpolyPolySumDef_62.2 (by omega), mul_zero]

private lemma coeff_eq_lem_754 (c : ℚ) : IsCoeffEqZeroPred2 (C (C c)) 0 := by
  intro i j h
  rw [coeff_C]
  split_ifs with hi
  · subst hi
    rw [coeff_C]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma coeff_eq_lem_200 : IsCoeffEqZeroPred2 (C X) 1 := by
  intro i j h
  rw [coeff_C]
  split_ifs with hi
  · subst hi
    rw [coeff_X]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma coeff_eq_lem_700 : IsCoeffEqZeroPred2 (X : ℚ[X][X]) 1 := by
  intro i j h
  rw [coeff_X]
  split_ifs with hi
  · subst hi
    rw [coeff_one]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma core_arithmetic_prop_lem_696 {G : ℚ[X][X]} {r : ℕ} (hG : IsCoeffEqZeroPred2 G r) (n : ℕ) :
    IsCoeffEqZeroPred2 (G ^ n) (n * r) := by
  induction n with
  | zero => simpa using coeff_eq_lem_754 1
  | succ n ih => simpa [pow_succ, Nat.succ_mul] using core_arithmetic_prop_lem_1924 ih hG

private lemma supp_coeff_sum_mem_lem_34 (G : ℚ[X][X]) :
    G = ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, C (C ((G.coeff i).coeff j)) * (C X) ^ j * X ^ i := by
  calc G = ∑ i ∈ G.support, C (G.coeff i) * X ^ i := G.as_sum_support_C_mul_X_pow
    _ = _ := Finset.sum_congr rfl fun i _ => by
      conv_lhs => rw [(G.coeff i).as_sum_support_C_mul_X_pow]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow]

private def mvpolyPolyDef_1350 (a b : ℚ) : ℚ[X][X] →+* ℚ[X][X] :=
  (compRingHom (X + C (C b))).comp (mapRingHom (compRingHom (X + C a)))

private lemma mvpoly_poly_eq_lem_76 (G : ℚ[X][X]) (a b : ℚ) : shift G a b = mvpolyPolyDef_1350 a b G := rfl

private lemma core_arithmetic_eq_lem_4624 (a b c : ℚ) : mvpolyPolyDef_1350 a b (C (C c)) = C (C c) := by
  simp [mvpolyPolyDef_1350]

private lemma core_arithmetic_eq_lem_23884 (a b : ℚ) : mvpolyPolyDef_1350 a b (C X) = C X + C (C a) := by
  simp [mvpolyPolyDef_1350]

private lemma core_arithmetic_eq_lem_24066 (a b : ℚ) : mvpolyPolyDef_1350 a b X = X + C (C b) := by
  simp [mvpolyPolyDef_1350]

theorem core_arithmetic_le_lem_2438 : IsPolynomialRingsEqPred686 := by
  intro G a b r hG
  rw [mvpoly_poly_eq_lem_76, supp_coeff_sum_mem_lem_34 G, map_sum]
  refine sum_mem_lem_2026 fun i _ => ?_
  rw [map_sum]
  refine sum_mem_lem_2026 fun j hj => ?_
  have hij : i + j ≤ r := by
    by_contra h
    exact (mem_support_iff.mp hj) (hG i j (by omega))
  rw [map_mul, map_mul, map_pow, map_pow, core_arithmetic_eq_lem_4624, core_arithmetic_eq_lem_23884, core_arithmetic_eq_lem_24066]
  have hx : IsCoeffEqZeroPred2 (C X + C (C a) : ℚ[X][X]) 1 :=
    core_arithmetic_prop_lem_2722 coeff_eq_lem_200 (core_arithmetic_prop_lem_1850 (by omega) (coeff_eq_lem_754 a))
  have hy : IsCoeffEqZeroPred2 (X + C (C b) : ℚ[X][X]) 1 :=
    core_arithmetic_prop_lem_2722 coeff_eq_lem_700 (core_arithmetic_prop_lem_1850 (by omega) (coeff_eq_lem_754 b))
  refine core_arithmetic_prop_lem_1850 ?_
    (core_arithmetic_prop_lem_1924 (core_arithmetic_prop_lem_1924 (coeff_eq_lem_754 _) (core_arithmetic_prop_lem_696 hx j))
      (core_arithmetic_prop_lem_696 hy i))
  omega

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
