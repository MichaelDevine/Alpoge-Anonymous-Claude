import Proofs.PolynomialRings.IntegralPointsArtinGaloisStruct12
import Proofs.PolynomialRings.PolynomialRingsNs2298PolynomialRingsEq

noncomputable section
namespace Arithmetic2.IntegralPoints
open NumberField Polynomial D.PolynomialRingsNs2298
open WittSubspaceNs70 (logHeightFinrankDef_2)

namespace PolynomialRingsNs2082
section
variable {R : Type} [CommRing R] {a N : ℕ} {G : R[X][X]}

def poly_tot_deg_mem_of_mvpoly_lem (a N : ℕ) (G : R[X][X]) (x w : R) (i : ℕ) : R :=
  ∑ j ∈ (G.coeff i).support, (G.coeff i).coeff j * x ^ j * w ^ (2 * N * (a * N - a * i - j))

theorem abs_sum_le_of_matrix_lem_20 (hG : WittSubspaceNs8 a N G) {i j : ℕ} (hi : i ≤ N) (hj : j ∈ (G.coeff i).support) :
    ∃ r, a * N = a * i + j + r := by
  have h := (le_natDegree_of_mem_supp j hj).trans (hG.wt i)
  have h2 := Nat.mul_le_mul_left a hi
  rw [Nat.mul_sub] at h
  exact ⟨a * N - a * i - j, by omega⟩

theorem matrix_linear_iff_lem_1244 (hG : WittSubspaceNs8 a N G) (m0 : R) : rho a N G m0 0 = ∑ i ∈ Finset.range (N + 1), ∑ j ∈ (G.coeff i).support,
    MvPolynomial.C ((G.coeff i).coeff j) * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
      MvPolynomial.X 2 ^ (2 * N * (a * N - a * i - j)) := by
  show MvPolynomial.rename _ (mvpolyPolyDef_1266 a N G) = _
  rw [mvpolyPolyDef_1266, sum_over_range _ (by simp), hG.deg]
  simp [sum_def]

theorem mvpoly_poly_sum_mem_lem_8 (hG : WittSubspaceNs8 a N G) (m0 x y w u1 core_arithmetic_eq_lem_20322 : R) :
    MvPolynomial.eval ![x, y, w, u1, core_arithmetic_eq_lem_20322] (rho a N G m0 0) = ∑ i ∈ Finset.range (N + 1), poly_tot_deg_mem_of_mvpoly_lem a N G x w i * y ^ i := by
  rw [matrix_linear_iff_lem_1244 hG]
  simp only [poly_tot_deg_mem_of_mvpoly_lem, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [mul_right_comm]

theorem coeff_eq_lem_500 [Nontrivial R] (hG : WittSubspaceNs8 a N G) (x w : R) : poly_tot_deg_mem_of_mvpoly_lem a N G x w N = 1 := by
  have h : G.coeff N = C 1 := hG.deg ▸ hG.monic.coeff_natDegree
  rw [poly_tot_deg_mem_of_mvpoly_lem, h, support_C one_ne_zero]
  simp

theorem card_le_of_matrix_lem_2 (hG : WittSubspaceNs8 a N G) (i : ℕ) : (((G.coeff i).support.card : ℕ) : ℝ) ≤ a * N + 1 := by
  have h := (card_supp_le_succ_natDegree (G.coeff i)).trans
    (Nat.succ_le_succ ((hG.wt i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))))
  exact_mod_cast h
end

variable {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (𝓞 F)[X][X]}

theorem matrix_linear_exists_of_poly_lem (hG : WittSubspaceNs8 a N G) {s t : F} {x w : 𝓞 F} (h : D.linearRecurrenceDef_156 (up G) t s = 0) (hx : (x : F) = t * (w : F) ^ (2 * N)) :
    ∑ i ∈ Finset.range (N + 1), algebraMap (𝓞 F) F (poly_tot_deg_mem_of_mvpoly_lem a N G x w i) * (s * (w : F) ^ (2 * N * a)) ^ i = 0 := by
  rw [D.linearRecurrenceDef_156, eval_map, eval₂_eq_sum_range, hG.deg, eval_finset_sum] at h
  rw [← mul_zero ((w : F) ^ (2 * N * (a * N))), ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [eval_mul, eval_pow, eval_C, coe_mapRingHom, eval_map, eval₂_eq_sum, sum_def, poly_tot_deg_mem_of_mvpoly_lem, map_sum, Finset.sum_mul,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨r, hr⟩ := abs_sum_le_of_matrix_lem_20 hG (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hj
  rw [map_mul, map_mul, map_pow, map_pow, show a * N - a * i - j = r by omega, hr,
    show algebraMap (𝓞 F) F x = _ from hx, show algebraMap (𝓞 F) F w = (w : F) from rfl]
  ring

theorem exp_le_lem_264 (hG : WittSubspaceNs8 a N G) {Λ L : ℝ} (hB : AbelianHeightsNs314 G Λ) {x w : 𝓞 F} (hx : logHeightFinrankDef_2 x ≤ L) (hw : 2 * N * logHeightFinrankDef_2 w ≤ L)
    {i : ℕ} (hi : i ≤ N) :
    house ((poly_tot_deg_mem_of_mvpoly_lem a N G x w i : 𝓞 F) : F) ≤ (a * N + 1) * (Real.exp Λ * (Real.exp L ^ a) ^ (N - i)) := by
  refine (card_sum_le_lem_114 _ _ fun j hj => ?_).trans (mul_le_mul_of_nonneg_right (card_le_of_matrix_lem_2 hG i) (by positivity))
  obtain ⟨r, hr⟩ := abs_sum_le_of_matrix_lem_20 hG hi hj
  have h1 : house ((w : F) ^ (2 * N)) ≤ Real.exp L := by
    rw [house_pow]
    refine (pow_le_pow_left₀ (house_nonneg _) (finrank_exp_le_lem_14 w) _).trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by exact_mod_cast hw)
  rw [show a * N - a * i - j = r by omega, ← pow_mul, Nat.mul_sub, show a * N - a * i = j + r by omega, pow_add,
    pow_mul, ← mul_assoc]
  push_cast
  refine (house_mul_le _ _).trans (mul_le_mul ((house_mul_le _ _).trans (mul_le_mul
    ((finrank_exp_le_lem_14 _).trans (Real.exp_le_exp.2 (hB i j))) ?_ (house_nonneg _) (by positivity))) ?_
    (house_nonneg _) (by positivity)) <;> rw [house_pow]
  · exact pow_le_pow_left₀ (house_nonneg _) ((finrank_exp_le_lem_14 x).trans (Real.exp_le_exp.2 hx)) _
  · exact pow_le_pow_left₀ (house_nonneg _) h1 _

theorem mvpoly_poly_coeff_le_lem_22 (k : 𝓞 F) (d μ : Fin 5 →₀ ℕ) :
    house (((MvPolynomial.monomial d k).coeff μ : 𝓞 F) : F) ≤ house (k : F) := by
  classical
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact le_rfl
  · simp [NumberField.house]

end PolynomialRingsNs2082

open PolynomialRingsNs2082 in
theorem polynomial_rings_le_lem_512 : PolynomialRingsNs2082 := by
  intro a N F _ _ G s t x w u1 core_arithmetic_eq_lem_20322 m0 Λ L ha hN hG hB matrix_linear_exists_lem_288 hx hm hxL h_finrank_le_hyp_36 h_mem_hyp_494
  have hΛ : 0 ≤ Λ := le_trans (Real.log_nonneg (le_max_left 1 _)) h_mem_hyp_494
  have hL : 0 ≤ L := le_trans (Real.log_nonneg (le_max_left 1 _)) hxL
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by linarith) ha'
  have hb : (N : ℝ) + a * N ≤ ArtinGaloisStruct12 a N 1 := by unfold ArtinGaloisStruct12; push_cast; nlinarith
  have hc : ((N : ℝ) + 1) * (a * N + 1) ≤ Real.exp (ArtinGaloisStruct12 a N 1) := by
    refine le_trans ?_ (Real.exp_le_exp.2 hb)
    rw [Real.exp_add]
    exact mul_le_mul (Real.add_one_le_exp _) (Real.add_one_le_exp _) (by positivity) (by positivity)
  have hE := Real.one_le_exp hΛ
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := matrix_linear_exists_of_poly_lem hG matrix_linear_exists_lem_288 hx
  have h_coeff_eq_hyp_52 := witt_subspace_prop_of_mvpoly_poly_lem_138
  rw [Finset.sum_range_succ, coeff_eq_lem_500 hG, map_one, one_mul, add_comm] at h_coeff_eq_hyp_52
  have hint : IsIntegral (𝓞 F) (s * (w : F) ^ (2 * N * a)) := by
    refine ⟨X ^ N + ∑ i : Fin N, C (poly_tot_deg_mem_of_mvpoly_lem a N G x w i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
    rw [Finset.sum_range] at h_coeff_eq_hyp_52
    simpa [eval₂_finset_sum] using h_coeff_eq_hyp_52
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hy] at witt_subspace_prop_of_mvpoly_poly_lem_138 h_coeff_eq_hyp_52
  refine ⟨y, log_exp_le_lem_52 _ (by nlinarith) ?_, Fin.forall_fin_two.2 ⟨⟨?_, fun μ => ?_, ?_⟩, ?_, fun μ => ?_, ?_⟩⟩
  · refine Arithmetic2.F.CombinatoricsGraphNs386.finrank_card_le_of_norm_lem _ (by positivity) fun φ => ?_
    have hφ := congrArg φ h_coeff_eq_hyp_52
    simp only [map_add, map_sum, map_zero, map_mul, map_pow] at hφ
    refine (norm_le_of_sum_lem_26 (μ := (a * N + 1) * Real.exp Λ * Real.exp L ^ a) (by omega) (by positivity) _ _
      (fun i hi => ?_) hφ).trans ?_
    · refine (Arithmetic2.F.CombinatoricsGraphNs386.norm_le_lem_1184 _ φ).trans ((exp_le_lem_264 hG hB hxL h_finrank_le_hyp_36 hi.le).trans ?_)
      rw [mul_pow _ (_ ^ a), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by nlinarith) (by omega)) (by positivity)
    · rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      have : 0 ≤ Real.exp L ^ a * Real.exp Λ := by positivity
      nlinarith
  · rw [matrix_linear_iff_lem_1244 hG]
    refine MvPolynomial.totalDegree_finsetSum_le fun i hi => MvPolynomial.totalDegree_finsetSum_le fun j hj => ?_
    obtain ⟨r, hr⟩ := abs_sum_le_of_matrix_lem_20 hG (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hj
    refine (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add_right ((MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _)) _).trans ?_)
    simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow]
    rw [show a * N - a * i - j = r by omega, show 2 * a * N ^ 2 = 2 * N * (a * N) by ring, hr]
    nlinarith [Nat.le_mul_of_pos_left i ha]
  · refine log_exp_le_lem_52 _ (by linarith) ?_
    rw [matrix_linear_iff_lem_1244 hG, MvPolynomial.coeff_sum]
    refine (card_sum_le_lem_114 (B := (a * N + 1) * Real.exp Λ) _ _ fun i _ => ?_).trans ?_
    · rw [MvPolynomial.coeff_sum]
      refine (card_sum_le_lem_114 _ _ fun j _ => ?_).trans (mul_le_mul_of_nonneg_right (card_le_of_matrix_lem_2 hG i) (by positivity))
      simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul, mul_one]
      exact (mvpoly_poly_coeff_le_lem_22 _ _ _).trans ((finrank_exp_le_lem_14 _).trans (Real.exp_le_exp.2 (hB i j)))
    · rw [Finset.card_range, Real.exp_add]
      push_cast
      nlinarith
  · apply IsFractionRing.injective (𝓞 F) F
    rw [mvpoly_poly_sum_mem_lem_8 hG, map_zero, ← witt_subspace_prop_of_mvpoly_poly_lem_138]
    simp only [map_sum, map_mul, map_pow]
  · have h2 : 2 ≤ 2 * a * N ^ 2 := by nlinarith [Nat.mul_le_mul ha (Nat.one_le_pow 2 N (by omega))]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
      (max_le ?_ ?_)) ?_)
    · rw [MvPolynomial.totalDegree_C]; omega
    all_goals
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
  · have h_mem_hyp_3122 : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
    have h_step_hyp_30444 : ∀ i j : Fin 5,
        house ((((MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤ 1 := by
      intro i j
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      exact (mvpoly_poly_coeff_le_lem_22 _ _ _).trans h_mem_hyp_3122.le
    have hC := (mvpoly_poly_coeff_le_lem_22 m0 0 μ).trans ((finrank_exp_le_lem_14 _).trans (Real.exp_le_exp.2 h_mem_hyp_494))
    refine log_exp_le_lem_52 _ (by linarith) ?_
    show house (((MvPolynomial.monomial 0 m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F) ≤ _
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, Real.exp_add]
    push_cast
    refine ((matrix_linear_le_lem_2126 _ _).trans (add_le_add ((matrix_linear_le_lem_2126 _ _).trans (add_le_add hC (h_step_hyp_30444 3 0)))
      (h_step_hyp_30444 4 2))).trans ?_
    have : 3 ≤ Real.exp (ArtinGaloisStruct12 a N 1) := by linarith [Real.add_one_le_exp (ArtinGaloisStruct12 a N 1)]
    nlinarith
  · simp [rho, hm]

end Arithmetic2.IntegralPoints
