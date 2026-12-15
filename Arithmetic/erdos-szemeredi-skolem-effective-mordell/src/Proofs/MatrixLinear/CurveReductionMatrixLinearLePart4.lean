module
public import Proofs.MatrixLinear.CurveReductionMatrixExistsLin
public import Proofs.CombinatoricsGraph.CurveReductionCoeffNormLe
public import Proofs.MatrixLinear.CurveReductionMatrixLinearLePart5
import all Proofs.MatrixLinear.CurveReductionMatrixLinearLePart5

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain AbcStatement
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

private theorem matrix_linear_le_lem_1810 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b m n D B : ℕ} (hm : m ≤ G^[i] b) (hn : n ≤ G^[i] b)
    (hB : B ≤ G^[i] b) (h_le_hyp_7018 : n * D ≤ B) : IsMatrixLinearLePred52 m n D B ≤ G^[i + 25] b := by
  unfold IsMatrixLinearLePred52
  have hn1 : n + 1 ≤ G^[i + 1] b := hG.combinatorics_graph_le_lem_26 hn
  have h2 : n.factorial ^ (n + 1) ≤ G^[i + 2] b := hG.artin_galois_le_of_nat_deg_lem (hG.core_arithmetic_le_lem_62 hn) hn1
  have hc : ⌈IsCoeffNormSumLePred B⌉₊ + 1 ≤ G^[i + 11] b := hG.combinatorics_graph_le_lem_26 (hG.core_arithmetic_eventually_lem (combinatorics_graph_le_lem_152 hG hB))
  have h3 : (m + 1) * (⌈IsCoeffNormSumLePred B⌉₊ + 1) * (n + 1) ≤ G^[i + 13] b :=
    hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 (hG.up (hG.combinatorics_graph_le_lem_26 hm) (by omega)) hc) (hG.up hn1 (by omega))
  have hsq : n ^ 2 ≤ G^[i + 1] b := by rw [sq]; exact hG.tensor_liouville_le_lem_8 hn hn
  have h4 : n ^ 2 * 2 ^ n * (n * D + 1) + 1 ≤ G^[i + 4] b :=
    hG.combinatorics_graph_le_lem_26 (hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 hsq (hG.core_arithmetic_le_lem_770 hn)) (hG.up (hG.combinatorics_graph_le_lem_26 (h_le_hyp_7018.trans hB)) (by omega)))
  have h5 : (n ^ 2 * 2 ^ n * (n * D + 1) + 1) ^ (n + 1) ≤ G^[i + 5] b := hG.artin_galois_le_of_nat_deg_lem h4 (hG.up hn1 (by omega))
  exact hG.up (hG.tensor_liouville_le_lem_8 (hG.up h2 (by omega)) (hG.tensor_liouville_le_lem_8 h3 (hG.up h5 (by omega)))) (by omega)

theorem MatrixLinearNs2866.matrix_linear_prop_of_finrank_lin_indep_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {Φ : Type} [Finite Φ] {J : ℝ} {S : MatrixLinearNs2866 F K Φ} {E : Submodule F K}
    {k m n D B : ℕ} {u : Fin m → K} (hΦ : Nat.card Φ ≤ G^[i] b) (hm : m ≤ G^[i] b) (hn : n ≤ G^[i] b)
    (hB : B ≤ G^[i] b) (hd : finrank ℚ F ≤ G^[i] b) (h_le_hyp_7018 : n * D ≤ B) (hE : S.PrimeSpectrumInfPlaceStruct E k n D)
    (hu : LinearIndependent F u) (h_mem_hyp_2074 : Submodule.span F (Set.range u) = E)
    (matrix_linear_mem_lem_1702 : ∀ c (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ j, (coreArithmeticDef_1356 F J).size
      (((S.frame c).artinGaloisDef_116 (∏ a, (S.frame c).triv k (u a) ^ γ a)).coeff j) ≤ G^[i] b) :
    ∃ M : ℕ, Real.log M ≤ (G^[i + 40] b : ℕ) * max 1 J ∧ MatrixLinearNs2876 E (S.submodule_eq_lem_8 E k) (S.norm B k) M u := by
  classical
  have := Fintype.ofFinite Φ
  have h_eq_hyp_6258 : ∀ a, u a ∈ E := fun a => h_mem_hyp_2074 ▸ Submodule.subset_span (Set.mem_range_self a)
  have hex : ∀ c, ∃ (γ : Fin m → Fin m → ℕ) (I : Fin m → ℕ) (P : Matrix (Fin m) (Fin m) F),
      (∀ r, ∑ a, γ r a < n) ∧ (∀ a r, (coreArithmeticDef_1356 F J).size (P a r) ≤ G^[i + 5] b) ∧
        ∀ (x : Fin m → F) a, x a = ∑ r, P a r * (S.frame c).primeSpectrumSubmoduleCoeffDef k u (γ r) (I r) (∑ e, x e • u e) :=
    fun c => Frame.matrix_exists_of_lin_indep_coeff_lem hG hm (hE.degree_le c) hu (fun a => hE.isBounded c _ (h_eq_hyp_6258 a)) (matrix_linear_mem_lem_1702 c)
  choose γ I P hγ hP hx using hex
  have deriv_coeff_nat_deg_le_lem_6 : ∀ c a (j : ℕ), (∏ a', (S.frame c).triv k (u a') ^ (Pi.single a j : Fin m → ℕ) a') =
      (S.frame c).triv k (u a) ^ j := fun c a j => by
    rw [Fintype.prod_eq_single a fun a' h => by simp [h]]; simp
  have witt_subspace_eq_zero_lem_174 : ∀ c a j i, j < n → n * D < i →
      ((S.frame c).artinGaloisDef_116 ((S.frame c).triv k (u a) ^ (j + 1))).coeff i = 0 := fun c a j i hj hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt ((((hE.isBounded c _ (h_eq_hyp_6258 a)).pow (j + 1)).nat_deg_le_lem_94).trans_lt
      ((Nat.mul_le_mul_right D hj).trans_lt hi))
  have h_card_hyp_108 : Nat.card (Φ × Fin m × Fin n × Fin (n * D + 1)) ≤ G^[i + 4] b :=
    hG.card_le_lem_482 (hG.up hΦ (by omega)) (hG.card_le_lem_482 (hG.up (hG.card_le_lem_784 hm) (by omega))
      (hG.card_le_lem_482 (hG.up (hG.card_le_lem_784 hn) (by omega)) (hG.card_le_lem_784 (hG.combinatorics_graph_le_lem_26 (h_le_hyp_7018.trans hB)))))
  have h_card_hyp_84 : Nat.card (Φ × Fin m × Fin m) ≤ G^[i + 5] b :=
    hG.up (hG.card_le_lem_482 (hG.up hΦ (by omega)) (hG.card_le_lem_482 (hG.card_le_lem_784 hm) (hG.card_le_lem_784 hm))) (by omega)
  obtain ⟨N₁, hN₁, h_log_hyp_500, hval₁, h_step_hyp_53778⟩ := prime_spectrum_inf_place_le_of_finrank_card_lem (i := i + 4) hG
    (fun q : Φ × Fin m × Fin n × Fin (n * D + 1) =>
      ((S.frame q.1).artinGaloisDef_116 ((S.frame q.1).triv k (u q.2.1) ^ ((q.2.2.1 : ℕ) + 1))).coeff q.2.2.2)
    (hG.up hd (by omega)) h_card_hyp_108 fun q => by
    have := matrix_linear_mem_lem_1702 q.1 (Pi.single q.2.1 ((q.2.2.1 : ℕ) + 1))
      (by rw [Fintype.sum_eq_single q.2.1 fun a h => by simp [h]]; simp) q.2.2.2
    rw [deriv_coeff_nat_deg_le_lem_6] at this
    exact hG.up this (by omega)
  obtain ⟨N₂, hN₂, h_log_hyp_336, hval₂, h_step_hyp_45676⟩ := prime_spectrum_inf_place_le_of_finrank_card_lem (i := i + 5) hG
    (fun q : Φ × Fin m × Fin m => P q.1 q.2.1 q.2.2) (hG.up hd (by omega)) h_card_hyp_84 fun q => hP q.1 q.2.1 q.2.2
  refine ⟨IsMatrixLinearLePred52 m n D B * N₁ ^ (n + 1) * N₂, ?_, matrix_linear_prop_of_lin_indep_submodule_lem_2 h_le_hyp_7018 hE hu h_mem_hyp_2074 hγ hx hN₁ hN₂
    (fun l c a j i hj => ?_) (fun v c a j i hj => ?_) (fun l c a r => hval₂ l (c, a, r)) fun v c a r => h_step_hyp_45676 v (c, a, r)⟩
  · have hT : G^[i + 25] b + (n + 1) * G^[i + 4 + 5] b + G^[i + 5 + 5] b ≤ G^[i + 40] b :=
      hG.up (hG.log_le_lem_14 (hG.log_le_lem_14 le_rfl (hG.up (hG.tensor_liouville_le_lem_8 (hG.up (hG.combinatorics_graph_le_lem_26 hn) (by omega)) le_rfl) (by omega)))
        (hG.up le_rfl (by omega))) (by omega)
    have hT' : ((G^[i + 25] b : ℕ) : ℝ) + (n + 1) * (G^[i + 4 + 5] b : ℕ) + (G^[i + 5 + 5] b : ℕ) ≤
        (G^[i + 40] b : ℕ) := by exact_mod_cast hT
    have hL : (1 : ℝ) ≤ max 1 J := le_max_left _ _
    have hn₁ : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
    have hn₂ : (0 : ℝ) < N₂ := by exact_mod_cast hN₂
    have hs : (0 : ℝ) < IsMatrixLinearLePred52 m n D B := by
      exact_mod_cast (show 0 < IsMatrixLinearLePred52 m n D B by unfold IsMatrixLinearLePred52; positivity)
    have polynomial_rings_eq_of_mvpoly_poly_lem_1140 : Real.log (IsMatrixLinearLePred52 m n D B) ≤ (G^[i + 25] b : ℕ) * max 1 J :=
      ((Real.log_le_self hs.le).trans (by exact_mod_cast matrix_linear_le_lem_1810 hG hm hn hB h_le_hyp_7018)).trans
        (le_mul_of_one_le_right (by positivity) hL)
    have h1 := mul_le_mul_of_nonneg_left h_log_hyp_500 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    push_cast
    rw [Real.log_mul (by positivity) hn₂.ne', Real.log_mul hs.ne' (by positivity), Real.log_pow]
    push_cast
    calc _ ≤ (G^[i + 25] b : ℕ) * max 1 J + (n + 1) * ((G^[i + 4 + 5] b : ℕ) * max 1 J) +
          (G^[i + 5 + 5] b : ℕ) * max 1 J := add_le_add (add_le_add polynomial_rings_eq_of_mvpoly_poly_lem_1140 h1) h_log_hyp_336
      _ = (((G^[i + 25] b : ℕ) : ℝ) + (n + 1) * (G^[i + 4 + 5] b : ℕ) + (G^[i + 5 + 5] b : ℕ)) * max 1 J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hT' (by linarith)
  · by_cases hi : i ≤ n * D
    · exact hval₁ l (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [witt_subspace_eq_zero_lem_174 c a j i hj (by omega), mul_zero, map_zero]; exact zero_le
  · by_cases hi : i ≤ n * D
    · exact h_step_hyp_53778 v (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [witt_subspace_eq_zero_lem_174 c a j i hj (by omega), map_zero]; positivity

end Arithmetic2.CurveReduction
