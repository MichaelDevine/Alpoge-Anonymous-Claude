import Proofs.General.AuxLeLemmas123
import Proofs.WittVector.WittNumberFieldDerivation
import Proofs.Polynomial.PolyMatrixRingHom2

noncomputable section
namespace aux_sym_5167.AuxNs4750
open NumberField Polynomial aux_sym_4249
open D (aux_sym_825)
open aux_sym_349 (aux_sym_2211)

section
variable {F : Type} [Field F] [NumberField F]

theorem le_of_eval_lem (hS : AuxNs1095) (hR : AuxNs1919) {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) {aux_sym_5294 : (𝓞 F)[X][X]}
    (hG : AuxNs38 a N aux_sym_5294) {Λ : ℝ} (hΛ : aux_sym_5701 aux_sym_5294 Λ) (h_step_12207 : (N : ℝ) ≤ Λ) (aux_sym_8036 : aux_sym_2804 (up aux_sym_5294) (derivative (up aux_sym_5294)) ≠ 0)
    {t : F} (ht : (aux_sym_2804 (up aux_sym_5294) (derivative (up aux_sym_5294))).eval t = 0) :
    aux_sym_4157.ht t ≤ 2 * ((a * N ^ 2 : ℕ) + 1) * (1 + aux_sym_363 a N 1 ^ 4 * (1 + 2 * Λ)) := by
  have h0 : 0 ≤ Λ := (Nat.cast_nonneg N).trans h_step_12207
  have aux_sym_5060 : (aux_sym_2804 aux_sym_5294 (derivative aux_sym_5294)).map (algebraMap (𝓞 F) F) = aux_sym_2804 (up aux_sym_5294) (derivative (up aux_sym_5294)) := by
    rw [derivative_map]
    exact D.norm_of_poly_ring_hom_lem_2 (mapRingHom (algebraMap (𝓞 F) F)) hG.monic _
  have hc : ∀ i, (derivative aux_sym_5294).coeff i = aux_sym_5294.coeff (i + 1) * C ((i : 𝓞 F) + 1) := fun i => by
    rw [coeff_derivative]; simp
  have hb : aux_sym_5701 (derivative aux_sym_5294) (2 * Λ) := fun i j => by
    rw [hc, coeff_mul_C]
    by_cases hi : i < N
    · have h₁ := D.log_le_lem_130 ((aux_sym_5294.coeff (i + 1)).coeff j) ((i : 𝓞 F) + 1)
      have h₂ := D.log_le_lem_643 (F := F) i
      have h₃ : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      have h₄ := hΛ (i + 1) j
      unfold aux_sym_2211 at h₄ ⊢
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (p := aux_sym_5294) (by rw [hG.deg]; omega)]
      simp [aux_sym_2211, house, h0]
  obtain ⟨aux_sym_8921, aux_sym_2965⟩ := hS a N F aux_sym_5294 (derivative aux_sym_5294) (2 * Λ) ha hN hG
    ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
    (fun i => by
      rw [hc]
      exact (natDegree_mul_C_le _ _).trans ((hG.wt _).trans (Nat.mul_le_mul_left _ (by omega))))
    (fun i j => (hΛ i j).trans (by linarith)) hb
  exact hR _ F _ t _ (fun h => aux_sym_8036 (by rw [← aux_sym_5060, h, Polynomial.map_zero])) aux_sym_8921 aux_sym_2965 (by rw [aux_sym_5060]; exact ht)

end

theorem aux_le_lem_450 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (aux_sym_1538 : 1 ≤ d) :
    aux_sym_363 a N 1 ≤ aux_sym_363 a N d ∧ 0 ≤ aux_sym_363 a N 1 ∧ (10 * ((2 * N : ℕ) : ℝ) * d) ^ 3 ≤ aux_sym_363 a N d ^ 3 ∧
      2 * (((a * N ^ 2 : ℕ) : ℝ) + 1) ≤ aux_sym_363 a N d ∧ 120 * (d : ℝ) ≤ aux_sym_363 a N d ∧ (N : ℝ) ≤ aux_sym_363 a N d ∧
      (aux_sym_2217 a N : ℝ) + 1 ≤ aux_sym_363 a N d ^ 2 ∧ aux_sym_363 a N d ≤ (aux_sym_825 (2 * a * N) N d : ℝ) ∧
      20 * ((max a d : ℕ) : ℝ) ≤ aux_sym_363 a N d := by
  obtain ⟨-, k₂, -, k₄, h_step_22847, -, h_step_26263, h_step_25434⟩ := aux_le_lem_2104 ha hN aux_sym_1538
  have hBc : aux_sym_363 a N d = ((30 * a * N ^ 2 * d : ℕ) : ℝ) := by unfold aux_sym_363; push_cast; ring
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hB1 : aux_sym_363 a N 1 ≤ aux_sym_363 a N d := by
    unfold aux_sym_363; rw [Nat.cast_one]; exact mul_le_mul_of_nonneg_left hd' (by positivity)
  have hB0 : 0 ≤ aux_sym_363 a N 1 := by unfold aux_sym_363; positivity
  have aux_sym_6184 : (10 * ((2 * N : ℕ) : ℝ) * d) ^ 3 ≤ aux_sym_363 a N d ^ 3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    unfold aux_sym_363
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (N : ℝ) ^ 2 ≤ a * N ^ 2 := le_mul_of_one_le_left (by positivity) ha'
    nlinarith
  have h_step_6099 : 2 * (((a * N ^ 2 : ℕ) : ℝ) + 1) ≤ aux_sym_363 a N d := by
    refine le_trans ?_ hB1
    unfold aux_sym_363
    push_cast
    have : (N : ℝ) ^ 2 ≤ a * N ^ 2 := le_mul_of_one_le_left (by positivity) ha'
    nlinarith
  have h_step_14542 : 120 * (d : ℝ) ≤ aux_sym_363 a N d := by rw [hBc]; exact_mod_cast h_step_25434
  have hBN : (N : ℝ) ≤ aux_sym_363 a N d := by rw [hBc]; exact_mod_cast h_step_26263
  have h_step_27164 : (aux_sym_2217 a N : ℝ) + 1 ≤ aux_sym_363 a N d ^ 2 := by rw [hBc]; exact_mod_cast k₂
  have h_step_23733 : aux_sym_363 a N d ≤ (aux_sym_825 (2 * a * N) N d : ℝ) := by rw [hBc]; exact_mod_cast k₄
  have h_step_29442 : 20 * ((max a d : ℕ) : ℝ) ≤ aux_sym_363 a N d := by rw [hBc]; exact_mod_cast h_step_22847
  exact ⟨hB1, hB0, aux_sym_6184, h_step_6099, h_step_14542, hBN, h_step_27164, h_step_23733, h_step_29442⟩

end aux_sym_5167.AuxNs4750
