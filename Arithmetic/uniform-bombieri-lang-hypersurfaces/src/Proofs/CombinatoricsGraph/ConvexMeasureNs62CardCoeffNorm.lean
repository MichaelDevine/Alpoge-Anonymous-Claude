module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.PolynomialRings.ConvexMeasureNs62MvpolyPoly586
public import Proofs.CombinatoricsGraph.ConvexMeasureNs62Prime128
public import Proofs.CombinatoricsGraph.ConvexMeasureNs62NormLe456
import Proofs.CoreArithmetic.CorollariesZmodPrime32
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart17

@[expose] public section

namespace Corollaries.ConvexMeasureNs62


open Polynomial UpperHalfPlane Real
open scoped MatrixGroups

private theorem card_coeff_norm_le_lem_2 {ι : Type*} (S : Finset ι) (g : ι → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ ψ ∈ S, ‖g ψ‖ ≤ M) (i : ℕ) :
    ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff i‖ ≤ (S.card.choose i : ℝ) * M ^ (S.card - i) := by
  classical
  induction S using Finset.induction_on generalizing i with
  | empty =>
    rcases i with _ | j
    · simp
    · simp [coeff_one]
  | insert a S ha ih =>
    have hS : ∀ ψ ∈ S, ‖g ψ‖ ≤ M := fun ψ h => hg ψ (Finset.mem_insert_of_mem h)
    have ha' : ‖g a‖ ≤ M := hg a (Finset.mem_insert_self a S)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, mul_comm]
    rcases i with _ | j
    · have h0 := ih hS 0
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at h0 ⊢
      rw [mul_coeff_zero]
      calc ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff 0 * (X - C (g a)).coeff 0‖
          = ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff 0‖ * ‖g a‖ := by simp
        _ ≤ M ^ S.card * M := mul_le_mul h0 ha' (norm_nonneg _) (pow_nonneg hM _)
        _ = M ^ (S.card + 1) := (pow_succ M _).symm
    · rw [coeff_mul_X_sub_C, Nat.choose_succ_succ, Nat.add_sub_add_right]
      have h1 := ih hS j
      have h2 := ih hS (j + 1)
      have h3 : (S.card.choose (j + 1) : ℝ) * M ^ (S.card - (j + 1)) * M ≤
          (S.card.choose (j + 1) : ℝ) * M ^ (S.card - j) := by
        by_cases hj : j + 1 ≤ S.card
        · rw [mul_assoc, ← pow_succ, Nat.sub_add_eq, Nat.sub_add_cancel (by omega)]
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp
      calc ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff j - (∏ ψ ∈ S, (X - C (g ψ))).coeff (j + 1) * g a‖
          ≤ ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff j‖ +
              ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff (j + 1)‖ * ‖g a‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul]
        _ ≤ (S.card.choose j : ℝ) * M ^ (S.card - j) +
              (S.card.choose (j + 1) : ℝ) * M ^ (S.card - (j + 1)) * M := by
            gcongr
        _ ≤ ((S.card.choose j + S.card.choose (j + 1) : ℕ) : ℝ) * M ^ (S.card - j) := by
            push_cast
            linarith

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_54 {p : ℕ} [Fact p.Prime] (hp : 10 ^ 40 ≤ p)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ConvexMeasureNs256 t N A r b β n m R)
    (Q : Polynomial (MvPolynomial (Fin 2) (matrixZmodPrimeDef p))) (hQ : Q.Monic)
    (hφ : ∀ σ : matrixZmodPrimeDef p ≃+* matrixZmodPrimeDef p,
      ∃ φ : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p),
        (∀ ψ, ψ.det = t → (φ ψ).det = t) ∧
        ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom ((matrixZmodPrimeDef p).subtype.comp σ.toRingHom)
            ![discrMatrixDef z₁, discrMatrixDef z₂]) =
          ∏ ψ ∈ Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t),
            (X - C (R (φ ψ) z₁ z₂)))
    (E : Subfield ℂ) (hE : ∀ x ∈ matrixZmodPrimeDef p, x ∈ E) (x₀ x₁ y : E) (e : ℕ)
    (log_height_le_lem_26 : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣
      (mvpolyPolyDef_586 (primeDef_128 p E hE) Q x₀).coeff i)
    (hy : (coeffNatDegSumDef_4 (mvpolyPolyDef_586 (primeDef_128 p E hE) Q x₀) x₁ e).IsRoot y) (s : E →+* ℂ) :
    log ‖s y‖ ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log p ^ 3) := by
  classical
  obtain ⟨σ, hσ⟩ := core_arithmetic_mem_of_prime_lem E hE s
  obtain ⟨φ, h_step_hyp_9694, h_mem_hyp_384⟩ := hφ σ
  set S := Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t) with h_step_hyp_43226
  set P := mvpolyPolyDef_586 (primeDef_128 p E hE) Q x₀ with h_step_hyp_50862
  have h_step_hyp_1450 : P.Monic := hQ.map _
  have hPdeg : P.natDegree = Q.natDegree := hQ.natDegree_map _
  set P' := P.map (mapRingHom s) with h_step_hyp_4686
  have h_step_hyp_54500 : P'.Monic := h_step_hyp_1450.map _
  have h_tot_deg_le_hyp_20 : P'.natDegree = Q.natDegree := by rw [h_step_hyp_1450.natDegree_map, hPdeg]
  have hy' : (coeffNatDegSumDef_4 P' (s x₁) e).IsRoot (s y) := by
    have := hy.map (f := s)
    rwa [polynomial_rings_eq_lem_5756] at this
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ u : ℂ, (Polynomial.evalRingHom u).comp ((mapRingHom s).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp (primeDef_128 p E hE))
        ![Polynomial.C x₀, Polynomial.X])) =
      MvPolynomial.eval₂Hom ((matrixZmodPrimeDef p).subtype.comp σ.toRingHom) ![s x₀, u] := by
    intro u
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [primeDef_128] using hσ a.1 a.2
    · intro i
      fin_cases i <;> simp
  have hcoeff : ∀ i (z₀ z : ℍ), discrMatrixDef z₀ = s x₀ →
      (P'.coeff i).eval (discrMatrixDef z) = (∏ ψ ∈ S, (X - C (R (φ ψ) z₀ z))).coeff i := by
    intro i z₀ z h0
    rw [← h_mem_hyp_384 z₀ z, coeff_map, h0, ← matrix_linear_eq_of_mvpoly_poly_lem_12 (discrMatrixDef z)]
    rw [coeff_map, h_step_hyp_50862, mvpolyPolyDef_586, coeff_map]
    rfl
  obtain ⟨z₀, hz₀⟩ := core_arithmetic_eq_lem_5572.1 (s x₀)
  have h_lt_hyp_898 : Q.natDegree = S.card := by
    have h := congrArg Polynomial.natDegree (h_mem_hyp_384 z₀ z₀)
    rwa [hQ.natDegree_map, natDegree_finsetProd_X_sub_C_eq_card] at h
  have hSp : (S.card : ℝ) ≤ (p : ℝ) ^ 4 := by
    have : S.card ≤ p ^ 4 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ]
      change Fintype.card (Fin 2 → Fin 2 → ZMod p) ≤ p ^ 4
      simp [ZMod.card, ← pow_mul]
    exact_mod_cast this
  set L := log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log 2 + log p ^ 3 with h_log_abs_hyp_20
  set M := exp (10 ^ 30 * N * L) with h_step_hyp_22732
  have prop_fld_1538 : 0 ≤ M := (exp_pos _).le
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_step_hyp_16080 : ∀ z : ℍ, ‖discrMatrixDef z - s x₁‖ = 1 → ∀ ψ ∈ S, ‖R (φ ψ) z₀ z‖ ≤ M := by
    intro z hz ψ hψ
    have diff_det_eq_of_matrix_lem_6 : (φ ψ).det = t := h_step_hyp_9694 ψ (Finset.mem_filter.1 hψ).2
    have log_height_finrank_log_le_lem_8 := hR.size (φ ψ) z₀ z diff_det_eq_of_matrix_lem_6
    have hu : log⁺ ‖discrMatrixDef z‖ ≤ log⁺ ‖s x₁‖ + log 2 := by
      have hle : ‖discrMatrixDef z‖ ≤ ‖s x₁‖ + 1 := by
        calc ‖discrMatrixDef z‖ = ‖(discrMatrixDef z - s x₁) + s x₁‖ := by rw [sub_add_cancel]
          _ ≤ ‖discrMatrixDef z - s x₁‖ + ‖s x₁‖ := norm_add_le _    _
          _ = ‖s x₁‖ + 1 := by rw [hz, add_comm]
      calc log⁺ ‖discrMatrixDef z‖ ≤ log⁺ (‖s x₁‖ + 1) :=
            posLog_le_posLog (by linarith [norm_nonneg (discrMatrixDef z)]) hle
        _ ≤ log 2 + log⁺ ‖s x₁‖ + log⁺ 1 := posLog_add
        _ = log⁺ ‖s x₁‖ + log 2 := by rw [posLog_one]; ring
    by_cases h0 : R (φ ψ) z₀ z = 0
    · rw [h0, norm_zero]
      exact prop_fld_1538
    · rw [← exp_log (norm_pos_iff.2 h0), h_step_hyp_22732]
      apply exp_le_exp.2
      rw [hz₀] at log_height_finrank_log_le_lem_8
      refine log_height_finrank_log_le_lem_8.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [h_log_abs_hyp_20]
      linarith
  have h_step_hyp_42360 : ∀ i, (X - C (s x₁)) ^ ((P'.natDegree - i) * e) ∣ P'.coeff i := by
    intro i
    rw [h_tot_deg_le_hyp_20, h_step_hyp_4686, coeff_map, coe_mapRingHom]
    simpa [Polynomial.map_pow, Polynomial.map_sub] using Polynomial.map_dvd s (log_height_le_lem_26 i)
  have h_step_hyp_41202 : ∀ i (u : ℂ), ‖u - s x₁‖ = 1 →
      ‖(P'.coeff i).eval u‖ ≤ (P'.natDegree.choose i : ℝ) * M ^ (P'.natDegree - i) := by
    intro i u hu
    obtain ⟨z, rfl⟩ := core_arithmetic_eq_lem_5572.1 u
    rw [hcoeff i z₀ z hz₀, h_tot_deg_le_hyp_20, h_lt_hyp_898]
    exact card_coeff_norm_le_lem_2 S _ prop_fld_1538 (h_step_hyp_16080 z hu) i
  have hbound := nat_deg_norm_le_of_coeff_lem h_step_hyp_54500 (s x₁) e M prop_fld_1538 h_step_hyp_42360 h_step_hyp_41202 (s y) hy'
  rw [h_tot_deg_le_hyp_20, h_lt_hyp_898] at hbound
  have h_le_hyp_6836 : (8 : ℝ) ≤ p := by
    have : 8 ≤ p := le_trans (by norm_num) hp
    exact_mod_cast this
  have h_log_le_hyp_966 : 2 ≤ log p := by
    have h_dvd_hyp_98 : log 8 = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
    have := log_le_log (by norm_num) h_le_hyp_6836
    linarith [log_two_gt_d9]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hR.pos.1
  have hA : 0 ≤ log⁺ ‖s x₀‖ := posLog_nonneg
  have hB : 0 ≤ log⁺ ‖s x₁‖ := posLog_nonneg
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : log 2 < 1 := by linarith [log_two_lt_d9]
  have h_log_eq_hyp_10 : 0 < log 2 := by linarith [log_two_gt_d9]
  have h_step_hyp_38058 : 0 ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log p ^ 3) := by
    positivity
  by_cases hsy : s y = 0
  · rw [hsy, norm_zero, log_zero]
    exact h_step_hyp_38058
  have hpos : 0 < ‖s y‖ := norm_pos_iff.2 hsy
  have hp0 : (0 : ℝ) < p := by linarith
  calc log ‖s y‖ ≤ log (2 * (p : ℝ) ^ 4 * M) := by
        refine log_le_log hpos (hbound.trans ?_)
        gcongr
    _ = log 2 + 4 * log p + 10 ^ 30 * N * L := by
        rw [log_mul (by positivity) (exp_pos _).ne', log_mul (by norm_num) (by positivity),
          log_pow, log_exp]
        push_cast
        ring
    _ ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log p ^ 3) := by
        rw [h_log_abs_hyp_20]
        push_cast
        have hsq : 4 ≤ log p ^ 2 := by nlinarith
        have hp3 : 4 * log p ≤ log p ^ 3 := by
          have := mul_le_mul_of_nonneg_right hsq (by linarith : (0 : ℝ) ≤ log p)
          linarith [show log p ^ 3 = log p ^ 2 * log p by ring]
        have h_le_hyp_6586 : 8 ≤ log p ^ 3 := by linarith
        have hK : (2 : ℝ) ≤ 10 ^ 30 * N := by nlinarith
        have hK0 : (0 : ℝ) ≤ 10 ^ 30 * N := by linarith
        have f1 := mul_le_mul_of_nonneg_left hp3 hK0
        have f2 := mul_le_mul_of_nonneg_left h_le_hyp_6586 hK0
        have linear_recurrence_eq_lem_228 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ log p)
        have linear_recurrence_eq_lem_836 := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170.le hK0
        have linear_recurrence_eq_lem_360 : 0 ≤ 10 ^ 30 * (N : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖) := by positivity
        nlinarith

end Corollaries.ConvexMeasureNs62
