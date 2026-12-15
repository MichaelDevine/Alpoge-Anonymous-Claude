import Proofs.PolynomialRings.PolynomialRingsNs1842AbelianHeightsLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open MvPolynomial Arithmetic2.V.EffectiveForm
open Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390 (witt_subspace_prop_of_mvpoly_poly_lem_190 artin_galois_prop_lem_3028)

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem mvpoly_poly_tot_deg_le_lem_60 {σ : Type} {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.1 m hm

private theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : PolynomialRingsNs1488 g q) : PolynomialRingsNs1488 g' q :=
  ⟨hq.1.trans h, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hq.2 k)⟩

private theorem mvpoly_poly_prop_lem_354 {σ : Type} {n : ℕ} (hn : 1 ≤ n) {c : MvPolynomial σ ℤ} (hc : Bounded2 n c) :
    PolynomialRingsNs1488 n (Polynomial.X - Polynomial.C c) := by
  refine ⟨by rw [Polynomial.natDegree_X_sub_C]; exact hn, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa [Bounded2] using hc
  · simpa using mvpoly_poly_tot_deg_le_lem_60 (σ := σ) (g := n) (m := 1) (by simp [Nat.one_le_two_pow])
  · have h0 : (Polynomial.X - Polynomial.C c : Polynomial (MvPolynomial σ ℤ)).coeff (k + 1 + 1) = 0 := by
      simp [Polynomial.coeff_X]
    rw [h0]
    simpa using mvpoly_poly_tot_deg_le_lem_60 (σ := σ) (g := n) (m := 0) (by simp)

private theorem mvpoly_poly_prop_lem_324 (hM : PolynomialRingsNs10.LinearRecurrenceNs88) (hC : PolynomialRingsNs10.MvpolyPolyMatrixStruct34) {τ K : Type} [Field K]
    (y : τ → K) (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ)) (α β : K) (hV : V.Monic) (hW : W.Monic)
    (h_step_hyp_15584 : PolynomialRingsNs1488 n V) (h_step_hyp_44912 : PolynomialRingsNs1488 n W) (hα : V.eval₂ (aeval y).toRingHom α = 0)
    (hβ : W.eval₂ (aeval y).toRingHom β = 0) :
    (∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ PolynomialRingsNs1488 ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α + β) = 0) ∧
    ∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ PolynomialRingsNs1488 ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α * β) = 0 := by
  obtain ⟨N, S, P, hN, hSP, hS, hP⟩ := hM y n V W α β hV hW h_step_hyp_15584 h_step_hyp_44912 hα hβ
  have hle : (Fintype.card (Fin N) + 2 * n + 1) ^ 2 ≤ (n ^ 2 + 2 * n + 1) ^ 2 := by
    rw [Fintype.card_fin]; exact Nat.pow_le_pow_left (by omega) 2
  exact ⟨⟨S.charpoly, S.charpoly_monic, witt_subspace_prop_of_mvpoly_poly_lem_18 hle (hC S (2 * n) fun i j => (hSP i j).1), hS⟩,
    ⟨P.charpoly, P.charpoly_monic, witt_subspace_prop_of_mvpoly_poly_lem_18 hle (hC P (2 * n) fun i j => (hSP i j).2), hP⟩⟩

private theorem linear_recurrence_le_lem_20 {B k x : ℕ} (hB : 2 ≤ B) (h : x ≤ B ^ k) : x + 1 ≤ B ^ (k + 1) := by
  have h1 : 1 ≤ B ^ k := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  nlinarith

private theorem linear_recurrence_le_lem_114 {B k k' m : ℕ} (hB : 2 ≤ B) (hm : m + 1 ≤ B ^ k) (hk : 4 * k + 1 ≤ k') :
    (m ^ 2 + 2 * m + 1) ^ 2 + 1 ≤ B ^ k' := by
  have e : (m ^ 2 + 2 * m + 1) ^ 2 = (m + 1) ^ 4 := by ring
  rw [e]
  have h4 : (m + 1) ^ 4 ≤ B ^ (4 * k) := by rw [pow_mul']; exact Nat.pow_le_pow_left hm 4
  exact (linear_recurrence_le_lem_20 hB h4).trans (Nat.pow_le_pow_right (by omega) hk)

private theorem abelian_heights_le_lem_248 {g n0 n1 polynomial_rings_not_lem_24 : ℕ} (h0 : n0 = g * g + 1) (h1 : n1 = (n0 ^ 2 + 2 * n0 + 1) ^ 2)
    (h2 : polynomial_rings_not_lem_24 = (n1 ^ 2 + 2 * n1 + 1) ^ 2) :
    1 ≤ n0 ∧ 2 * g ≤ n0 ∧ g + 1 ≤ n0 ∧ n0 ≤ n1 ∧ n1 ≤ polynomial_rings_not_lem_24 ∧ polynomial_rings_not_lem_24 ≤ (polynomial_rings_not_lem_24 + 2) ^ 2 ∧ (polynomial_rings_not_lem_24 + 2) ^ 2 ≤ (g + 2) ^ 200 := by
  have hB : 2 ≤ g + 2 := by omega
  have s0 : n0 + 1 ≤ (g + 2) ^ 2 := by rw [h0]; nlinarith
  have s1 : n1 + 1 ≤ (g + 2) ^ 9 := by rw [h1]; exact linear_recurrence_le_lem_114 hB s0 (by norm_num)
  have s2 : polynomial_rings_not_lem_24 + 1 ≤ (g + 2) ^ 37 := by rw [h2]; exact linear_recurrence_le_lem_114 hB s1 (by norm_num)
  have witt_subspace_eq_lem_2272 : polynomial_rings_not_lem_24 + 2 ≤ (g + 2) ^ 38 := by have := linear_recurrence_le_lem_20 hB s2; omega
  refine ⟨by omega, by rw [h0]; nlinarith, by rw [h0]; nlinarith, ?_, ?_,
    (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by norm_num) _), ?_⟩
  · rw [h1, show (n0 ^ 2 + 2 * n0 + 1) ^ 2 = (n0 + 1) ^ 4 by ring]
    exact (Nat.le_succ n0).trans (Nat.le_self_pow (by norm_num) _)
  · rw [h2, show (n1 ^ 2 + 2 * n1 + 1) ^ 2 = (n1 + 1) ^ 4 by ring]
    exact (Nat.le_succ n1).trans (Nat.le_self_pow (by norm_num) _)
  · calc (polynomial_rings_not_lem_24 + 2) ^ 2 ≤ ((g + 2) ^ 38) ^ 2 := Nat.pow_le_pow_left witt_subspace_eq_lem_2272 2
      _ = (g + 2) ^ 76 := by rw [← pow_mul]
      _ ≤ (g + 2) ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem linear_recurrence_eq_lem_672 : PolynomialRingsNs1842.IsPolynomialRingsEqPred632 := by
  intro h_step_hyp_52974 h_step_hyp_49766 hC hM zmodDef_244 E g a b ha hb
  beta_reduce
  set n0 := g * g + 1 with core_arithmetic_le_lem_1142
  set n1 := (n0 ^ 2 + 2 * n0 + 1) ^ 2 with hn1
  set polynomial_rings_not_lem_24 := (n1 ^ 2 + 2 * n1 + 1) ^ 2 with hn2
  obtain ⟨h_le_hyp_2184, hg0, hg1, matrix_linear_le_lem_662, h12, hT, h_step_hyp_47444⟩ := abelian_heights_le_lem_248 core_arithmetic_le_lem_1142 hn1 hn2
  generalize (g + 2) ^ 200 = top at h_step_hyp_47444 ⊢
  obtain ⟨hia, hy, hm⟩ := h_step_hyp_52974 E.y g a
  replace hia := hia ha
  refine ⟨?_, ?_, artin_galois_prop_lem_3028 (by omega) hia.1, artin_galois_prop_lem_3028 (by omega) hia.2,
    fun i => artin_galois_prop_lem_3028 (by omega) (hy i), fun m hm' => artin_galois_prop_lem_3028 (by omega) (hm m hm')⟩
  all_goals
    obtain ⟨matrix_deriv_coeff_eq_lem, h_step_hyp_62816, hca, h_eq_zero_hyp_134, h_analytic_hyp_30, h_step_hyp_17906, h_step_hyp_6716⟩ := h_step_hyp_49766 E g a ha
    obtain ⟨IsCoreArithmeticLtPred24, CoreArithmeticNs632, hcb, h_step_hyp_48444, h_step_hyp_44912, h_step_hyp_14138, h_step_hyp_40204⟩ := h_step_hyp_49766 E g b hb
    have h_step_hyp_39174 : PolynomialRingsNs1488 n0 h_step_hyp_62816 := witt_subspace_prop_of_mvpoly_poly_lem_18 (by omega) h_step_hyp_17906
    have h_step_hyp_40980 : PolynomialRingsNs1488 n0 CoreArithmeticNs632 := witt_subspace_prop_of_mvpoly_poly_lem_18 (by omega) h_step_hyp_14138
    have hc : Bounded2 polynomial_rings_not_lem_24 (matrix_deriv_coeff_eq_lem * IsCoreArithmeticLtPred24) := witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_300 hca hcb)
    have hc0 : aeval E.y (matrix_deriv_coeff_eq_lem * IsCoreArithmeticLtPred24) ≠ 0 := by rw [map_mul]; exact mul_ne_zero h_eq_zero_hyp_134 h_step_hyp_48444
  ·
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ c : MvPolynomial E.τ ℤ, (Polynomial.X - Polynomial.C c).eval₂ (aeval E.y).toRingHom
        (aeval E.y c) = 0 := fun c => by simp
    obtain ⟨-, PolynomialRingsNs994, val_fld_4958, h_step_hyp_42082, h_step_hyp_47246⟩ := mvpoly_poly_prop_lem_324 hM hC E.y n0 h_step_hyp_62816 _ _ _ h_analytic_hyp_30 (Polynomial.monic_X_sub_C IsCoreArithmeticLtPred24)
      h_step_hyp_39174 (mvpoly_poly_prop_lem_354 h_le_hyp_2184 (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) hcb)) h_step_hyp_6716 (witt_subspace_prop_of_mvpoly_poly_lem_138 IsCoreArithmeticLtPred24)
    obtain ⟨-, PolynomialRingsNs2000, polynomial_rings_le_lem_644, h_step_hyp_14224, h_step_hyp_33064⟩ := mvpoly_poly_prop_lem_324 hM hC E.y n0 CoreArithmeticNs632 _ _ _ h_step_hyp_44912 (Polynomial.monic_X_sub_C matrix_deriv_coeff_eq_lem)
      h_step_hyp_40980 (mvpoly_poly_prop_lem_354 h_le_hyp_2184 (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) hca)) h_step_hyp_40204 (witt_subspace_prop_of_mvpoly_poly_lem_138 matrix_deriv_coeff_eq_lem)
    obtain ⟨⟨U, hU, h_step_hyp_39754, h_eq_hyp_4974⟩, -⟩ := mvpoly_poly_prop_lem_324 hM hC E.y n1 PolynomialRingsNs994 PolynomialRingsNs2000 _ _ val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_42082 h_step_hyp_14224 h_step_hyp_47246 h_step_hyp_33064
    refine artin_galois_prop_lem_3028 h_step_hyp_47444 (zmodDef_244 E.y polynomial_rings_not_lem_24 (matrix_deriv_coeff_eq_lem * IsCoreArithmeticLtPred24) U (a + b) hc hc0 hU h_step_hyp_39754 ?_)
    rw [← h_eq_hyp_4974, map_mul]; ring_nf
  ·
    obtain ⟨-, U, hU, h_step_hyp_39754, h_eq_hyp_4974⟩ := mvpoly_poly_prop_lem_324 hM hC E.y n0 h_step_hyp_62816 CoreArithmeticNs632 _ _ h_analytic_hyp_30 h_step_hyp_44912 h_step_hyp_39174 h_step_hyp_40980 h_step_hyp_6716 h_step_hyp_40204
    refine artin_galois_prop_lem_3028 h_step_hyp_47444 (zmodDef_244 E.y polynomial_rings_not_lem_24 (matrix_deriv_coeff_eq_lem * IsCoreArithmeticLtPred24) U (a * b) hc hc0 hU (witt_subspace_prop_of_mvpoly_poly_lem_18 h12 h_step_hyp_39754) ?_)
    rw [← h_eq_hyp_4974, map_mul]; ring_nf

end Arithmetic2.PolynomialRingsNs1842
