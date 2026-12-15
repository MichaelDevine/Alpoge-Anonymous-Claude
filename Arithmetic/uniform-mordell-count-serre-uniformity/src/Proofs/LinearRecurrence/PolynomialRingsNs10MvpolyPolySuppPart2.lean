module
public import Proofs.LinearRecurrence.PolynomialRingsNs10PolynomialRingsNs930

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

private def mvpolyPolySuppDef_88 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_mem_of_mvpoly_poly_lem_38 {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : mvpolyPolySuppDef_88 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [MvPolynomial.notMem_support_iff.mp ha]

private theorem supp_le_of_mvpoly_poly_lem_16 {σ : Type} (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_88 (P + Q) ≤ mvpolyPolySuppDef_88 P + mvpolyPolySuppDef_88 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_38 (P + Q) support_add, coeff_sum_mem_of_mvpoly_poly_lem_38 P Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_38 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem mvpoly_poly_supp_le_lem_136 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : mvpolyPolySuppDef_88 (monomial m c) ≤ c.natAbs := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_38 _ support_monomial_subset]
  simp [coeff_monomial]

private theorem mvpoly_poly_le_lem_294 {σ : Type} (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_88 (P * Q) ≤ mvpolyPolySuppDef_88 P * mvpolyPolySuppDef_88 Q := by
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  have witt_subspace_eq_zero_lem_174 : mvpolyPolySuppDef_88 (0 : MvPolynomial σ ℤ) = 0 := by simp [mvpolyPolySuppDef_88]
  rw [hPQ]
  calc _ ≤ ∑ a ∈ P.support, mvpolyPolySuppDef_88 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        Finset.le_sum_of_subadditive mvpolyPolySuppDef_88 witt_subspace_eq_zero_lem_174.le supp_le_of_mvpoly_poly_lem_16 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (Finset.le_sum_of_subadditive mvpolyPolySuppDef_88 witt_subspace_eq_zero_lem_174.le supp_le_of_mvpoly_poly_lem_16 _ _).trans
          (Finset.sum_le_sum fun b _ => (mvpoly_poly_supp_le_lem_136 _ _).trans (Int.natAbs_mul _ _).le)
    _ = mvpolyPolySuppDef_88 P * mvpolyPolySuppDef_88 Q := by rw [mvpolyPolySuppDef_88, mvpolyPolySuppDef_88, Finset.sum_mul_sum]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : PolynomialRingsNs1488 g q) : PolynomialRingsNs1488 g' q :=
  ⟨hq.1.trans h, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hq.2 k)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {g g' : ℕ} (h : g ≤ g') {x : K}
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (mvpoly_poly_le_lem_294 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem mvpoly_poly_tot_deg_le_lem_60 {σ : Type} {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C m).le.trans (Nat.zero_le _), ?_⟩
  change mvpolyPolySuppDef_88 (C m : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [coeff_sum_mem_of_mvpoly_poly_lem_38 _ (s := {0}) (by rw [C_apply]; exact support_monomial_subset), Finset.sum_singleton,
    coeff_zero_C]
  exact hm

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

private theorem mvpoly_poly_prop_lem_324 (hM : LinearRecurrenceNs88) (hC : MvpolyPolyMatrixStruct34) {τ K : Type} [Field K] (y : τ → K)
    (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ)) (α β : K) (hV : V.Monic) (hW : W.Monic) (h_step_hyp_15584 : PolynomialRingsNs1488 n V)
    (h_step_hyp_44912 : PolynomialRingsNs1488 n W) (hα : V.eval₂ (aeval y).toRingHom α = 0) (hβ : W.eval₂ (aeval y).toRingHom β = 0) :
    (∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ PolynomialRingsNs1488 ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α + β) = 0) ∧
    ∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ PolynomialRingsNs1488 ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α * β) = 0 := by
  obtain ⟨N, S, P, hN, hSP, hS, hP⟩ := hM y n V W α β hV hW h_step_hyp_15584 h_step_hyp_44912 hα hβ
  have hle : (Fintype.card (Fin N) + 2 * n + 1) ^ 2 ≤ (n ^ 2 + 2 * n + 1) ^ 2 := by
    rw [Fintype.card_fin]; exact Nat.pow_le_pow_left (by omega) 2
  exact ⟨⟨S.charpoly, S.charpoly_monic, witt_subspace_prop_of_mvpoly_poly_lem_18 hle (hC S (2 * n) fun i j => (hSP i j).1), hS⟩,
    ⟨P.charpoly, P.charpoly_monic, witt_subspace_prop_of_mvpoly_poly_lem_18 hle (hC P (2 * n) fun i j => (hSP i j).2), hP⟩⟩

private theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

private theorem abs_le_lem_1902 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans ((Nat.le_add_right _ 2).trans (combinatorics_graph_le_lem_1332 hG _))

private theorem submodule_le_of_witt_mvpoly_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {m x : ℕ} (hm : m ≤ x) (hx : 2 ≤ x) :
    (m ^ 2 + 2 * m + 1) ^ 2 ≤ G x := by
  have h1 : (m ^ 2 + 2 * m + 1) ^ 2 = (m + 1) ^ 4 := by ring
  rw [h1]
  exact ((Nat.pow_le_pow_left (by omega : m + 1 ≤ x + 2) 4).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 x)

theorem linear_recurrence_eq_lem_348 : IsLinearRecurrenceEqPred100 := by
  intro h_step_hyp_52974 h_step_hyp_49766 hC hM zmodDef_244 G G' hL E g a b ha hb
  have hG := hL.1
  set n0 := g * g + 1 with core_arithmetic_le_lem_1142
  set n1 := (n0 ^ 2 + 2 * n0 + 1) ^ 2 with hn1
  set polynomial_rings_not_lem_24 := (n1 ^ 2 + 2 * n1 + 1) ^ 2 with hn2
  have h_le_hyp_9530 : n0 ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    calc n0 ≤ (g + 2) ^ 2 := by rw [core_arithmetic_le_lem_1142]; nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_le_hyp_4402 : n1 ≤ G (G g) := submodule_le_of_witt_mvpoly_lem hG h_le_hyp_9530 (by have := combinatorics_graph_le_lem_1332 hG g; omega)
  have h_le_hyp_10692 : polynomial_rings_not_lem_24 ≤ G (G (G g)) := submodule_le_of_witt_mvpoly_lem hG h_le_hyp_4402 (by have := combinatorics_graph_le_lem_1332 hG (G g); omega)
  have h_step_hyp_47444 : (polynomial_rings_not_lem_24 + 2) ^ 2 ≤ G' g := by
    have h4 : (polynomial_rings_not_lem_24 + 2) ^ 2 ≤ G (G (G (G g))) := by
      have h3 := combinatorics_graph_le_lem_1332 hG (G (G g))
      exact ((Nat.pow_le_pow_left (by omega : polynomial_rings_not_lem_24 + 2 ≤ G (G (G g)) + 2) 2).trans
        (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 _)
    have h_step_hyp_53004 : G (G (G (G g))) ≤ G^[99] g := by
      rw [show 99 = 95 + 4 from rfl, Function.iterate_add_apply]
      exact abs_le_lem_1902 hG 95 _
    exact h4.trans (h_step_hyp_53004.trans (hL.2 g))
  have hg0 : 2 * g ≤ n0 := by rw [core_arithmetic_le_lem_1142]; nlinarith
  have matrix_linear_le_lem_662 : n0 ≤ n1 := by rw [hn1]; nlinarith
  have h12 : n1 ≤ polynomial_rings_not_lem_24 := by rw [hn2]; nlinarith
  have hT : polynomial_rings_not_lem_24 ≤ (polynomial_rings_not_lem_24 + 2) ^ 2 := by nlinarith
  have h_le_hyp_2184 : 1 ≤ n0 := by omega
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

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
