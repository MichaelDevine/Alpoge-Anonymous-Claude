module
public import Proofs.MatrixLinear.MatrixLinearNs2836MvpolyPolyMvpoly
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial Arithmetic2.V.EffectiveForm Fintype

namespace PolynomialRingsNs2314

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P := (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) := (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) := (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem polynomial_rings_prop_of_mvpoly_poly_lem_404 {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g k : ℕ} (hq : q.natDegree ≤ k)
    (hc : ∀ i, Bounded2 g (q.coeff i)) : Bounded2 (g + k + (k + 1)) (mvpolyPolyMvpolyDef_234 q) := by
  rw [mvpolyPolyMvpolyDef_234, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hq)]
  have h := ((combinatorics_graph_eq_lem_6106 (σ ⊕ Unit) ℕ (g + k) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.range (k + 1))
    (fun i => (rename Sum.inl).toRingHom (q.coeff i) * X (Sum.inr ()) ^ i) fun i hi => ?_).1
  · rwa [Finset.card_range] at h
  · rw [Finset.mem_range] at hi
    exact polynomial_rings_prop_of_mvpoly_poly_lem_300 ((combinatorics_graph_eq_lem_6106 σ (σ ⊕ Unit) g g (q.coeff i) (q.coeff i)).2.2.2.2.2.2.2.2.2.1 (hc i) Sum.inl)
      (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_318 ((combinatorics_graph_eq_lem_6106 (σ ⊕ Unit) (σ ⊕ Unit) 0 0 0 0).2.2.1 (Sum.inr ())) i))

theorem coeff_tot_deg_le_of_mvpoly_poly_lem_50 {σ : Type} {g L N : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hg : g ≤ L)
    (hN : 2 ^ L ≤ N) : P.totalDegree ≤ N ∧ ∀ a, |P.coeff a| ≤ N := by
  have h2 : 2 ^ g ≤ N := (Nat.pow_le_pow_right (by norm_num) hg).trans hN
  have hL : L < 2 ^ L := by first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self L | exact Nat.abs_le_lem_2432 L
  refine ⟨hP.1.trans (hg.trans (hL.le.trans hN)), fun a => ?_⟩
  by_cases h0 : P.coeff a = 0
  · simp [h0]
  · have ha : a ∈ P.support := MvPolynomial.mem_support_iff.2 h0
    have : (P.coeff a).natAbs ≤ ∑ b ∈ P.support, (P.coeff b).natAbs :=
      Finset.single_le_sum (f := fun b => (P.coeff b).natAbs) (fun _ _ => Nat.zero_le _) ha
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (this.trans hP.2).trans h2

end PolynomialRingsNs2314

open PolynomialRingsNs2314 in
public theorem polynomial_rings_eq_lem_7164 : PolynomialRingsNs2314 := by
  intro ι α β γ K _ _ _ _ _ s ρ n m N w θ u v π hN
  obtain ⟨log_height_finrank_log_le_lem_8, hF, hΔ, hnum, -, -, -⟩ := π.size
  have h_ne_zero_hyp_1294 : 2 ^ ((m + 1) * (3 * s + 3) ^ 2) ≤ N := le_trans (Nat.le_add_left _ _) hN
  have h_le_hyp_2026 : card γ * card α ≤ N := le_trans (Nat.le_add_right _ _) hN
  have h_le_hyp_12380 : (m + 1) * (3 * s + 3) ^ 2 < 2 ^ ((m + 1) * (3 * s + 3) ^ 2) := by
    first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self _ | exact Nat.abs_le_lem_2432 _
  have hsq : 6 * s + 2 ≤ (3 * s + 3) ^ 2 := by nlinarith
  have h_log_supp_eq_hyp_4 : m * (6 * s + 2) ≤ (m + 1) * (3 * s + 3) ^ 2 := Nat.mul_le_mul (Nat.le_succ m) hsq
  have hsL : 5 * s + 1 ≤ (m + 1) * (3 * s + 3) ^ 2 := by nlinarith
  have hA := polynomial_rings_prop_of_mvpoly_poly_lem_404 hF.1 hF.2
  have hnA := fun o => polynomial_rings_prop_of_mvpoly_poly_lem_404 (hnum o).1 (hnum o).2
  have h_step_hyp_29088 : (Polynomial.derivative π.F).natDegree ≤ s :=
    (Polynomial.natDegree_derivative_le _).trans (by have := hF.1; omega)
  have h_cont_hyp_196 : ∀ i, Bounded2 (s + s) ((Polynomial.derivative π.F).coeff i) := by
    intro i
    rw [Polynomial.coeff_derivative]
    by_cases hi : i + 1 ≤ s
    · have hC : ((i : MvPolynomial (Fin (n + 2)) ℤ) + 1) = C ((i : ℤ) + 1) := by simp
      rw [hC]
      refine polynomial_rings_prop_of_mvpoly_poly_lem_300 (hF.2 (i + 1)) ((combinatorics_graph_eq_lem_6106 (Fin (n + 2)) (Fin (n + 2))         s s 0 0).2.2.2.1 _ ?_)
      have : i + 1 < 2 ^ s := lt_of_le_of_lt hi (by first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self s | exact Nat.abs_le_lem_2432 s)
      omega
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hF.1; omega), zero_mul]
      exact (combinatorics_graph_eq_lem_6106 (Fin (n + 2)) (Fin (n + 2)) (s + s) (s + s) 0 0).2.1
  have hD := polynomial_rings_prop_of_mvpoly_poly_lem_300 ((combinatorics_graph_eq_lem_6106 (Fin (n + 2)) (Fin (n + 2) ⊕ Unit) s s π.Δ π.Δ).2.2.2.2.2.2.2.2.2.1 hΔ Sum.inl)
    (polynomial_rings_prop_of_mvpoly_poly_lem_404 h_step_hyp_29088 h_cont_hyp_196)
  refine ⟨{mvpolyPolyMvpolyDef_234 π.F}, fun _ => π.F, by
      show Ideal.span (({mvpolyPolyMvpolyDef_234 π.F} : Finset (MvPolynomial (Fin (n + 2) ⊕ Unit) ℤ)) :
        Set (MvPolynomial (Fin (n + 2) ⊕ Unit) ℤ)) = Ideal.span {mvpolyPolyMvpolyDef_234 π.F}
      rw [Finset.coe_singleton],
    (Finset.card_singleton _).le.trans (Nat.one_le_two_pow.trans h_ne_zero_hyp_1294), fun G hG => ?_, fun y => ?_, ?_, ?_, ?_,
    ?_, fun _ => ?_, ?_, fun f => ?_, fun _ => ?_, fun _ _ => ?_⟩
  · have hG' : G = mvpolyPolyMvpolyDef_234 π.F := Finset.mem_singleton.1 hG
    subst hG'
    exact coeff_tot_deg_le_of_mvpoly_poly_lem_50 hA (by omega) h_ne_zero_hyp_1294
  · refine ⟨π.monic.1, by cases y; exact Ideal.subset_span rfl, hF.1.trans (by omega),
      fun k => coeff_tot_deg_le_of_mvpoly_poly_lem_50 (hF.2 k) (by omega) h_ne_zero_hyp_1294⟩
  · show Fintype.card (Fin (n + 2)) ≤ N
    rw [Fintype.card_fin]; omega
  · show Fintype.card Unit ≤ N
    rw [Fintype.card_unit]; omega
  · show Fintype.card (γ × α) ≤ N
    rw [Fintype.card_prod]; exact h_le_hyp_2026
  · show Fintype.card Unit ≤ N
    rw [Fintype.card_unit]; omega
  · show π.wt ≤ N
    omega
  · show 2 * m * π.Δ.totalDegree ≤ N
    have h1 : 2 * m * π.Δ.totalDegree ≤ 2 * m * s := Nat.mul_le_mul_left _ hΔ.1
    have h2 : 2 * m * s ≤ m * (6 * s + 2) := by nlinarith
    omega
  · exact coeff_tot_deg_le_of_mvpoly_poly_lem_50 (polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hnA _) (hnA _)) m) (by nlinarith) h_ne_zero_hyp_1294
  · exact coeff_tot_deg_le_of_mvpoly_poly_lem_50 hD (by omega) h_ne_zero_hyp_1294
  · exact coeff_tot_deg_le_of_mvpoly_poly_lem_50 hA (by omega) h_ne_zero_hyp_1294

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
