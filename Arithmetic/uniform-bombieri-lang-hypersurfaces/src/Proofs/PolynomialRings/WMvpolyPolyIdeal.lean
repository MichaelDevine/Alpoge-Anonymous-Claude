import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.PolynomialRings.CoreArithmeticInjNs2FilteredRingGrading
set_option autoImplicit false

namespace UniformPoints2.PolynomialRingsNs144.W
open MvPolynomial UniformPoints2.PolynomialRingsNs144.CoreArithmeticInjNs2
open Fintype (card)

theorem mvpoly_poly_ideal_eq_zero_lem_18 (lin : UniformPoints2.SumStruct4) : UniformPoints2.W.IsMvpolyPolyTotDegExistsPred32 := by
  refine ⟨fun n => 9 * ((n + 1) ^ (n + 1) * (n + 1) ^ (n + 1)), fun n => UniformPoints2.W.AbelianHeightsNs314.mono (j := 4)
    (.mul .abelian_heights_le_lem_14 (.mul (.pow (.computable_eq_lem_30 .coreArithmeticDef_56) (.computable_eq_lem_30 .coreArithmeticDef_56)) (.pow (.computable_eq_lem_30 .coreArithmeticDef_56) (.computable_eq_lem_30 .coreArithmeticDef_56)))), fun n k _ _ _ τ ι ν _ _ _ N hc hN δ => ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (n + 1) ^ (n + 1) := ⟨_, rfl⟩
  simp only [← hY]
  have sumDef_200 : n + 1 ≤ Y := hY ▸ Nat.le_self_pow n.succ_ne_zero _
  have core_arithmetic_le_lem_1694 : ∀ d e, d ≤ n → e ≤ n → (d + 1) ^ e ≤ Y := fun d e a b =>
    hY ▸ (Nat.pow_le_pow_left (Nat.succ_le_succ a) e).trans (Nat.pow_le_pow_right n.succ_pos (b.trans n.le_succ))
  have IsMvpolyPolyCardExistsPred10 : ∀ t, (artin_galois_le_lem_2234 t N).totalDegree ≤ n ∧ ∀ α, ((artin_galois_le_lem_2234 t N).coeff α).totalDegree ≤ n := fun t => mvpoly_poly_coeff_le_lem_150.mvpoly_poly_supp_le_lem_98 (by
    rintro (i | i | i)
    exacts [mvpoly_poly_coeff_le_lem_128 i, mvpoly_poly_coeff_le_lem_92 _ (totalDegree_X i).le, mvpoly_poly_coeff_le_lem_92 _ ((totalDegree_C _).trans_le zero_le_one)]) hN
  have ev : ∀ t a z, eval₂ (eval z) a (artin_galois_le_lem_2234 t N) = eval (Sum.elim a (Sum.elim z t)) N := fun t a z => (polynomial_rings_eq_of_mvpoly_poly_lem_288 a z _ N).trans
    (congrArg (eval · N) (funext (by rintro (i | i | i) <;> simp)))
  have dg : ∀ t (c : MvPolynomial ι k) P, c ≠ 0 → artin_galois_le_lem_2234 t N = C c * P → ∀ α ∈ P.support,
      ∑ i ∈ α.support, α i ≤ n ∧ c.totalDegree + (P.coeff α).totalDegree ≤ n := fun t c P c0 e α m => by
    have u : (artin_galois_le_lem_2234 t N).coeff α = c * P.coeff α := by rw [e, coeff_C_mul]
    refine ⟨(le_totalDegree (mem_support_iff.2 (u.trans_ne (mul_ne_zero c0 (mem_support_iff.1 m))))).trans (IsMvpolyPolyCardExistsPred10 t).1, ?_⟩
    rw [← totalDegree_mul_of_isDomain c0 (mem_support_iff.1 m), ← u]
    exact (IsMvpolyPolyCardExistsPred10 t).2 α
  by_cases hδ : δ ≤ n
  swap
  · obtain ⟨M, l, T, e, h1, h2⟩ := core_arithmetic_prop_lem_2 (k := k) (ν := ν) (V := Empty) (B := 9 * (Y * Y)) (by
      have := Nat.le_mul_self Y
      simp only [Fintype.card_sum, Fintype.card_eq_zero]
      omega) (fun _ : Unit => 1) fun _ => by simp
    refine ⟨M, l, _, e, ⟨T, h1, rfl⟩, h2.trans (Set.ext fun t => ⟨fun ⟨w, h⟩ => absurd (h ()) (by simp), fun ⟨c, c0, P, p, u⟩ => absurd ?_ hδ⟩)⟩
    exact p.2 ▸ Finset.sup_le fun α m => (Nat.le_add_left _ _).trans (dg t c P c0 u α m).2
  obtain ⟨F, f1, f2⟩ := box ι n
  obtain ⟨F', h_log_le_hyp_674, h_log_le_hyp_206⟩ := box ι δ
  obtain ⟨G, g1, g2⟩ := box τ n
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := abelian_heights_le_lem_14 sumDef_200 (a := card ν) (b := card ι) (by omega) (by omega) (f1.trans (core_arithmetic_le_lem_1694 _ _ le_rfl (by omega)))
    (h_log_le_hyp_674.trans (core_arithmetic_le_lem_1694 _ _ hδ (by omega))) (g1.trans (core_arithmetic_le_lem_1694 _ _ le_rfl (by omega))) hδ
  obtain ⟨M, l, T, e, h1, h2⟩ := mvpoly_poly_tot_deg_exists_lem_2 N F F' G hN (fun β => (f2 β).1) (fun β m => ((h_log_le_hyp_206 β).1 m).trans hδ) (fun β => (g2 β).1) mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  refine ⟨M, l, _, e, ⟨T, h1, rfl⟩, h2.trans (Set.ext fun t => ?_)⟩
  have e1 : ∀ (c : F → k) (P : G → F' → k), artin_galois_le_lem_2234 t N = C (mvpolyPolySumDef F c) * mvpolyPolySumDef G (fun α => mvpolyPolySumDef F' (P α)) ↔
      ∀ a z, eval (Sum.elim a (Sum.elim z t)) N = suppSumProdDef F c z * suppSumProdDef G (fun α => suppSumProdDef F' (P α) z) a := fun c P => by
    have u : ∀ a z, eval₂ (eval z) a (C (mvpolyPolySumDef F c) * mvpolyPolySumDef G fun α => mvpolyPolySumDef F' (P α)) = suppSumProdDef F c z * suppSumProdDef G (fun α => suppSumProdDef F' (P α) z) a := fun a z => by
      rw [eval₂_mul, eval₂_C, polynomial_rings_eq_lem_4786]
      exact congrArg₂ (· * suppSumProdDef G · a) (polynomial_rings_eq_lem_4786 (RingHom.id k) c z) (funext fun α => polynomial_rings_eq_lem_4786 (RingHom.id k) (P α) z)
    exact ⟨fun h a z => by rw [← ev, h, u], fun h => mvpoly_poly_coeff_eq_lem_76 fun a z => by rw [ev, h, u]⟩
  have e2 : ∀ P : G → F' → k, MatrixLinearGenNs δ (mvpolyPolySumDef G fun α => mvpolyPolySumDef F' (P α)) ↔ ∃ (p q : ι → k) (A : G → Fin (δ + 1) → k) (w : G → k) (ρ : Fin δ → k),
      (∀ s, ∑ α, w α * suppSumProdDef F' (P α) (fun i => p i + q i * s) = s ^ δ + ∑ j, ρ j * s ^ j.1) ∧
        ∀ s, ∑ α, (∑ j, A α j * s ^ j.1) * suppSumProdDef F' (P α) (fun i => p i + q i * s) = 1 := fun P => by
    have d : ∀ α, ((mvpolyPolySumDef G fun α => mvpolyPolySumDef F' (P α)).coeff α).totalDegree ≤ δ := fun α => by
      by_cases m : α ∈ G
      · exact (congrArg totalDegree (coeff_eq_zero_lem_232 _ ⟨α, m⟩)).trans_le (mvpoly_poly_le_of_sum_lem _ fun β => (h_log_le_hyp_206 β).1)
      · simp [mvpoly_poly_supp_eq_zero_lem_18 _ m]
    refine (lin k ι τ δ _).trans ((and_iff_right d).trans (exists₂_congr fun p q => (coeff_nat_deg_sum_iff_lem (G := G)
      (fun α m => by_contra fun u => mem_support_iff.1 m (mvpoly_poly_supp_eq_zero_lem_18 _ u)) (fun α m => by rw [notMem_support_iff.1 m, map_zero]) fun α =>
        (aeval_natDegree_le _ (d α) _ (n := 1) fun i => by
          rw [add_comm]
          exact Polynomial.natDegree_linear_le).trans_eq (mul_one δ)).trans ?_))
    simp only [poly_eq_of_mvpoly_lem_20, coeff_eq_zero_lem_232, polynomial_rings_eq_lem_4786, RingHom.id_apply]
  constructor
  · rintro ⟨c, u, P, p, q, A, w, ρ, a, b, h⟩
    refine ⟨mvpolyPolySumDef F c, fun z => one_ne_zero (b.symm.trans (Finset.sum_eq_zero fun β _ => ?_)), _, (e2 P).2 ⟨p, q, A, w, ρ, h⟩, (e1 c P).2 a⟩
    rw [← coeff_eq_zero_lem_232 c β, z]
    simp
  · rintro ⟨c, c0, P, pr, u⟩
    have P0 : P ≠ 0 := fun z => not_isUnit_zero (pr.1 0 fun α => by simp [z])
    obtain ⟨α, m⟩ := support_nonempty.2 P0
    have s1 : c.support ⊆ F := fun β b => (f2 β).2 ((le_totalDegree b).trans ((Nat.le_add_right _ _).trans (dg t c P c0 u α m).2))
    have s2 : (mvpolyPolySumDef G fun α => mvpolyPolySumDef F' fun β => (P.coeff α).coeff β) = P :=
      (congrArg (mvpolyPolySumDef G) (funext fun α => mvpoly_poly_supp_le_lem_82 fun β b => (h_log_le_hyp_206 β).2 ((le_totalDegree b).trans (((lin k ι τ δ P).1 pr).1 α)))).trans
        (mvpoly_poly_supp_le_lem_82 fun α m => (g2 α).2 (dg t c P c0 u α m).1)
    obtain ⟨β, b⟩ := support_nonempty.2 c0
    obtain ⟨p, q, A, w, ρ, h⟩ := (e2 fun α β => (P.coeff α).coeff β).1 (s2.symm ▸ pr)
    classical
    refine ⟨fun β => c.coeff β, Pi.single ⟨β, s1 b⟩ (c.coeff β)⁻¹, _, p, q, A, w, ρ, (e1 _ _).1 (by rw [s2, mvpoly_poly_supp_le_lem_82 s1, u]), ?_, h⟩
    simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact inv_mul_cancel₀ (mem_support_iff.1 b)

end UniformPoints2.PolynomialRingsNs144.W
