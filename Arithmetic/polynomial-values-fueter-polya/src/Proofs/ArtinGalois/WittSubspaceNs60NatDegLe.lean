module
public import Proofs.ArtinGalois.WittSubspaceNs60MatrixLinearEq

public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610.WittSubspaceNs60
open Polynomial Real IntermediateField Arithmetic2.V.EffectiveForm Corollaries.Curves

namespace ArtinGaloisNs588

private theorem nat_deg_le_lem_254 {k K : Type} [Field k] [Field K] [Algebra k K] {P q : k[X][X]} {x y : K}
    (h : IsModel P x y) (hq : q.Monic) (hy : q.eval₂ (aeval x : k[X] →ₐ[k] K).toRingHom y = 0) :
    P.natDegree ≤ q.natDegree := by
  let ψ : k[X] →+* k⟮x⟯ := (aeval (AdjoinSimple.gen k x)).toRingHom
  have hψ : (algebraMap k⟮x⟯ K).comp ψ = (aeval x : k[X] →ₐ[k] K).toRingHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [ψ]
    · simp [ψ]
  have hq' : (q.map ψ).Monic := hq.map ψ
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval y (q.map ψ) = 0 := by rw [aeval_def, eval₂_map, hψ]; exact hy
  have hint : IsIntegral k⟮x⟯ y := ⟨q.map ψ, hq', witt_subspace_prop_of_mvpoly_poly_lem_138⟩
  have hle : (minpoly k⟮x⟯ y).natDegree ≤ q.natDegree := by
    rw [← hq.natDegree_map ψ]
    exact natDegree_le_of_dvd (minpoly.dvd _ y witt_subspace_prop_of_mvpoly_poly_lem_138) hq'.ne_zero
  have htop : k⟮x⟯⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ (k⟮x⟯⟮y⟯).restrictScalars k := by
      rw [adjoin_simple_adjoin_simple, h.adjoin_eq]
      trivial
    exact hz
  have hfin := adjoin.finrank hint
  rw [htop, IntermediateField.finrank_top'] at hfin
  rw [h.natDegree_eq, hfin]
  exact hle

private theorem irreducible {k K : Type} [Field k] [Field K] [Algebra k K] {P : k[X][X]} {x y : K} (hP : P.Monic)
    (h : IsModel P x y) : Irreducible P := by
  rw [hP.irreducible_iff_natDegree]
  refine ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have := h.natDegree_pos
    rw [h1, natDegree_one] at this
    omega
  · have hsum : f.natDegree + g.natDegree = P.natDegree := by rw [← hfg, hf.natDegree_mul hg]
    have witt_subspace_prop_of_mvpoly_poly_lem_138 := h.root
    rw [← hfg, eval₂_mul, mul_eq_zero] at witt_subspace_prop_of_mvpoly_poly_lem_138
    rcases witt_subspace_prop_of_mvpoly_poly_lem_138 with hr | hr
    · have := nat_deg_le_lem_254 h hf hr
      omega
    · have := nat_deg_le_lem_254 h hg hr
      omega

private theorem artin_galois_prop_lem_410 {P : ℚ[X][X]} {J J' : ℝ} {T : Finset (ℚ × ℚ)} (h : IsMatrixLinearEqPred1534 P J T) (matrix_eq_zero_lem_168 : J ≤ J') :
    IsMatrixLinearEqPred1534 P J' T :=
  fun z hz => ⟨(h z hz).1.trans matrix_eq_zero_lem_168, (h z hz).2.1.trans matrix_eq_zero_lem_168, (h z hz).2.2⟩

private theorem artin_galois_prop_lem_2202 {P : ℚ[X][X]} {n m : ℕ} (h : DegreeLe P n) (hnm : n ≤ m) : DegreeLe P m :=
  ⟨h.1.trans hnm, fun i => (h.2 i).trans hnm⟩

private theorem artin_galois_prop_lem_414 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {A : k[X][X]} {B : k[X]}
    (hab : a ≤ b) (h : ArtinGaloisSpreadNs8 S d a A B) : ArtinGaloisSpreadNs8 S d b A B :=
  ⟨h.1, fun i => (h.2.1 i).trans hab, h.2.2.1, h.2.2.2.1.trans hab, h.2.2.2.2⟩

private theorem artin_galois_prop_lem_2814 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (ℚ × ℚ)}
    (hab : a ≤ b) (h : IsInjCardProdExistsPred S d a T) : IsInjCardProdExistsPred S d b T := by
  obtain ⟨A, A', B, e, E, hf, hf', h1, h2, h3, h4, h5⟩ := h
  exact ⟨A, A', B, e, E, artin_galois_prop_lem_414 hab hf, artin_galois_prop_lem_414 hab hf', h1, h2, h3, h4.trans hab, h5⟩

private theorem core_arithmetic_le_lem_46 (n : ℕ) : n ≤ (n + 2) ^ 4 :=
  (Nat.le_add_right n 2).trans (Nat.le_self_pow (by norm_num) _)

private theorem matrix_linear_le_lem_1186 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (n : ℕ) : (n + 2) ^ 4 ≤ G^[2] n :=
  hG.core_arithmetic_le_lem_5132 (i := 1) (by simpa using (hG.core_arithmetic_le_lem_36 n).le)
    (by have := hG.witt_subspace_le_lem_236 n; simp only [Function.iterate_one]; omega)

private theorem polynomial_rings_le_lem_1534 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (n : ℕ) : 16 * n ^ 3 ≤ G^[2] n := by
  have h0 : (16 * n ^ 3 : ℤ) ≤ ((n : ℤ) + 2) ^ 4 := by
    nlinarith [sq_nonneg ((n : ℤ) * ((n : ℤ) - 4)), sq_nonneg (n : ℤ), (Int.natCast_nonneg n)]
  have h1 : 16 * n ^ 3 ≤ (n + 2) ^ 4 := by exact_mod_cast h0
  exact h1.trans (matrix_linear_le_lem_1186 hG n)

private theorem discr_log_abs_le_lem_54 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (n : ℕ) : G ((n + 2) ^ 4) * (n + 1) ≤ G^[4] n := by
  have a2 : G ((n + 2) ^ 4) ≤ G^[3] n := hG.abelian_heights_le_lem_2 (matrix_linear_le_lem_1186 hG n)
  have a3 : n + 1 ≤ G^[3] n := by have := hG.artin_galois_le_lem_3310 3 n; omega
  exact hG.tensor_liouville_le_lem_8 a2 a3

private theorem abs_le_lem_410 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (n : ℕ) : 3 * G (G ((n + 2) ^ 4) * (n + 1)) ≤ G^[6] n := by
  have polynomial_rings_le_lem_1056 : G (G ((n + 2) ^ 4) * (n + 1)) ≤ G^[5] n := hG.abelian_heights_le_lem_2 (discr_log_abs_le_lem_54 hG n)
  have a3 : 3 ≤ G^[5] n := by have := hG.artin_galois_le_lem_3310 5 n; omega
  exact hG.tensor_liouville_le_lem_8 a3 polynomial_rings_le_lem_1056

private theorem exp_le_of_log_lem_10 {a J : ℝ} (n : ℕ) (ha : 1 ≤ a) (matrix_eq_zero_lem_168 : 0 ≤ J) :
    exp (a * max 1 J / (a * (n + 1) + 1)) ≤ 3 * exp (J / (n + 1)) := by
  have hJ' : 0 < max 1 J := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmax : max 1 J ≤ J + 1 := max_le (by linarith) (by linarith)
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : a * max 1 J / (a * (n + 1) + 1) ≤ max 1 J / (n + 1) := by
    rw [div_le_div_iff₀ (by positivity) hn]
    nlinarith
  have h2 : max 1 J / (n + 1) ≤ J / (n + 1) + 1 := by
    rw [div_add_one hn.ne', div_le_div_iff_of_pos_right hn]
    have : (1 : ℝ) ≤ n + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    linarith
  calc exp (a * max 1 J / (a * (n + 1) + 1)) ≤ exp (J / (n + 1) + 1) := exp_le_exp.2 (h1.trans h2)
    _ = exp 1 * exp (J / (n + 1)) := by rw [exp_add, mul_comm]
    _ ≤ 3 * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos _).le

private theorem artin_galois_prop_of_irred_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (convex_measure_prop_lem_1778 : CombinatoricsGraphNs74 G) (combinatorics_graph_prop_lem_72 : CombinatoricsGraphNs292 G) {n : ℕ} {J : ℝ}
    (matrix_eq_zero_lem_168 : 0 ≤ J) {P : ℚ[X][X]} {T : Finset (ℚ × ℚ)} (hm : P.Monic) (hi : Irreducible P) (hd : DegreeLe P n)
    (hz : IsMatrixLinearEqPred1534 P J T) (hD : IsInjCardProdExistsPred (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T) :
    (T.card : ℝ) ≤ (3 * G (G ((n + 2) ^ 4) * (n + 1)) : ℕ) * exp (J / (n + 1)) := by
  have hJ1 : (1 : ℝ) ≤ max 1 J := le_max_left _ _
  obtain ⟨F, _, _, hF, hDF⟩ := convex_measure_prop_lem_1778 P.natDegree ((n + 2) ^ 4) (max 1 J) T (hd.1.trans (core_arithmetic_le_lem_46 n)) hJ1
    (fun z h_eq_hyp_6356 => ⟨(hz z h_eq_hyp_6356).1.trans (le_max_right _ _), (hz z h_eq_hyp_6356).2.1.trans (le_max_right _ _)⟩) hD
  have h_step_hyp_33556 : (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := (hG.core_arithmetic_le_lem_36 _).le
  have hF' : G ((n + 2) ^ 4) ≤ G ((n + 2) ^ 4) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have h_step_hyp_34306 : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := by
    have := hG.log_le_lem_14 (i := 0) (b := (n + 2) ^ 4) (x := (n + 2) ^ 4) (y := (n + 2) ^ 4) le_rfl le_rfl
    exact (by omega : 2 * (n + 2) ^ 4 = (n + 2) ^ 4 + (n + 2) ^ 4) ▸ this
  have h1 : (1 : ℝ) ≤ G ((n + 2) ^ 4) := by
    have := hG.witt_subspace_le_lem_236 ((n + 2) ^ 4)
    exact_mod_cast (by omega : 1 ≤ G ((n + 2) ^ 4))
  have h_le_hyp_6682 : (1 : ℝ) ≤ G ((n + 2) ^ 4) * max 1 J := by nlinarith
  have h_le_hyp_4674 : J ≤ G ((n + 2) ^ 4) * max 1 J := by nlinarith [le_max_right 1 J]
  have hn : n ≤ G ((n + 2) ^ 4) * (n + 1) := ((core_arithmetic_le_lem_46 n).trans h_step_hyp_33556).trans hF'
  have hc := combinatorics_graph_prop_lem_72 (G ((n + 2) ^ 4) * (n + 1)) (G ((n + 2) ^ 4) * max 1 J) P T F h_le_hyp_6682 hm hi
    (artin_galois_prop_lem_2202 hd hn) (artin_galois_prop_lem_410 hz h_le_hyp_4674) ⟨hF.1.trans hF', hF.2⟩ (artin_galois_prop_lem_2814 (h_step_hyp_34306.trans hF') hDF)
  have he := exp_le_of_log_lem_10 n h1 matrix_eq_zero_lem_168
  push_cast at hc ⊢
  calc (T.card : ℝ) ≤ _ := hc
    _ ≤ G (G ((n + 2) ^ 4) * (n + 1)) * (3 * exp (J / (n + 1))) :=
        mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
    _ = _ := by ring

end ArtinGaloisNs588

open ArtinGaloisNs588 in
theorem poly_prop_lem_4 (model : CombinatoricsGraphNs114) (common : CoreArithmeticNs3862) (G G' : ℕ → ℕ) (hG : Arithmetic2.V.EffectiveForm.Lift G G')
    (high : Corollaries.Curves.IsFinrankNcardAbsEqZeroPred G) (convex_measure_prop_lem_1778 : Corollaries.CombinatoricsGraphNs610.WittSubspaceNs60.CombinatoricsGraphNs74 G)
    (combinatorics_graph_prop_lem_72 : CombinatoricsGraphNs292 G) : IsCardLePred62 Polynomial.Monic G' := by
  intro n J K _ _ P x y T matrix_eq_zero_lem_168 h_mem_hyp_2010 h_step_hyp_43076 absDef_164 hd hprim hm hz
  have hi : Irreducible P := irreducible hm absDef_164
  have matrix_linear_eq_lem_5150 : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have abs_sum_le_of_matrix_det_lem : ∀ B : ℕ, T.card ≤ B → B ≤ G' n → (T.card : ℝ) ≤ G' n * exp (J / (n + 1)) := fun B h1 h2 =>
    calc (T.card : ℝ) ≤ G' n := by exact_mod_cast h1.trans h2
      _ ≤ G' n * exp (J / (n + 1)) := le_mul_of_one_le_right (Nat.cast_nonneg _) matrix_linear_eq_lem_5150
  by_cases hg : 2 ≤ genus ℚ K
  · refine abs_sum_le_of_matrix_det_lem (G (n + 1)) ?_ (hG.le (hG.1.abelian_heights_le_lem_2 (i := 1) (by simpa using hG.1.artin_galois_le_lem_3310 1 n)) (by norm_num))
    have h_closed_hyp_32 := high n ℚ K P x y h_mem_hyp_2010 hg absDef_164 hd hprim
    rw [Module.finrank_self] at h_closed_hyp_32
    have hsub : (↑T : Set (ℚ × ℚ)) ⊆ {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0} := fun z h_eq_hyp_6356 => (hz z h_eq_hyp_6356).2.2
    have h := (Set.encard_le_encard hsub).trans h_closed_hyp_32
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  have hg1 : genus ℚ K = 1 := by omega
  have hpos : 0 < P.natDegree := absDef_164.natDegree_pos
  by_cases h_step_hyp_33510 : ∀ z ∈ T, (derivative P).evalEval z.1 z.2 = 0
  · refine abs_sum_le_of_matrix_det_lem (16 * n ^ 3) ?_ (hG.le (polynomial_rings_le_lem_1534 hG.1 n) (by norm_num))
    have coeff_ne_zero_of_val_lem : derivative P ≠ 0 := fun h => hpos.ne' (derivative_eq_zero.1 h)
    have hlt : (derivative P).natDegree < P.natDegree := natDegree_derivative_lt hpos.ne'
    have hcoeff : ∀ i, ((derivative P).coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_derivative, show ((i : ℚ[X]) + 1) = C ((i : ℚ) + 1) by simp]
      exact (natDegree_mul_C_le _ _).trans (hd.2 (i + 1))
    have hsub : (↑T : Set (ℚ × ℚ)) ⊆ {z : ℚ × ℚ | P.evalEval z.1 z.2 = 0 ∧
        (derivative P).evalEval (z.1 : ℚ) (z.2 : ℚ) = 0} := fun z h_eq_hyp_6356 => ⟨(hz z h_eq_hyp_6356).2.2, by simpa using h_step_hyp_33510 z h_eq_hyp_6356⟩
    have h := (Set.encard_le_encard hsub).trans (common ℚ n P (derivative P) hm hi hd coeff_ne_zero_of_val_lem hlt hcoeff)
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  simp only [not_forall] at h_step_hyp_33510
  obtain ⟨z, h_eq_hyp_6356, h_step_hyp_21172⟩ := h_step_hyp_33510
  have hD := model K P x y z.1 z.2 n J T hm absDef_164 hg1 hd (hz z h_eq_hyp_6356).2.2 h_step_hyp_21172 hz
  refine (artin_galois_prop_of_irred_lem hG.1 convex_measure_prop_lem_1778 combinatorics_graph_prop_lem_72 matrix_eq_zero_lem_168 hm hi hd hz hD).trans
    (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  exact_mod_cast hG.le (abs_le_lem_410 hG.1 n) (by norm_num)

end Corollaries.CombinatoricsGraphNs610.WittSubspaceNs60
