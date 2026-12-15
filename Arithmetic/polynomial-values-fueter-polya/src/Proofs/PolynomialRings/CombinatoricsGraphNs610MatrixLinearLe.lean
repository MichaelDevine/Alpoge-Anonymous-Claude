module
public import Proofs.AbelianHeights.CombinatoricsGraphNs610DataMvpolyPolyNat
public import Proofs.ArtinGalois.CoreArithmeticNs2430ArtinGalois746

public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610
open Polynomial Real Arithmetic2.V.EffectiveForm Corollaries.Curves

namespace PolynomialRingsNs2188

private def IsMatrixLinearLePred68 (G : ℕ → ℕ) (n : ℕ) : ℕ := G (G ((n + 2) ^ 4) * (n + 1))

private theorem coeff_eq_lem_322 (p : ℚ[X][X]) (i k : ℕ) :
    ((Bivariate.swap p).coeff k).coeff i = (p.coeff i).coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hm : m = k <;> by_cases hn : n = i <;> simp [coeff_monomial, hm, hn]

private theorem coeff_nat_deg_iff_lem (p : ℚ[X][X]) (n : ℕ) :
    (∀ i, (p.coeff i).natDegree ≤ n) ↔ (Bivariate.swap p).natDegree ≤ n := by
  constructor
  · intro h
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    ext i
    rw [coeff_eq_lem_322, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt ((h i).trans_lt hk)
  · intro h i
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [← coeff_eq_lem_322, coeff_eq_zero_of_natDegree_lt (h.trans_lt hk), coeff_zero]

private theorem coeff_nat_deg_le_lem_74 {p q : ℚ[X][X]} {n : ℕ} (hq : q ∣ p) (hp : p ≠ 0)
    (h : ∀ i, (p.coeff i).natDegree ≤ n) : ∀ i, (q.coeff i).natDegree ≤ n := by
  rw [coeff_nat_deg_iff_lem] at h ⊢
  refine (natDegree_le_of_dvd (map_dvd Bivariate.swap hq) fun h0 => hp ?_).trans h
  exact Bivariate.swap.injective (h0.trans (map_zero _).symm)

private theorem polynomial_rings_prop_lem_930 {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) : IsUnit q.leadingCoeff := by
  obtain ⟨r, rfl⟩ := h
  have := hP.leadingCoeff
  rw [leadingCoeff_mul] at this
  exact ⟨⟨q.leadingCoeff, r.leadingCoeff, this, by rw [mul_comm]; exact this⟩, rfl⟩

private theorem nat_deg_lt_lem {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) (hq : Irreducible q) :
    0 < q.natDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  apply hq.not_isUnit
  rw [eq_C_of_natDegree_eq_zero h0]
  have := polynomial_rings_prop_lem_930 hP h
  rw [leadingCoeff, h0] at this
  exact this.map C

private theorem polynomial_rings_iff_of_irred_lem_6 {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) (hq : Irreducible q) :
    ∃ Q : ℚ[X][X], Q.Monic ∧ Irreducible Q ∧ Q ∣ P ∧ ∀ a b : ℚ, Q.evalEval a b = 0 ↔ q.evalEval a b = 0 := by
  obtain ⟨c, hc1⟩ : ∃ c : ℚ[X], c * q.leadingCoeff = 1 := ⟨_, (polynomial_rings_prop_lem_930 hP h).val_inv_mul⟩
  have hcu : IsUnit c := ⟨⟨c, q.leadingCoeff, hc1, by rw [mul_comm]; exact hc1⟩, rfl⟩
  have hc : IsUnit (C c : ℚ[X][X]) := hcu.map C
  refine ⟨C c * q, ?_, (irreducible_isUnit_mul hc).2 hq, hc.mul_left_dvd.2 h, fun a b => ?_⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C]
    exact hc1
  · rw [evalEval_mul, evalEval_C, mul_eq_zero, or_iff_right]
    have := (hcu.map (evalRingHom a)).ne_zero
    rwa [coe_evalRingHom] at this

private theorem factor_zeros_in_closed_ball {P : ℚ[X][X]} (hP : P.Monic) {T : Finset (Fin 2 → ℤ)}
    (hT : ∀ z ∈ T, P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0) (coeff_ne_zero_of_val_lem : T.Nonempty) :
    ∃ Q : ℚ[X][X], Q.Monic ∧ Irreducible Q ∧ Q ∣ P ∧
      T.card ≤ P.natDegree * (T.filter fun z => Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
  set m := UniqueFactorizationMonoid.factors P with hm
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP.ne_zero
  have hcover : ∀ z ∈ T, ∃ q ∈ m, q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 := by
    intro z hz
    have h0 := hT z hz
    rw [← hu, evalEval_mul, evalEval_multiset_prod] at h0
    have hu0 : evalEval (z 0 : ℚ) (z 1 : ℚ) (u : ℚ[X][X]) ≠ 0 := by
      have := (u.isUnit.map (evalEvalRingHom (z 0 : ℚ) (z 1 : ℚ))).ne_zero
      rwa [coe_evalEvalRingHom] at this
    obtain ⟨q, hq, polynomial_rings_eq_lem_1442⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_right hu0))
    exact ⟨q, hq, polynomial_rings_eq_lem_1442⟩
  have IsPolyCoeffNatDegLePred6 : m.card ≤ P.natDegree := by
    have h1 : m.prod.natDegree ≤ P.natDegree := natDegree_le_of_dvd ⟨u, hu.symm⟩ hP.ne_zero
    have h0 : (0 : ℚ[X][X]) ∉ m := fun h => (UniqueFactorizationMonoid.irreducible_of_factor 0 h).ne_zero rfl
    rw [natDegree_multiset_prod m h0] at h1
    have h2 := Multiset.card_nsmul_le_sum (s := m.map natDegree) (a := 1) (by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
      exact nat_deg_lt_lem hP (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
        (UniqueFactorizationMonoid.irreducible_of_factor q hq))
    simp only [Multiset.card_map, smul_eq_mul, mul_one] at h2
    omega
  obtain ⟨z, hz⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨q₀, hq₀, -⟩ := hcover z hz
  obtain ⟨q, hq, hmax⟩ := m.toFinset.exists_max_image
    (fun q => (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card) ⟨q₀, Multiset.mem_toFinset.2 hq₀⟩
  rw [Multiset.mem_toFinset] at hq
  obtain ⟨Q, h_eq_hyp_5318, hQi, hQP, hQz⟩ := polynomial_rings_iff_of_irred_lem_6 hP (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
    (UniqueFactorizationMonoid.irreducible_of_factor q hq)
  refine ⟨Q, h_eq_hyp_5318, hQi, hQP, ?_⟩
  rw [Finset.filter_congr fun z _ => hQz (z 0 : ℚ) (z 1 : ℚ)]
  calc T.card ≤ (m.toFinset.biUnion fun q => T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨q', hq', h_ne_zero_hyp_1986⟩ := hcover z hz
        exact Finset.mem_biUnion.2 ⟨q', Multiset.mem_toFinset.2 hq', Finset.mem_filter.2 ⟨hz, h_ne_zero_hyp_1986⟩⟩
    _ ≤ ∑ q ∈ m.toFinset, (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := Finset.card_biUnion_le
    _ ≤ m.toFinset.card • (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card :=
        Finset.sum_le_card_nsmul _ _ _ hmax
    _ ≤ P.natDegree * (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le m).trans IsPolyCoeffNatDegLePred6)

private theorem artin_galois_prop_lem_2202 {Q : ℚ[X][X]} {n m : ℕ} (h : DegreeLe Q n) (hnm : n ≤ m) : DegreeLe Q m :=
  ⟨h.1.trans hnm, fun i => (h.2 i).trans hnm⟩

private theorem artin_galois_prop_lem_410 {Q : ℚ[X][X]} {J J' : ℝ} {T : Finset (Fin 2 → ℤ)} (h : IsMatrixLinearEqPred1534 Q J T) (matrix_eq_zero_lem_168 : J ≤ J') :
    IsMatrixLinearEqPred1534 Q J' T :=
  fun z hz => ⟨fun i => ((h z hz).1 i).trans (exp_le_exp.2 matrix_eq_zero_lem_168), (h z hz).2⟩

private theorem artin_galois_prop_lem_414 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {A : k[X][X]} {B : k[X]}
    (hab : a ≤ b) (h : ArtinGaloisSpreadNs8 S d a A B) : ArtinGaloisSpreadNs8 S d b A B :=
  ⟨h.1, fun i => (h.2.1 i).trans hab, h.2.2.1, h.2.2.2.1.trans hab, h.2.2.2.2⟩

private theorem polynomial_rings_prop_lem_304 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}
    (hab : a ≤ b) (h : IsCardCoeffNatDegExistsPred S d a T) : IsCardCoeffNatDegExistsPred S d b T := by
  obtain ⟨A, B, p, r, α, β, E, hf, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, h_step_hyp_48100, h_step_hyp_13094⟩ := h
  exact ⟨A, B, p, r, α, β, E, artin_galois_prop_lem_414 hab hf, h1, h2, h3, h4, h5.trans hab, core_arithmetic_eq_lem_23628.trans hab, h7, h_dvd_hyp_98, h_eq_hyp_32,
    h_step_hyp_48100.trans hab, h_step_hyp_13094⟩

private theorem artin_galois_prop_lem_2814 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}
    (hab : a ≤ b) (h : IsInjCardProdExistsPred S d a T) : IsInjCardProdExistsPred S d b T := by
  obtain ⟨A, A', B, e, E, hf, hf', h1, h2, h3, h4, h5⟩ := h
  exact ⟨A, A', B, e, E, artin_galois_prop_lem_414 hab hf, artin_galois_prop_lem_414 hab hf', h1, h2, h3, h4.trans hab, h5⟩

private theorem core_arithmetic_le_lem_46 (n : ℕ) : n ≤ (n + 2) ^ 4 :=
  (Nat.le_add_right n 2).trans (Nat.le_self_pow (by norm_num) _)

private theorem polynomial_rings_le_lem_1434 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (n : ℕ) : (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) * (n + 1) :=
  (hG.core_arithmetic_le_lem_36 _).le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))

private theorem polynomial_rings_le_lem_146 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (n : ℕ) : G ((n + 2) ^ 4) ≤ IsMatrixLinearLePred68 G n :=
  hG.1 (((hG.core_arithmetic_le_lem_36 _).le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))))

private theorem polynomial_rings_le_lem_1250 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (n : ℕ) : G (n + 1) ≤ IsMatrixLinearLePred68 G n :=
  hG.1 ((show n + 1 ≤ (n + 2) ^ 4 from (by omega : n + 1 ≤ n + 2).trans (Nat.le_self_pow (by norm_num) _)).trans
    (polynomial_rings_le_lem_1434 hG n))

private theorem polynomial_rings_le_lem_1534 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (n : ℕ) : 16 * n ^ 3 ≤ IsMatrixLinearLePred68 G n := by
  have h0 : (16 * n ^ 3 : ℤ) ≤ ((n : ℤ) + 2) ^ 4 := by
    nlinarith [sq_nonneg ((n : ℤ) * ((n : ℤ) - 4)), sq_nonneg (n : ℤ), (Int.natCast_nonneg n)]
  have h1 : 16 * n ^ 3 ≤ (n + 2) ^ 4 := by exact_mod_cast h0
  exact h1.trans ((polynomial_rings_le_lem_1434 hG n).trans (hG.core_arithmetic_le_lem_36 _).le)

private theorem polynomial_rings_le_lem_1178 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (n : ℕ) : IsMatrixLinearLePred68 G n ≤ G^[6] n := by
  have a1 : (n + 2) ^ 4 ≤ G^[2] n := hG.core_arithmetic_le_lem_5132 (i := 1) (by simpa using (hG.core_arithmetic_le_lem_36 n).le)
    (by have := hG.witt_subspace_le_lem_236 n; simp only [Function.iterate_one]; omega)
  have a2 : G ((n + 2) ^ 4) ≤ G^[3] n := hG.abelian_heights_le_lem_2 a1
  have a3 : n + 1 ≤ G^[3] n := by have := hG.artin_galois_le_lem_3310 3 n; omega
  have polynomial_rings_le_lem_1128 : G ((n + 2) ^ 4) * (n + 1) ≤ G^[4] n := hG.tensor_liouville_le_lem_8 a2 a3
  exact (hG.abelian_heights_le_lem_2 polynomial_rings_le_lem_1128).trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)

private theorem card_le_lem_1040 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (n : ℕ) : n * IsMatrixLinearLePred68 G n ≤ G^[7] n :=
  hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_262 6 n) (polynomial_rings_le_lem_1178 hG n)

private theorem polynomial_rings_eq_of_card_lem_8 {n B : ℕ} {J : ℝ} {T : Finset (Fin 2 → ℤ)} (matrix_eq_zero_lem_168 : 0 ≤ J) (h : T.card ≤ B) :
    IsCardNatDegAbsExistsPred2 (fun _ => B) n J T := by
  left
  calc (T.card : ℝ) ≤ B := by exact_mod_cast h
    _ ≤ B * exp (J / (n + 1)) := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_exp (by positivity))

private theorem artin_galois_prop_of_mvpoly_poly_lem_104 {G : ℕ → ℕ} {m n B : ℕ} {J : ℝ} {T : Finset (Fin 2 → ℤ)} (matrix_eq_zero_lem_168 : 0 ≤ J)
    (h : IsCardNatDegAbsExistsPred2 G m J T) (hnm : n ≤ m) (hB : G m ≤ B) : IsCardNatDegAbsExistsPred2 (fun _ => B) n J T := by
  rcases h with h | ⟨p, T', hT', hc, hp, hs⟩
  · left
    refine h.trans (mul_le_mul (by exact_mod_cast hB) (exp_le_exp.2 ?_) (exp_pos _).le (Nat.cast_nonneg _))
    exact div_le_div_of_nonneg_left matrix_eq_zero_lem_168 (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  · right
    refine ⟨p, T', hT', hc.trans (Nat.mul_le_mul_right _ hB), fun i => (hp i).trans hB, fun x hx => ?_⟩
    obtain ⟨s, hs1, det_eq_lem_132⟩ := hs x hx
    exact ⟨s, hs1.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hB) matrix_eq_zero_lem_168)), det_eq_lem_132⟩

private theorem polynomial_rings_prop_of_card_lem_36 {G' : ℕ → ℕ} {n B : ℕ} {J : ℝ} {T T₀ : Finset (Fin 2 → ℤ)} (matrix_eq_zero_lem_168 : 0 ≤ J)
    (h : IsCardNatDegAbsExistsPred2 (fun _ => B) n J T₀) (hsub : T₀ ⊆ T) (hcard : T.card ≤ n * T₀.card) (h1 : n * B ≤ G' n)
    (h2 : B ≤ G' n) : IsCardNatDegAbsExistsPred2 G' n J T := by
  rcases h with h | ⟨p, T', hT', hc, hp, hs⟩
  · left
    calc (T.card : ℝ) ≤ n * T₀.card := by exact_mod_cast hcard
      _ ≤ n * (B * exp (J / (n + 1))) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = ((n * B : ℕ) : ℝ) * exp (J / (n + 1)) := by push_cast; ring
      _ ≤ G' n * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (exp_pos _).le
  · right
    refine ⟨p, T', hT'.trans hsub, ?_, fun i => (hp i).trans h2, fun x hx => ?_⟩
    · calc T.card ≤ n * T₀.card := hcard
        _ ≤ n * (B * T'.card) := Nat.mul_le_mul_left _ hc
        _ = n * B * T'.card := by ring
        _ ≤ G' n * T'.card := Nat.mul_le_mul_right _ h1
    · obtain ⟨s, hs1, det_eq_lem_132⟩ := hs x hx
      exact ⟨s, hs1.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) matrix_eq_zero_lem_168)), det_eq_lem_132⟩

private theorem artin_galois_prop_of_irred_lem {D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop}
    (mono : ∀ {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}, a ≤ b → D S d a T →
      D S d b T)
    {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (convex_measure_prop_lem_1778 : CombinatoricsGraphNs74 G D) (count : CombinatoricsGraphNs292 G D) {n : ℕ} {J : ℝ} (matrix_eq_zero_lem_168 : 1 ≤ J)
    {Q : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)} (hm : Q.Monic) (hi : Irreducible Q) (hd : DegreeLe Q n)
    (hz : IsMatrixLinearEqPred1534 Q J T) (hD : D (k := AlgebraicClosure ℚ) (fun _ => True) Q.natDegree ((n + 2) ^ 4) T) :
    (T.card : ℝ) ≤ IsMatrixLinearLePred68 G n * exp (J / (n + 1)) := by
  obtain ⟨F, _, _, hF, hDF⟩ := convex_measure_prop_lem_1778 Q.natDegree ((n + 2) ^ 4) J T (hd.1.trans (core_arithmetic_le_lem_46 n)) matrix_eq_zero_lem_168
    (fun z h_eq_hyp_6356 => (hz z h_eq_hyp_6356).1) hD
  have h_step_hyp_33556 := polynomial_rings_le_lem_1434 hG n
  have h1 : 1 ≤ G ((n + 2) ^ 4) := by have := hG.witt_subspace_le_lem_236 ((n + 2) ^ 4); omega
  have h_eq_hyp_8490 : (1 : ℝ) ≤ G ((n + 2) ^ 4) := by exact_mod_cast h1
  have hF' : G ((n + 2) ^ 4) ≤ G ((n + 2) ^ 4) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have h_step_hyp_34306 : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := by
    have := hG.log_le_lem_14 (i := 0) (b := (n + 2) ^ 4) (x := (n + 2) ^ 4) (y := (n + 2) ^ 4) le_rfl le_rfl
    exact (by omega : 2 * (n + 2) ^ 4 = (n + 2) ^ 4 + (n + 2) ^ 4) ▸ this
  have h2 : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) * (n + 1) := h_step_hyp_34306.trans hF'
  have hJ1 : (1 : ℝ) ≤ G ((n + 2) ^ 4) * J := by nlinarith
  have h_le_hyp_4674 : J ≤ G ((n + 2) ^ 4) * J := by nlinarith
  have hn : n ≤ G ((n + 2) ^ 4) * (n + 1) := (core_arithmetic_le_lem_46 n).trans h_step_hyp_33556
  have hc := count (G ((n + 2) ^ 4) * (n + 1)) (G ((n + 2) ^ 4) * J) Q T F hJ1 hm hi (artin_galois_prop_lem_2202 hd hn)
    (artin_galois_prop_lem_410 hz h_le_hyp_4674) ⟨hF.1.trans hF', hF.2⟩ (mono h2 hDF)
  refine hc.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (Nat.cast_nonneg _))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

private theorem polynomial_rings_prop_of_irred_lem_2 (branch : PolynomialRingsNs486) (combinatoricsGraphDef_72 : ArtinGaloisNs2918) (artin_galois_exists_lem_316 : ArtinGaloisNs1942)
    (fraction : MatrixLinearNs638) (val_fld_1730 : IsCoreArithmeticEqPred2968) (val_fld_232 : CombinatoricsGraphNs138) (common : CoreArithmeticNs3862)
    {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (high : IsFinrankNcardAbsEqZeroPred G) (combinatorics_graph_eq_lem_3346 : CombinatoricsGraphNs74 G IsCardCoeffNatDegExistsPred)
    (combinatorics_graph_eq_lem_5866 : CombinatoricsGraphNs74 G IsInjCardProdExistsPred) (polynomial : AbelianHeightsNs484 G) (combinatoricsGraphDef_488 : CombinatoricsGraphNs292 G IsCardCoeffNatDegExistsPred)
    (prop_fld_1212 : CombinatoricsGraphNs292 G IsInjCardProdExistsPred) {n : ℕ} {J : ℝ} (matrix_eq_zero_lem_168 : 1 ≤ J) {Q : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)}
    (hm : Q.Monic) (hi : Irreducible Q) (hd : DegreeLe Q n) (hz : IsMatrixLinearEqPred1534 Q J T) :
    IsCardNatDegAbsExistsPred2 (fun _ => IsMatrixLinearLePred68 G n) n J T := by
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have hpos : 0 < Q.natDegree := nat_deg_lt_lem hm dvd_rfl hi
  by_cases h_step_hyp_33510 : ∀ z ∈ T, (derivative Q).evalEval (z 0 : ℚ) (z 1 : ℚ) = 0
  · refine polynomial_rings_eq_of_card_lem_8 h_lt_hyp_1466 (le_trans ?_ (polynomial_rings_le_lem_1534 hG n))
    have coeff_ne_zero_of_val_lem : derivative Q ≠ 0 := fun h => hpos.ne' (derivative_eq_zero.1 h)
    have hlt : (derivative Q).natDegree < Q.natDegree := natDegree_derivative_lt hpos.ne'
    have hcoeff : ∀ i, ((derivative Q).coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_derivative, show ((i : ℚ[X]) + 1) = C ((i : ℚ) + 1) by simp]
      exact (natDegree_mul_C_le _ _).trans (hd.2 (i + 1))
    have hsub : (↑T : Set (Fin 2 → ℤ)) ⊆ {z : Fin 2 → ℤ | Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧
        (derivative Q).evalEval (z 0 : ℚ) (z 1 : ℚ) = 0} := fun z h_eq_hyp_6356 => ⟨(hz z h_eq_hyp_6356).2, h_step_hyp_33510 z h_eq_hyp_6356⟩
    have h := (Set.encard_le_encard hsub).trans (common ℚ n Q (derivative Q) hm hi hd coeff_ne_zero_of_val_lem hlt hcoeff)
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  simp only [not_forall] at h_step_hyp_33510
  obtain ⟨z, h_eq_hyp_6356, h_step_hyp_21172⟩ := h_step_hyp_33510
  obtain ⟨K, _, _, t, y, absDef_164⟩ := Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430.irred_eq_lem_6 Q hi hpos
  obtain ⟨h_mem_hyp_2010, ι, hι⟩ := branch K Q t y (z 0 : ℚ) (z 1 : ℚ) hm absDef_164 (hz z h_eq_hyp_6356).2 h_step_hyp_21172
  by_cases hg : 2 ≤ Corollaries.Curves.genus ℚ K
  · refine polynomial_rings_eq_of_card_lem_8 h_lt_hyp_1466 (le_trans ?_ (polynomial_rings_le_lem_1250 hG n))
    have h_closed_hyp_32 := high n ℚ K Q t y h_mem_hyp_2010 hg absDef_164 hd hm.isPrimitive
    rw [Module.finrank_self] at h_closed_hyp_32
    have hsub : (fun z : Fin 2 → ℤ => ((z 0 : ℚ), (z 1 : ℚ))) '' ↑T ⊆ {p : ℚ × ℚ | Q.evalEval p.1 p.2 = 0} := by
      rintro _ ⟨z, h_eq_hyp_6356, rfl⟩
      exact (hz z h_eq_hyp_6356).2
    have hinj : Set.InjOn (fun z : Fin 2 → ℤ => ((z 0 : ℚ), (z 1 : ℚ))) ↑T := by
      intro a _ b _ hab
      simp only [Prod.mk.injEq, Int.cast_inj] at hab
      funext i
      fin_cases i
      · exact hab.1
      · exact hab.2
    have h := Set.encard_le_encard hsub
    rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h.trans h_closed_hyp_32
  have hV : ∀ j : ℕ, ∃ V : Submodule ℚ K, j ≤ Module.finrank ℚ V ∧ ∀ f ∈ V, IsAbelianHeightsIffPred2 ι j f := by
    intro j
    obtain ⟨V, h1, h2⟩ := combinatoricsGraphDef_72 K Q t y (z 0 : ℚ) (z 1 : ℚ) ι hm absDef_164 (hz z h_eq_hyp_6356).2 h_step_hyp_21172 h_mem_hyp_2010 hι j
    exact ⟨V, by omega, h2⟩
  have h_eq_hyp_3838 := (artin_galois_exists_lem_316 K ι h_mem_hyp_2010 hV).elim
    (val_fld_1730 fraction K Q t y (z 0 : ℚ) (z 1 : ℚ) ι n J T hm absDef_164 h_mem_hyp_2010 hd hι hz)
    (val_fld_232 fraction K Q t y (z 0 : ℚ) (z 1 : ℚ) ι n J T hm absDef_164 h_mem_hyp_2010 hd hι hz)
  rcases h_eq_hyp_3838 with hp | hu | hc
  · exact artin_galois_prop_of_mvpoly_poly_lem_104 h_lt_hyp_1466 (polynomial _ J Q T matrix_eq_zero_lem_168 hm (artin_galois_prop_lem_2202 hd (core_arithmetic_le_lem_46 n)) hz hp) (core_arithmetic_le_lem_46 n)
      (polynomial_rings_le_lem_146 hG n)
  · exact Or.inl (artin_galois_prop_of_irred_lem (D := IsCardCoeffNatDegExistsPred) polynomial_rings_prop_lem_304 hG combinatorics_graph_eq_lem_3346 combinatoricsGraphDef_488 matrix_eq_zero_lem_168 hm hi hd hz hu)
  · exact Or.inl (artin_galois_prop_of_irred_lem (D := IsInjCardProdExistsPred) artin_galois_prop_lem_2814 hG combinatorics_graph_eq_lem_5866 prop_fld_1212 matrix_eq_zero_lem_168 hm hi hd hz hc)

end PolynomialRingsNs2188

open PolynomialRingsNs2188 in
theorem polynomial_rings_prop_lem_230 (branch : PolynomialRingsNs486) (combinatoricsGraphDef_72 : ArtinGaloisNs2918) (artin_galois_exists_lem_316 : ArtinGaloisNs1942)
    (fraction : MatrixLinearNs638) (val_fld_1730 : IsCoreArithmeticEqPred2968) (val_fld_232 : CombinatoricsGraphNs138) (common : CoreArithmeticNs3862)
    (G G' : ℕ → ℕ) (hG : Arithmetic2.V.EffectiveForm.Lift G G') (high : Corollaries.Curves.IsFinrankNcardAbsEqZeroPred G)
    (combinatorics_graph_eq_lem_3346 : CombinatoricsGraphNs74 G IsCardCoeffNatDegExistsPred) (combinatorics_graph_eq_lem_5866 : CombinatoricsGraphNs74 G IsInjCardProdExistsPred) (polynomial : AbelianHeightsNs484 G)
    (combinatoricsGraphDef_488 : CombinatoricsGraphNs292 G IsCardCoeffNatDegExistsPred) (prop_fld_1212 : CombinatoricsGraphNs292 G IsInjCardProdExistsPred) : PolynomialRingsNs2188 G' := by
  intro n J P T matrix_eq_zero_lem_168 hP hd hz
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := by linarith
  rcases T.eq_empty_or_nonempty with rfl | hT
  · left
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨Q, h_eq_hyp_5318, hQi, hQP, hcard⟩ := factor_zeros_in_closed_ball hP (fun z h_eq_hyp_6356 => (hz z h_eq_hyp_6356).2) hT
  have h_step_hyp_19510 : DegreeLe Q n :=
    ⟨(natDegree_le_of_dvd hQP hP.ne_zero).trans hd.1, coeff_nat_deg_le_lem_74 hQP hP.ne_zero hd.2⟩
  have h_step_hyp_31988 : IsMatrixLinearEqPred1534 Q J (T.filter fun z => Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0) := fun z h_eq_hyp_6356 => by
    rw [Finset.mem_filter] at h_eq_hyp_6356
    exact ⟨(hz z h_eq_hyp_6356.1).1, h_eq_hyp_6356.2⟩
  exact polynomial_rings_prop_of_card_lem_36 h_lt_hyp_1466 (polynomial_rings_prop_of_irred_lem_2 branch combinatoricsGraphDef_72 artin_galois_exists_lem_316 fraction val_fld_1730 val_fld_232 common hG.1 high
    combinatorics_graph_eq_lem_3346 combinatorics_graph_eq_lem_5866 polynomial combinatoricsGraphDef_488 prop_fld_1212 matrix_eq_zero_lem_168 h_eq_hyp_5318 hQi h_step_hyp_19510 h_step_hyp_31988) (Finset.filter_subset _ _)
    (hcard.trans (Nat.mul_le_mul_right _ hd.1)) (hG.le (card_le_lem_1040 hG.1 n) (by norm_num))
    (hG.le (polynomial_rings_le_lem_1178 hG.1 n) (by norm_num))

end Corollaries.CombinatoricsGraphNs610
