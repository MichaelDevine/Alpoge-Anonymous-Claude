module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace95
public import Proofs.IntermediateField.IntermediateFieldPolyFinrank25

public section

noncomputable section
namespace AuxNs3019.AuxNs3895
open Polynomial Real aux_sym_5167.V.aux_sym_7037 AuxNs3019.AuxNs6255

namespace AuxNs6504

private def auxDef_5010 (G : ℕ → ℕ) (n : ℕ) : ℕ := G (G ((n + 2) ^ 4) * (n + 1))

private theorem coeff_eq_of_poly_lem_21 (p : ℚ[X][X]) (i k : ℕ) :
    ((Bivariate.swap p).coeff k).coeff i = (p.coeff i).coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hm : m = k <;> by_cases hn : n = i <;> simp [coeff_monomial, hm, hn]

private theorem poly_coeff_iff_lem (p : ℚ[X][X]) (n : ℕ) :
    (∀ i, (p.coeff i).natDegree ≤ n) ↔ (Bivariate.swap p).natDegree ≤ n := by
  constructor
  · intro h
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    ext i
    rw [coeff_eq_of_poly_lem_21, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt ((h i).trans_lt hk)
  · intro h i
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [← coeff_eq_of_poly_lem_21, coeff_eq_zero_of_natDegree_lt (h.trans_lt hk), coeff_zero]

private theorem poly_coeff_le_lem_41 {p q : ℚ[X][X]} {n : ℕ} (hq : q ∣ p) (hp : p ≠ 0)
    (h : ∀ i, (p.coeff i).natDegree ≤ n) : ∀ i, (q.coeff i).natDegree ≤ n := by
  rw [poly_coeff_iff_lem] at h ⊢
  refine (natDegree_le_of_dvd (map_dvd Bivariate.swap hq) fun h0 => hp ?_).trans h
  exact Bivariate.swap.injective (h0.trans (map_zero _).symm)

private theorem of_poly_lem_134 {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) : IsUnit q.leadingCoeff := by
  obtain ⟨r, rfl⟩ := h
  have := hP.leadingCoeff
  rw [leadingCoeff_mul] at this
  exact ⟨⟨q.leadingCoeff, r.leadingCoeff, this, by rw [mul_comm]; exact this⟩, rfl⟩

private theorem poly_lt_lem {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) (hq : Irreducible q) :
    0 < q.natDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  apply hq.not_isUnit
  rw [eq_C_of_natDegree_eq_zero h0]
  have := of_poly_lem_134 hP h
  rw [leadingCoeff, h0] at this
  exact this.map C

private theorem poly_iff_lem_7 {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) (hq : Irreducible q) :
    ∃ Q : ℚ[X][X], Q.Monic ∧ Irreducible Q ∧ Q ∣ P ∧ ∀ a b : ℚ, Q.evalEval a b = 0 ↔ q.evalEval a b = 0 := by
  obtain ⟨c, hc1⟩ : ∃ c : ℚ[X], c * q.leadingCoeff = 1 := ⟨_, (of_poly_lem_134 hP h).val_inv_mul⟩
  have hcu : IsUnit c := ⟨⟨c, q.leadingCoeff, hc1, by rw [mul_comm]; exact hc1⟩, rfl⟩
  have hc : IsUnit (C c : ℚ[X][X]) := hcu.map C
  refine ⟨C c * q, ?_, (irreducible_isUnit_mul hc).2 hq, hc.mul_left_dvd.2 h, fun a b => ?_⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C]
    exact hc1
  · rw [evalEval_mul, evalEval_C, mul_eq_zero, or_iff_right]
    have := (hcu.map (evalRingHom a)).ne_zero
    rwa [coe_evalRingHom] at this

private theorem aux_lem_6728 {P : ℚ[X][X]} (hP : P.Monic) {T : Finset (Fin 2 → ℤ)}
    (hT : ∀ z ∈ T, P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0) (aux_sym_8036 : T.Nonempty) :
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
    obtain ⟨q, hq, aux_sym_2439⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_right hu0))
    exact ⟨q, hq, aux_sym_2439⟩
  have aux_sym_8921 : m.card ≤ P.natDegree := by
    have h1 : m.prod.natDegree ≤ P.natDegree := natDegree_le_of_dvd ⟨u, hu.symm⟩ hP.ne_zero
    have h0 : (0 : ℚ[X][X]) ∉ m := fun h => (UniqueFactorizationMonoid.irreducible_of_factor 0 h).ne_zero rfl
    rw [natDegree_multiset_prod m h0] at h1
    have h2 := Multiset.card_nsmul_le_sum (s := m.map natDegree) (a := 1) (by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
      exact poly_lt_lem hP (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
        (UniqueFactorizationMonoid.irreducible_of_factor q hq))
    simp only [Multiset.card_map, smul_eq_mul, mul_one] at h2
    omega
  obtain ⟨z, hz⟩ := aux_sym_8036
  obtain ⟨q₀, hq₀, -⟩ := hcover z hz
  obtain ⟨q, hq, hmax⟩ := m.toFinset.exists_max_image
    (fun q => (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card) ⟨q₀, Multiset.mem_toFinset.2 hq₀⟩
  rw [Multiset.mem_toFinset] at hq
  obtain ⟨Q, h_step_30683, hQi, hQP, hQz⟩ := poly_iff_lem_7 hP (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
    (UniqueFactorizationMonoid.irreducible_of_factor q hq)
  refine ⟨Q, h_step_30683, hQi, hQP, ?_⟩
  rw [Finset.filter_congr fun z _ => hQz (z 0 : ℚ) (z 1 : ℚ)]
  calc T.card ≤ (m.toFinset.biUnion fun q => T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨q', hq', h_step_53183⟩ := hcover z hz
        exact Finset.mem_biUnion.2 ⟨q', Multiset.mem_toFinset.2 hq', Finset.mem_filter.2 ⟨hz, h_step_53183⟩⟩
    _ ≤ ∑ q ∈ m.toFinset, (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := Finset.card_biUnion_le
    _ ≤ m.toFinset.card • (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card :=
        Finset.sum_le_card_nsmul _ _ _ hmax
    _ ≤ P.natDegree * (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le m).trans aux_sym_8921)

private theorem of_poly_lem_206 {Q : ℚ[X][X]} {n m : ℕ} (h : auxDef_682 Q n) (hnm : n ≤ m) : auxDef_682 Q m :=
  ⟨h.1.trans hnm, fun i => (h.2 i).trans hnm⟩

private theorem of_poly_finset_lem_2 {Q : ℚ[X][X]} {J J' : ℝ} {T : Finset (Fin 2 → ℤ)} (h : auxDef_10876 Q J T) (aux_sym_5952 : J ≤ J') :
    auxDef_10876 Q J' T :=
  fun z hz => ⟨fun i => ((h z hz).1 i).trans (exp_le_exp.2 aux_sym_5952), (h z hz).2⟩

private theorem of_poly_lem_47 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {A : k[X][X]} {B : k[X]}
    (hab : a ≤ b) (h : AuxNs6069 S d a A B) : AuxNs6069 S d b A B :=
  ⟨h.1, fun i => (h.2.1 i).trans hab, h.2.2.1, h.2.2.2.1.trans hab, h.2.2.2.2⟩

private theorem of_finset_lem_56 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}
    (hab : a ≤ b) (h : polyFinsetCardDef_17 S d a T) : polyFinsetCardDef_17 S d b T := by
  obtain ⟨A, B, p, r, α, β, E, hf, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554, h_step_11541⟩ := h
  exact ⟨A, B, p, r, α, β, E, of_poly_lem_47 hab hf, h1, h2, h3, h4, h5.trans hab, aux_sym_10106.trans hab, h7, h_step_21241, h_step_256,
    h_step_42554.trans hab, h_step_11541⟩

private theorem of_finset_lem_365 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}
    (hab : a ≤ b) (h : polyFinsetCardDef_10 S d a T) : polyFinsetCardDef_10 S d b T := by
  obtain ⟨A, A', B, e, E, hf, hf', h1, h2, h3, h4, h5⟩ := h
  exact ⟨A, A', B, e, E, of_poly_lem_47 hab hf, of_poly_lem_47 hab hf', h1, h2, h3, h4.trans hab, h5⟩

private theorem aux_lem_194 (n : ℕ) : n ≤ (n + 2) ^ 4 :=
  (Nat.le_add_right n 2).trans (Nat.le_self_pow (by norm_num) _)

private theorem aux_le_lem_7879 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (n : ℕ) : (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) * (n + 1) :=
  (hG.aux_sym_117 _).le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))

private theorem aux_le_lem_721 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (n : ℕ) : G ((n + 2) ^ 4) ≤ auxDef_5010 G n :=
  hG.1 (((hG.aux_sym_117 _).le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))))

private theorem aux_le_lem_6754 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (n : ℕ) : G (n + 1) ≤ auxDef_5010 G n :=
  hG.1 ((show n + 1 ≤ (n + 2) ^ 4 from (by omega : n + 1 ≤ n + 2).trans (Nat.le_self_pow (by norm_num) _)).trans
    (aux_le_lem_7879 hG n))

private theorem aux_le_lem_8443 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (n : ℕ) : 16 * n ^ 3 ≤ auxDef_5010 G n := by
  have h0 : (16 * n ^ 3 : ℤ) ≤ ((n : ℤ) + 2) ^ 4 := by
    nlinarith [sq_nonneg ((n : ℤ) * ((n : ℤ) - 4)), sq_nonneg (n : ℤ), (Int.natCast_nonneg n)]
  have h1 : 16 * n ^ 3 ≤ (n + 2) ^ 4 := by exact_mod_cast h0
  exact h1.trans ((aux_le_lem_7879 hG n).trans (hG.aux_sym_117 _).le)

private theorem aux_le_lem_6353 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (n : ℕ) : auxDef_5010 G n ≤ G^[6] n := by
  have a1 : (n + 2) ^ 4 ≤ G^[2] n := hG.aux_le_lem_7996 (i := 1) (by simpa using (hG.aux_sym_117 n).le)
    (by have := hG.aux_le_lem_2123 n; simp only [Function.iterate_one]; omega)
  have a2 : G ((n + 2) ^ 4) ≤ G^[3] n := hG.aux_le_lem_6 a1
  have a3 : n + 1 ≤ G^[3] n := by have := hG.aux_le_lem_9459 3 n; omega
  have aux_sym_6438 : G ((n + 2) ^ 4) * (n + 1) ≤ G^[4] n := hG.aux_sym_351 a2 a3
  exact (hG.aux_le_lem_6 aux_sym_6438).trans (hG.aux_sym_3857 (by norm_num) le_rfl)

private theorem aux_le_lem_9064 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (n : ℕ) : n * auxDef_5010 G n ≤ G^[7] n :=
  hG.aux_sym_351 (hG.aux_sym_582 6 n) (aux_le_lem_6353 hG n)

private theorem of_finset_card_lem_21 {n B : ℕ} {J : ℝ} {T : Finset (Fin 2 → ℤ)} (aux_sym_5952 : 0 ≤ J) (h : T.card ≤ B) :
    polyExpFinsetDef (fun _ => B) n J T := by
  left
  calc (T.card : ℝ) ≤ B := by exact_mod_cast h
    _ ≤ B * exp (J / (n + 1)) := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_exp (by positivity))

private theorem aux_lem_8730 {G : ℕ → ℕ} {m n B : ℕ} {J : ℝ} {T : Finset (Fin 2 → ℤ)} (aux_sym_5952 : 0 ≤ J)
    (h : polyExpFinsetDef G m J T) (hnm : n ≤ m) (hB : G m ≤ B) : polyExpFinsetDef (fun _ => B) n J T := by
  rcases h with h | ⟨p, T', hT', hc, hp, hs⟩
  · left
    refine h.trans (mul_le_mul (by exact_mod_cast hB) (exp_le_exp.2 ?_) (exp_pos _).le (Nat.cast_nonneg _))
    exact div_le_div_of_nonneg_left aux_sym_5952 (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  · right
    refine ⟨p, T', hT', hc.trans (Nat.mul_le_mul_right _ hB), fun i => (hp i).trans hB, fun x hx => ?_⟩
    obtain ⟨s, hs1, aux_sym_4074⟩ := hs x hx
    exact ⟨s, hs1.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hB) aux_sym_5952)), aux_sym_4074⟩

private theorem of_finset_card_lem_22 {G' : ℕ → ℕ} {n B : ℕ} {J : ℝ} {T T₀ : Finset (Fin 2 → ℤ)} (aux_sym_5952 : 0 ≤ J)
    (h : polyExpFinsetDef (fun _ => B) n J T₀) (hsub : T₀ ⊆ T) (hcard : T.card ≤ n * T₀.card) (h1 : n * B ≤ G' n)
    (h2 : B ≤ G' n) : polyExpFinsetDef G' n J T := by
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
    · obtain ⟨s, hs1, aux_sym_4074⟩ := hs x hx
      exact ⟨s, hs1.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) aux_sym_5952)), aux_sym_4074⟩

private theorem exp_card_le_of_poly_lem {D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop}
    (mono : ∀ {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}, a ≤ b → D S d a T →
      D S d b T)
    {G : ℕ → ℕ} (hG : aux_sym_8606 G) (aux_sym_10753 : AuxNs641 G D) (count : AuxNs2073 G D) {n : ℕ} {J : ℝ} (aux_sym_5952 : 1 ≤ J)
    {Q : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)} (hm : Q.Monic) (hi : Irreducible Q) (hd : auxDef_682 Q n)
    (hz : auxDef_10876 Q J T) (hD : D (k := AlgebraicClosure ℚ) (fun _ => True) Q.natDegree ((n + 2) ^ 4) T) :
    (T.card : ℝ) ≤ auxDef_5010 G n * exp (J / (n + 1)) := by
  obtain ⟨F, _, _, hF, hDF⟩ := aux_sym_10753 Q.natDegree ((n + 2) ^ 4) J T (hd.1.trans (aux_lem_194 n)) aux_sym_5952
    (fun z h_step_36618 => (hz z h_step_36618).1) hD
  have h_step_29544 := aux_le_lem_7879 hG n
  have h1 : 1 ≤ G ((n + 2) ^ 4) := by have := hG.aux_le_lem_2123 ((n + 2) ^ 4); omega
  have h_step_48525 : (1 : ℝ) ≤ G ((n + 2) ^ 4) := by exact_mod_cast h1
  have hF' : G ((n + 2) ^ 4) ≤ G ((n + 2) ^ 4) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have h_step_30231 : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := by
    have := hG.aux_sym_266 (i := 0) (b := (n + 2) ^ 4) (x := (n + 2) ^ 4) (y := (n + 2) ^ 4) le_rfl le_rfl
    exact (by omega : 2 * (n + 2) ^ 4 = (n + 2) ^ 4 + (n + 2) ^ 4) ▸ this
  have h2 : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) * (n + 1) := h_step_30231.trans hF'
  have hJ1 : (1 : ℝ) ≤ G ((n + 2) ^ 4) * J := by nlinarith
  have h_step_16957 : J ≤ G ((n + 2) ^ 4) * J := by nlinarith
  have hn : n ≤ G ((n + 2) ^ 4) * (n + 1) := (aux_lem_194 n).trans h_step_29544
  have hc := count (G ((n + 2) ^ 4) * (n + 1)) (G ((n + 2) ^ 4) * J) Q T F hJ1 hm hi (of_poly_lem_206 hd hn)
    (of_poly_finset_lem_2 hz h_step_16957) ⟨hF.1.trans hF', hF.2⟩ (mono h2 hDF)
  refine hc.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (Nat.cast_nonneg _))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

private theorem of_poly_finset_lem_9 (branch : AuxNs1528) (aux_sym_889 : AuxNs6340) (aux_sym_3642 : AuxNs4235)
    (fraction : AuxNs1659) (aux_sym_3043 : auxDef_13789) (aux_sym_786 : AuxNs1133) (common : AuxNs6631)
    {G : ℕ → ℕ} (hG : aux_sym_8606 G) (high : numberFieldPolyFinrankDef_11 G) (aux_sym_6152 : AuxNs641 G polyFinsetCardDef_17)
    (aux_sym_10178 : AuxNs641 G polyFinsetCardDef_10) (polynomial : AuxNs5627 G) (aux_sym_7676 : AuxNs2073 G polyFinsetCardDef_17)
    (aux_sym_5850 : AuxNs2073 G polyFinsetCardDef_10) {n : ℕ} {J : ℝ} (aux_sym_5952 : 1 ≤ J) {Q : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)}
    (hm : Q.Monic) (hi : Irreducible Q) (hd : auxDef_682 Q n) (hz : auxDef_10876 Q J T) :
    polyExpFinsetDef (fun _ => auxDef_5010 G n) n J T := by
  have h_step_35628 : 0 ≤ J := by linarith
  have hpos : 0 < Q.natDegree := poly_lt_lem hm dvd_rfl hi
  by_cases h_step_29503 : ∀ z ∈ T, (derivative Q).evalEval (z 0 : ℚ) (z 1 : ℚ) = 0
  · refine of_finset_card_lem_21 h_step_35628 (le_trans ?_ (aux_le_lem_8443 hG n))
    have aux_sym_8036 : derivative Q ≠ 0 := fun h => hpos.ne' (derivative_eq_zero.1 h)
    have hlt : (derivative Q).natDegree < Q.natDegree := natDegree_derivative_lt hpos.ne'
    have hcoeff : ∀ i, ((derivative Q).coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_derivative, show ((i : ℚ[X]) + 1) = C ((i : ℚ) + 1) by simp]
      exact (natDegree_mul_C_le _ _).trans (hd.2 (i + 1))
    have hsub : (↑T : Set (Fin 2 → ℤ)) ⊆ {z : Fin 2 → ℤ | Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧
        (derivative Q).evalEval (z 0 : ℚ) (z 1 : ℚ) = 0} := fun z h_step_36618 => ⟨(hz z h_step_36618).2, h_step_29503 z h_step_36618⟩
    have h := (Set.encard_le_encard hsub).trans (common ℚ n Q (derivative Q) hm hi hd aux_sym_8036 hlt hcoeff)
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  simp only [not_forall] at h_step_29503
  obtain ⟨z, h_step_36618, h_step_18726⟩ := h_step_29503
  obtain ⟨K, _, _, t, y, aux_sym_3024⟩ := aux_sym_5167.AuxNs6785.AuxStruct209.aux_lem_1762 Q hi hpos
  obtain ⟨h_step_25907, ι, hι⟩ := branch K Q t y (z 0 : ℚ) (z 1 : ℚ) hm aux_sym_3024 (hz z h_step_36618).2 h_step_18726
  by_cases hg : 2 ≤ AuxNs3019.AuxNs6255.aux_sym_2928 ℚ K
  · refine of_finset_card_lem_21 h_step_35628 (le_trans ?_ (aux_le_lem_6754 hG n))
    have h_step_10179 := high n ℚ K Q t y h_step_25907 hg aux_sym_3024 hd hm.isPrimitive
    rw [Module.finrank_self] at h_step_10179
    have hsub : (fun z : Fin 2 → ℤ => ((z 0 : ℚ), (z 1 : ℚ))) '' ↑T ⊆ {p : ℚ × ℚ | Q.evalEval p.1 p.2 = 0} := by
      rintro _ ⟨z, h_step_36618, rfl⟩
      exact (hz z h_step_36618).2
    have hinj : Set.InjOn (fun z : Fin 2 → ℤ => ((z 0 : ℚ), (z 1 : ℚ))) ↑T := by
      intro a _ b _ hab
      simp only [Prod.mk.injEq, Int.cast_inj] at hab
      funext i
      fin_cases i
      · exact hab.1
      · exact hab.2
    have h := Set.encard_le_encard hsub
    rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h.trans h_step_10179
  have hV : ∀ j : ℕ, ∃ V : Submodule ℚ K, j ≤ Module.finrank ℚ V ∧ ∀ f ∈ V, laurentAlgHomDef_7 ι j f := by
    intro j
    obtain ⟨V, h1, h2⟩ := aux_sym_889 K Q t y (z 0 : ℚ) (z 1 : ℚ) ι hm aux_sym_3024 (hz z h_step_36618).2 h_step_18726 h_step_25907 hι j
    exact ⟨V, by omega, h2⟩
  have h_step_21725 := (aux_sym_3642 K ι h_step_25907 hV).elim
    (aux_sym_3043 fraction K Q t y (z 0 : ℚ) (z 1 : ℚ) ι n J T hm aux_sym_3024 h_step_25907 hd hι hz)
    (aux_sym_786 fraction K Q t y (z 0 : ℚ) (z 1 : ℚ) ι n J T hm aux_sym_3024 h_step_25907 hd hι hz)
  rcases h_step_21725 with hp | hu | hc
  · exact aux_lem_8730 h_step_35628 (polynomial _ J Q T aux_sym_5952 hm (of_poly_lem_206 hd (aux_lem_194 n)) hz hp) (aux_lem_194 n)
      (aux_le_lem_721 hG n)
  · exact Or.inl (exp_card_le_of_poly_lem (D := polyFinsetCardDef_17) of_finset_lem_56 hG aux_sym_6152 aux_sym_7676 aux_sym_5952 hm hi hd hz hu)
  · exact Or.inl (exp_card_le_of_poly_lem (D := polyFinsetCardDef_10) of_finset_lem_365 hG aux_sym_10178 aux_sym_5850 aux_sym_5952 hm hi hd hz hc)

end AuxNs6504

open AuxNs6504 in
theorem aux_lem_3651 (branch : AuxNs1528) (aux_sym_889 : AuxNs6340) (aux_sym_3642 : AuxNs4235)
    (fraction : AuxNs1659) (aux_sym_3043 : auxDef_13789) (aux_sym_786 : AuxNs1133) (common : AuxNs6631)
    (G G' : ℕ → ℕ) (hG : aux_sym_5167.V.aux_sym_7037.Lift G G') (high : AuxNs3019.AuxNs6255.numberFieldPolyFinrankDef_11 G)
    (aux_sym_6152 : AuxNs641 G polyFinsetCardDef_17) (aux_sym_10178 : AuxNs641 G polyFinsetCardDef_10) (polynomial : AuxNs5627 G)
    (aux_sym_7676 : AuxNs2073 G polyFinsetCardDef_17) (aux_sym_5850 : AuxNs2073 G polyFinsetCardDef_10) : AuxNs6504 G' := by
  intro n J P T aux_sym_5952 hP hd hz
  have h_step_35628 : (0 : ℝ) ≤ J := by linarith
  rcases T.eq_empty_or_nonempty with rfl | hT
  · left
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨Q, h_step_30683, hQi, hQP, hcard⟩ := aux_lem_6728 hP (fun z h_step_36618 => (hz z h_step_36618).2) hT
  have h_step_17269 : auxDef_682 Q n :=
    ⟨(natDegree_le_of_dvd hQP hP.ne_zero).trans hd.1, poly_coeff_le_lem_41 hQP hP.ne_zero hd.2⟩
  have h_step_28206 : auxDef_10876 Q J (T.filter fun z => Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0) := fun z h_step_36618 => by
    rw [Finset.mem_filter] at h_step_36618
    exact ⟨(hz z h_step_36618.1).1, h_step_36618.2⟩
  exact of_finset_card_lem_22 h_step_35628 (of_poly_finset_lem_9 branch aux_sym_889 aux_sym_3642 fraction aux_sym_3043 aux_sym_786 common hG.1 high
    aux_sym_6152 aux_sym_10178 polynomial aux_sym_7676 aux_sym_5850 aux_sym_5952 h_step_30683 hQi h_step_17269 h_step_28206) (Finset.filter_subset _ _)
    (hcard.trans (Nat.mul_le_mul_right _ hd.1)) (hG.le (aux_le_lem_9064 hG.1 n) (by norm_num))
    (hG.le (aux_le_lem_6353 hG.1 n) (by norm_num))

end AuxNs3019.AuxNs3895
