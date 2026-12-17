module
public import Proofs.MvPolynomial.MvpolyPolyMatrix67

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

private def coeffSumDef_13 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_eq_of_mvpoly_lem_47 {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : coeffSumDef_13 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [MvPolynomial.notMem_support_iff.mp ha]

private theorem aux_le_lem_10104 {σ : Type} (P Q : MvPolynomial σ ℤ) : coeffSumDef_13 (P + Q) ≤ coeffSumDef_13 P + coeffSumDef_13 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_47 (P + Q) support_add, coeff_sum_eq_of_mvpoly_lem_47 P Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_47 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem aux_le_lem_7747 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : coeffSumDef_13 (monomial m c) ≤ c.natAbs := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_47 _ support_monomial_subset]
  simp [coeff_monomial]

private theorem le_of_mvpoly_lem_139 {σ : Type} (P Q : MvPolynomial σ ℤ) : coeffSumDef_13 (P * Q) ≤ coeffSumDef_13 P * coeffSumDef_13 Q := by
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  have aux_sym_6647 : coeffSumDef_13 (0 : MvPolynomial σ ℤ) = 0 := by simp [coeffSumDef_13]
  rw [hPQ]
  calc _ ≤ ∑ a ∈ P.support, coeffSumDef_13 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        Finset.le_sum_of_subadditive coeffSumDef_13 aux_sym_6647.le aux_le_lem_10104 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (Finset.le_sum_of_subadditive coeffSumDef_13 aux_sym_6647.le aux_le_lem_10104 _ _).trans
          (Finset.sum_le_sum fun b _ => (aux_le_lem_7747 _ _).trans (Int.natAbs_mul _ _).le)
    _ = coeffSumDef_13 P * coeffSumDef_13 Q := by rw [coeffSumDef_13, coeffSumDef_13, Finset.sum_mul_sum]

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem of_mvpoly_poly_lem_7 {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : AuxNs4315 g q) : AuxNs4315 g' q :=
  ⟨hq.1.trans h, fun k => aux_sym_6714 h (hq.2 k)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {g g' : ℕ} (h : g ≤ g') {x : K}
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

private theorem aux_lem_8754 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) :
    aux_sym_388 (g + g') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (le_of_mvpoly_lem_139 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem mvpoly_lem_66 {σ : Type} {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : aux_sym_388 g (C m : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C m).le.trans (Nat.zero_le _), ?_⟩
  change coeffSumDef_13 (C m : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [coeff_sum_eq_of_mvpoly_lem_47 _ (s := {0}) (by rw [C_apply]; exact support_monomial_subset), Finset.sum_singleton,
    coeff_zero_C]
  exact hm

private theorem poly_lem_150 {σ : Type} {n : ℕ} (hn : 1 ≤ n) {c : MvPolynomial σ ℤ} (hc : aux_sym_388 n c) :
    AuxNs4315 n (Polynomial.X - Polynomial.C c) := by
  refine ⟨by rw [Polynomial.natDegree_X_sub_C]; exact hn, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa [aux_sym_388] using hc
  · simpa using mvpoly_lem_66 (σ := σ) (g := n) (m := 1) (by simp [Nat.one_le_two_pow])
  · have h0 : (Polynomial.X - Polynomial.C c : Polynomial (MvPolynomial σ ℤ)).coeff (k + 1 + 1) = 0 := by
      simp [Polynomial.coeff_X]
    rw [h0]
    simpa using mvpoly_lem_66 (σ := σ) (g := n) (m := 0) (by simp)

private theorem mvpoly_poly_eq_zero_lem_25 (hM : AuxNs3550) (hC : mvpolyMatrixCardDef_7) {τ K : Type} [Field K] (y : τ → K)
    (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ)) (α β : K) (hV : V.Monic) (hW : W.Monic) (h_step_13759 : AuxNs4315 n V)
    (h_step_39649 : AuxNs4315 n W) (hα : V.eval₂ (aeval y).toRingHom α = 0) (hβ : W.eval₂ (aeval y).toRingHom β = 0) :
    (∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ AuxNs4315 ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α + β) = 0) ∧
    ∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ AuxNs4315 ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α * β) = 0 := by
  obtain ⟨N, S, P, hN, hSP, hS, hP⟩ := hM y n V W α β hV hW h_step_13759 h_step_39649 hα hβ
  have hle : (Fintype.card (Fin N) + 2 * n + 1) ^ 2 ≤ (n ^ 2 + 2 * n + 1) ^ 2 := by
    rw [Fintype.card_fin]; exact Nat.pow_le_pow_left (by omega) 2
  exact ⟨⟨S.charpoly, S.charpoly_monic, of_mvpoly_poly_lem_7 hle (hC S (2 * n) fun i j => (hSP i j).1), hS⟩,
    ⟨P.charpoly, P.charpoly_monic, of_mvpoly_poly_lem_7 hle (hC P (2 * n) fun i j => (hSP i j).2), hP⟩⟩

private theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

private theorem aux_le_lem_8254 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans ((Nat.le_add_right _ 2).trans (aux_sym_5016 hG _))

private theorem aux_lem_13978 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {m x : ℕ} (hm : m ≤ x) (hx : 2 ≤ x) :
    (m ^ 2 + 2 * m + 1) ^ 2 ≤ G x := by
  have h1 : (m ^ 2 + 2 * m + 1) ^ 2 = (m + 1) ^ 4 := by ring
  rw [h1]
  exact ((Nat.pow_le_pow_left (by omega : m + 1 ≤ x + 2) 4).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 x)

theorem aux_lem_11516 : auxDef_6370 := by
  intro h_step_46907 h_step_44060 hC hM aux_sym_6973 G G' hL E g a b ha hb
  have hG := hL.1
  set n0 := g * g + 1 with aux_sym_1930
  set n1 := (n0 ^ 2 + 2 * n0 + 1) ^ 2 with hn1
  set aux_sym_6544 := (n1 ^ 2 + 2 * n1 + 1) ^ 2 with hn2
  have h_step_33895 : n0 ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    calc n0 ≤ (g + 2) ^ 2 := by rw [aux_sym_1930]; nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_16061 : n1 ≤ G (G g) := aux_lem_13978 hG h_step_33895 (by have := aux_sym_5016 hG g; omega)
  have h_step_38222 : aux_sym_6544 ≤ G (G (G g)) := aux_lem_13978 hG h_step_16061 (by have := aux_sym_5016 hG (G g); omega)
  have h_step_41943 : (aux_sym_6544 + 2) ^ 2 ≤ G' g := by
    have h4 : (aux_sym_6544 + 2) ^ 2 ≤ G (G (G (G g))) := by
      have h3 := aux_sym_5016 hG (G (G g))
      exact ((Nat.pow_le_pow_left (by omega : aux_sym_6544 + 2 ≤ G (G (G g)) + 2) 2).trans
        (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 _)
    have h_step_46925 : G (G (G (G g))) ≤ G^[99] g := by
      rw [show 99 = 95 + 4 from rfl, Function.iterate_add_apply]
      exact aux_le_lem_8254 hG 95 _
    exact h4.trans (h_step_46925.trans (hL.2 g))
  have hg0 : 2 * g ≤ n0 := by rw [aux_sym_1930]; nlinarith
  have aux_sym_3145 : n0 ≤ n1 := by rw [hn1]; nlinarith
  have h12 : n1 ≤ aux_sym_6544 := by rw [hn2]; nlinarith
  have hT : aux_sym_6544 ≤ (aux_sym_6544 + 2) ^ 2 := by nlinarith
  have h_step_8021 : 1 ≤ n0 := by omega
  obtain ⟨hia, hy, hm⟩ := h_step_46907 E.y g a
  replace hia := hia ha
  refine ⟨?_, ?_, aux_sym_10705 (by omega) hia.1, aux_sym_10705 (by omega) hia.2,
    fun i => aux_sym_10705 (by omega) (hy i), fun m hm' => aux_sym_10705 (by omega) (hm m hm')⟩
  all_goals
    obtain ⟨aux_sym_741, h_step_55606, hca, h_step_47580, h_step_42474, h_step_15805, h_step_5873⟩ := h_step_44060 E g a ha
    obtain ⟨aux_sym_3044, aux_sym_1473, hcb, h_step_42867, h_step_39649, h_step_12459, h_step_35493⟩ := h_step_44060 E g b hb
    have h_step_34620 : AuxNs4315 n0 h_step_55606 := of_mvpoly_poly_lem_7 (by omega) h_step_15805
    have h_step_36197 : AuxNs4315 n0 aux_sym_1473 := of_mvpoly_poly_lem_7 (by omega) h_step_12459
    have hc : aux_sym_388 aux_sym_6544 (aux_sym_741 * aux_sym_3044) := aux_sym_6714 (by omega) (aux_lem_8754 hca hcb)
    have hc0 : aeval E.y (aux_sym_741 * aux_sym_3044) ≠ 0 := by rw [map_mul]; exact mul_ne_zero h_step_47580 h_step_42867
  ·
    have aux_sym_5102 : ∀ c : MvPolynomial E.τ ℤ, (Polynomial.X - Polynomial.C c).eval₂ (aeval E.y).toRingHom
        (aeval E.y c) = 0 := fun c => by simp
    obtain ⟨-, aux_sym_4540, aux_sym_8118, h_step_37118, h_step_41762⟩ := mvpoly_poly_eq_zero_lem_25 hM hC E.y n0 h_step_55606 _ _ _ h_step_42474 (Polynomial.monic_X_sub_C aux_sym_3044)
      h_step_34620 (poly_lem_150 h_step_8021 (aux_sym_6714 (by omega) hcb)) h_step_5873 (aux_sym_5102 aux_sym_3044)
    obtain ⟨-, aux_sym_9513, aux_sym_3777, h_step_12545, h_step_29139⟩ := mvpoly_poly_eq_zero_lem_25 hM hC E.y n0 aux_sym_1473 _ _ _ h_step_39649 (Polynomial.monic_X_sub_C aux_sym_741)
      h_step_36197 (poly_lem_150 h_step_8021 (aux_sym_6714 (by omega) hca)) h_step_35493 (aux_sym_5102 aux_sym_741)
    obtain ⟨⟨U, hU, h_step_35108, h_step_28804⟩, -⟩ := mvpoly_poly_eq_zero_lem_25 hM hC E.y n1 aux_sym_4540 aux_sym_9513 _ _ aux_sym_8118 aux_sym_3777 h_step_37118 h_step_12545 h_step_41762 h_step_29139
    refine aux_sym_10705 h_step_41943 (aux_sym_6973 E.y aux_sym_6544 (aux_sym_741 * aux_sym_3044) U (a + b) hc hc0 hU h_step_35108 ?_)
    rw [← h_step_28804, map_mul]; ring_nf
  ·
    obtain ⟨-, U, hU, h_step_35108, h_step_28804⟩ := mvpoly_poly_eq_zero_lem_25 hM hC E.y n0 h_step_55606 aux_sym_1473 _ _ h_step_42474 h_step_39649 h_step_34620 h_step_36197 h_step_5873 h_step_35493
    refine aux_sym_10705 h_step_41943 (aux_sym_6973 E.y aux_sym_6544 (aux_sym_741 * aux_sym_3044) U (a * b) hc hc0 hU (of_mvpoly_poly_lem_7 h12 h_step_35108) ?_)
    rw [← h_step_28804, map_mul]; ring_nf

end aux_sym_5167.V.aux_sym_7037.AuxNs32
