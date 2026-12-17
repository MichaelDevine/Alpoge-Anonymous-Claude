import Proofs.NumberField.NumberFieldMvpolySubfield
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.NumberField.NumberFieldMvpolyLog6

noncomputable section
namespace aux_sym_5167.AuxNs5494
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.AuxNs890.aux_sym_7242 (aux_sym_6714 aux_sym_10705)

private theorem aux_lem_8754 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) :
    aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem mvpoly_lem_66 {σ : Type} {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : aux_sym_388 g (C m : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ g g 0 0).2.2.2.1 m hm

private theorem of_mvpoly_poly_lem_7 {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : AuxNs4315 g q) : AuxNs4315 g' q :=
  ⟨hq.1.trans h, fun k => aux_sym_6714 h (hq.2 k)⟩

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

private theorem mvpoly_poly_eq_zero_lem_25 (hM : AuxNs32.AuxNs3550) (hC : AuxNs32.mvpolyMatrixCardDef_7) {τ K : Type} [Field K]
    (y : τ → K) (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ)) (α β : K) (hV : V.Monic) (hW : W.Monic)
    (h_step_13759 : AuxNs4315 n V) (h_step_39649 : AuxNs4315 n W) (hα : V.eval₂ (aeval y).toRingHom α = 0)
    (hβ : W.eval₂ (aeval y).toRingHom β = 0) :
    (∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ AuxNs4315 ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α + β) = 0) ∧
    ∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ AuxNs4315 ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α * β) = 0 := by
  obtain ⟨N, S, P, hN, hSP, hS, hP⟩ := hM y n V W α β hV hW h_step_13759 h_step_39649 hα hβ
  have hle : (Fintype.card (Fin N) + 2 * n + 1) ^ 2 ≤ (n ^ 2 + 2 * n + 1) ^ 2 := by
    rw [Fintype.card_fin]; exact Nat.pow_le_pow_left (by omega) 2
  exact ⟨⟨S.charpoly, S.charpoly_monic, of_mvpoly_poly_lem_7 hle (hC S (2 * n) fun i j => (hSP i j).1), hS⟩,
    ⟨P.charpoly, P.charpoly_monic, of_mvpoly_poly_lem_7 hle (hC P (2 * n) fun i j => (hSP i j).2), hP⟩⟩

private theorem aux_le_lem_1882 {B k x : ℕ} (hB : 2 ≤ B) (h : x ≤ B ^ k) : x + 1 ≤ B ^ (k + 1) := by
  have h1 : 1 ≤ B ^ k := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  nlinarith

private theorem aux_le_lem_10577 {B k k' m : ℕ} (hB : 2 ≤ B) (hm : m + 1 ≤ B ^ k) (hk : 4 * k + 1 ≤ k') :
    (m ^ 2 + 2 * m + 1) ^ 2 + 1 ≤ B ^ k' := by
  have e : (m ^ 2 + 2 * m + 1) ^ 2 = (m + 1) ^ 4 := by ring
  rw [e]
  have h4 : (m + 1) ^ 4 ≤ B ^ (4 * k) := by rw [pow_mul']; exact Nat.pow_le_pow_left hm 4
  exact (aux_le_lem_1882 hB h4).trans (Nat.pow_le_pow_right (by omega) hk)

private theorem aux_sym_2227 {g n0 n1 aux_sym_6544 : ℕ} (h0 : n0 = g * g + 1) (h1 : n1 = (n0 ^ 2 + 2 * n0 + 1) ^ 2)
    (h2 : aux_sym_6544 = (n1 ^ 2 + 2 * n1 + 1) ^ 2) :
    1 ≤ n0 ∧ 2 * g ≤ n0 ∧ g + 1 ≤ n0 ∧ n0 ≤ n1 ∧ n1 ≤ aux_sym_6544 ∧ aux_sym_6544 ≤ (aux_sym_6544 + 2) ^ 2 ∧ (aux_sym_6544 + 2) ^ 2 ≤ (g + 2) ^ 200 := by
  have hB : 2 ≤ g + 2 := by omega
  have s0 : n0 + 1 ≤ (g + 2) ^ 2 := by rw [h0]; nlinarith
  have s1 : n1 + 1 ≤ (g + 2) ^ 9 := by rw [h1]; exact aux_le_lem_10577 hB s0 (by norm_num)
  have s2 : aux_sym_6544 + 1 ≤ (g + 2) ^ 37 := by rw [h2]; exact aux_le_lem_10577 hB s1 (by norm_num)
  have aux_sym_7098 : aux_sym_6544 + 2 ≤ (g + 2) ^ 38 := by have := aux_le_lem_1882 hB s2; omega
  refine ⟨by omega, by rw [h0]; nlinarith, by rw [h0]; nlinarith, ?_, ?_,
    (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by norm_num) _), ?_⟩
  · rw [h1, show (n0 ^ 2 + 2 * n0 + 1) ^ 2 = (n0 + 1) ^ 4 by ring]
    exact (Nat.le_succ n0).trans (Nat.le_self_pow (by norm_num) _)
  · rw [h2, show (n1 ^ 2 + 2 * n1 + 1) ^ 2 = (n1 + 1) ^ 4 by ring]
    exact (Nat.le_succ n1).trans (Nat.le_self_pow (by norm_num) _)
  · calc (aux_sym_6544 + 2) ^ 2 ≤ ((g + 2) ^ 38) ^ 2 := Nat.pow_le_pow_left aux_sym_7098 2
      _ = (g + 2) ^ 76 := by rw [← pow_mul]
      _ ≤ (g + 2) ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem aux_lem_22077 : AuxNs5494.auxDef_5645 := by
  intro h_step_46907 h_step_44060 hC hM aux_sym_6973 E g a b ha hb
  beta_reduce
  set n0 := g * g + 1 with aux_sym_1930
  set n1 := (n0 ^ 2 + 2 * n0 + 1) ^ 2 with hn1
  set aux_sym_6544 := (n1 ^ 2 + 2 * n1 + 1) ^ 2 with hn2
  obtain ⟨h_step_8021, hg0, hg1, aux_sym_3145, h12, hT, h_step_41943⟩ := aux_sym_2227 aux_sym_1930 hn1 hn2
  generalize (g + 2) ^ 200 = top at h_step_41943 ⊢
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

end aux_sym_5167.AuxNs5494
