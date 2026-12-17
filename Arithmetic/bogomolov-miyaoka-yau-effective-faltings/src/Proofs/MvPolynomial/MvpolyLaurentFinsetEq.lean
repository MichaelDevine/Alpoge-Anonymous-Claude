import Proofs.General.AuxLemmas707
import Proofs.General.AuxLeLemmas59

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_7037
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.MvpolyLaurentNs5
open AuxNs204
open HahnSeries (single)

variable {g : ℕ}

section Bounded

variable {σ τ : Type}

private theorem coeff_sum_eq_of_mvpoly_lem_39 {P : MvPolynomial σ ℤ} {T : Finset (σ →₀ ℕ)} (hT : P.support ⊆ T) :
    ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ T, (P.coeff a).natAbs :=
  Finset.sum_subset hT fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

private theorem coeff_sum_le_of_mvpoly_lem_16 (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_39 (T := P.support ∪ Q.support) (support_sub σ P Q),
    coeff_sum_eq_of_mvpoly_lem_39 (T := P.support ∪ Q.support) Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_39 (T := P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [coeff_sub]; exact Int.natAbs_sub_le _ _

private theorem coeff_sum_le_lem_12 (d : σ →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (monomial d c).support, ((monomial d c).coeff a).natAbs ≤ c.natAbs := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_39 (support_monomial_subset), Finset.sum_singleton]
  simp

private theorem coeff_sum_eq_of_mvpoly_lem_54 (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  rw [support_mul_X, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => by simp only [addRightEmbedding_apply, coeff_mul_X]

theorem aux_sym_6714 {s s' : ℕ} (h : s ≤ s') {P : MvPolynomial σ ℤ} (hP : aux_sym_388 s P) : aux_sym_388 s' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem mvpoly_lem_83 (s : ℕ) : aux_sym_388 s (0 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp

theorem mvpoly_lem_226 {s : ℕ} (hs : 1 ≤ s) (i : σ) : aux_sym_388 s (X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X]; exact hs, ?_⟩
  refine (coeff_sum_le_lem_12 (Finsupp.single i 1) 1).trans ?_
  simpa using Nat.one_le_two_pow

theorem aux_sym_10023 {f : σ → τ} (hf : Function.Injective f) {s : ℕ} {P : MvPolynomial σ ℤ}
    (hP : aux_sym_388 s P) : aux_sym_388 s (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun a _ => ?_) hP.2
  rw [coeff_rename_mapDomain f hf]

private theorem aux_lem_27481 {s : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 s P) (hQ : aux_sym_388 s Q) :
    aux_sym_388 (s + 1) (P - Q) := by
  refine ⟨(totalDegree_sub P Q).trans (max_le (hP.1.trans (Nat.le_succ s)) (hQ.1.trans (Nat.le_succ s))), ?_⟩
  refine (coeff_sum_le_of_mvpoly_lem_16 P Q).trans ?_
  have := hP.2
  have := hQ.2
  rw [pow_succ]
  omega

private theorem aux_sym_413 (s : ℕ) : aux_sym_388 s (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, C_apply]
  refine (coeff_sum_le_lem_12 0 1).trans ?_
  simpa using Nat.one_le_two_pow

theorem of_mvpoly_lem_418 {s : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 s P) (i : σ) :
    aux_sym_388 (s + 2) (P * X i - 1) := by
  have h : aux_sym_388 (s + 1) (P * X i) := by
    refine ⟨(totalDegree_mul P (X i)).trans ?_, ?_⟩
    · have := hP.1
      rw [totalDegree_X]; omega
    · rw [coeff_sum_eq_of_mvpoly_lem_54]; exact hP.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s))
  exact aux_lem_27481 h (aux_sym_413 _)

theorem of_mvpoly_lem_142 {s : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 s P) (i : σ) :
    aux_sym_388 (s + 2) (X i - P) :=
  aux_lem_27481 (mvpoly_lem_226 (s := s + 1) (by omega) i) (aux_sym_6714 (Nat.le_succ s) hP)

theorem mvpoly_lem_216 {s n : ℕ} (hn : n ≤ 2 ^ s) (i : σ) :
    aux_sym_388 (s + 2) ((n : MvPolynomial σ ℤ) * X i - 1) := by
  have hC : aux_sym_388 s (C (n : ℤ) : MvPolynomial σ ℤ) := by
    refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
    rw [C_apply]
    exact (coeff_sum_le_lem_12 0 (n : ℤ)).trans (by simpa using hn)
  have e : (n : MvPolynomial σ ℤ) = C (n : ℤ) := (map_natCast C n).symm
  rw [e]
  exact of_mvpoly_lem_418 hC i

theorem mvpoly_aeval_iff_of_card_lem {T V : Type} [Fintype T] {n s : ℕ} (hT : Fintype.card T ≤ n)
    (E : T → MvPolynomial V ℤ) (hE : ∀ j, aux_sym_388 s (E j)) : ∃ P : Fin n → MvPolynomial V ℤ,
      (∀ i, aux_sym_388 s (P i)) ∧ ∀ (R : Type) [CommRing R] (v : V → R),
        (∀ i, aeval v (P i) = 0) ↔ ∀ j, aeval v (E j) = 0 := by
  classical
  let e := Fintype.equivFin T
  refine ⟨fun i => if h : (i : ℕ) < Fintype.card T then E (e.symm ⟨i, h⟩) else 0, fun i => ?_,
    fun R _ v => ⟨fun h j => ?_, fun h i => ?_⟩⟩
  · dsimp only
    split_ifs
    · exact hE _
    · exact mvpoly_lem_83 s
  · have := h ⟨e j, (e j).2.trans_le hT⟩
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
    exact this
  · dsimp only
    split_ifs
    · exact h _
    · simp

theorem card_le_lem_111 {N : ℕ} (co : Fin N → ℕ × ℤ) (aux_sym_8282 : Function.Injective co)
    (hrange : Set.range co = aux_sym_8337 g) :
    Fintype.card (Fin 3 ⊕ Fin (2 * g) ⊕ Fin (2 * g) ⊕ Fin N) ≤ aux_decl_751 g := by
  classical
  have hN : N = (aux_sym_8337 g).card := by
    have h_step_5657 : Finset.univ.image co = aux_sym_8337 g := by
      apply Finset.coe_injective
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hrange]
    rw [← h_step_5657, Finset.card_image_of_injective _ aux_sym_8282, Finset.card_univ, Fintype.card_fin]
  have aux_sym_903 : (aux_sym_8337 g).card = (4 * g + 2) * ((4 * g + 2) ^ 2 + 1 + 2 * g) := by
    rw [aux_sym_8337, Finset.card_product, Finset.card_range, Int.card_Icc]
    rw [show ((4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ))) = (((4 * g + 2) ^ 2 + 1 + 2 * g : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  simp only [Fintype.card_sum, Fintype.card_fin]
  rw [hN, aux_sym_903]
  set x := 4 * g + 2 with hx
  have hx2 : 2 ≤ x := by omega
  have hg : 2 * g ≤ x := by omega
  have h1 : x ^ 2 + 1 + 2 * g ≤ x ^ 2 + x := by omega
  have h3 : 1 ≤ x ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h4 : x ≤ x ^ 3 := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h5 : x ^ 2 ≤ x ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have aux_sym_10106 : 4 ≤ x ^ 2 := by nlinarith
  have h7 : 4 * x ^ 3 ≤ x ^ 8 := by
    calc 4 * x ^ 3 ≤ x ^ 2 * x ^ 3 := Nat.mul_le_mul_right _ aux_sym_10106
      _ = x ^ 5 := by ring
      _ ≤ x ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hmul : x * (x ^ 2 + 1 + 2 * g) ≤ x ^ 3 + x ^ 2 := by
    calc x * (x ^ 2 + 1 + 2 * g) ≤ x * (x ^ 2 + x) := Nat.mul_le_mul_left _ h1
      _ = x ^ 3 + x ^ 2 := by ring
  have h_step_21241 := AuxNs5327.aux_le_lem_7877 g (k := 2) le_rfl
  have h_step_256 := AuxNs5327.aux_lt_lem_512 (g := g) (k := 2) (by omega)
  rw [← hx] at h_step_21241
  omega

end Bounded

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.MvpolyLaurentNs5
