module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6821
open MvPolynomial

namespace IntermediateFieldDerivationNs6

theorem mvpoly_eq_zero_of_finset_lem_2 {k n : Type} [CommRing k] [DecidableEq n] {s : Finset n}
    (q : MvPolynomial s k) {i : n} (hi : i ∉ s) : pderiv i (rename Subtype.val q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    have hj : (j : n) ≠ i := fun h => hi (h ▸ j.2)
    simp [Derivation.leibniz, hp, pderiv_X_of_ne hj]

def aux_sym_9076 {k K n : Type} [CommRing k] [CommRing K] [Algebra k K] [DecidableEq n] (ξ : n → K) (l : n) :
    MvPolynomial n k →ₐ[k] Polynomial K :=
  aeval fun j => if j = l then Polynomial.X else Polynomial.C (ξ j)

theorem aeval_eval_eq_of_mvpoly_lem_18 {k K n : Type} [CommRing k] [CommRing K] [Algebra k K] [DecidableEq n] (ξ : n → K)
    (l : n) (f : MvPolynomial n k) : (aux_sym_9076 ξ l f).eval (ξ l) = aeval ξ f := by
  have h : ((Polynomial.aeval (ξ l)).restrictScalars k).comp (aux_sym_9076 (k := k) ξ l) = aeval ξ := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases hj : j = l
    · subst hj; simp [aux_sym_9076]
    · simp [aux_sym_9076, hj]
  simpa using congrArg (fun φ => φ f) h

theorem mvpoly_poly_eq_lem_27 {k K n : Type} [CommRing k] [CommRing K] [Algebra k K] [DecidableEq n] (ξ : n → K)
    (l : n) (f : MvPolynomial n k) :
    Polynomial.derivative (aux_sym_9076 ξ l f) = aux_sym_9076 ξ l (pderiv l f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [aux_sym_9076]
  | add p q hp hq => simp only [map_add, Polynomial.derivative_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul,
      map_mul]
    by_cases hj : j = l
    · subst hj; simp [aux_sym_9076, add_comm, mul_comm]
    · simp [aux_sym_9076, hj, pderiv_X_of_ne hj, mul_comm]

theorem mvpoly_aeval_ne_zero_of_finset_lem_4 {k K n : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
    [DecidableEq n] (ξ : n → K) (s : Finset n) {l : n} (hl : l ∉ s)
    (h : IsAlgebraic (Algebra.adjoin k (ξ '' (s : Set n))) (ξ l)) :
    ∃ F : MvPolynomial n k, aeval ξ F = 0 ∧ aeval ξ (pderiv l F) ≠ 0 ∧ ∀ i, i ∉ s → i ≠ l → pderiv i F = 0 := by
  set A := Algebra.adjoin k (ξ '' (s : Set n))
  obtain ⟨P, hP0, hP⟩ := h
  have hinj : Function.Injective (algebraMap A K) := Subtype.val_injective
  set Pm := P.map (algebraMap A K) with h_step_1237
  have h_step_440 : Pm ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hP0
  have aux_sym_5102 : Pm.IsRoot (ξ l) := by
    rw [Polynomial.IsRoot, h_step_1237, Polynomial.eval_map_algebraMap]; exact hP
  set r := Pm.rootMultiplicity (ξ l)
  have hr : 0 < r := (Polynomial.rootMultiplicity_pos h_step_440).2 aux_sym_5102
  set Q := Polynomial.derivative^[r - 1] P with h_step_49587
  have h_step_30683 : Q.map (algebraMap A K) = Polynomial.derivative^[r - 1] Pm := by
    rw [h_step_49587, h_step_1237, Polynomial.iterate_derivative_map]
  have h_step_28980 : (Q.map (algebraMap A K)).IsRoot (ξ l) := by
    rw [h_step_30683]; exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  have hQ' : ¬ (Polynomial.derivative (Q.map (algebraMap A K))).IsRoot (ξ l) := by
    intro h'
    have hlt : r < r := Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative h_step_440 fun m hm => by
      rcases hm.lt_or_eq with hm | hm
      · exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity hm
      · rw [h_step_30683, ← Function.iterate_succ_apply' Polynomial.derivative] at h'
        rwa [hm, show r = r - 1 + 1 by omega]
    exact lt_irrefl _ hlt
  have himage : ξ '' (s : Set n) = Set.range fun i : s => ξ i := by
    ext x; simp
  have hlift : ∀ a : A, ∃ q : MvPolynomial s k, aeval (fun i : s => ξ i) q = a := by
    intro a
    have ha : (a : K) ∈ Algebra.adjoin k (Set.range fun i : s => ξ i) := himage ▸ a.2
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨q, hq⟩ := ha
    exact ⟨q, hq⟩
  choose q hq using hlift
  let F : MvPolynomial n k :=
    ∑ i ∈ Finset.range (Q.natDegree + 1), rename Subtype.val (q (Q.coeff i)) * X l ^ i
  have h_step_55918 : ∀ p : MvPolynomial s k,
      aux_sym_9076 ξ l (rename Subtype.val p) = Polynomial.C (aeval (fun i : s => ξ i) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [aux_sym_9076]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      have hj : (j : n) ≠ l := fun h => hl (h ▸ j.2)
      simp only [map_mul, hp, rename_X, Polynomial.C_mul]
      simp [aux_sym_9076, hj]
  have hspec : aux_sym_9076 ξ l F = Q.map (algebraMap A K) := by
    conv_rhs => rw [(Q.map (algebraMap A K)).as_sum_range_C_mul_X_pow,
      Polynomial.natDegree_map_eq_of_injective hinj]
    simp only [F, map_sum, map_mul, map_pow, h_step_55918, hq, Polynomial.coeff_map]
    simp [aux_sym_9076]
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [← aeval_eval_eq_of_mvpoly_lem_18 ξ l F, hspec]; exact h_step_28980
  · rw [← aeval_eval_eq_of_mvpoly_lem_18 ξ l, ← mvpoly_poly_eq_lem_27, hspec]; exact hQ'
  · intro i hi aux_sym_5033
    simp only [F, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Derivation.leibniz, mvpoly_eq_zero_of_finset_lem_2 _ hi]
    simp [Derivation.leibniz_pow, pderiv_X_of_ne (Ne.symm aux_sym_5033)]

end IntermediateFieldDerivationNs6

open IntermediateFieldDerivationNs6 in
theorem aeval_sum_eq_zero_of_intermediate_field_lem {k K M : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Field M] [Algebra k M]
    {n : Type} [Fintype n] [DecidableEq n] {ξ : n → K} (hξ : IntermediateField.adjoin k (Set.range ξ) = ⊤)
    (κ : K →ₐ[k] M) (c : n → MvPolynomial n k) (hc : ∀ D : Derivation k K K, ∑ l, aeval ξ (c l) * D (ξ l) = 0)
    (Y : n → M)
    (hY : ∀ f : MvPolynomial n k, aeval ξ f = 0 → ∑ l, aeval (fun j => κ (ξ j)) (pderiv l f) * Y l = 0) :
    ∑ l, aeval (fun j => κ (ξ j)) (c l) * Y l = 0 := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨s, h_step_48857, h_step_45947⟩ := Finset.exists_max_image
    (Finset.univ.filter fun s : Finset n => AlgebraicIndepOn k ξ (s : Set n)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Finset.coe_empty]; exact algebraicIndependent_empty_type⟩⟩
  have hs : AlgebraicIndepOn k ξ (s : Set n) := (Finset.mem_filter.1 h_step_48857).2
  have halg : ∀ l ∉ s, IsAlgebraic (Algebra.adjoin k (ξ '' (s : Set n))) (ξ l) := by
    intro l hl
    by_contra aux_sym_6778
    have h_step_35346 : AlgebraicIndepOn k ξ (insert l (s : Set n)) :=
      (AlgebraicIndepOn.insert_iff (by simpa using hl)).2 ⟨hs, aux_sym_6778⟩
    have hle := h_step_45947 (insert l s) (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [Finset.coe_insert]⟩)
    rw [Finset.card_insert_of_notMem hl] at hle
    omega
  choose b hb using fun j : s =>
    IntermediateFieldDerivationNs38.derivation_eq_lem (C := K) (K := K) (y := fun i : s => ξ i) hs
      fun i : s => if i = j then (1 : K) else 0
  have hκ : ∀ p : MvPolynomial n k, aeval (fun j => κ (ξ j)) p = κ (aeval ξ p) := fun p => by
    induction p using MvPolynomial.induction_on <;> simp_all
  set Z : n → M := fun i => Y i - ∑ j : s, κ (b j (ξ i)) * Y j with h_step_28647
  have aux_sym_5944 : ∀ f : MvPolynomial n k, aeval ξ f = 0 → ∑ i, κ (aeval ξ (pderiv i f)) * Z i = 0 := by
    intro f hf
    have h1 : ∑ i, κ (aeval ξ (pderiv i f)) * Y i = 0 := by simpa [hκ] using hY f hf
    have h2 : ∀ j : s, ∑ i, κ (aeval ξ (pderiv i f)) * κ (b j (ξ i)) = 0 := by
      intro j
      have hd := IntermediateFieldDerivationNs38.aeval_lem (b j) ξ f
      rw [hf, map_zero] at hd
      have hd' : ∑ i, aeval ξ (pderiv i f) * b j (ξ i) = 0 := by simpa [smul_eq_mul] using hd.symm
      calc ∑ i, κ (aeval ξ (pderiv i f)) * κ (b j (ξ i))
          = κ (∑ i, aeval ξ (pderiv i f) * b j (ξ i)) := by simp [map_sum, map_mul]
        _ = 0 := by rw [hd', map_zero]
    calc ∑ i, κ (aeval ξ (pderiv i f)) * Z i
        = ∑ i, κ (aeval ξ (pderiv i f)) * Y i -
            ∑ j : s, (∑ i, κ (aeval ξ (pderiv i f)) * κ (b j (ξ i))) * Y j := by
          simp only [Z, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          congr 1
          exact Finset.sum_comm
      _ = 0 := by simp [h1, h2]
  have h_step_44884 : ∀ i : s, Z i = 0 := by
    intro i
    simp [Z, hb]
  have h_step_40506 : ∀ l, Z l = 0 := by
    intro l
    by_cases hl : l ∈ s
    · exact h_step_44884 ⟨l, hl⟩
    obtain ⟨F, hF, h_step_53365, hFi⟩ := mvpoly_aeval_ne_zero_of_finset_lem_4 (k := k) ξ s hl (halg l hl)
    have h := aux_sym_5944 F hF
    rw [Fintype.sum_eq_single l] at h
    · exact (mul_eq_zero.1 h).resolve_left (by simpa using h_step_53365)
    · intro i hi
      by_cases his : i ∈ s
      · rw [(h_step_44884 ⟨i, his⟩ : Z i = 0), mul_zero]
      · rw [hFi i his hi, map_zero, map_zero, zero_mul]
  have h_step_5914 : ∀ l, Y l = ∑ j : s, κ (b j (ξ l)) * Y j := fun l => sub_eq_zero.1 (h_step_40506 l)
  have hsum : ∑ l, aeval (fun j => κ (ξ j)) (c l) * Y l =
      ∑ l, κ (aeval ξ (c l)) * ∑ j : s, κ (b j (ξ l)) * Y j :=
    Finset.sum_congr rfl fun l _ => by rw [hκ, ← h_step_5914 l]
  rw [hsum]
  simp only [Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [hc (b j), map_zero, zero_mul]

end AuxNs3019.AuxNs3294.AuxNs6821
