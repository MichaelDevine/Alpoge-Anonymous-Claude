import Mathlib
import Proofs.MvPolynomial.MvpolyPolyLinIndep3
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq6
import Proofs.Matrix.MatrixDetSubmodule4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.E.AuxNs797

open MvPolynomial aux_sym_8266.G

noncomputable section

theorem card_sum_ne_zero_lem {ι J : Type} [Fintype J] (h : ℕ) (Ψ : J → ι →₀ ℤ) (k₀ : J)
    (hn : ∀ k, sumDef_88 (Ψ k) ≤ 2 ^ h)
    (hex : ∃ v : J → ℚ, v k₀ ≠ 0 ∧ ∀ x : ι, ∑ k, v k * (Ψ k x : ℚ) = 0) :
    ∃ w : J → ℤ, w k₀ ≠ 0 ∧ (∀ k, |w k| ≤ 2 ^ (Fintype.card J * (2 * h + Fintype.card J))) ∧
      ∀ x : ι, ∑ k, w k * Ψ k x = 0 := by
  classical
  let e := Fintype.equivFin J
  obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := hex
  obtain ⟨w, hw0, hwb, hw⟩ := aux_sym_8266.G.aux_lem_13193 ι (Fintype.card J) h (fun i => Ψ (e.symm i)) (e k₀)
    (fun i => hn _) ⟨fun i => v (e.symm i), by simpa using aux_sym_10642, fun x => by
      show ∑ i, v (e.symm i) * (Ψ (e.symm i) x : ℚ) = 0
      rw [Equiv.sum_comp e.symm (fun k => v k * (Ψ k x : ℚ))]; exact aux_sym_6589 x⟩
  refine ⟨fun k => w (e k), hw0, fun k => hwb _, fun x => ?_⟩
  have h2 := Equiv.sum_comp e (fun i => w i * Ψ (e.symm i) x)
  simp only [Equiv.symm_apply_apply] at h2
  rw [h2]; exact hw x

def mvpolyPolyFinsetDef_4 {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    ((_ : ℕ) × (Fin n →₀ ℕ)) →₀ ℤ :=
  Finsupp.onFinset ((Finset.range T).sigma fun i => (P.coeff i).support)
    (fun x => if x.1 < T then (P.coeff x.1).coeff x.2 else 0) (by
      intro x hx
      rw [Finset.mem_sigma, Finset.mem_range]
      split_ifs at hx with h
      · exact ⟨h, mem_support_iff.mpr hx⟩
      · exact absurd rfl hx)

theorem coeff_lt_of_mvpoly_poly_lem {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ))
    (x : (_ : ℕ) × (Fin n →₀ ℕ)) :
    mvpolyPolyFinsetDef_4 T P x = if x.1 < T then (P.coeff x.1).coeff x.2 else 0 := by
  unfold mvpolyPolyFinsetDef_4; rw [Finsupp.onFinset_apply]

theorem finset_coeff_le_of_mvpoly_lem_2 {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    sumDef_88 (mvpolyPolyFinsetDef_4 T P) ≤ ∑ i ∈ Finset.range T, aux_sym_1060 (P.coeff i) := by
  classical
  unfold sumDef_88 aux_sym_1060
  calc ∑ x ∈ (mvpolyPolyFinsetDef_4 T P).support, ((mvpolyPolyFinsetDef_4 T P) x).natAbs
      ≤ ∑ x ∈ (Finset.range T).sigma (fun i => (P.coeff i).support), ((mvpolyPolyFinsetDef_4 T P) x).natAbs :=
        Finset.sum_le_sum_of_subset (by unfold mvpolyPolyFinsetDef_4; exact Finsupp.support_onFinset_subset)
    _ = ∑ i ∈ Finset.range T, ∑ c ∈ (P.coeff i).support, ((P.coeff i).coeff c).natAbs := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro c _
        rw [coeff_lt_of_mvpoly_poly_lem, if_pos (Finset.mem_range.mp hi)]

theorem aux_eq_zero_lem_251 {n : ℕ} : aux_sym_1060 (0 : MvPolynomial (Fin n) ℤ) = 0 := by simp [aux_sym_1060]

theorem finset_coeff_le_of_mvpoly_lem {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    ∑ i ∈ Finset.range T, aux_sym_1060 (P.coeff i) ≤ ∑ i ∈ P.support, aux_sym_1060 (P.coeff i) := by
  classical
  calc ∑ i ∈ Finset.range T, aux_sym_1060 (P.coeff i)
      ≤ ∑ i ∈ Finset.range T ∪ P.support, aux_sym_1060 (P.coeff i) :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ i ∈ P.support, aux_sym_1060 (P.coeff i) := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro x _ hx
        rw [Polynomial.notMem_support_iff.mp hx, aux_eq_zero_lem_251]

theorem poly_le_of_mvpoly_lem_21 {n : ℕ} (T : ℕ) (p : MvPolynomial (Fin n) ℤ) :
    sumDef_88 (mvpolyPolyFinsetDef_4 T (Polynomial.C p)) ≤ aux_sym_1060 p := by
  refine le_trans (finset_coeff_le_of_mvpoly_lem_2 T _) (le_trans (finset_coeff_le_of_mvpoly_lem T _) ?_)
  refine le_trans (Finset.sum_le_sum_of_subset (Polynomial.support_C_subset p)) ?_
  simp

theorem poly_coeff_le_of_mvpoly_lem_14 {n : ℕ} (T i' : ℕ) (s : Fin n →₀ ℕ)
    (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    sumDef_88 (mvpolyPolyFinsetDef_4 T (Polynomial.monomial i' (monomial s 1) * P)) ≤
      ∑ k ∈ P.support, aux_sym_1060 (P.coeff k) := by
  refine le_trans (finset_coeff_le_of_mvpoly_lem_2 T _) ?_
  have h_step_12338 : ∀ i, aux_sym_1060 ((Polynomial.monomial i' (monomial s 1) * P).coeff i) ≤
      if i' ≤ i then aux_sym_1060 (P.coeff (i - i')) else 0 := by
    intro i
    rw [poly_coeff_le_lem_3]
    split_ifs
    · refine le_trans (AuxNs4928.aux_le_lem_3409 _ _) ?_
      rw [AuxNs4928.aux_eq_lem_10134]; simp
    · simp [aux_eq_zero_lem_251]
  refine le_trans (Finset.sum_le_sum fun i _ => h_step_12338 i) ?_
  calc ∑ i ∈ Finset.range T, (if i' ≤ i then aux_sym_1060 (P.coeff (i - i')) else 0)
      ≤ ∑ i ∈ Finset.range (i' + T), (if i' ≤ i then aux_sym_1060 (P.coeff (i - i')) else 0) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left _ _))
    _ = ∑ k ∈ Finset.range T, aux_sym_1060 (P.coeff k) := by
        rw [Finset.sum_range_add]
        rw [Finset.sum_eq_zero (fun i hi => if_neg (by simp at hi; omega)), zero_add]
        apply Finset.sum_congr rfl
        intro k _
        rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    _ ≤ _ := finset_coeff_le_of_mvpoly_lem T P

def aux_sym_6951 {n : ℕ} (z0 T : ℕ) (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) :
    Finset ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) :=
  (aux_sym_6156 (n := n) z0 ×ˢ Finset.range T).sigma supp

def mvpolyPolyFinsetDef_16 {R : Type} [CommRing R] {n : ℕ} (T : ℕ) (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ))
    (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R) (j : Fin n) : Polynomial (MvPolynomial (Fin n) R) :=
  ∑ i ∈ Finset.range T, Polynomial.monomial i (∑ s ∈ supp (j, i), monomial s (a ⟨(j, i), s⟩))

theorem poly_coeff_of_mvpoly_lem_2 {R : Type} [CommRing R] {n : ℕ} (i' i : ℕ) (s c : Fin n →₀ ℕ) (r : R)
    (P : Polynomial (MvPolynomial (Fin n) R)) :
    ((Polynomial.monomial i' (monomial s r) * P).coeff i).coeff c =
      r * ((Polynomial.monomial i' (monomial s 1) * P).coeff i).coeff c := by
  rw [poly_coeff_le_lem_3, poly_coeff_le_lem_3]
  split_ifs
  · rw [coeff_monomial_mul', coeff_monomial_mul']; split_ifs <;> simp
  · simp

theorem poly_coeff_mem_of_mvpoly_lem {R : Type} [CommRing R] {n : ℕ} (z0 T : ℕ)
    (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R)
    (Q : Fin n → Polynomial (MvPolynomial (Fin n) R)) (i : ℕ) (c : Fin n →₀ ℕ) :
    ((∑ j ∈ aux_sym_6156 (n := n) z0, mvpolyPolyFinsetDef_16 T supp a j * Q j).coeff i).coeff c =
      ∑ t ∈ aux_sym_6951 z0 T supp,
        a t * ((Polynomial.monomial t.1.2 (monomial t.2 1) * Q t.1.1).coeff i).coeff c := by
  rw [aux_sym_6951, Finset.sum_sigma, Finset.sum_product]
  simp only [mvpolyPolyFinsetDef_16, map_sum, Finset.sum_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i' _
  apply Finset.sum_congr rfl; intro s _
  exact poly_coeff_of_mvpoly_lem_2 _ _ _ _ _ _

theorem coeff_sum_lt_of_finset_lem {R : Type} [CommRing R] {n : ℕ} (T : ℕ)
    (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R)
    (j : Fin n) (k : ℕ) :
    (mvpolyPolyFinsetDef_16 T supp a j).coeff k =
      if k < T then ∑ s ∈ supp (j, k), monomial s (a ⟨(j, k), s⟩) else 0 := by
  simp [mvpolyPolyFinsetDef_16, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']

theorem coeff_sum_lem_3 {R : Type} [CommRing R] {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → R) (m : Fin n →₀ ℕ) :
    (∑ s ∈ S, monomial s (b s)).coeff m = if m ∈ S then b m else 0 := by
  simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']

theorem mvpoly_sum_le_of_finset_lem_4 {R : Type} [CommRing R] {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → R) (B : ℕ) (hS : ∀ s ∈ S, s.degree ≤ B) :
    (∑ s ∈ S, monomial s (b s)).totalDegree ≤ B := by
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun s hs => ?_)
  exact le_trans (totalDegree_monomial_le _ _) (hS s hs)

theorem aux_le_lem_8643 {R : Type} [CommSemiring R] {n : ℕ} (p : MvPolynomial (Fin n) R) (B : ℕ)
    (h : p.totalDegree ≤ B) : p.support.card ≤ (B + 1) ^ n := by
  classical
  have : (Fintype.piFinset fun _ : Fin n => Finset.range (B + 1)).card = (B + 1) ^ n := by simp
  rw [← this]
  apply Finset.card_le_card_of_injOn (fun s : Fin n →₀ ℕ => (fun k => s k : Fin n → ℕ))
  · intro s hs
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro k; have := mvpoly_le_lem_188 hs k; omega
  · intro s _ t _ hst
    exact Finsupp.ext (fun k => congrFun hst k)

theorem coeff_eq_of_poly_lem_50 {S : Type} [CommSemiring S] (P Q R : Polynomial S) (i : ℕ)
    (h : ∀ k ≤ i, P.coeff k = Q.coeff k) : (P * R).coeff i = (Q * R).coeff i := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [h x.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega)]

theorem poly_coeff_of_mvpoly_lem_13 {R : Type} [CommRing R] {n : ℕ} {I : Type} [Fintype I] (v : I → R)
    (Ψ : I → MvPolynomial (Fin n) R) (i : ℕ) (c : Fin n →₀ ℕ) :
    ((Polynomial.C (∑ ι, v ι • Ψ ι)).coeff i).coeff c =
      ∑ ι, v ι * ((Polynomial.C (Ψ ι)).coeff i).coeff c := by
  simp only [Polynomial.coeff_C]
  split_ifs
  · simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
  · simp

theorem mvpoly_poly_ne_zero_of_prod_lem (n z0 T' ω aux_sym_1531 h : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℤ))
    (I : Type) [Fintype I] (Ψ : I → MvPolynomial (Fin n) ℤ)
    (hL : ∀ j : Fin n, z0 ≤ j.val → AuxNs5705 j ((Rel j).coeff 0))
    (hω : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i)
    (hΨ : ∀ ι, (Ψ ι).totalDegree ≤ aux_sym_1531)
    (h_step_17159 : ∀ ι, aux_sym_1060 (Ψ ι) ≤ 2 ^ h)
    (h_step_11261 : ∀ j : Fin n, z0 ≤ j.val → ∑ i ∈ (Rel j).support, aux_sym_1060 ((Rel j).coeff i) ≤ 2 ^ h)
    (hcard : T' * (∏ j ∈ aux_sym_6156 (n := n) z0, ((Rel j).coeff 0).totalDegree) *
      (aux_sym_1531 + ω * T' + 1) ^ z0 < Fintype.card I) :
    ∃ v : I → ℤ, v ≠ 0 ∧ (∀ ι, |v ι| ≤ 2 ^ ((Fintype.card I + n * T' * (aux_sym_1531 + ω * T' + 1) ^ n) *
        (2 * h + (Fintype.card I + n * T' * (aux_sym_1531 + ω * T' + 1) ^ n)))) ∧
      ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℤ),
        (∀ j i, ((A j).coeff i).totalDegree ≤ aux_sym_1531 + ω * i) ∧
        (∀ j i mon, |((A j).coeff i).coeff mon| ≤
          2 ^ ((Fintype.card I + n * T' * (aux_sym_1531 + ω * T' + 1) ^ n) *
            (2 * h + (Fintype.card I + n * T' * (aux_sym_1531 + ω * T' + 1) ^ n)))) ∧
        ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ aux_sym_6156 (n := n) z0, A j * Rel j).coeff i = 0 := by
  classical
  let φ : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have h_step_9420 : ∀ p : MvPolynomial (Fin n) ℤ, (φ p).totalDegree = p.totalDegree := by
    intro p; unfold MvPolynomial.totalDegree; rw [support_map_of_injective p hinj]
  let h_step_17174 : Fin n → Polynomial (MvPolynomial (Fin n) ℚ) := fun j => (Rel j).map φ
  let h_step_36497 : I → MvPolynomial (Fin n) ℚ := fun ι => φ (Ψ ι)
  have h_step_30974 : ∀ j : Fin n, z0 ≤ j.val → AuxNs5705 j ((h_step_17174 j).coeff 0) := by
    intro j hj
    obtain ⟨⟨aux_sym_6589, hc⟩, hd⟩ := hL j hj
    simp only [h_step_17174, Polynomial.coeff_map]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [vars_map_of_injective _ hinj]; exact aux_sym_6589
    · rw [h_step_9420, coeff_map]; simpa using hc
    · rw [h_step_9420]; exact hd
  have h_step_54697 : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((h_step_17174 j).coeff i).totalDegree ≤ ω * i := by
    intro j hj i hi; simp only [h_step_17174, Polynomial.coeff_map, h_step_9420]; exact hω j hj i hi
  have h_step_8299 : ∀ ι, (h_step_36497 ι).totalDegree ≤ aux_sym_1531 := by intro ι; simp only [h_step_36497, h_step_9420]; exact hΨ ι
  have h_step_14426 : T' * (∏ j ∈ aux_sym_6156 (n := n) z0, ((h_step_17174 j).coeff 0).totalDegree) *
      (aux_sym_1531 + ω * T' + 1) ^ z0 < Fintype.card I := by
    simp only [h_step_17174, Polynomial.coeff_map, h_step_9420]; exact hcard
  obtain ⟨aux_sym_10744, h_step_15316, aux_sym_1863, h_step_46466, h_step_5424⟩ := mvpoly_poly_ne_zero_of_card_lem ℚ n z0 T' ω aux_sym_1531 h_step_17174 I h_step_36497 h_step_30974 h_step_54697 h_step_8299 h_step_14426
  obtain ⟨ι₀, h_step_55660⟩ := Function.ne_iff.mp h_step_15316
  let supp : Fin n × ℕ → Finset (Fin n →₀ ℕ) := fun p => ((aux_sym_1863 p.1).coeff p.2).support
  let aux_sym_6772 := aux_sym_6951 z0 T' supp
  let col : I ⊕ aux_sym_6772 → ((_ : ℕ) × (Fin n →₀ ℕ)) →₀ ℤ :=
    Sum.elim (fun ι => mvpolyPolyFinsetDef_4 T' (Polynomial.C (Ψ ι)))
      (fun t => mvpolyPolyFinsetDef_4 T' (Polynomial.monomial t.1.1.2 (monomial t.1.2 1) * Rel t.1.1.1))
  have h_step_51829 : ∀ t ∈ aux_sym_6772, z0 ≤ t.1.1.val ∧ t.1.2 < T' ∧ t.2 ∈ supp t.1 := by
    intro t ht
    simp only [aux_sym_6772, aux_sym_6951, Finset.mem_sigma, Finset.mem_product, Finset.mem_range, aux_sym_3352] at ht
    exact ⟨ht.1.1, ht.1.2, ht.2⟩
  have hn : ∀ k, sumDef_88 (col k) ≤ 2 ^ h := by
    rintro (ι | t)
    · exact le_trans (poly_le_of_mvpoly_lem_21 T' _) (h_step_17159 ι)
    · exact le_trans (poly_coeff_le_of_mvpoly_lem_14 T' _ _ _) (h_step_11261 _ (h_step_51829 t.1 t.2).1)
  let aux_sym_6480 : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → ℚ := fun t => ((aux_sym_1863 t.1.1).coeff t.1.2).coeff t.2
  let aux_sym_816 : I ⊕ aux_sym_6772 → ℚ := Sum.elim aux_sym_10744 (fun t => -aux_sym_6480 t.1)
  have hcast : ∀ (P : Polynomial (MvPolynomial (Fin n) ℤ)) (i : ℕ) (c : Fin n →₀ ℕ),
      (((P.coeff i).coeff c : ℤ) : ℚ) = ((P.map φ).coeff i).coeff c := by
    intro P i c; simp [φ, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have h_step_14808 : ∀ (i' : ℕ) (s : Fin n →₀ ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)),
      (Polynomial.monomial i' (monomial s 1) * P).map φ = Polynomial.monomial i' (monomial s 1) * P.map φ := by
    intro i' s P; simp [φ, Polynomial.map_mul, Polynomial.map_monomial, MvPolynomial.map_monomial]
  have hrel : ∀ x, ∑ k, aux_sym_816 k * ((col k x : ℤ) : ℚ) = 0 := by
    rintro ⟨i, c⟩
    rw [Fintype.sum_sum_type]
    simp only [aux_sym_816, col, Sum.elim_inl, Sum.elim_inr, coeff_lt_of_mvpoly_poly_lem]
    by_cases hi : i < T'
    · simp only [if_pos hi, hcast, h_step_14808, Polynomial.map_C]
      rw [Finset.sum_coe_sort aux_sym_6772 (fun t : (_ : Fin n × ℕ) × (Fin n →₀ ℕ) => -aux_sym_6480 t *
        ((Polynomial.monomial t.1.2 (monomial t.2 (1 : ℚ)) * Polynomial.map φ (Rel t.1.1)).coeff i).coeff c)]
      have hA' : ((∑ j ∈ aux_sym_6156 (n := n) z0, mvpolyPolyFinsetDef_16 T' supp aux_sym_6480 j * h_step_17174 j).coeff i) =
          ((∑ j ∈ aux_sym_6156 (n := n) z0, aux_sym_1863 j * h_step_17174 j).coeff i) := by
        rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        apply Finset.sum_congr rfl; intro j _
        apply coeff_eq_of_poly_lem_50; intro k hk
        rw [coeff_sum_lt_of_finset_lem, if_pos (by omega)]
        exact support_sum_monomial_coeff _
      have hE := congrArg (fun p => p.coeff c) (h_step_5424 i hi)
      simp only [Polynomial.coeff_sub, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hE
      rw [← hA', poly_coeff_mem_of_mvpoly_lem, poly_coeff_of_mvpoly_lem_13] at hE
      simp only [neg_mul, Finset.sum_neg_distrib]
      simpa [h_step_36497, h_step_17174, aux_sym_6772, sub_eq_add_neg] using hE
    · simp [if_neg hi]
  obtain ⟨w, hw0, hwb, hw⟩ := card_sum_ne_zero_lem h col (Sum.inl ι₀) hn ⟨aux_sym_816, by simpa [aux_sym_816] using h_step_55660, hrel⟩
  let aux_sym_8770 : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → ℤ :=
    fun x => if hx : x ∈ aux_sym_6772 then w (Sum.inr ⟨x, hx⟩) else 0
  have h_step_19435 : ∀ t : aux_sym_6772, aux_sym_8770 t.1 = w (Sum.inr t) := fun t => by simp [aux_sym_8770, t.2]
  have aux_sym_5952 : Fintype.card (I ⊕ aux_sym_6772) ≤ Fintype.card I + n * T' * (aux_sym_1531 + ω * T' + 1) ^ n := by
    rw [Fintype.card_sum, Fintype.card_coe]
    apply Nat.add_le_add_left
    simp only [aux_sym_6772, aux_sym_6951]
    rw [Finset.card_sigma]
    calc ∑ p ∈ aux_sym_6156 (n := n) z0 ×ˢ Finset.range T', (supp p).card
        ≤ ∑ p ∈ aux_sym_6156 (n := n) z0 ×ˢ Finset.range T', (aux_sym_1531 + ω * T' + 1) ^ n := by
          apply Finset.sum_le_sum; intro p hp
          rw [Finset.mem_product, Finset.mem_range] at hp
          apply aux_le_lem_8643
          exact le_trans (h_step_46466 p.1 p.2) (by have := Nat.mul_le_mul_left ω (le_of_lt hp.2); omega)
      _ = (aux_sym_6156 (n := n) z0).card * T' * (aux_sym_1531 + ω * T' + 1) ^ n := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul]
      _ ≤ n * T' * (aux_sym_1531 + ω * T' + 1) ^ n := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
          exact le_trans (Finset.card_le_univ _) (by simp)
  have hbound : ∀ k, |w k| ≤ 2 ^ ((Fintype.card I + n * T' * (aux_sym_1531 + ω * T' + 1) ^ n) *
      (2 * h + (Fintype.card I + n * T' * (aux_sym_1531 + ω * T' + 1) ^ n))) := fun k =>
    le_trans (hwb k) (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul aux_sym_5952 (by omega)))
  refine ⟨fun ι => w (Sum.inl ι), ?_, fun ι => hbound _,
    mvpolyPolyFinsetDef_16 T' supp (fun x => -aux_sym_8770 x), ?_, ?_, ?_⟩
  · intro aux_sym_6589; exact hw0 (by simpa using congrFun aux_sym_6589 ι₀)
  · intro j i
    rw [coeff_sum_lt_of_finset_lem]
    split_ifs
    · exact mvpoly_sum_le_of_finset_lem_4 _ _ _ (fun s hs => le_trans (le_totalDegree hs) (h_step_46466 j i))
    · simp
  · intro j i mon
    rw [coeff_sum_lt_of_finset_lem]
    split_ifs
    · rw [coeff_sum_lem_3]
      split_ifs
      · rw [abs_neg]
        by_cases hx : (⟨(j, i), mon⟩ : (_ : Fin n × ℕ) × (Fin n →₀ ℕ)) ∈ aux_sym_6772
        · simp only [aux_sym_8770, dif_pos hx]; exact hbound _
        · simp only [aux_sym_8770, dif_neg hx, abs_zero]; positivity
      · simp only [abs_zero]; positivity
    · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, abs_zero]; positivity
  · intro i hi
    ext c
    have hG := hw ⟨i, c⟩
    rw [Fintype.sum_sum_type] at hG
    simp only [col, Sum.elim_inl, Sum.elim_inr, coeff_lt_of_mvpoly_poly_lem, if_pos hi, ← h_step_19435] at hG
    rw [Finset.sum_coe_sort aux_sym_6772 (fun t : (_ : Fin n × ℕ) × (Fin n →₀ ℕ) => aux_sym_8770 t *
      ((Polynomial.monomial t.1.2 (monomial t.2 (1 : ℤ)) * Rel t.1.1).coeff i).coeff c)] at hG
    rw [Polynomial.coeff_sub, MvPolynomial.coeff_sub, poly_coeff_of_mvpoly_lem_13, poly_coeff_mem_of_mvpoly_lem]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
    exact hG

end

end aux_sym_8266.E.AuxNs797

namespace aux_sym_8266.E

theorem aux_lem_24062 : aux_sym_8266.E.mvpolyPolyCardDef_2 := by
  intro n z0 T' ω aux_sym_1531 h Rel I _ Ψ hL hω hΨ h_step_17159 h_step_11261 hcard
  exact aux_sym_8266.E.AuxNs797.mvpoly_poly_ne_zero_of_prod_lem n z0 T' ω aux_sym_1531 h Rel I Ψ hL hω hΨ h_step_17159 h_step_11261 hcard

end aux_sym_8266.E
