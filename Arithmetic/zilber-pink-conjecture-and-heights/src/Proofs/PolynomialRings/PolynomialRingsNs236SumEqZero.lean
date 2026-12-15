import Mathlib
import Proofs.MatrixLinear.PolynomialRingsNs236MvpolyPoly182
import Proofs.PolynomialRings.GCoeffSumMem
import Proofs.MatrixLinear.MatrixLinearNs2176MatrixMatrix4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.E.PolynomialRingsNs236

open MvPolynomial AbelianHeightsNs446.G

noncomputable section

theorem sum_eq_zero_of_card_abs_lem {ι J : Type} [Fintype J] (h : ℕ) (Ψ : J → ι →₀ ℤ) (k₀ : J)
    (hn : ∀ k, mvpolyPolySuppDef_34 (Ψ k) ≤ 2 ^ h)
    (hex : ∃ v : J → ℚ, v k₀ ≠ 0 ∧ ∀ x : ι, ∑ k, v k * (Ψ k x : ℚ) = 0) :
    ∃ w : J → ℤ, w k₀ ≠ 0 ∧ (∀ k, |w k| ≤ 2 ^ (Fintype.card J * (2 * h + Fintype.card J))) ∧
      ∀ x : ι, ∑ k, w k * Ψ k x = 0 := by
  classical
  let e := Fintype.equivFin J
  obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := hex
  obtain ⟨w, hw0, hwb, hw⟩ := AbelianHeightsNs446.G.matrix_linear_eq_lem_5546 ι (Fintype.card J) h (fun i => Ψ (e.symm i)) (e k₀)
    (fun i => hn _) ⟨fun i => v (e.symm i), by simpa using abs_sum_le_lem_246, fun x => by
      show ∑ i, v (e.symm i) * (Ψ (e.symm i) x : ℚ) = 0
      rw [Equiv.sum_comp e.symm (fun k => v k * (Ψ k x : ℚ))]; exact core_arithmetic_eq_lem_15176 x⟩
  refine ⟨fun k => w (e k), hw0, fun k => hwb _, fun x => ?_⟩
  have h2 := Equiv.sum_comp e (fun i => w i * Ψ (e.symm i) x)
  simp only [Equiv.symm_apply_apply] at h2
  rw [h2]; exact hw x

def mvpolyPolyDef_138 {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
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
    mvpolyPolyDef_138 T P x = if x.1 < T then (P.coeff x.1).coeff x.2 else 0 := by
  unfold mvpolyPolyDef_138; rw [Finsupp.onFinset_apply]

theorem coeff_sum_le_of_mvpoly_poly_lem {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    mvpolyPolySuppDef_34 (mvpolyPolyDef_138 T P) ≤ ∑ i ∈ Finset.range T, mvpolyPolySuppDef_6 (P.coeff i) := by
  classical
  unfold mvpolyPolySuppDef_34 mvpolyPolySuppDef_6
  calc ∑ x ∈ (mvpolyPolyDef_138 T P).support, ((mvpolyPolyDef_138 T P) x).natAbs
      ≤ ∑ x ∈ (Finset.range T).sigma (fun i => (P.coeff i).support), ((mvpolyPolyDef_138 T P) x).natAbs :=
        Finset.sum_le_sum_of_subset (by unfold mvpolyPolyDef_138; exact Finsupp.support_onFinset_subset)
    _ = ∑ i ∈ Finset.range T, ∑ c ∈ (P.coeff i).support, ((P.coeff i).coeff c).natAbs := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro c _
        rw [coeff_lt_of_mvpoly_poly_lem, if_pos (Finset.mem_range.mp hi)]

theorem mvpoly_poly_supp_eq_zero_lem {n : ℕ} : mvpolyPolySuppDef_6 (0 : MvPolynomial (Fin n) ℤ) = 0 := by simp [mvpolyPolySuppDef_6]

theorem supp_coeff_le_of_mvpoly_poly_lem_8 {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    ∑ i ∈ Finset.range T, mvpolyPolySuppDef_6 (P.coeff i) ≤ ∑ i ∈ P.support, mvpolyPolySuppDef_6 (P.coeff i) := by
  classical
  calc ∑ i ∈ Finset.range T, mvpolyPolySuppDef_6 (P.coeff i)
      ≤ ∑ i ∈ Finset.range T ∪ P.support, mvpolyPolySuppDef_6 (P.coeff i) :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ i ∈ P.support, mvpolyPolySuppDef_6 (P.coeff i) := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro x _ hx
        rw [Polynomial.notMem_support_iff.mp hx, mvpoly_poly_supp_eq_zero_lem]

theorem poly_le_of_mvpoly_lem {n : ℕ} (T : ℕ) (p : MvPolynomial (Fin n) ℤ) :
    mvpolyPolySuppDef_34 (mvpolyPolyDef_138 T (Polynomial.C p)) ≤ mvpolyPolySuppDef_6 p := by
  refine le_trans (coeff_sum_le_of_mvpoly_poly_lem T _) (le_trans (supp_coeff_le_of_mvpoly_poly_lem_8 T _) ?_)
  refine le_trans (Finset.sum_le_sum_of_subset (Polynomial.support_C_subset p)) ?_
  simp

theorem poly_supp_le_of_mvpoly_lem_2 {n : ℕ} (T i' : ℕ) (s : Fin n →₀ ℕ)
    (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    mvpolyPolySuppDef_34 (mvpolyPolyDef_138 T (Polynomial.monomial i' (monomial s 1) * P)) ≤
      ∑ k ∈ P.support, mvpolyPolySuppDef_6 (P.coeff k) := by
  refine le_trans (coeff_sum_le_of_mvpoly_poly_lem T _) ?_
  have h_abs_hyp_36 : ∀ i, mvpolyPolySuppDef_6 ((Polynomial.monomial i' (monomial s 1) * P).coeff i) ≤
      if i' ≤ i then mvpolyPolySuppDef_6 (P.coeff (i - i')) else 0 := by
    intro i
    rw [poly_coeff_le_lem]
    split_ifs
    · refine le_trans (ArtinGaloisCoreNs6.poly_le_lem_24 _ _) ?_
      rw [ArtinGaloisCoreNs6.mvpoly_poly_supp_le_lem_116]; simp
    · simp [mvpoly_poly_supp_eq_zero_lem]
  refine le_trans (Finset.sum_le_sum fun i _ => h_abs_hyp_36 i) ?_
  calc ∑ i ∈ Finset.range T, (if i' ≤ i then mvpolyPolySuppDef_6 (P.coeff (i - i')) else 0)
      ≤ ∑ i ∈ Finset.range (i' + T), (if i' ≤ i then mvpolyPolySuppDef_6 (P.coeff (i - i')) else 0) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left _ _))
    _ = ∑ k ∈ Finset.range T, mvpolyPolySuppDef_6 (P.coeff k) := by
        rw [Finset.sum_range_add]
        rw [Finset.sum_eq_zero (fun i hi => if_neg (by simp at hi; omega)), zero_add]
        apply Finset.sum_congr rfl
        intro k _
        rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    _ ≤ _ := supp_coeff_le_of_mvpoly_poly_lem_8 T P

def IsMatrixLinearEqPred1230 {n : ℕ} (z0 T : ℕ) (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) :
    Finset ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) :=
  (IsPolynomialRingsLePred120 (n := n) z0 ×ˢ Finset.range T).sigma supp

def mvpolyPolyDef_736 {R : Type} [CommRing R] {n : ℕ} (T : ℕ) (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ))
    (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R) (j : Fin n) : Polynomial (MvPolynomial (Fin n) R) :=
  ∑ i ∈ Finset.range T, Polynomial.monomial i (∑ s ∈ supp (j, i), monomial s (a ⟨(j, i), s⟩))

theorem poly_coeff_eq_of_mvpoly_lem_8 {R : Type} [CommRing R] {n : ℕ} (i' i : ℕ) (s c : Fin n →₀ ℕ) (r : R)
    (P : Polynomial (MvPolynomial (Fin n) R)) :
    ((Polynomial.monomial i' (monomial s r) * P).coeff i).coeff c =
      r * ((Polynomial.monomial i' (monomial s 1) * P).coeff i).coeff c := by
  rw [poly_coeff_le_lem, poly_coeff_le_lem]
  split_ifs
  · rw [coeff_monomial_mul', coeff_monomial_mul']; split_ifs <;> simp
  · simp

theorem sum_mem_of_mvpoly_poly_lem_12 {R : Type} [CommRing R] {n : ℕ} (z0 T : ℕ)
    (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R)
    (Q : Fin n → Polynomial (MvPolynomial (Fin n) R)) (i : ℕ) (c : Fin n →₀ ℕ) :
    ((∑ j ∈ IsPolynomialRingsLePred120 (n := n) z0, mvpolyPolyDef_736 T supp a j * Q j).coeff i).coeff c =
      ∑ t ∈ IsMatrixLinearEqPred1230 z0 T supp,
        a t * ((Polynomial.monomial t.1.2 (monomial t.2 1) * Q t.1.1).coeff i).coeff c := by
  rw [IsMatrixLinearEqPred1230, Finset.sum_sigma, Finset.sum_product]
  simp only [mvpolyPolyDef_736, map_sum, Finset.sum_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i' _
  apply Finset.sum_congr rfl; intro s _
  exact poly_coeff_eq_of_mvpoly_lem_8 _ _ _ _ _ _

theorem coeff_sum_lt_lem_16 {R : Type} [CommRing R] {n : ℕ} (T : ℕ)
    (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R)
    (j : Fin n) (k : ℕ) :
    (mvpolyPolyDef_736 T supp a j).coeff k =
      if k < T then ∑ s ∈ supp (j, k), monomial s (a ⟨(j, k), s⟩) else 0 := by
  simp [mvpolyPolyDef_736, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']

theorem matrix_linear_mem_of_coeff_sum_lem_2 {R : Type} [CommRing R] {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → R) (m : Fin n →₀ ℕ) :
    (∑ s ∈ S, monomial s (b s)).coeff m = if m ∈ S then b m else 0 := by
  simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']

theorem tot_deg_sum_le_of_deg_lem_2 {R : Type} [CommRing R] {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → R) (B : ℕ) (hS : ∀ s ∈ S, s.degree ≤ B) :
    (∑ s ∈ S, monomial s (b s)).totalDegree ≤ B := by
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun s hs => ?_)
  exact le_trans (totalDegree_monomial_le _ _) (hS s hs)

theorem card_supp_le_of_mvpoly_poly_lem_30 {R : Type} [CommSemiring R] {n : ℕ} (p : MvPolynomial (Fin n) R) (B : ℕ)
    (h : p.totalDegree ≤ B) : p.support.card ≤ (B + 1) ^ n := by
  classical
  have : (Fintype.piFinset fun _ : Fin n => Finset.range (B + 1)).card = (B + 1) ^ n := by simp
  rw [← this]
  apply Finset.card_le_card_of_injOn (fun s : Fin n →₀ ℕ => (fun k => s k : Fin n → ℕ))
  · intro s hs
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro k; have := tot_deg_le_of_mvpoly_poly_lem_196 hs k; omega
  · intro s _ t _ hst
    exact Finsupp.ext (fun k => congrFun hst k)

theorem coeff_eq_of_poly_lem_8 {S : Type} [CommSemiring S] (P Q R : Polynomial S) (i : ℕ)
    (h : ∀ k ≤ i, P.coeff k = Q.coeff k) : (P * R).coeff i = (Q * R).coeff i := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [h x.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega)]

theorem poly_coeff_eq_of_mvpoly_lem_32 {R : Type} [CommRing R] {n : ℕ} {I : Type} [Fintype I] (v : I → R)
    (Ψ : I → MvPolynomial (Fin n) R) (i : ℕ) (c : Fin n →₀ ℕ) :
    ((Polynomial.C (∑ ι, v ι • Ψ ι)).coeff i).coeff c =
      ∑ ι, v ι * ((Polynomial.C (Ψ ι)).coeff i).coeff c := by
  simp only [Polynomial.coeff_C]
  split_ifs
  · simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
  · simp

theorem polynomial_rings_prop_of_mvpoly_poly_lem_914 (n z0 T' ω CoreArithmeticNs646 h : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℤ))
    (I : Type) [Fintype I] (Ψ : I → MvPolynomial (Fin n) ℤ)
    (hL : ∀ j : Fin n, z0 ≤ j.val → CombinatoricsGraphNs888 j ((Rel j).coeff 0))
    (hω : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i)
    (hΨ : ∀ ι, (Ψ ι).totalDegree ≤ CoreArithmeticNs646)
    (h_step_hyp_19390 : ∀ ι, mvpolyPolySuppDef_6 (Ψ ι) ≤ 2 ^ h)
    (h_le_hyp_3060 : ∀ j : Fin n, z0 ≤ j.val → ∑ i ∈ (Rel j).support, mvpolyPolySuppDef_6 ((Rel j).coeff i) ≤ 2 ^ h)
    (hcard : T' * (∏ j ∈ IsPolynomialRingsLePred120 (n := n) z0, ((Rel j).coeff 0).totalDegree) *
      (CoreArithmeticNs646 + ω * T' + 1) ^ z0 < Fintype.card I) :
    ∃ v : I → ℤ, v ≠ 0 ∧ (∀ ι, |v ι| ≤ 2 ^ ((Fintype.card I + n * T' * (CoreArithmeticNs646 + ω * T' + 1) ^ n) *
        (2 * h + (Fintype.card I + n * T' * (CoreArithmeticNs646 + ω * T' + 1) ^ n)))) ∧
      ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℤ),
        (∀ j i, ((A j).coeff i).totalDegree ≤ CoreArithmeticNs646 + ω * i) ∧
        (∀ j i mon, |((A j).coeff i).coeff mon| ≤
          2 ^ ((Fintype.card I + n * T' * (CoreArithmeticNs646 + ω * T' + 1) ^ n) *
            (2 * h + (Fintype.card I + n * T' * (CoreArithmeticNs646 + ω * T' + 1) ^ n)))) ∧
        ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ IsPolynomialRingsLePred120 (n := n) z0, A j * Rel j).coeff i = 0 := by
  classical
  let φ : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have h_step_hyp_10728 : ∀ p : MvPolynomial (Fin n) ℤ, (φ p).totalDegree = p.totalDegree := by
    intro p; unfold MvPolynomial.totalDegree; rw [support_map_of_injective p hinj]
  let h_poly_hyp_26 : Fin n → Polynomial (MvPolynomial (Fin n) ℚ) := fun j => (Rel j).map φ
  let h_mvpoly_poly_hyp_98 : I → MvPolynomial (Fin n) ℚ := fun ι => φ (Ψ ι)
  have h_eq_hyp_5380 : ∀ j : Fin n, z0 ≤ j.val → CombinatoricsGraphNs888 j ((h_poly_hyp_26 j).coeff 0) := by
    intro j hj
    obtain ⟨⟨core_arithmetic_eq_lem_15176, hc⟩, hd⟩ := hL j hj
    simp only [h_poly_hyp_26, Polynomial.coeff_map]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [vars_map_of_injective _ hinj]; exact core_arithmetic_eq_lem_15176
    · rw [h_step_hyp_10728, coeff_map]; simpa using hc
    · rw [h_step_hyp_10728]; exact hd
  have h_step_hyp_61806 : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((h_poly_hyp_26 j).coeff i).totalDegree ≤ ω * i := by
    intro j hj i hi; simp only [h_poly_hyp_26, Polynomial.coeff_map, h_step_hyp_10728]; exact hω j hj i hi
  have h_step_hyp_9446 : ∀ ι, (h_mvpoly_poly_hyp_98 ι).totalDegree ≤ CoreArithmeticNs646 := by intro ι; simp only [h_mvpoly_poly_hyp_98, h_step_hyp_10728]; exact hΨ ι
  have h_step_hyp_16384 : T' * (∏ j ∈ IsPolynomialRingsLePred120 (n := n) z0, ((h_poly_hyp_26 j).coeff 0).totalDegree) *
      (CoreArithmeticNs646 + ω * T' + 1) ^ z0 < Fintype.card I := by
    simp only [h_poly_hyp_26, Polynomial.coeff_map, h_step_hyp_10728]; exact hcard
  obtain ⟨polynomialRingsDef_1212, h_ne_zero_hyp_534, CoreArithmeticNs742, h_step_hyp_52490, h_step_hyp_6224⟩ := matrix_linear_prop_of_mvpoly_poly_lem_230 ℚ n z0 T' ω CoreArithmeticNs646 h_poly_hyp_26 I h_mvpoly_poly_hyp_98 h_eq_hyp_5380 h_step_hyp_61806 h_step_hyp_9446 h_step_hyp_16384
  obtain ⟨ι₀, h_inj_hyp_350⟩ := Function.ne_iff.mp h_ne_zero_hyp_534
  let supp : Fin n × ℕ → Finset (Fin n →₀ ℕ) := fun p => ((CoreArithmeticNs742 p.1).coeff p.2).support
  let IsAbsLePred118 := IsMatrixLinearEqPred1230 z0 T' supp
  let col : I ⊕ IsAbsLePred118 → ((_ : ℕ) × (Fin n →₀ ℕ)) →₀ ℤ :=
    Sum.elim (fun ι => mvpolyPolyDef_138 T' (Polynomial.C (Ψ ι)))
      (fun t => mvpolyPolyDef_138 T' (Polynomial.monomial t.1.1.2 (monomial t.1.2 1) * Rel t.1.1.1))
  have h_mem_hyp_4026 : ∀ t ∈ IsAbsLePred118, z0 ≤ t.1.1.val ∧ t.1.2 < T' ∧ t.2 ∈ supp t.1 := by
    intro t ht
    simp only [IsAbsLePred118, IsMatrixLinearEqPred1230, Finset.mem_sigma, Finset.mem_product, Finset.mem_range, mvpoly_poly_tot_deg_iff_lem_6] at ht
    exact ⟨ht.1.1, ht.1.2, ht.2⟩
  have hn : ∀ k, mvpolyPolySuppDef_34 (col k) ≤ 2 ^ h := by
    rintro (ι | t)
    · exact le_trans (poly_le_of_mvpoly_lem T' _) (h_step_hyp_19390 ι)
    · exact le_trans (poly_supp_le_of_mvpoly_lem_2 T' _ _ _) (h_le_hyp_3060 _ (h_mem_hyp_4026 t.1 t.2).1)
  let artin_galois_le_lem_2152 : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → ℚ := fun t => ((CoreArithmeticNs742 t.1.1).coeff t.1.2).coeff t.2
  let coreArithmeticDef_224 : I ⊕ IsAbsLePred118 → ℚ := Sum.elim polynomialRingsDef_1212 (fun t => -artin_galois_le_lem_2152 t.1)
  have hcast : ∀ (P : Polynomial (MvPolynomial (Fin n) ℤ)) (i : ℕ) (c : Fin n →₀ ℕ),
      (((P.coeff i).coeff c : ℤ) : ℚ) = ((P.map φ).coeff i).coeff c := by
    intro P i c; simp [φ, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have h_step_hyp_16812 : ∀ (i' : ℕ) (s : Fin n →₀ ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)),
      (Polynomial.monomial i' (monomial s 1) * P).map φ = Polynomial.monomial i' (monomial s 1) * P.map φ := by
    intro i' s P; simp [φ, Polynomial.map_mul, Polynomial.map_monomial, MvPolynomial.map_monomial]
  have hrel : ∀ x, ∑ k, coreArithmeticDef_224 k * ((col k x : ℤ) : ℚ) = 0 := by
    rintro ⟨i, c⟩
    rw [Fintype.sum_sum_type]
    simp only [coreArithmeticDef_224, col, Sum.elim_inl, Sum.elim_inr, coeff_lt_of_mvpoly_poly_lem]
    by_cases hi : i < T'
    · simp only [if_pos hi, hcast, h_step_hyp_16812, Polynomial.map_C]
      rw [Finset.sum_coe_sort IsAbsLePred118 (fun t : (_ : Fin n × ℕ) × (Fin n →₀ ℕ) => -artin_galois_le_lem_2152 t *
        ((Polynomial.monomial t.1.2 (monomial t.2 (1 : ℚ)) * Polynomial.map φ (Rel t.1.1)).coeff i).coeff c)]
      have hA' : ((∑ j ∈ IsPolynomialRingsLePred120 (n := n) z0, mvpolyPolyDef_736 T' supp artin_galois_le_lem_2152 j * h_poly_hyp_26 j).coeff i) =
          ((∑ j ∈ IsPolynomialRingsLePred120 (n := n) z0, CoreArithmeticNs742 j * h_poly_hyp_26 j).coeff i) := by
        rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        apply Finset.sum_congr rfl; intro j _
        apply coeff_eq_of_poly_lem_8; intro k hk
        rw [coeff_sum_lt_lem_16, if_pos (by omega)]
        exact support_sum_monomial_coeff _
      have hE := congrArg (fun p => p.coeff c) (h_step_hyp_6224 i hi)
      simp only [Polynomial.coeff_sub, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hE
      rw [← hA', sum_mem_of_mvpoly_poly_lem_12, poly_coeff_eq_of_mvpoly_lem_32] at hE
      simp only [neg_mul, Finset.sum_neg_distrib]
      simpa [h_mvpoly_poly_hyp_98, h_poly_hyp_26, IsAbsLePred118, sub_eq_add_neg] using hE
    · simp [if_neg hi]
  obtain ⟨w, hw0, hwb, hw⟩ := sum_eq_zero_of_card_abs_lem h col (Sum.inl ι₀) hn ⟨coreArithmeticDef_224, by simpa [coreArithmeticDef_224] using h_inj_hyp_350, hrel⟩
  let core_arithmetic_mem_of_ideal_lem_12 : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → ℤ :=
    fun x => if hx : x ∈ IsAbsLePred118 then w (Sum.inr ⟨x, hx⟩) else 0
  have h_step_hyp_21984 : ∀ t : IsAbsLePred118, core_arithmetic_mem_of_ideal_lem_12 t.1 = w (Sum.inr t) := fun t => by simp [core_arithmetic_mem_of_ideal_lem_12, t.2]
  have matrix_eq_zero_lem_168 : Fintype.card (I ⊕ IsAbsLePred118) ≤ Fintype.card I + n * T' * (CoreArithmeticNs646 + ω * T' + 1) ^ n := by
    rw [Fintype.card_sum, Fintype.card_coe]
    apply Nat.add_le_add_left
    simp only [IsAbsLePred118, IsMatrixLinearEqPred1230]
    rw [Finset.card_sigma]
    calc ∑ p ∈ IsPolynomialRingsLePred120 (n := n) z0 ×ˢ Finset.range T', (supp p).card
        ≤ ∑ p ∈ IsPolynomialRingsLePred120 (n := n) z0 ×ˢ Finset.range T', (CoreArithmeticNs646 + ω * T' + 1) ^ n := by
          apply Finset.sum_le_sum; intro p hp
          rw [Finset.mem_product, Finset.mem_range] at hp
          apply card_supp_le_of_mvpoly_poly_lem_30
          exact le_trans (h_step_hyp_52490 p.1 p.2) (by have := Nat.mul_le_mul_left ω (le_of_lt hp.2); omega)
      _ = (IsPolynomialRingsLePred120 (n := n) z0).card * T' * (CoreArithmeticNs646 + ω * T' + 1) ^ n := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul]
      _ ≤ n * T' * (CoreArithmeticNs646 + ω * T' + 1) ^ n := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
          exact le_trans (Finset.card_le_univ _) (by simp)
  have hbound : ∀ k, |w k| ≤ 2 ^ ((Fintype.card I + n * T' * (CoreArithmeticNs646 + ω * T' + 1) ^ n) *
      (2 * h + (Fintype.card I + n * T' * (CoreArithmeticNs646 + ω * T' + 1) ^ n))) := fun k =>
    le_trans (hwb k) (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul matrix_eq_zero_lem_168 (by omega)))
  refine ⟨fun ι => w (Sum.inl ι), ?_, fun ι => hbound _,
    mvpolyPolyDef_736 T' supp (fun x => -core_arithmetic_mem_of_ideal_lem_12 x), ?_, ?_, ?_⟩
  · intro core_arithmetic_eq_lem_15176; exact hw0 (by simpa using congrFun core_arithmetic_eq_lem_15176 ι₀)
  · intro j i
    rw [coeff_sum_lt_lem_16]
    split_ifs
    · exact tot_deg_sum_le_of_deg_lem_2 _ _ _ (fun s hs => le_trans (le_totalDegree hs) (h_step_hyp_52490 j i))
    · simp
  · intro j i mon
    rw [coeff_sum_lt_lem_16]
    split_ifs
    · rw [matrix_linear_mem_of_coeff_sum_lem_2]
      split_ifs
      · rw [abs_neg]
        by_cases hx : (⟨(j, i), mon⟩ : (_ : Fin n × ℕ) × (Fin n →₀ ℕ)) ∈ IsAbsLePred118
        · simp only [core_arithmetic_mem_of_ideal_lem_12, dif_pos hx]; exact hbound _
        · simp only [core_arithmetic_mem_of_ideal_lem_12, dif_neg hx, abs_zero]; positivity
      · simp only [abs_zero]; positivity
    · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, abs_zero]; positivity
  · intro i hi
    ext c
    have hG := hw ⟨i, c⟩
    rw [Fintype.sum_sum_type] at hG
    simp only [col, Sum.elim_inl, Sum.elim_inr, coeff_lt_of_mvpoly_poly_lem, if_pos hi, ← h_step_hyp_21984] at hG
    rw [Finset.sum_coe_sort IsAbsLePred118 (fun t : (_ : Fin n × ℕ) × (Fin n →₀ ℕ) => core_arithmetic_mem_of_ideal_lem_12 t *
      ((Polynomial.monomial t.1.2 (monomial t.2 (1 : ℤ)) * Rel t.1.1).coeff i).coeff c)] at hG
    rw [Polynomial.coeff_sub, MvPolynomial.coeff_sub, poly_coeff_eq_of_mvpoly_lem_32, sum_mem_of_mvpoly_poly_lem_12]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
    exact hG

end

end AbelianHeightsNs446.E.PolynomialRingsNs236

namespace AbelianHeightsNs446.E

theorem polynomial_rings_eq_lem_5368 : AbelianHeightsNs446.E.IsMvpolyPolySuppLePred10 := by
  intro n z0 T' ω CoreArithmeticNs646 h Rel I _ Ψ hL hω hΨ h_step_hyp_19390 h_le_hyp_3060 hcard
  exact AbelianHeightsNs446.E.PolynomialRingsNs236.polynomial_rings_prop_of_mvpoly_poly_lem_914 n z0 T' ω CoreArithmeticNs646 h Rel I Ψ hL hω hΨ h_step_hyp_19390 h_le_hyp_3060 hcard

end AbelianHeightsNs446.E
