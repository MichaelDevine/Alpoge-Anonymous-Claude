import Proofs.WittSubspace.WittSubspaceNs138RationalMvpolyPoly66
import Proofs.CombinatoricsGraph.WittSubspaceNs86MvpolyPolySupp
import Proofs.PolynomialRings.WittSubspaceNs60PolynomialRingsEqPart2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 Arithmetic2.V MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

section PolynomialRingsNs1824
variable {γ ι φ : Type}

private def IsMvpolyPolySuppLePred22 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_abs_mem_of_mvpoly_poly_lem_2 {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : IsMvpolyPolySuppLePred22 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem combinatorics_graph_le_of_mvpoly_poly_lem_62 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (P + Q) ≤ IsMvpolyPolySuppLePred22 P + IsMvpolyPolySuppLePred22 Q := by
  classical
  rw [coeff_abs_mem_of_mvpoly_poly_lem_2 (support_add (p := P) (q := Q)),
    coeff_abs_mem_of_mvpoly_poly_lem_2 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_abs_mem_of_mvpoly_poly_lem_2 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem mvpoly_poly_supp_le_lem_102 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    IsMvpolyPolySuppLePred22 (monomial m c) = c.natAbs := by
  classical
  unfold IsMvpolyPolySuppLePred22
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem sum_le_of_mvpoly_poly_lem_34 {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, IsMvpolyPolySuppLePred22 (f j) := by
  classical
  refine Finset.induction_on s (by simp [IsMvpolyPolySuppLePred22]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (combinatorics_graph_le_of_mvpoly_poly_lem_62 _ _).trans (Nat.add_le_add_left ih _)

private def polynomialRingsDef_352 : γ ⊕ ι → Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

private def polynomialRingsDef_70 (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v

private def polynomialRingsDef_872 (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v

private theorem polynomial_rings_eq_lem_5190 (s : γ ⊕ ι →₀ ℕ) :
    polynomialRingsDef_70 s + polynomialRingsDef_872 s = s.sum fun _ e => e := by
  unfold polynomialRingsDef_70 polynomialRingsDef_872
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp

private def mvpolyPolyDef_490 (K : ℕ) (s : γ ⊕ ι →₀ ℕ) : Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ →₀ ℕ :=
  s.mapDomain polynomialRingsDef_352 + Finsupp.single (.inl none) (K - polynomialRingsDef_70 s) +
    Finsupp.single (.inr (.inl none)) (K - polynomialRingsDef_872 s)

private def IsMvpolyPolySuppLePred16 (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ) ℤ :=
  ∑ s ∈ P.support, monomial (mvpolyPolyDef_490 K s) (P.coeff s)

private theorem polynomial_rings_eq_lem_1766 {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    mvpolyPolyDef_56 c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [mvpolyPolyDef_56, eval₂_monomial]

private theorem polynomial_rings_eq_lem_3420 {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ polynomialRingsDef_70 s * M ^ polynomialRingsDef_872 s := by
  unfold polynomialRingsDef_70 polynomialRingsDef_872 Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_574 (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ → R) (c : γ → R) (t
        : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    mvpolyPolyDef_56 c' x (IsMvpolyPolySuppLePred16 φ K P) = (c' none * x (.inl none)) ^ K * mvpolyPolyDef_56 c t P := by
  have core_arithmetic_eq_lem_15176 : ∀ v, Sum.elim c' x (polynomialRingsDef_352 (φ := φ) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [polynomialRingsDef_352, hc, hx]
  have h_step_hyp_18768 : ∀ s ∈ P.support, mvpolyPolyDef_56 c' x (monomial (mvpolyPolyDef_490 K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * mvpolyPolyDef_56 c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := polynomial_rings_eq_lem_5190 s
    have e1 : c' none ^ polynomialRingsDef_70 s * c' none ^ (K - polynomialRingsDef_70 s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ polynomialRingsDef_872 s * x (.inl none) ^ (K - polynomialRingsDef_872 s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [polynomial_rings_eq_lem_1766, polynomial_rings_eq_lem_1766, mvpolyPolyDef_490,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [core_arithmetic_eq_lem_15176, mul_pow, Finsupp.prod_mul, polynomial_rings_eq_lem_3420, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [IsMvpolyPolySuppLePred16, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl h_step_hyp_18768

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_136 (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded2 K P) :
    Bounded2 (2 * K) (IsMvpolyPolySuppLePred16 φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := polynomial_rings_eq_lem_5190 s
    rw [mvpolyPolyDef_490, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : IsMvpolyPolySuppLePred22 (IsMvpolyPolySuppLePred16 φ K P) ≤ IsMvpolyPolySuppLePred22 P :=
      (sum_le_of_mvpoly_poly_lem_34 _ _).trans_eq (by simp only [mvpoly_poly_supp_le_lem_102]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

end PolynomialRingsNs1824

section Laws
variable {σ κ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem mvpoly_poly_eq_lem_264 (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (WittSubspaceNs86.mvpoly_poly_det_le_lem σ σ g g' P 0).1 h hP

private theorem mvpoly_poly_eq_lem_654 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (WittSubspaceNs86.mvpoly_poly_det_le_lem σ σ 0 0 0 0).2.2.1 i

private theorem polynomial_rings_eq_lem_5638 (hP : Bounded2 g P) : Bounded2 g (-P) :=
  (WittSubspaceNs86.mvpoly_poly_det_le_lem σ σ g 0 P 0).2.2.2.2.1 hP

private theorem convex_measure_prop_of_log_lem_56 (hP : Bounded2 g P) (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) :=
  (WittSubspaceNs86.mvpoly_poly_det_le_lem σ σ g 0 P Q).2.2.2.2.2.1 hP hQ

private theorem polynomial_rings_eq_lem_6312 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (WittSubspaceNs86.mvpoly_poly_det_le_lem σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem combinatorics_graph_le_lem_28 (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) :=
  (WittSubspaceNs86.mvpoly_poly_det_le_lem σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k

private theorem sum_le_lem_816 (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((WittSubspaceNs86.mvpoly_poly_det_le_lem σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem prod_le_lem_22 (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (s.card * g) (∏ i ∈ s, f i) :=
  ((WittSubspaceNs86.mvpoly_poly_det_le_lem σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_880 {q : Polynomial (MvPolynomial σ ℤ)} {r : MvPolynomial σ ℤ}
    (hq : PolynomialRingsNs1488 g q) (hr : Bounded2 g r) : Bounded2 ((g + 1) ^ 2) (q.eval r) := by
  rw [Polynomial.eval_eq_sum_range]
  have h_abs_hyp_36 : ∀ i ∈ Finset.range (q.natDegree + 1), Bounded2 (g + g * g) (q.coeff i * r ^ i) :=
    fun i hi => mvpoly_poly_eq_lem_264 (Nat.add_le_add_left (Nat.mul_le_mul_right g
      (by have := Finset.mem_range.mp hi; have := hq.1; omega)) g)
      (polynomial_rings_eq_lem_6312 (hq.2 i) (combinatorics_graph_le_lem_28 hr i))
  refine mvpoly_poly_eq_lem_264 ?_ (sum_le_lem_816 _ _ h_abs_hyp_36)
  rw [Finset.card_range]
  have := hq.1
  nlinarith

end Laws

section System
variable {γ ι ζ φ : Type} [Fintype φ]

private def mvpolyPolyAbsDef_82 (K A : ℕ) (contDerivSumDef : MvPolynomial (Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ) ℤ)
    (h_poly_hyp_20 h_mvpoly_poly_hyp_118 : φ → MvPolynomial (Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ) ℤ) : MvPolynomial (Option γ ⊕
             WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ) ℤ :=
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * contDerivSumDef * (∏ f, h_poly_hyp_20 f) *
      (∏ f, (X (.inr (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f true)) * X (.inr
          (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f true)) ^ A
          * h_mvpoly_poly_hyp_118 f)

private def mvpolyPolyMvpolyDef_152 (K e : ℕ) (contDerivSumDef ConvexMeasureNs736 : MvPolynomial (Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ) ℤ)
    (h_poly_hyp_20 : φ → MvPolynomial (Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ) ℤ) : MvPolynomial (Option γ ⊕
             WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ) ℤ :=
  X (.inl none) * X (.inr (.inl none)) * ConvexMeasureNs736 * contDerivSumDef * (∏ f, h_poly_hyp_20 f) *
    (∏ f, (X (.inr (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f true)) * X (.inr
        (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e

private def mvpolyPolyAbsDef_68 (K A : ℕ) (contDerivSumDef : MvPolynomial (Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ) ℤ)
    (h_poly_hyp_20 h_mvpoly_poly_hyp_118 : φ → MvPolynomial (Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ) ℤ)
    (CoreArithmeticNs2548 : φ × ζ → MvPolynomial (Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ) ℤ) :
    WittSubspaceNs612.WittSubspaceNs60.WittSubspaceStruct232 ζ φ → MvPolynomial (Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ) ℤ :=
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * contDerivSumDef * (∏ f, h_poly_hyp_20 f) *
        (∏ f, (X (.inr (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f true)) * X (.inr
            (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f true))
              ^ A * h_mvpoly_poly_hyp_118 f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f false))
              ^ A * h_mvpoly_poly_hyp_118 f))
    fun h_step_hyp_2048 => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, h_poly_hyp_20 f) *
        (∏ f, (X (.inr (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f true)) * X (.inr
            (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f true)) ^
            A * h_mvpoly_poly_hyp_118 f) *
      (X (.inr (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 h_step_hyp_2048.1 h_step_hyp_2048.2.1)) * CoreArithmeticNs2548 (h_step_hyp_2048.1, h_step_hyp_2048.2.2))

open Classical in
private theorem polynomial_rings_prop_of_mvpoly_poly_lem_204 (𝒜 : WittSubspaceNs526 γ ι ζ φ) (hW : 𝒜.W.natDegree = 1) (K A e : ℕ)
    (contDerivSumDef ConvexMeasureNs736 : MvPolynomial (Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ) ℤ)
    (h_poly_hyp_20 h_mvpoly_poly_hyp_118 : φ → MvPolynomial (Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ) ℤ)
    (CoreArithmeticNs2548 : φ × ζ → MvPolynomial (Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        mvpolyPolyDef_56 c' x contDerivSumDef = (c' none * x (.inl none)) ^ K * mvpolyPolyDef_56 c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        mvpolyPolyDef_56 c' x ConvexMeasureNs736 =
          (c' none * x (.inl none)) ^ K * mvpolyPolyDef_56 c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, mvpolyPolyDef_56 c' x (h_poly_hyp_20 f) =
          (c' none * x (.inl none)) ^ K * mvpolyPolyDef_56 c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (IsConvexMeasureExistsPred82 : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ → R) (c : γ
             → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ artin_galois_mem_lem_526 : φ × ζ, mvpolyPolyDef_56 c' x (CoreArithmeticNs2548 artin_galois_mem_lem_526) =
          (c' none * x (.inl none)) ^ K * mvpolyPolyDef_56 c t ((𝒜.z artin_galois_mem_lem_526.1 artin_galois_mem_lem_526.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, mvpolyPolyDef_56 c' x (h_mvpoly_poly_hyp_118 f) = (c' none * x (.inl none)) ^ K *
          mvpolyPolyDef_56 c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    WittSubspaceNs612.WittSubspaceNs60.CoreArithmeticNs3336 𝒜 A e (mvpolyPolyAbsDef_82 K A contDerivSumDef h_poly_hyp_20 h_mvpoly_poly_hyp_118) (mvpolyPolyMvpolyDef_152 K e contDerivSumDef ConvexMeasureNs736 h_poly_hyp_20) (mvpolyPolyAbsDef_68 K A contDerivSumDef h_poly_hyp_20 h_mvpoly_poly_hyp_118
        CoreArithmeticNs2548) := by
  intro R _ c' x
  refine ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [mvpolyPolyAbsDef_82, map_mul, map_pow, WittSubspaceNs612.WittSubspaceNs60.polynomial_rings_eq_lem_3788, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have witt_subspace_prop_of_mvpoly_poly_lem_138 := WittSubspaceNs612.WittSubspaceNs60.coeff_eq_of_mvpoly_poly_lem_282 𝒜 hW c t Θ hΘ
    have h_step_hyp_20798 : ∀ j s, mvpolyPolyDef_56 c' x
          (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f s)) ^
              A * h_mvpoly_poly_hyp_118 f) =
        (c' none * x (.inl none)) ^ K *
          WittSubspaceNs612.WittSubspaceNs60.wittSubspaceDef_682 A x (mvpolyPolyDef_56 c t 𝒜.D)
            (fun f => mvpolyPolyDef_56 c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, WittSubspaceNs612.WittSubspaceNs60.polynomial_rings_eq_lem_3788, Sum.elim_inr, hE R c' x c t hc
          hx, map_prod,
        WittSubspaceNs612.WittSubspaceNs60.wittSubspaceDef_682, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [mvpolyPolyAbsDef_82, mvpolyPolyMvpolyDef_152, witt_subspace_prop_of_mvpoly_poly_lem_138, map_mul, map_pow, map_prod, WittSubspaceNs612.WittSubspaceNs60.polynomial_rings_eq_lem_3788,
        Sum.elim_inl,
      Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, h_step_hyp_20798]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [mvpolyPolyAbsDef_68, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, WittSubspaceNs612.WittSubspaceNs60.polynomial_rings_eq_lem_3788, Sum.elim_inl,
              Sum.elim_inr,
            hB R c' x c t hc hx,
            IsConvexMeasureExistsPred82 R c' x c t hc hx, h_step_hyp_20798] at h'
          exact (WittSubspaceNs612.WittSubspaceNs60.polynomial_rings_iff_lem_312 hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [mvpolyPolyAbsDef_68, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, WittSubspaceNs612.WittSubspaceNs60.polynomial_rings_eq_lem_3788, Sum.elim_inl,
              Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_step_hyp_20798] at h'
          exact (WittSubspaceNs612.WittSubspaceNs60.polynomial_rings_iff_lem_514 hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [mvpolyPolyAbsDef_68, Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, WittSubspaceNs612.WittSubspaceNs60.polynomial_rings_eq_lem_3788, Sum.elim_inl,
              Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_step_hyp_20798]
          exact (WittSubspaceNs612.WittSubspaceNs60.polynomial_rings_iff_lem_514 hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [mvpolyPolyAbsDef_68, Option.elim]
          simp only [map_mul, map_pow, map_prod, WittSubspaceNs612.WittSubspaceNs60.polynomial_rings_eq_lem_3788, Sum.elim_inl,
              Sum.elim_inr,
            hB R c' x c t hc hx,
            IsConvexMeasureExistsPred82 R c' x c t hc hx, h_step_hyp_20798]
          exact (WittSubspaceNs612.WittSubspaceNs60.polynomial_rings_iff_lem_312 hu hD' (by ring)).mpr (hs f s i)

end System

section Bounds
variable {γ ι ζ φ : Type} [Fintype φ]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_772 {g H K A e : ℕ} (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g) (hK : K ≤ H)
    {contDerivSumDef ConvexMeasureNs736 : MvPolynomial (Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ) ℤ}
    {h_poly_hyp_20 h_mvpoly_poly_hyp_118 : φ → MvPolynomial (Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ) ℤ}
    {CoreArithmeticNs2548 : φ × ζ → MvPolynomial (Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ) ℤ} (hD : Bounded2 H contDerivSumDef) (hP :
             Bounded2 H ConvexMeasureNs736)
    (hB : ∀ f, Bounded2 H (h_poly_hyp_20 f)) (hE : ∀ f, Bounded2 H (h_mvpoly_poly_hyp_118 f)) (IsConvexMeasureExistsPred82 : ∀ artin_galois_mem_lem_526, Bounded2 H (CoreArithmeticNs2548 artin_galois_mem_lem_526)) :
    Bounded2 (4 * (g + 2) * (H + 2)) (mvpolyPolyAbsDef_82 K A contDerivSumDef h_poly_hyp_20 h_mvpoly_poly_hyp_118) ∧
      Bounded2 (4 * (g + 2) * (H + 2)) (mvpolyPolyMvpolyDef_152 K e contDerivSumDef ConvexMeasureNs736 h_poly_hyp_20) ∧
      ∀ l, Bounded2 (4 * (g + 2) * (H + 2)) (mvpolyPolyAbsDef_68 K A contDerivSumDef h_poly_hyp_20 h_mvpoly_poly_hyp_118 CoreArithmeticNs2548 l) := by
  have h_le_hyp_11060 : card φ * H ≤ g * H := Nat.mul_le_mul_right H hφ
  have h_step_hyp_30444 : ∀ u v : Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ, Bounded2 (1 + 1) (X u * X v :
      MvPolynomial _ ℤ) :=
    fun u v => polynomial_rings_eq_lem_6312 (mvpoly_poly_eq_lem_654 u) (mvpoly_poly_eq_lem_654 v)
  have h_step_hyp_13114 : Bounded2 (card φ * H) (∏ f, h_poly_hyp_20 f) := by
    simpa using prod_le_lem_22 Finset.univ h_poly_hyp_20 fun f _ => hB f
  have h_step_hyp_52966 : Bounded2 (card φ * (1 + 1))
      (∏ f, (X (.inr (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f true)) * X (.inr
          (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f false)) :
        MvPolynomial (Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ) ℤ)) := by
    simpa using prod_le_lem_22 Finset.univ _ fun f _ => h_step_hyp_30444 _ _
  have h_step_hyp_6654 : ∀ (j : Fin 4) (s : Bool), Bounded2 (1 + A * 1 + H + card φ)
      (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f s)) ^ A *
          h_mvpoly_poly_hyp_118 f :
        MvPolynomial (Option γ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 ι φ) ℤ) := by
    intro j s
    simpa using sum_le_lem_816 Finset.univ _ fun f _ =>
      polynomial_rings_eq_lem_6312 (polynomial_rings_eq_lem_6312 (mvpoly_poly_eq_lem_654 _) (combinatorics_graph_le_lem_28 (mvpoly_poly_eq_lem_654 _) A)) (hE f)
  have h_step_hyp_378 : Bounded2 (A * 1 + H + card φ * H + card φ * (1 + 1) + 1 + 1)
      (X (.inr (.inl none)) ^ A * contDerivSumDef * (∏ f, h_poly_hyp_20 f) *
        (∏ f, (X (.inr (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f true)) * X (.inr
            (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1)))) :=
    polynomial_rings_eq_lem_6312 (polynomial_rings_eq_lem_6312 (polynomial_rings_eq_lem_6312 (polynomial_rings_eq_lem_6312 (polynomial_rings_eq_lem_6312 (combinatorics_graph_le_lem_28 (mvpoly_poly_eq_lem_654 _) A) hD) h_step_hyp_13114) h_step_hyp_52966)
      (mvpoly_poly_eq_lem_654 _)) (mvpoly_poly_eq_lem_654 _)
  refine ⟨mvpoly_poly_eq_lem_264 ?_ (polynomial_rings_eq_lem_6312 (combinatorics_graph_le_lem_28 (h_step_hyp_30444 _ _) (K + 1)) (polynomial_rings_eq_lem_6312 h_step_hyp_378 (h_step_hyp_6654 2 true))),
    mvpoly_poly_eq_lem_264 ?_ (polynomial_rings_eq_lem_6312 (polynomial_rings_eq_lem_6312 (polynomial_rings_eq_lem_6312 (polynomial_rings_eq_lem_6312 (polynomial_rings_eq_lem_6312 (polynomial_rings_eq_lem_6312 (polynomial_rings_eq_lem_6312
      (h_step_hyp_30444 _ _) hP) hD) h_step_hyp_13114) h_step_hyp_52966) (mvpoly_poly_eq_lem_654 _)) (combinatorics_graph_le_lem_28 (h_step_hyp_30444 _ _) K))
      (combinatorics_graph_le_lem_28 (mvpoly_poly_eq_lem_654 _) e)),
    ?_⟩
  · nlinarith
  · nlinarith
  rintro (_ | ⟨f, s, i⟩)
  · have hsub := convex_measure_prop_of_log_lem_56 (mvpoly_poly_eq_lem_264 (le_max_left _ (1 + (1 + A * 1 + H + card φ)))
      (polynomial_rings_eq_lem_6312 (mvpoly_poly_eq_lem_654 (.inr (.inr (.inr 1)))) (h_step_hyp_6654 2 true)))
      (mvpoly_poly_eq_lem_264 (le_max_right (1 + (1 + A * 1 + H + card φ)) _)
        (polynomial_rings_eq_lem_5638 (polynomial_rings_eq_lem_6312 (mvpoly_poly_eq_lem_654 (.inr (.inr (.inr 0)))) (h_step_hyp_6654 3 false))))
    rw [← sub_eq_add_neg, max_self] at hsub
    have h_computable_hyp_52 := polynomial_rings_eq_lem_6312 (polynomial_rings_eq_lem_6312 (polynomial_rings_eq_lem_6312 (polynomial_rings_eq_lem_6312
      (combinatorics_graph_le_lem_28 (mvpoly_poly_eq_lem_654 (.inr (.inl none))) A) hD) h_step_hyp_13114) h_step_hyp_52966) (mvpoly_poly_eq_lem_654 (.inr (.inr (.inr 1))))
    refine mvpoly_poly_eq_lem_264 ?_ (polynomial_rings_eq_lem_6312 (polynomial_rings_eq_lem_6312 (combinatorics_graph_le_lem_28 (h_step_hyp_30444 _ _) (K + 1)) h_computable_hyp_52) hsub)
    nlinarith
  · have h_computable_hyp_52 := polynomial_rings_eq_lem_6312 (polynomial_rings_eq_lem_6312 (polynomial_rings_eq_lem_6312 (polynomial_rings_eq_lem_6312
      (combinatorics_graph_le_lem_28 (mvpoly_poly_eq_lem_654 (.inr (.inl none))) A) h_step_hyp_13114) h_step_hyp_52966)
      (mvpoly_poly_eq_lem_654 (.inr (.inr (.inr 0))))) (mvpoly_poly_eq_lem_654 (.inr (.inr (.inr 1))))
    refine mvpoly_poly_eq_lem_264 ?_ (polynomial_rings_eq_lem_6312 (polynomial_rings_eq_lem_6312 (combinatorics_graph_le_lem_28 (h_step_hyp_30444 _ _) (K + 1))
      (polynomial_rings_eq_lem_6312 h_computable_hyp_52 (h_step_hyp_6654 2 true))) (polynomial_rings_eq_lem_6312 (mvpoly_poly_eq_lem_654 _) (IsConvexMeasureExistsPred82 _)))
    nlinarith

private theorem core_arithmetic_le_lem_1364 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (b : ℕ) :
    coreArithmeticDef_1626 a b ≤ G' b := by
  obtain ⟨⟨hmono, h_le_hyp_5482⟩, hG'⟩ := h
  have ideal_mem_lem_130 : ∀ y, y ≤ G y := fun y =>
    (Nat.lt_of_lt_of_le (by omega : y < a + y + 2)
      (Nat.le_self_pow (by positivity) (a + y + 2))).le.trans (h_le_hyp_5482 y)
  have coreArithmeticDef_2274 : ∀ n y, y ≤ G^[n] y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply']; exact (ih y).trans (ideal_mem_lem_130 _)
  calc coreArithmeticDef_1626 a b ≤ G b := h_le_hyp_5482 b
    _ ≤ G (G^[8] b) := hmono (coreArithmeticDef_2274 8 b)
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := hG' b

private theorem polynomial_rings_le_lem_1556 (a g : ℕ) : 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ coreArithmeticDef_1626 a g := by
  have h1 : (g + 1) ^ 3 ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (g + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : 16 ≤ (g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  calc 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ 16 * (g + 2) ^ 4 := by nlinarith
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 4 := Nat.mul_le_mul_right _ h3
    _ = (g + 2) ^ 8 := by ring
    _ ≤ (a + g + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num : 8 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))

end Bounds

open Classical in
private theorem core_arithmetic_eq_lem_5154 {γ ι ζ φ : Type} [Fintype φ] (𝒜 : WittSubspaceNs526 γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1) (K A e g : ℕ) (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g)
    (h_ne_zero_hyp_1494 : Bounded2 K 𝒜.D) (hPK : Bounded2 K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hBK : ∀ f, Bounded2 K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (h_eq_hyp_4722 : ∀ artin_galois_mem_lem_526 : φ × ζ, Bounded2 K ((𝒜.z artin_galois_mem_lem_526.1 artin_galois_mem_lem_526.2).eval (-𝒜.W.coeff 0)))
    (h_step_hyp_9670 : ∀ f, Bounded2 K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    ∃ den cof num, Bounded2 (4 * (g + 2) * (2 * K + 2)) den ∧
      Bounded2 (4 * (g + 2) * (2 * K + 2)) cof ∧
      (∀ l, Bounded2 (4 * (g + 2) * (2 * K + 2)) (num l)) ∧ WittSubspaceNs612.WittSubspaceNs60.CoreArithmeticNs3336 𝒜 A e den cof
          num := by
  have hb := polynomial_rings_prop_of_mvpoly_poly_lem_772 (ζ := ζ) (H := 2 * K) (K := K) hφ hA he (by omega)
    (polynomial_rings_prop_of_mvpoly_poly_lem_136 (φ := φ) K h_ne_zero_hyp_1494) (polynomial_rings_prop_of_mvpoly_poly_lem_136 (φ := φ) K hPK)
    (fun f => polynomial_rings_prop_of_mvpoly_poly_lem_136 (φ := φ) K (hBK f)) (fun f => polynomial_rings_prop_of_mvpoly_poly_lem_136 (φ := φ) K (h_step_hyp_9670 f))
    (fun artin_galois_mem_lem_526 => polynomial_rings_prop_of_mvpoly_poly_lem_136 (φ := φ) K (h_eq_hyp_4722 artin_galois_mem_lem_526))
  refine ⟨_, _, _, hb.1, hb.2.1, hb.2.2, polynomial_rings_prop_of_mvpoly_poly_lem_204 𝒜 hW K A e (IsMvpolyPolySuppLePred16 φ K 𝒜.D)
    (IsMvpolyPolySuppLePred16 φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => IsMvpolyPolySuppLePred16 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => IsMvpolyPolySuppLePred16 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
    (fun artin_galois_mem_lem_526 => IsMvpolyPolySuppLePred16 φ K ((𝒜.z artin_galois_mem_lem_526.1 artin_galois_mem_lem_526.2).eval (-𝒜.W.coeff 0))) ?_ ?_ ?_ ?_ ?_⟩
  · exact fun R _ c' x c t hc hx => polynomial_rings_eq_of_mvpoly_poly_lem_574 K _ h_ne_zero_hyp_1494.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx => polynomial_rings_eq_of_mvpoly_poly_lem_574 K _ hPK.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => polynomial_rings_eq_of_mvpoly_poly_lem_574 K _ (hBK f).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx artin_galois_mem_lem_526 => polynomial_rings_eq_of_mvpoly_poly_lem_574 K _ (h_eq_hyp_4722 artin_galois_mem_lem_526).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => polynomial_rings_eq_of_mvpoly_poly_lem_574 K _ (h_step_hyp_9670 f).1 c' x c t hc hx

theorem CombinatoricsGraphNs718.polynomial_rings_eq_lem_5378 : MatrixLinearNs1300 WittSubspaceNs86.IsNatDegExistsPred10 := by
  intro a G G' core_arithmetic_exists_lem_630 γ ι ζ φ _ _ 𝒜 A e g hW hsize hcov
  classical
  obtain ⟨h_eq_hyp_986, h_nat_deg_le_hyp_114, h_mem_hyp_4080, h_step_hyp_58406⟩ := hcov
  have hφ : card φ ≤ g := by omega
  have hr : Bounded2 g (-𝒜.W.coeff 0) := polynomial_rings_eq_lem_5638 (h_nat_deg_le_hyp_114.2 0)
  have hβ : ∀ f, Bounded2 ((g + 1) ^ 2) ((𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    fun f => polynomial_rings_prop_of_mvpoly_poly_lem_880 (h_step_hyp_58406 f) hr
  have hgb : g ≤ (g + 1) ^ 2 := by nlinarith
  have h_step_hyp_50392 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hPK : Bounded2 ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) := by
    refine mvpoly_poly_eq_lem_264 ?_ (prod_le_lem_22 Finset.univ _ fun f _ => hβ f)
    rw [Finset.card_univ]
    calc card φ * (g + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (g + 1) ^ 3 := by ring
  have h_step_hyp_9670 : ∀ f, Bounded2 ((g + 1) ^ 3)
      (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := by
    intro f
    refine mvpoly_poly_eq_lem_264 ?_ (polynomial_rings_eq_lem_6312 h_eq_hyp_986 (prod_le_lem_22 _ _ fun f' _ => hβ f'))
    have hc : (Finset.univ.erase f).card ≤ g := (Finset.card_le_univ _).trans hφ
    calc g + (Finset.univ.erase f).card * (g + 1) ^ 2 ≤ (g + 1) ^ 2 + g * (g + 1) ^ 2 :=
          Nat.add_le_add hgb (Nat.mul_le_mul_right _ hc)
      _ = (g + 1) ^ 3 := by ring
  obtain ⟨den, cof, num, h1, h2, h3, hp⟩ :=
    core_arithmetic_eq_lem_5154 𝒜 hW ((g + 1) ^ 3) A e g hφ (by omega) (by omega)
    (mvpoly_poly_eq_lem_264 (hgb.trans h_step_hyp_50392) h_eq_hyp_986) hPK (fun f => mvpoly_poly_eq_lem_264 h_step_hyp_50392 (hβ f))
    (fun artin_galois_mem_lem_526 => mvpoly_poly_eq_lem_264 h_step_hyp_50392 (polynomial_rings_prop_of_mvpoly_poly_lem_880 (h_mem_hyp_4080 artin_galois_mem_lem_526.1 artin_galois_mem_lem_526.2) hr)) h_step_hyp_9670
  have hT := (polynomial_rings_le_lem_1556 a g).trans (core_arithmetic_le_lem_1364 core_arithmetic_exists_lem_630 g)
  exact ⟨den, cof, num, mvpoly_poly_eq_lem_264 hT h1, mvpoly_poly_eq_lem_264 hT h2,
    fun l => mvpoly_poly_eq_lem_264 hT (h3 l), hp⟩

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
