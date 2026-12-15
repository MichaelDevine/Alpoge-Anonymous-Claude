module
public import Proofs.MatrixLinear.MatrixLinearNs2264SubmoduleExistsPred32
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.ArtinGalois.ConvexMeasureNs62ArtinGaloisEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264 (abs_sum_exists_of_deg_lem power_2)
open Fintype (card)

private def IsMvpolyPolySuppLePred22 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_mem_of_mvpoly_poly_lem_2 {σ : Type} {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : IsMvpolyPolySuppLePred22 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.1 ha]; rfl

private theorem combinatorics_graph_le_of_mvpoly_poly_lem_62 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (P + Q) ≤ IsMvpolyPolySuppLePred22 P + IsMvpolyPolySuppLePred22 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_2 support_add, coeff_sum_mem_of_mvpoly_poly_lem_2 (P := P) Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_2 (P := Q) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    have hc : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [hc]; exact Int.natAbs_add_le _ _

private theorem sum_le_of_mvpoly_poly_lem_34 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, IsMvpolyPolySuppLePred22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsMvpolyPolySuppLePred22]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (combinatorics_graph_le_of_mvpoly_poly_lem_62 _ _).trans (by omega)

private theorem abs_le_lem_2406 {σ : Type} (a : σ →₀ ℕ) (c : ℤ) :
    IsMvpolyPolySuppLePred22 (monomial a c) ≤ c.natAbs := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_2 support_monomial_subset, Finset.sum_singleton]; simp

private theorem combinatorics_graph_le_of_mvpoly_poly_lem_26 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (P * Q) ≤ IsMvpolyPolySuppLePred22 P * IsMvpolyPolySuppLePred22 Q := by
  calc IsMvpolyPolySuppLePred22 (P * Q)
      = IsMvpolyPolySuppLePred22 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial a (P.coeff a) * monomial b (Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support,
          IsMvpolyPolySuppLePred22 (monomial a (P.coeff a) * monomial b (Q.coeff b)) :=
        (sum_le_of_mvpoly_poly_lem_34 _ _).trans (Finset.sum_le_sum fun a _ => sum_le_of_mvpoly_poly_lem_34 _ _)
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          rw [monomial_mul_monomial, ← Int.natAbs_mul]; exact abs_le_lem_2406 _ _
    _ = IsMvpolyPolySuppLePred22 P * IsMvpolyPolySuppLePred22 Q := by rw [IsMvpolyPolySuppLePred22, IsMvpolyPolySuppLePred22, Finset.sum_mul_sum]

private theorem prod_le_of_mvpoly_poly_lem_28 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, IsMvpolyPolySuppLePred22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [C_1] using abs_le_lem_2406 (σ := σ) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (combinatorics_graph_le_of_mvpoly_poly_lem_26 _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem mvpoly_poly_le_lem_266 {σ : Type} (i : σ) (e : ℕ) :
    IsMvpolyPolySuppLePred22 (X i ^ e : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]; exact abs_le_lem_2406 _ _

private theorem mvpoly_poly_deg_le_lem_8 {σ : Type} (i : σ) : IsMvpolyPolySuppLePred22 (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using mvpoly_poly_le_lem_266 i 1

private theorem artin_galois_le_of_mvpoly_poly_lem_28 {σ : Type} (P : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (-P) ≤ IsMvpolyPolySuppLePred22 P := by
  have h : -P = monomial 0 (-1) * P := by rw [← C_apply, C_neg, C_1, neg_one_mul]
  rw [h]
  exact (combinatorics_graph_le_of_mvpoly_poly_lem_26 _ _).trans
    (by simpa using Nat.mul_le_mul_right _ (abs_le_lem_2406 (σ := σ) 0 (-1)))

private theorem combinatorics_graph_le_of_mvpoly_poly_lem_30 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (rename f P) ≤ IsMvpolyPolySuppLePred22 P := by
  calc IsMvpolyPolySuppLePred22 (rename f P) = IsMvpolyPolySuppLePred22 (∑ a ∈ P.support, rename f (monomial a (P.coeff a))) := by
        conv_lhs => rw [P.as_sum, map_sum]
    _ ≤ ∑ a ∈ P.support, IsMvpolyPolySuppLePred22 (rename f (monomial a (P.coeff a))) := sum_le_of_mvpoly_poly_lem_34 _ _
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs :=
        Finset.sum_le_sum fun a _ => by rw [rename_monomial]; exact abs_le_lem_2406 _ _
    _ = IsMvpolyPolySuppLePred22 P := rfl

private theorem deriv_tot_deg_le_of_mvpoly_poly_lem_18 {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (pderiv i P) ≤ P.totalDegree * IsMvpolyPolySuppLePred22 P := by
  calc IsMvpolyPolySuppLePred22 (pderiv i P) = IsMvpolyPolySuppLePred22 (∑ a ∈ P.support, pderiv i (monomial a (P.coeff a))) := by
        conv_lhs => rw [P.as_sum, map_sum]
    _ ≤ ∑ a ∈ P.support, IsMvpolyPolySuppLePred22 (pderiv i (monomial a (P.coeff a))) := sum_le_of_mvpoly_poly_lem_34 _ _
    _ ≤ ∑ a ∈ P.support, P.totalDegree * (P.coeff a).natAbs := Finset.sum_le_sum fun a ha => by
        rw [pderiv_monomial]
        refine (abs_le_lem_2406 _ _).trans ?_
        rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
        exact Nat.mul_le_mul_right _
          ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree _ _))
    _ = P.totalDegree * IsMvpolyPolySuppLePred22 P := by rw [IsMvpolyPolySuppLePred22, Finset.mul_sum]

private theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun a ha => ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  have := Finsupp.degree_mono (tsub_le_self : a - Finsupp.single i 1 ≤ a)
  simpa [Finsupp.degree_apply, Finsupp.sum] using this

private theorem deriv_eq_of_mvpoly_poly_lem_214 {K σ : Type} [Field K] [CharZero K] [Fintype σ]
    (D : Derivation ℚ K K) (u : σ → K) (P : MvPolynomial σ ℤ) :
    D (aeval u P) = ∑ i, aeval u (pderiv i P) * D (u i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : aeval u (C c : MvPolynomial σ ℤ) = algebraMap ℚ K (c : ℚ) := by simp
    rw [h, D.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have h : ∀ i, aeval u (pderiv i (p * X j)) * D (u i) =
        aeval u (pderiv i p) * D (u i) * u j + if i = j then aeval u p * D (u j) else 0 := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        aeval_X]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]; ring
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ j]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp,
      ← Finset.sum_mul]
    ring

private theorem mvpoly_poly_tot_deg_le_lem_216 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (u : σ → K) {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (Q : Fin r → σ → MvPolynomial σ ℤ)
    (hQ : ∀ a l, aeval u (Q a l) = v a (u l)) (q R : ℕ) (hq : ∀ a l, (Q a l).totalDegree ≤ q)
    (hR : ∀ a l, IsMvpolyPolySuppLePred22 (Q a l) ≤ R) (P : MvPolynomial σ ℤ) :
    ∀ (m : ℕ) (a : Fin m → Fin r), ∃ P' : MvPolynomial σ ℤ, P'.totalDegree ≤ P.totalDegree + m * q ∧
      IsMvpolyPolySuppLePred22 P' ≤ IsMvpolyPolySuppLePred22 P * (card σ * (P.totalDegree + m * q) * R) ^ m ∧
      aeval u P' = abs_sum_exists_of_deg_lem (v ∘ a) (aeval u P) := by
  intro m
  induction m with
  | zero => intro a; exact ⟨P, by simp, by simp, by simp [abs_sum_exists_of_deg_lem]⟩
  | succ m ih =>
    intro a
    obtain ⟨P', IsPolyCoeffNatDegLePred6, hnorm, heq⟩ := ih (a ∘ Fin.succ)
    refine ⟨∑ i, pderiv i P' * Q (a 0) i, ?_, ?_, ?_⟩
    · refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
      have := deriv_tot_deg_le_of_mvpoly_poly_lem_30 i P'
      have := hq (a 0) i
      rw [add_mul, one_mul]
      omega
    · have hW : card σ * (P.totalDegree + m * q) * R ≤
          card σ * (P.totalDegree + (m + 1) * q) * R := by
        gcongr; omega
      have h_finrank_le_hyp_42 : P'.totalDegree ≤ P.totalDegree + (m + 1) * q := by rw [add_mul]; omega
      calc IsMvpolyPolySuppLePred22 (∑ i, pderiv i P' * Q (a 0) i)
          ≤ ∑ i : σ, P'.totalDegree * IsMvpolyPolySuppLePred22 P' * R :=
            (sum_le_of_mvpoly_poly_lem_34 _ _).trans (Finset.sum_le_sum fun i _ => (combinatorics_graph_le_of_mvpoly_poly_lem_26 _ _).trans
              (Nat.mul_le_mul (deriv_tot_deg_le_of_mvpoly_poly_lem_18 i P') (hR (a 0) i)))
        _ = card σ * (P'.totalDegree * IsMvpolyPolySuppLePred22 P' * R) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ card σ * ((P.totalDegree + (m + 1) * q) *
              (IsMvpolyPolySuppLePred22 P * (card σ * (P.totalDegree + (m + 1) * q) * R) ^ m) * R) := by
            gcongr
            exact hnorm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW m))
        _ = IsMvpolyPolySuppLePred22 P * (card σ * (P.totalDegree + (m + 1) * q) * R) ^ (m + 1) := by ring
    · rw [map_sum]
      simp only [map_mul, hQ]
      rw [← deriv_eq_of_mvpoly_poly_lem_214, heq, Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.ConvexMeasureNs62.matrix_linear_eq_lem_2640]
      rfl

private theorem mvpoly_poly_prod_le_lem {σ : Type} : IsMvpolyPolySuppLePred22 (1 : MvPolynomial σ ℤ) ≤ 1 := by
  rw [← C_1, C_apply]; exact abs_le_lem_2406 _ _

private theorem prod_le_of_mvpoly_poly_lem_12 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, IsMvpolyPolySuppLePred22 (f i) ≤ 1) : IsMvpolyPolySuppLePred22 (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_prod_le_lem (σ := σ)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine (combinatorics_graph_le_of_mvpoly_poly_lem_26 _ _).trans ?_
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun l hl => h l (Finset.mem_insert_of_mem hl)
    calc IsMvpolyPolySuppLePred22 (f i) * IsMvpolyPolySuppLePred22 (∏ l ∈ s, f l) ≤ 1 * 1 := Nat.mul_le_mul h1 h2
      _ = 1 := rfl

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hn⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hn.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem core_arithmetic_mem_lem_502 (G : ℕ → ℕ) (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G)
    (hD : IsSumExistsPred128 G) (CoreArithmeticNs812 : ComplexAnalyticNs64) (r g : ℕ) (v : Fin r → Derivation ℚ CoreArithmeticNs812.K CoreArithmeticNs812.K)
    (hX : CoreArithmeticNs812.PolynomialRingsNs10 g) (core_arithmetic_eq_lem_15176 : CoreArithmeticNs812.MatrixLinearNs220 g v) :
    ∃ (σ : Type) (_ : Fintype σ) (u : σ → CoreArithmeticNs812.K) (j : Fin CoreArithmeticNs812.s → σ)
      (Q : Fin r → σ → MvPolynomial σ ℤ),
      card σ ≤ g + g * g ∧ (∀ l, AlgOfSize (G (G (G g))) CoreArithmeticNs812.y (u l)) ∧ (∀ i, u (j i) = CoreArithmeticNs812.T i) ∧
      (∀ a l, aeval u (Q a l) = v a (u l)) ∧ (∀ a l, (Q a l).totalDegree ≤ 2 * G (G g) + 3) ∧
      ∀ a l, IsMvpolyPolySuppLePred22 (Q a l) ≤ (g + 1) * (G (G g) + 1) * 4 ^ G (G g) := by
  classical
  have hX' : Sized2 g CoreArithmeticNs812.toPolynomialRingsNs44 CoreArithmeticNs812.y CoreArithmeticNs812.c CoreArithmeticNs812.w := hX
  obtain ⟨hind, -, htop, hcard, hc, hw, hT⟩ := hX'
  let ξ := CoreArithmeticNs812.γ ⊕ CoreArithmeticNs812.ι ⊕ Fin CoreArithmeticNs812.s
  let x : ξ → CoreArithmeticNs812.K := Sum.elim CoreArithmeticNs812.c (Sum.elim CoreArithmeticNs812.w CoreArithmeticNs812.T)
  have h_exp_card_le_hyp_2 : card ξ ≤ g := by
    simp only [ξ, Fintype.card_sum, Fintype.card_fin] at hcard ⊢; omega
  have hx : ∀ l, AlgOfSize g CoreArithmeticNs812.y (x l) := by
    rintro (k | l | i)
    · exact hc k
    · exact hw l
    · exact hT i
  have hgen : ∀ f : CoreArithmeticNs812.K, f ∈ gen x := by
    intro f
    have hle : gen (Sum.elim CoreArithmeticNs812.c CoreArithmeticNs812.w) ≤ gen x := by
      refine IntermediateField.adjoin.mono ℚ _ _ ?_
      rintro _ ⟨k | l, rfl⟩
      · exact ⟨Sum.inl k, rfl⟩
      · exact ⟨Sum.inr (Sum.inl l), rfl⟩
    exact hle (htop ▸ IntermediateField.mem_top)
  let E : ArtinGaloisNs758 := { K := CoreArithmeticNs812.K, τ := Fin CoreArithmeticNs812.m ⊕ Fin CoreArithmeticNs812.s, y := CoreArithmeticNs812.y, indep := hind }
  obtain ⟨hr, hvf, -, -⟩ := hD CoreArithmeticNs812 g (Fin r) v hX core_arithmetic_eq_lem_15176
  rw [Fintype.card_fin] at hr
  have h_le_hyp_13138 : g ≤ G g := (hG.core_arithmetic_le_lem_36 g).le
  have hgd : g ≤ G (G g) := h_le_hyp_13138.trans (hG.core_arithmetic_le_lem_36 _).le
  have sumDef_588 : E.ConvexMeasureNs1988 (G g) x := by
    refine ⟨?_, h_exp_card_le_hyp_2.trans h_le_hyp_13138, fun l => artin_galois_prop_lem_3028 h_le_hyp_13138 (hx l)⟩
    show card (Fin CoreArithmeticNs812.m ⊕ Fin CoreArithmeticNs812.s) ≤ G g
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard ⊢; omega
  have hquot : ∀ a l, QuotOfSize (G (G g)) x (v a (x l)) := fun a l =>
    hS.2.2.2.2.1 E (G g) ξ x (v a (x l)) sumDef_588 (hvf a _ (hx l)) (hgen _)
  choose A B hA hB hB0 hAB using hquot
  obtain ⟨d, hd⟩ : ∃ d, d = G (G g) := ⟨_, rfl⟩
  rw [← hd] at hA hB hgd ⊢
  let σ := ξ ⊕ (Fin r × ξ)
  obtain ⟨u, hul, complex_analytic_ne_zero_lem_68⟩ : ∃ u : σ → CoreArithmeticNs812.K, (∀ l, u (Sum.inl l) = x l) ∧
      ∀ p : Fin r × ξ, u (Sum.inr p) = (aeval x (B p.1 p.2))⁻¹ :=
    ⟨Sum.elim x _, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨QL, h_eq_hyp_9128⟩ : ∃ QL : Fin r → ξ → MvPolynomial σ ℤ,
      ∀ a l, QL a l = rename Sum.inl (A a l) * X (Sum.inr (a, l)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨PolynomialRingsNs134, hQR⟩ : ∃ PolynomialRingsNs134 : Fin r → Fin r × ξ → MvPolynomial σ ℤ, ∀ a p, PolynomialRingsNs134 a p =
      -(X (Sum.inr p) ^ 2 * ∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l) :=
    ⟨_, fun _ _ => rfl⟩
  have hxu : ∀ P : MvPolynomial ξ ℤ, aeval u (rename Sum.inl P) = aeval x P := fun P => by
    rw [aeval_rename, show u ∘ Sum.inl = x from funext hul]
  have hvx : ∀ a l, aeval u (QL a l) = v a (x l) := fun a l => by
    rw [h_eq_hyp_9128, map_mul, hxu, aeval_X, complex_analytic_ne_zero_lem_68, ← hAB, mul_right_comm, mul_inv_cancel₀ (hB0 a l), one_mul]
  have h_step_hyp_868 : ∀ a p, aeval u (PolynomialRingsNs134 a p) = v a (u (Sum.inr p)) := fun a p => by
    rw [hQR, complex_analytic_ne_zero_lem_68, Derivation.leibniz_inv, deriv_eq_of_mvpoly_poly_lem_214]
    simp only [map_neg, map_mul, map_pow, map_sum, hxu, aeval_X, complex_analytic_ne_zero_lem_68, hvx, smul_eq_mul, neg_mul]
  have h_step_hyp_24618 : ∀ p : Fin r × ξ, ∀ l,
      (rename Sum.inl (pderiv l (B p.1 p.2)) : MvPolynomial σ ℤ).totalDegree ≤ d ∧
      IsMvpolyPolySuppLePred22 (rename Sum.inl (pderiv l (B p.1 p.2)) : MvPolynomial σ ℤ) ≤ d * 2 ^ d := fun p l =>
    ⟨(totalDegree_rename_le _ _).trans ((deriv_tot_deg_le_of_mvpoly_poly_lem_30 _ _).trans (hB p.1 p.2).1),
      (combinatorics_graph_le_of_mvpoly_poly_lem_30 _ _).trans ((deriv_tot_deg_le_of_mvpoly_poly_lem_18 _ _).trans
        (Nat.mul_le_mul (hB p.1 p.2).1 (hB p.1 p.2).2))⟩
  have h_ne_zero_hyp_1758 : ∀ a l, (QL a l).totalDegree ≤ d + 1 ∧ IsMvpolyPolySuppLePred22 (QL a l) ≤ 2 ^ d := fun a l => by
    rw [h_eq_hyp_9128]
    refine ⟨(totalDegree_mul _ _).trans ?_, (combinatorics_graph_le_of_mvpoly_poly_lem_26 _ _).trans ?_⟩
    · rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl : ξ → σ) (A a l)).trans (hA a l).1
      omega
    · have := (combinatorics_graph_le_of_mvpoly_poly_lem_30 (Sum.inl : ξ → σ) (A a l)).trans (hA a l).2
      have := mvpoly_poly_deg_le_lem_8 (Sum.inr (a, l) : σ)
      calc _ ≤ 2 ^ d * 1 := Nat.mul_le_mul ‹_› ‹_›
        _ = 2 ^ d := mul_one _
  have h4 : (2 : ℕ) ^ d * 2 ^ d = 4 ^ d := by rw [← mul_pow]; norm_num
  have hRb : ∀ a p, (PolynomialRingsNs134 a p).totalDegree ≤ 2 * d + 3 ∧
      IsMvpolyPolySuppLePred22 (PolynomialRingsNs134 a p) ≤ g * (d * 4 ^ d) := fun a p => by
    rw [hQR]
    refine ⟨?_, (artin_galois_le_of_mvpoly_poly_lem_28 _).trans ((combinatorics_graph_le_of_mvpoly_poly_lem_26 _ _).trans ?_)⟩
    · rw [totalDegree_neg]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X_pow]
      have : (∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l).totalDegree ≤ 2 * d + 1 :=
        totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans (by
          have := (h_step_hyp_24618 p l).1; have := (h_ne_zero_hyp_1758 a l).1; omega)
      omega
    · calc IsMvpolyPolySuppLePred22 (X (Sum.inr p) ^ 2 : MvPolynomial σ ℤ) *
            IsMvpolyPolySuppLePred22 (∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l)
          ≤ 1 * ∑ l : ξ, d * 2 ^ d * 2 ^ d :=
            Nat.mul_le_mul (mvpoly_poly_le_lem_266 _ _) ((sum_le_of_mvpoly_poly_lem_34 _ _).trans
              (Finset.sum_le_sum fun l _ => (combinatorics_graph_le_of_mvpoly_poly_lem_26 _ _).trans
                (Nat.mul_le_mul (h_step_hyp_24618 p l).2 (h_ne_zero_hyp_1758 a l).2)))
        _ = card ξ * (d * 4 ^ d) := by
            rw [one_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc, h4]
        _ ≤ g * (d * 4 ^ d) := Nat.mul_le_mul_right _ h_exp_card_le_hyp_2
  refine ⟨σ, inferInstance, u, fun i => Sum.inl (Sum.inr (Sum.inr i)),
    fun a => Sum.elim (QL a) (PolynomialRingsNs134 a), ?_, ?_, fun i => hul _, ?_, ?_, ?_⟩
  · simp only [σ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add h_exp_card_le_hyp_2 (Nat.mul_le_mul (hr.trans
      (by simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega)) h_exp_card_le_hyp_2)
  · rintro (l | p)
    · rw [hul]; exact artin_galois_prop_lem_3028 (hgd.trans (hG.core_arithmetic_le_lem_36 _).le) (hx l)
    · rw [complex_analytic_ne_zero_lem_68]
      have hxd : ∀ l, AlgOfSize d E.y (x l) := fun l => artin_galois_prop_lem_3028 hgd (hx l)
      have := (hS.2.1 E d ξ).1 x _ hxd ⟨1, B p.1 p.2,
        ⟨by simp, mvpoly_poly_prod_le_lem.trans Nat.one_le_two_pow⟩,
        hB p.1 p.2, hB0 p.1 p.2, by rw [map_one, mul_inv_cancel₀ (hB0 p.1 p.2)]⟩
      exact this
  · rintro a (l | p)
    · rw [hul]; exact hvx a l
    · exact h_step_hyp_868 a p
  · rintro a (l | p)
    · exact (h_ne_zero_hyp_1758 a l).1.trans (by omega)
    · exact (hRb a p).1
  · have hR : 2 ^ d ≤ (g + 1) * (d + 1) * 4 ^ d := by
      calc 2 ^ d ≤ 1 * 1 * 4 ^ d := by
            rw [one_mul, one_mul, ← h4]; exact Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ _ := by gcongr <;> omega
    rintro a (l | p)
    · exact (h_ne_zero_hyp_1758 a l).2.trans hR
    · refine (hRb a p).2.trans ?_
      calc g * (d * 4 ^ d) ≤ (g + 1) * ((d + 1) * 4 ^ d) := by gcongr <;> omega
        _ = _ := by ring

private theorem witt_subspace_le_lem_1068 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g b : ℕ} (hgb : g ≤ b) :
    2 * G (G g) + 3 ≤ G^[4] b ∧ (g + 1) * (G (G g) + 1) * 4 ^ G (G g) ≤ G^[5] b ∧
      g + g * g ≤ G^[2] b := by
  have hd : G (G g) ≤ G^[2] b := hG.core_arithmetic_le_lem_2330 (i := 2) le_rfl hgb
  have h_step_hyp_54196 : 1000 ≤ G^[2] b := hG.core_arithmetic_le_lem_2840 b
  have hg0 : g ≤ G^[0] b := hgb
  have hg2 : g ≤ G^[2] b := hG.up hg0 (by norm_num)
  have h2 : 2 ≤ G^[2] b := le_trans (by norm_num) h_step_hyp_54196
  have h1 : 1 ≤ G^[2] b := le_trans (by norm_num) h_step_hyp_54196
  have h4 : 4 ≤ G^[2] b := le_trans (by norm_num) h_step_hyp_54196
  refine ⟨hG.log_le_lem_14 (hG.tensor_liouville_le_lem_8 h2 hd) (hG.up (le_trans (by norm_num) h_step_hyp_54196) (by norm_num)), ?_,
    hG.log_le_lem_14 (hG.up hg0 (by norm_num)) (hG.tensor_liouville_le_lem_8 hg0 hg0)⟩
  exact hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 (hG.log_le_lem_14 hg2 h1) (hG.log_le_lem_14 hd h1))
    (hG.up (hG.artin_galois_le_of_nat_deg_lem h4 hd) (by norm_num))

theorem artin_galois_eq_lem_832 : IsMatrixLinearEqPred210 := by
  intro G G' hL hS hD CoreArithmeticNs812 r g v hX core_arithmetic_eq_lem_15176
  classical
  have hG : CoreArithmeticNs3170 G := hL.1
  obtain ⟨σ, _, u, j, Q, hN, hsize, hj, hQ, hq, hR⟩ := core_arithmetic_mem_lem_502 G hG hS hD CoreArithmeticNs812 r g v hX core_arithmetic_eq_lem_15176
  obtain ⟨h_step_hyp_23992, -, h_ne_zero_hyp_1574⟩ := witt_subspace_le_lem_1068 hG (le_refl g)
  let e := Fintype.equivFin σ
  refine ⟨card σ, u ∘ e.symm, hL.le (hN.trans h_ne_zero_hyp_1574) (by norm_num),
    fun l => artin_galois_prop_lem_3028 ?_ (hsize _), fun n k m i a b => ?_⟩
  · exact hL.le (i := 3) (b := g) le_rfl (by norm_num)
  let P₀ : MvPolynomial σ ℤ := ∏ l, X (j (i l)) ^ (b l : ℕ)
  have hP₀ : aeval u P₀ = power_2 (CoreArithmeticNs812.T ∘ i) b := by
    simp only [P₀, power_2, map_prod, map_pow, aeval_X, hj, Function.comp_apply]
  have h_le_hyp_922 : P₀.totalDegree ≤ n * k := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ l, (X (j (i l)) ^ (b l : ℕ) : MvPolynomial σ ℤ).totalDegree
        ≤ ∑ _l : Fin n, k := Finset.sum_le_sum fun l _ => by
          rw [totalDegree_X_pow]; exact (b l).2.le
      _ = n * k := by simp
  have h_step_hyp_60406 : IsMvpolyPolySuppLePred22 P₀ ≤ 1 := prod_le_of_mvpoly_poly_lem_12 _ _ fun l _ => mvpoly_poly_le_lem_266 _ _
  obtain ⟨P', IsPolyCoeffNatDegLePred6, hnorm, heq⟩ := mvpoly_poly_tot_deg_le_lem_216 u v Q hQ _ _ hq hR P₀ m a
  set q := 2 * G (G g) + 3
  set R := (g + 1) * (G (G g) + 1) * 4 ^ G (G g)
  set matrix_det_ne_zero_of_lin_indep_lem_4 := g + n + k + m
  obtain ⟨hqb, hRb, h_le_hyp_4398⟩ := witt_subspace_le_lem_1068 hG (show g ≤ matrix_det_ne_zero_of_lin_indep_lem_4 by omega)
  have hn : n ≤ G^[0] matrix_det_ne_zero_of_lin_indep_lem_4 := show n ≤ matrix_det_ne_zero_of_lin_indep_lem_4 by omega
  have hk : k ≤ G^[0] matrix_det_ne_zero_of_lin_indep_lem_4 := show k ≤ matrix_det_ne_zero_of_lin_indep_lem_4 by omega
  have hm : m ≤ G^[0] matrix_det_ne_zero_of_lin_indep_lem_4 := show m ≤ matrix_det_ne_zero_of_lin_indep_lem_4 by omega
  have hnk : n * k ≤ G^[1] matrix_det_ne_zero_of_lin_indep_lem_4 := hG.tensor_liouville_le_lem_8 hn hk
  have matrix_linear_iff_lem_194 : m * q ≤ G^[5] matrix_det_ne_zero_of_lin_indep_lem_4 := hG.tensor_liouville_le_lem_8 (hG.up hm (by norm_num)) hqb
  have h_le_hyp_9930 : n * k + m * q ≤ G^[6] matrix_det_ne_zero_of_lin_indep_lem_4 := hG.log_le_lem_14 (hG.up hnk (by norm_num)) matrix_linear_iff_lem_194
  have hW : card σ * (n * k + m * q) * R ≤ G^[8] matrix_det_ne_zero_of_lin_indep_lem_4 :=
    hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 (hG.up (hN.trans h_le_hyp_4398) (by norm_num)) h_le_hyp_9930) (hG.up hRb (by norm_num))
  have h_step_hyp_59764 : (card σ * (n * k + m * q) * R) ^ m ≤ G^[9] matrix_det_ne_zero_of_lin_indep_lem_4 := hG.artin_galois_le_of_nat_deg_lem hW (hG.up hm (by norm_num))
  refine ⟨rename e P', ?_, ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_rename_le _ _).trans (IsPolyCoeffNatDegLePred6.trans ?_)
    have := hL.le h_step_hyp_23992 (by norm_num)
    have : m * q ≤ G' g * m := by rw [mul_comm]; exact Nat.mul_le_mul_right _ this
    omega
  · refine (totalDegree_rename_le _ _).trans (IsPolyCoeffNatDegLePred6.trans ?_)
    exact (Nat.add_le_add_right h_le_hyp_922 _).trans (hL.le h_le_hyp_9930 (by norm_num))
  · show IsMvpolyPolySuppLePred22 (rename e P') ≤ 2 ^ G' matrix_det_ne_zero_of_lin_indep_lem_4
    refine (combinatorics_graph_le_of_mvpoly_poly_lem_30 _ _).trans (hnorm.trans ?_)
    calc IsMvpolyPolySuppLePred22 P₀ * (card σ * (P₀.totalDegree + m * q) * R) ^ m
        ≤ 1 * (card σ * (n * k + m * q) * R) ^ m := by gcongr
      _ ≤ G' matrix_det_ne_zero_of_lin_indep_lem_4 := by rw [one_mul]; exact hL.le h_step_hyp_59764 (by norm_num)
      _ ≤ 2 ^ G' matrix_det_ne_zero_of_lin_indep_lem_4 := (Nat.lt_two_pow_self).le
  · rw [aeval_rename, show (u ∘ e.symm) ∘ e = u from funext fun l => by simp [e], heq, hP₀]

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
