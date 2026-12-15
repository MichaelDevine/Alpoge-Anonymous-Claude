import Proofs.ArtinGalois.ArtinGaloisNs1930ModelCoreArithmeticNs2430

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {K : Type} [Field K] [NumberField K]

def IsMvpolyPolySuppLePred4 (P : (𝓞 K)[X][X]) : ℝ :=
  ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, house (((P.coeff i).coeff j : 𝓞 K) : K)

section h_step_hyp_1384
variable {R : Type*} [Semiring R] (f : R → ℝ)

private def mvpolyPolySuppDef_64 (p : R[X]) : ℝ := ∑ j ∈ p.support, f (p.coeff j)

variable {f}

private theorem coeff_sum_mem_of_mvpoly_poly_lem_74 (h0 : f 0 = 0) {p : R[X]} {s : Finset ℕ}
    (hs : p.support ⊆ s) :
    mvpolyPolySuppDef_64 f p = ∑ j ∈ s, f (p.coeff j) :=
  Finset.sum_subset hs fun _ _ hj => by rw [notMem_support_iff.mp hj, h0]

private theorem mvpoly_poly_norm_le_lem_2 (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : 0 ≤ mvpolyPolySuppDef_64 f p :=
  Finset.sum_nonneg fun _ _ => hnn _

private theorem coeff_le_lem_16 (h0 : f 0 = 0) (hnn : ∀ a, 0 ≤ f a) (p : R[X]) (j : ℕ) :
    f (p.coeff j) ≤ mvpolyPolySuppDef_64 f p := by
  by_cases hj : j ∈ p.support
  · exact Finset.single_le_sum (f := fun i => f (p.coeff i)) (fun i _ => hnn _) hj
  · rw [notMem_support_iff.mp hj, h0]
    exact mvpoly_poly_norm_le_lem_2 hnn p

private theorem mvpoly_poly_eq_zero_lem_244 : mvpolyPolySuppDef_64 f (0 : R[X]) = 0 := by
  simp [mvpolyPolySuppDef_64]

private theorem mvpoly_poly_supp_eq_zero_lem_20 (h0 : f 0 = 0) (n : ℕ) (c : R) : mvpolyPolySuppDef_64 f (monomial n c) =
    f c := by
  rw [coeff_sum_mem_of_mvpoly_poly_lem_74 h0 (support_monomial_subset n c), Finset.sum_singleton,
      coeff_monomial_same]

private theorem abelian_heights_le_of_mvpoly_poly_lem_14 (h0 : f 0 = 0) (matrix_linear_le_lem_250 : ∀ a b, f (a + b) ≤ f a + f b) (p q : R[X]) :
    mvpolyPolySuppDef_64 f (p + q) ≤ mvpolyPolySuppDef_64 f p + mvpolyPolySuppDef_64 f q := by
  rw [coeff_sum_mem_of_mvpoly_poly_lem_74 h0 (support_add (p := p) (q := q)),
    coeff_sum_mem_of_mvpoly_poly_lem_74 h0 (Finset.subset_union_left (s₂ := q.support)),
    coeff_sum_mem_of_mvpoly_poly_lem_74 h0 (Finset.subset_union_right (s₁ := p.support)),
        ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by rw [coeff_add]; exact matrix_linear_le_lem_250 _ _

private theorem sum_le_of_mvpoly_poly_lem_10 (h0 : f 0 = 0) (matrix_linear_le_lem_250 : ∀ a b, f (a + b) ≤ f a + f b) {ι : Type*}
    (s : Finset ι) (g : ι → R[X]) : mvpolyPolySuppDef_64 f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_64 f (g i) :=
  Finset.le_sum_of_subadditive (mvpolyPolySuppDef_64 f) mvpoly_poly_eq_zero_lem_244.le (abelian_heights_le_of_mvpoly_poly_lem_14 h0 matrix_linear_le_lem_250) s g

private theorem polynomial_rings_le_of_mvpoly_poly_lem_154 (h0 : f 0 = 0) (matrix_linear_le_lem_250 : ∀ a b, f (a + b) ≤ f a + f b)
    (hmul : ∀ a b, f (a * b) ≤ f a * f b) (p q : R[X]) :
    mvpolyPolySuppDef_64 f (p * q) ≤ mvpolyPolySuppDef_64 f p * mvpolyPolySuppDef_64 f q := by
  calc mvpolyPolySuppDef_64 f (p * q)
      = mvpolyPolySuppDef_64 f (∑ i ∈ p.support, ∑ j ∈ q.support,
          monomial (i + j) (p.coeff i * q.coeff j)) := by
        rw [mul_eq_sum_sum]; rfl
    _ ≤ ∑ i ∈ p.support, mvpolyPolySuppDef_64 f (∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j)) :=
        sum_le_of_mvpoly_poly_lem_10 h0 matrix_linear_le_lem_250 _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, mvpolyPolySuppDef_64 f (monomial (i + j) (p.coeff i * q.coeff j)) :=
        Finset.sum_le_sum fun i _ => sum_le_of_mvpoly_poly_lem_10 h0 matrix_linear_le_lem_250 _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, f (p.coeff i) * f (q.coeff j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [mvpoly_poly_supp_eq_zero_lem_20 h0]; exact hmul _ _
    _ = mvpolyPolySuppDef_64 f p * mvpolyPolySuppDef_64 f q := by rw [mvpolyPolySuppDef_64, mvpolyPolySuppDef_64, Finset.sum_mul_sum]

private theorem artin_galois_le_lem_1282 (h0 : f 0 = 0) (matrix_linear_le_lem_250 : ∀ a b, f (a + b) ≤ f a + f b) (m : ℕ) (a : R) :
    f (m • a) ≤ m * f a := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [succ_nsmul]
    push_cast
    linarith [matrix_linear_le_lem_250 (m • a) a]

private theorem deriv_nat_deg_le_lem_6 (h0 : f 0 = 0) (matrix_linear_le_lem_250 : ∀ a b, f (a + b) ≤ f a + f b)
    (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : mvpolyPolySuppDef_64 f (derivative p) ≤ p.natDegree * mvpolyPolySuppDef_64 f p := by
  calc mvpolyPolySuppDef_64 f (derivative p)
      = mvpolyPolySuppDef_64 f (∑ n ∈ p.support, C (p.coeff n * n) * X ^ (n - 1)) := by
        rw [derivative_apply]; rfl
    _ ≤ ∑ n ∈ p.support, mvpolyPolySuppDef_64 f (C (p.coeff n * n) * X ^ (n - 1)) := sum_le_of_mvpoly_poly_lem_10 h0 matrix_linear_le_lem_250 _ _
    _ ≤ ∑ n ∈ p.support, (p.natDegree : ℝ) * f (p.coeff n) := Finset.sum_le_sum fun n hn => by
        rw [C_mul_X_pow_eq_monomial, mvpoly_poly_supp_eq_zero_lem_20 h0, ← nsmul_eq_mul']
        exact (artin_galois_le_lem_1282 h0 matrix_linear_le_lem_250 n _).trans <| mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (le_natDegree_of_mem_supp n hn)) (hnn _)
    _ = p.natDegree * mvpolyPolySuppDef_64 f p := by rw [mvpolyPolySuppDef_64, Finset.mul_sum]

end h_step_hyp_1384

private def artinGaloisDef_916 (a : 𝓞 K) : ℝ := house (a : K)

private theorem artin_galois_eq_zero_lem_736 : artinGaloisDef_916 (0 : 𝓞 K) = 0 := by
  simp [artinGaloisDef_916, house]

private theorem artin_galois_le_lem_2612 (a : 𝓞 K) : 0 ≤ artinGaloisDef_916 a := house_nonneg _

private theorem artin_galois_le_lem_1580 (a b : 𝓞 K) : artinGaloisDef_916 (a + b) ≤ artinGaloisDef_916 a + artinGaloisDef_916 b := by
  simpa [artinGaloisDef_916] using house_add_le (a : K) b

private theorem artin_galois_le_lem_746 (a b : 𝓞 K) : artinGaloisDef_916 (a * b) ≤ artinGaloisDef_916 a * artinGaloisDef_916 b := by
  simpa [artinGaloisDef_916] using house_mul_le (a : K) b

private def artinGaloisDef_1306 (p : (𝓞 K)[X]) : ℝ := mvpolyPolySuppDef_64 artinGaloisDef_916 p

private theorem artin_galois_eq_zero_lem_522 : artinGaloisDef_1306 (0 : (𝓞 K)[X]) = 0 := mvpoly_poly_eq_zero_lem_244

private theorem artin_galois_le_lem_968 (p : (𝓞 K)[X]) : 0 ≤ artinGaloisDef_1306 p :=
  mvpoly_poly_norm_le_lem_2 artin_galois_le_lem_2612 p

private theorem artin_galois_le_lem_3382 (p q : (𝓞 K)[X]) :
    artinGaloisDef_1306 (p + q) ≤ artinGaloisDef_1306 p + artinGaloisDef_1306 q :=
  abelian_heights_le_of_mvpoly_poly_lem_14 artin_galois_eq_zero_lem_736 artin_galois_le_lem_1580 p q

private theorem artin_galois_le_lem_1536 (p q : (𝓞 K)[X]) :
    artinGaloisDef_1306 (p * q) ≤ artinGaloisDef_1306 p * artinGaloisDef_1306 q :=
  polynomial_rings_le_of_mvpoly_poly_lem_154 artin_galois_eq_zero_lem_736 artin_galois_le_lem_1580 artin_galois_le_lem_746 p q

private theorem artin_galois_le_lem_1332 (P : (𝓞 K)[X][X]) : IsMvpolyPolySuppLePred4 P = mvpolyPolySuppDef_64 artinGaloisDef_1306 P := rfl

theorem mvpoly_poly_supp_le_lem_44 (P : (𝓞 K)[X][X]) : 0 ≤ IsMvpolyPolySuppLePred4 P :=
  mvpoly_poly_norm_le_lem_2 artin_galois_le_lem_968 P

theorem coeff_le_of_mvpoly_poly_lem_24 (P : (𝓞 K)[X][X]) (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ IsMvpolyPolySuppLePred4 P :=
  (coeff_le_lem_16 artin_galois_eq_zero_lem_736 artin_galois_le_lem_2612 (P.coeff i) j).trans
    ((coeff_le_lem_16 artin_galois_eq_zero_lem_522 artin_galois_le_lem_968 P i).trans_eq (artin_galois_le_lem_1332 P).symm)

theorem supp_coeff_sum_mem_lem_2 (p : (𝓞 K)[X]) :
    IsMvpolyPolySuppLePred4 (C p) = ∑ j ∈ p.support, house ((p.coeff j : 𝓞 K) : K) := by
  rw [artin_galois_le_lem_1332, ← monomial_zero_left, mvpoly_poly_supp_eq_zero_lem_20 artin_galois_eq_zero_lem_522]
  rfl

theorem polynomial_rings_le_of_mvpoly_poly_lem_38 (P Q : (𝓞 K)[X][X]) : IsMvpolyPolySuppLePred4 (P + Q) ≤ IsMvpolyPolySuppLePred4 P + IsMvpolyPolySuppLePred4 Q :=
  abelian_heights_le_of_mvpoly_poly_lem_14 artin_galois_eq_zero_lem_522 artin_galois_le_lem_3382 P Q

theorem polynomial_rings_le_of_mvpoly_poly_lem_82 (P Q : (𝓞 K)[X][X]) : IsMvpolyPolySuppLePred4 (P * Q) ≤ IsMvpolyPolySuppLePred4 P * IsMvpolyPolySuppLePred4 Q :=
  polynomial_rings_le_of_mvpoly_poly_lem_154 artin_galois_eq_zero_lem_522 artin_galois_le_lem_3382 artin_galois_le_lem_1536 P Q

theorem polynomial_rings_le_of_mvpoly_poly_lem_54 (P : (𝓞 K)[X][X]) (n : ℕ) : IsMvpolyPolySuppLePred4 (P ^ n) ≤ max 1 (IsMvpolyPolySuppLePred4 P) ^ n := by
  induction n with
  | zero =>
    have h1 : house (1 : K) = 1 := by simpa using house_pow (1 : K) 0
    rw [pow_zero, pow_zero, artin_galois_le_lem_1332, ← C_1, ← monomial_zero_left,
      mvpoly_poly_supp_eq_zero_lem_20 artin_galois_eq_zero_lem_522, artinGaloisDef_1306, ← C_1, ← monomial_zero_left,
      mvpoly_poly_supp_eq_zero_lem_20 artin_galois_eq_zero_lem_736, artinGaloisDef_916]
    simp [h1]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans <| mul_le_mul ih (le_max_right _ _) (mvpoly_poly_supp_le_lem_44 P)
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) n)

theorem deriv_nat_deg_le_lem_4 (P : (𝓞 K)[X][X]) :
    IsMvpolyPolySuppLePred4 (derivative P) ≤ P.natDegree * IsMvpolyPolySuppLePred4 P :=
  deriv_nat_deg_le_lem_6 artin_galois_eq_zero_lem_522 artin_galois_le_lem_3382 artin_galois_le_lem_968 P

theorem deriv_le_of_coeff_nat_deg_lem_4 (P : (𝓞 K)[X][X]) (n : ℕ) (hn : ∀ i, (P.coeff i).natDegree ≤ n) :
    IsMvpolyPolySuppLePred4 (P.sum fun i p => monomial i (derivative p)) ≤ n * IsMvpolyPolySuppLePred4 P := by
  rw [artin_galois_le_lem_1332, artin_galois_le_lem_1332, Polynomial.sum_def]
  calc mvpolyPolySuppDef_64 artinGaloisDef_1306 (∑ i ∈ P.support, monomial i (derivative (P.coeff i)))
      ≤ ∑ i ∈ P.support, mvpolyPolySuppDef_64 artinGaloisDef_1306 (monomial i (derivative (P.coeff i))) :=
        sum_le_of_mvpoly_poly_lem_10 artin_galois_eq_zero_lem_522 artin_galois_le_lem_3382 _ _
    _ ≤ ∑ i ∈ P.support, (n : ℝ) * artinGaloisDef_1306 (P.coeff i) := Finset.sum_le_sum fun i _ => by
        rw [mvpoly_poly_supp_eq_zero_lem_20 artin_galois_eq_zero_lem_522]
        exact (deriv_nat_deg_le_lem_6 artin_galois_eq_zero_lem_736 artin_galois_le_lem_1580 artin_galois_le_lem_2612 _).trans <|
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn i)) (artin_galois_le_lem_968 _)
    _ = n * mvpolyPolySuppDef_64 artinGaloisDef_1306 P := by rw [mvpolyPolySuppDef_64, Finset.mul_sum]

private theorem exp_coeff_le_lem_2 {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (h : Sized2 P n Λ)
    (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ Real.exp Λ := by
  have hl := (h.2 i).2 j
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at hl
  exact (le_max_right _ _).trans hl

theorem exp_le_lem_288 {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (h : Sized2 P n Λ) :
    IsMvpolyPolySuppLePred4 P ≤ (n + 1) ^ 2 * Real.exp Λ := by
  rw [artin_galois_le_lem_1332, coeff_sum_mem_of_mvpoly_poly_lem_74 artin_galois_eq_zero_lem_522
      (supp_subset_range (Nat.lt_succ_of_le h.1))]
  calc ∑ i ∈ Finset.range (n + 1), artinGaloisDef_1306 (P.coeff i)
      ≤ ∑ i ∈ Finset.range (n + 1), ((n + 1) * Real.exp Λ : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [artinGaloisDef_1306, coeff_sum_mem_of_mvpoly_poly_lem_74 artin_galois_eq_zero_lem_736
          (supp_subset_range (Nat.lt_succ_of_le (h.2 i).1))]
        calc ∑ j ∈ Finset.range (n + 1), artinGaloisDef_916 ((P.coeff i).coeff j)
            ≤ ∑ j ∈ Finset.range (n + 1), Real.exp Λ :=
              Finset.sum_le_sum fun j _ => exp_coeff_le_lem_2 h i j
          _ = (n + 1) * Real.exp Λ := by simp
    _ = (n + 1) ^ 2 * Real.exp Λ := by simp; ring

theorem artin_galois_prop_of_exp_coeff_lem {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (IsPolyCoeffNatDegLePred6 : P.natDegree ≤ n)
    (h_finrank_le_hyp_42 : ∀ i, (P.coeff i).natDegree ≤ n) (h : IsMvpolyPolySuppLePred4 P ≤ Real.exp Λ) : Sized2 P n Λ := by
  refine ⟨IsPolyCoeffNatDegLePred6, fun i => ⟨h_finrank_le_hyp_42 i, fun j => ?_⟩⟩
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp hΛ) ((coeff_le_of_mvpoly_poly_lem_24 P i j).trans h)

end ExplicitBounds.ArtinGaloisNs1930
