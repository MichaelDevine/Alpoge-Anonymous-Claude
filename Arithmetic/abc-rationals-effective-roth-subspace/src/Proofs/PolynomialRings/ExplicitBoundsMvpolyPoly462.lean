import Mathlib

noncomputable section

namespace ExplicitBounds

open Polynomial

section
variable {R : Type} [CommRing R]

def mvpolyPolyDef_462 : MvPolynomial (Fin 2) R →+* R[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]

private theorem mvpoly_poly_supp_mem_lem_58 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_964 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : m 0 + m 1 = n :=
  mvpoly_poly_supp_mem_lem_58 m ▸ hP (MvPolynomial.mem_support_iff.1 hm)

private theorem coeff_eq_zero_of_mvpoly_poly_lem_62 {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) {m : Fin 2 →₀ ℕ} (hm : m 0 + m 1 ≠ n) : P.coeff m = 0 :=
  MvPolynomial.notMem_support_iff.1 fun h ↦ hm (polynomial_rings_eq_of_mvpoly_poly_lem_964 hP h)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_924 {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) {m m' : Fin 2 →₀ ℕ} (hm : m 0 + m 1 = n) (hm' : m' ∈ P.support)
    (i : Fin 2) (h : m' i = m i) : m' = m := by
  have := polynomial_rings_eq_of_mvpoly_poly_lem_964 hP hm'
  ext j
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

end

section

theorem card_supp_le_of_mvpoly_poly_lem_44 {K : Type} [Field K] {c : MvPolynomial (Fin 2) K}
    {n : ℕ} (hc : c.IsHomogeneous n) : c.support.card ≤ n + 1 := by
  simpa using Finset.card_le_card_of_injOn (fun m ↦ m 1) (t := Finset.range (n + 1))
    (fun m hm ↦ by have := polynomial_rings_eq_of_mvpoly_poly_lem_964 hc hm; simp; omega)
    fun m hm m' hm' h ↦ polynomial_rings_eq_of_mvpoly_poly_lem_924 hc (polynomial_rings_eq_of_mvpoly_poly_lem_964 hc hm') hm 1 h

end

section
variable {R : Type} [CommRing R]

theorem supp_coeff_mem_of_mvpoly_poly_lem_60 (P : MvPolynomial (Fin 2) R) (k : ℕ) :
    (mvpolyPolyDef_462 P).coeff k = ∑ m ∈ P.support, if k = m 1 then P.coeff m else 0 := by
  simp [mvpolyPolyDef_462, MvPolynomial.eval₂_eq', Fin.prod_univ_two]

theorem coeff_eq_of_mvpoly_poly_lem_30 {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = n) :
    (mvpolyPolyDef_462 P).coeff (m 1) = P.coeff m := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_60, Finset.sum_eq_single m
    (fun b hb artin_galois_exists_lem_376 ↦ ite_eq_right fun h ↦ artin_galois_exists_lem_376 (polynomial_rings_eq_of_mvpoly_poly_lem_924 hP hm hb 1 h.symm))
    (fun h ↦ by simpa using h), ite_eq_left rfl]

theorem coeff_exists_of_mvpoly_poly_lem_30 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (k : ℕ) : ∃ m, (mvpolyPolyDef_462 P).coeff k = P.coeff m := by
  refine ⟨Finsupp.single 0 (n - k) + Finsupp.single 1 k, ?_⟩
  by_cases hk : k ≤ n
  · have h := coeff_eq_of_mvpoly_poly_lem_30 hP (Finsupp.single 0 (n - k) +
      Finsupp.single 1 k) (by simp [-Finsupp.single_tsub]; omega)
    rwa [show (Finsupp.single 0 (n - k) + Finsupp.single 1 k : Fin 2 →₀ ℕ) 1 = k by simp] at h
  · rw [supp_coeff_mem_of_mvpoly_poly_lem_60, coeff_eq_zero_of_mvpoly_poly_lem_62 hP (by simp [-Finsupp.single_tsub]; omega)]
    refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun h ↦ ?_
    have := polynomial_rings_eq_of_mvpoly_poly_lem_964 hP hb
    omega

theorem matrix_linear_eq_of_mvpoly_poly_lem_104 {P Q : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (hQ : Q.IsHomogeneous n) (h : mvpolyPolyDef_462 P = mvpolyPolyDef_462 Q) : P = Q := by
  ext m
  by_cases hm : m 0 + m 1 = n
  · rw [← coeff_eq_of_mvpoly_poly_lem_30 hP m hm,
      ← coeff_eq_of_mvpoly_poly_lem_30 hQ m hm, h]
  · rw [coeff_eq_zero_of_mvpoly_poly_lem_62 hP hm, coeff_eq_zero_of_mvpoly_poly_lem_62 hQ hm]

theorem mvpoly_poly_coeff_eq_lem_52 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    MvPolynomial.eval ![0, 1] P = (mvpolyPolyDef_462 P).coeff n := by
  rw [MvPolynomial.eval_eq', supp_coeff_mem_of_mvpoly_poly_lem_60]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have := polynomial_rings_eq_of_mvpoly_poly_lem_964 hP hm
  by_cases h0 : m 0 = 0 <;> simp [Fin.prod_univ_two, h0] <;> omega

theorem nat_deg_le_of_mvpoly_poly_lem_2 (P : MvPolynomial (Fin 2) R) :
    (mvpolyPolyDef_462 P).natDegree ≤ P.totalDegree := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [supp_coeff_mem_of_mvpoly_poly_lem_60]
  refine Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun h ↦ ?_
  have := MvPolynomial.le_totalDegree hm
  simp [Finsupp.sum_fintype, Fin.sum_univ_two] at this
  omega

theorem mvpoly_poly_eq_lem_1586 {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial (Fin 2) R) :
    (mvpolyPolyDef_462 P).map f = mvpolyPolyDef_462 (MvPolynomial.map f P) := by
  refine RingHom.congr_fun (f := (mapRingHom f).comp mvpolyPolyDef_462)
    (g := mvpolyPolyDef_462.comp (MvPolynomial.map f)) (MvPolynomial.ringHom_ext
    (fun r ↦ by simp [mvpolyPolyDef_462]) fun i ↦ by fin_cases i <;> simp [mvpolyPolyDef_462]) P

end

section
variable {K : Type} [Field K]

theorem nat_deg_tot_deg_le_of_mvpoly_poly_lem_26 {Δ h : MvPolynomial (Fin 2) K} {n : ℕ}
    (hΔ : Δ.IsHomogeneous n) (matrix_linear_le_lem_662 : MvPolynomial.eval ![0, 1] Δ ≠ 0) (hh : h ∣ Δ) :
    h.totalDegree ≤ (mvpolyPolyDef_462 h).natDegree := by
  obtain ⟨q, rfl⟩ := hh
  rw [mvpoly_poly_coeff_eq_lem_52 hΔ] at matrix_linear_le_lem_662
  have coeff_ne_zero_of_val_lem : h * q ≠ 0 := by rintro h0; simp [h0] at matrix_linear_le_lem_662
  have IsPolyCoeffNatDegLePred6 : (mvpolyPolyDef_462 (h * q)).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero ((nat_deg_le_of_mvpoly_poly_lem_2 _).trans hΔ.totalDegree_le)
      matrix_linear_le_lem_662
  have h_le_hyp_7034 := hΔ.totalDegree coeff_ne_zero_of_val_lem
  have hne' : mvpolyPolyDef_462 (h * q) ≠ 0 := by rintro h0; simp [h0] at matrix_linear_le_lem_662
  rw [MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul coeff_ne_zero_of_val_lem)
    (right_ne_zero_of_mul coeff_ne_zero_of_val_lem)] at h_le_hyp_7034
  rw [map_mul] at IsPolyCoeffNatDegLePred6 hne'
  rw [natDegree_mul (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne')] at IsPolyCoeffNatDegLePred6
  have := nat_deg_le_of_mvpoly_poly_lem_2 h
  have := nat_deg_le_of_mvpoly_poly_lem_2 q
  omega

def mvpolyPolyDef_10 (k : ℕ) (g : K[X]) : MvPolynomial (Fin 2) K :=
  ∑ i ∈ Finset.range (k + 1), MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ (k - i) *
    MvPolynomial.X 1 ^ i

theorem polynomial_rings_le_of_poly_lem (k : ℕ) (g : K[X]) : (mvpolyPolyDef_10 k g).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  have : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  convert ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)).mul
    (MvPolynomial.isHomogeneous_X_pow 0 (k - i))).mul (MvPolynomial.isHomogeneous_X_pow 1 i) using 1
  omega

theorem polynomial_rings_eq_of_poly_nat_deg_lem {k : ℕ} {g : K[X]} (hg : g.natDegree ≤ k) :
    mvpolyPolyDef_462 (mvpolyPolyDef_10 k g) = g := by
  rw [mvpolyPolyDef_10, map_sum]
  conv_rhs => rw [g.as_sum_range' (k + 1) (Nat.lt_succ_of_le hg)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mvpolyPolyDef_462, C_mul_X_pow_eq_monomial]

theorem nat_deg_dvd_lem {P : MvPolynomial (Fin 2) K} {n : ℕ} (hP : P.IsHomogeneous n) {g : K[X]}
    (hg : g ∣ mvpolyPolyDef_462 P) : mvpolyPolyDef_10 g.natDegree g ∣ P := by
  obtain ⟨r, hr⟩ := hg
  by_cases h0 : mvpolyPolyDef_462 P = 0
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_104 hP (MvPolynomial.isHomogeneous_zero _ _ n) (by simp [h0])]
    exact dvd_zero _
  have IsPolyCoeffNatDegLePred6 : g.natDegree + r.natDegree ≤ n := by
    rw [← natDegree_mul (by rintro rfl; simp_all) (by rintro rfl; simp_all), ← hr]
    exact (nat_deg_le_of_mvpoly_poly_lem_2 P).trans hP.totalDegree_le
  refine ⟨MvPolynomial.X 0 ^ (n - g.natDegree - r.natDegree) * mvpolyPolyDef_10 r.natDegree r,
    matrix_linear_eq_of_mvpoly_poly_lem_104 hP ?_ ?_⟩
  · convert (polynomial_rings_le_of_poly_lem _ g).mul ((MvPolynomial.isHomogeneous_X_pow 0 _).mul
      (polynomial_rings_le_of_poly_lem _ r)) using 1
    omega
  · rw [map_mul, map_mul, map_pow, polynomial_rings_eq_of_poly_nat_deg_lem le_rfl, polynomial_rings_eq_of_poly_nat_deg_lem le_rfl,
      hr]
    simp [mvpolyPolyDef_462]

theorem nat_deg_lt_of_tot_deg_lem [DecidableEq K] {Δ Φ : MvPolynomial (Fin 2) K} {D e c μ : ℕ}
    (hΔ : Δ.IsHomogeneous D) (hΦ : Φ.IsHomogeneous e)
    (hR : ∀ h : MvPolynomial (Fin 2) K, h ∣ Δ → h ∣ Φ → h.totalDegree + c < μ)
    (coeff_ne_zero_of_val_lem : mvpolyPolyDef_462 Δ ≠ 0) :
    (gcd (mvpolyPolyDef_462 Φ) (mvpolyPolyDef_462 Δ)).natDegree + c < μ := by
  set g := gcd (mvpolyPolyDef_462 Φ) (mvpolyPolyDef_462 Δ)
  have hg0 : g ≠ 0 := fun h ↦ coeff_ne_zero_of_val_lem ((gcd_eq_zero_iff _ _).1 h).2
  have hne' : mvpolyPolyDef_10 g.natDegree g ≠ 0 := fun h ↦ hg0 <| by
    rw [← polynomial_rings_eq_of_poly_nat_deg_lem (le_refl g.natDegree), h, map_zero]
  have := hR _ (nat_deg_dvd_lem hΔ (gcd_dvd_right _ _)) (nat_deg_dvd_lem hΦ (gcd_dvd_left _ _))
  rwa [(polynomial_rings_le_of_poly_lem g.natDegree g).totalDegree hne'] at this

end

section

theorem witt_subspace_prop_of_mvpoly_poly_lem_116 {R S ι : Type} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) {φ : MvPolynomial ι R} {n : ℕ}
    (h : (MvPolynomial.map f φ).IsHomogeneous n) : φ.IsHomogeneous n :=
  h.of_map hf

end

section

theorem mvpoly_poly_eq_lem_336 {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (μ x z : R) :
    MvPolynomial.eval ![μ * x, μ * z] p = μ ^ n * MvPolynomial.eval ![x, z] p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_964 hp he]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, pow_add]
  ring

theorem mvpoly_poly_deriv_prop_lem_2 {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (i : Fin 2) : (MvPolynomial.pderiv i p).IsHomogeneous (n - 1) :=
  hp.pderiv

end

section
variable {R : Type} [CommRing R]

private theorem mvpoly_poly_eq_lem_1816 (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p = mvpolyPolyDef_462 p :=
  rfl

theorem mvpoly_poly_supp_mem_lem_40 (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e ↦ e 1 = k), p.coeff e := by
  simp_rw [mvpoly_poly_eq_lem_1816, supp_coeff_mem_of_mvpoly_poly_lem_60, Finset.sum_filter, eq_comm]

theorem mvpoly_poly_supp_mem_lem_8 (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e ↦ e 0 = k), p.coeff e := by
  simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two, Finset.sum_filter,
    eq_comm]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_564 {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) {e e' : Fin 2 →₀ ℕ} (he : e ∈ p.support) (matrix_linear_eq_zero_lem_1192 : e' ∈ p.support)
    (i : Fin 2) (h : e i = e' i) : e = e' :=
  polynomial_rings_eq_of_mvpoly_poly_lem_924 hp (polynomial_rings_eq_of_mvpoly_poly_lem_964 hp matrix_linear_eq_zero_lem_1192) he i h

theorem supp_coeff_mem_of_mvpoly_poly_lem_28 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    {e : Fin 2 →₀ ℕ} (he : e ∈ p.support) (i : Fin 2) :
    ∑ e' ∈ p.support.filter (fun e' ↦ e' i = e i), p.coeff e' = p.coeff e :=
  Finset.sum_eq_single_of_mem e (Finset.mem_filter.2 ⟨he, rfl⟩) fun _ hb hbe ↦
    absurd (polynomial_rings_eq_of_mvpoly_poly_lem_564 hp (Finset.mem_filter.1 hb).1 he i
      (Finset.mem_filter.1 hb).2) hbe

theorem mvpoly_poly_coeff_exists_lem_24 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = 0 ∨
      ∃ e, (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = p.coeff e :=
  Or.inr (coeff_exists_of_mvpoly_poly_lem_30 hp k)

theorem mvpoly_poly_coeff_eq_lem_176 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff n = p.coeff (Finsupp.single 1 n) := by
  have h := coeff_eq_of_mvpoly_poly_lem_30 hp (Finsupp.single 1 n) (by simp)
  rwa [Finsupp.single_eq_same] at h

theorem mvpoly_poly_ne_zero_lem_176 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    (h0 : p ≠ 0) : MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p ≠ 0 := by
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 h0
  intro hq
  have h := congrArg (coeff · (e 0)) hq
  simp only [coeff_zero, mvpoly_poly_supp_mem_lem_8,
    supp_coeff_mem_of_mvpoly_poly_lem_28 hp (MvPolynomial.mem_support_iff.2 he) 0] at h
  exact he h

theorem mvpoly_poly_nat_deg_le_lem_22 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [mvpoly_poly_supp_mem_lem_8]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [Finset.mem_filter] at he
  have := polynomial_rings_eq_of_mvpoly_poly_lem_964 hp he.1
  omega

end

section

theorem mvpoly_poly_eq_lem_1256 {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) (x : K) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → K[X]) p).eval x = MvPolynomial.eval ![x, 1] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

theorem mvpoly_poly_eq_lem_878 {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin 2) R) (x : S) :
    Polynomial.aeval x (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p) =
      MvPolynomial.eval ![1, x] (MvPolynomial.map (algebraMap R S) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

end

end ExplicitBounds
