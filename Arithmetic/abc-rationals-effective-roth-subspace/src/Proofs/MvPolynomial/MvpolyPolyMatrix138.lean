import Mathlib

noncomputable section

namespace aux_sym_4781

open Polynomial

section
variable {R : Type} [CommRing R]

def aux_sym_3584 : MvPolynomial (Fin 2) R →+* R[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]

private theorem finsupp_eq_lem_74 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem aux_sym_7882 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : m 0 + m 1 = n :=
  finsupp_eq_lem_74 m ▸ hP (MvPolynomial.mem_support_iff.1 hm)

private theorem coeff_eq_zero_of_mvpoly_lem_18 {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) {m : Fin 2 →₀ ℕ} (hm : m 0 + m 1 ≠ n) : P.coeff m = 0 :=
  MvPolynomial.notMem_support_iff.1 fun h ↦ hm (aux_sym_7882 hP h)

private theorem aux_sym_7626 {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) {m m' : Fin 2 →₀ ℕ} (hm : m 0 + m 1 = n) (hm' : m' ∈ P.support)
    (i : Fin 2) (h : m' i = m i) : m' = m := by
  have := aux_sym_7882 hP hm'
  ext j
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

end

section

theorem card_le_lem_406 {K : Type} [Field K] {c : MvPolynomial (Fin 2) K}
    {n : ℕ} (hc : c.IsHomogeneous n) : c.support.card ≤ n + 1 := by
  simpa using Finset.card_le_card_of_injOn (fun m ↦ m 1) (t := Finset.range (n + 1))
    (fun m hm ↦ by have := aux_sym_7882 hc hm; simp; omega)
    fun m hm m' hm' h ↦ aux_sym_7626 hc (aux_sym_7882 hc hm') hm 1 h

end

section
variable {R : Type} [CommRing R]

theorem coeff_lem_29 (P : MvPolynomial (Fin 2) R) (k : ℕ) :
    (aux_sym_3584 P).coeff k = ∑ m ∈ P.support, if k = m 1 then P.coeff m else 0 := by
  simp [aux_sym_3584, MvPolynomial.eval₂_eq', Fin.prod_univ_two]

theorem coeff_eq_of_mvpoly_lem_7 {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = n) :
    (aux_sym_3584 P).coeff (m 1) = P.coeff m := by
  rw [coeff_lem_29, Finset.sum_eq_single m
    (fun b hb aux_sym_4348 ↦ ite_eq_right fun h ↦ aux_sym_4348 (aux_sym_7626 hP hm hb 1 h.symm))
    (fun h ↦ by simpa using h), ite_eq_left rfl]

theorem coeff_eq_of_mvpoly_lem_75 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (k : ℕ) : ∃ m, (aux_sym_3584 P).coeff k = P.coeff m := by
  refine ⟨Finsupp.single 0 (n - k) + Finsupp.single 1 k, ?_⟩
  by_cases hk : k ≤ n
  · have h := coeff_eq_of_mvpoly_lem_7 hP (Finsupp.single 0 (n - k) +
      Finsupp.single 1 k) (by simp [-Finsupp.single_tsub]; omega)
    rwa [show (Finsupp.single 0 (n - k) + Finsupp.single 1 k : Fin 2 →₀ ℕ) 1 = k by simp] at h
  · rw [coeff_lem_29, coeff_eq_zero_of_mvpoly_lem_18 hP (by simp [-Finsupp.single_tsub]; omega)]
    refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun h ↦ ?_
    have := aux_sym_7882 hP hb
    omega

theorem eq_of_mvpoly_lem_57 {P Q : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (hQ : Q.IsHomogeneous n) (h : aux_sym_3584 P = aux_sym_3584 Q) : P = Q := by
  ext m
  by_cases hm : m 0 + m 1 = n
  · rw [← coeff_eq_of_mvpoly_lem_7 hP m hm,
      ← coeff_eq_of_mvpoly_lem_7 hQ m hm, h]
  · rw [coeff_eq_zero_of_mvpoly_lem_18 hP hm, coeff_eq_zero_of_mvpoly_lem_18 hQ hm]

theorem mvpoly_coeff_eq_lem_21 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    MvPolynomial.eval ![0, 1] P = (aux_sym_3584 P).coeff n := by
  rw [MvPolynomial.eval_eq', coeff_lem_29]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have := aux_sym_7882 hP hm
  by_cases h0 : m 0 = 0 <;> simp [Fin.prod_univ_two, h0] <;> omega

theorem poly_le_of_mvpoly_lem_2 (P : MvPolynomial (Fin 2) R) :
    (aux_sym_3584 P).natDegree ≤ P.totalDegree := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [coeff_lem_29]
  refine Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun h ↦ ?_
  have := MvPolynomial.le_totalDegree hm
  simp [Finsupp.sum_fintype, Fin.sum_univ_two] at this
  omega

theorem mvpoly_eq_of_ring_hom_lem_14 {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial (Fin 2) R) :
    (aux_sym_3584 P).map f = aux_sym_3584 (MvPolynomial.map f P) := by
  refine RingHom.congr_fun (f := (mapRingHom f).comp aux_sym_3584)
    (g := aux_sym_3584.comp (MvPolynomial.map f)) (MvPolynomial.ringHom_ext
    (fun r ↦ by simp [aux_sym_3584]) fun i ↦ by fin_cases i <;> simp [aux_sym_3584]) P

end

section
variable {K : Type} [Field K]

theorem mvpoly_poly_le_of_eval_lem {Δ h : MvPolynomial (Fin 2) K} {n : ℕ}
    (hΔ : Δ.IsHomogeneous n) (aux_sym_3145 : MvPolynomial.eval ![0, 1] Δ ≠ 0) (hh : h ∣ Δ) :
    h.totalDegree ≤ (aux_sym_3584 h).natDegree := by
  obtain ⟨q, rfl⟩ := hh
  rw [mvpoly_coeff_eq_lem_21 hΔ] at aux_sym_3145
  have aux_sym_8036 : h * q ≠ 0 := by rintro h0; simp [h0] at aux_sym_3145
  have aux_sym_8921 : (aux_sym_3584 (h * q)).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero ((poly_le_of_mvpoly_lem_2 _).trans hΔ.totalDegree_le)
      aux_sym_3145
  have h_step_25190 := hΔ.totalDegree aux_sym_8036
  have hne' : aux_sym_3584 (h * q) ≠ 0 := by rintro h0; simp [h0] at aux_sym_3145
  rw [MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul aux_sym_8036)
    (right_ne_zero_of_mul aux_sym_8036)] at h_step_25190
  rw [map_mul] at aux_sym_8921 hne'
  rw [natDegree_mul (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne')] at aux_sym_8921
  have := poly_le_of_mvpoly_lem_2 h
  have := poly_le_of_mvpoly_lem_2 q
  omega

def aux_sym_45 (k : ℕ) (g : K[X]) : MvPolynomial (Fin 2) K :=
  ∑ i ∈ Finset.range (k + 1), MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ (k - i) *
    MvPolynomial.X 1 ^ i

theorem aux_sym_301 (k : ℕ) (g : K[X]) : (aux_sym_45 k g).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  have : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  convert ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)).mul
    (MvPolynomial.isHomogeneous_X_pow 0 (k - i))).mul (MvPolynomial.isHomogeneous_X_pow 1 i) using 1
  omega

theorem aux_eq_lem_4173 {k : ℕ} {g : K[X]} (hg : g.natDegree ≤ k) :
    aux_sym_3584 (aux_sym_45 k g) = g := by
  rw [aux_sym_45, map_sum]
  conv_rhs => rw [g.as_sum_range' (k + 1) (Nat.lt_succ_of_le hg)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [aux_sym_3584, C_mul_X_pow_eq_monomial]

theorem poly_lem_3 {P : MvPolynomial (Fin 2) K} {n : ℕ} (hP : P.IsHomogeneous n) {g : K[X]}
    (hg : g ∣ aux_sym_3584 P) : aux_sym_45 g.natDegree g ∣ P := by
  obtain ⟨r, hr⟩ := hg
  by_cases h0 : aux_sym_3584 P = 0
  · rw [eq_of_mvpoly_lem_57 hP (MvPolynomial.isHomogeneous_zero _ _ n) (by simp [h0])]
    exact dvd_zero _
  have aux_sym_8921 : g.natDegree + r.natDegree ≤ n := by
    rw [← natDegree_mul (by rintro rfl; simp_all) (by rintro rfl; simp_all), ← hr]
    exact (poly_le_of_mvpoly_lem_2 P).trans hP.totalDegree_le
  refine ⟨MvPolynomial.X 0 ^ (n - g.natDegree - r.natDegree) * aux_sym_45 r.natDegree r,
    eq_of_mvpoly_lem_57 hP ?_ ?_⟩
  · convert (aux_sym_301 _ g).mul ((MvPolynomial.isHomogeneous_X_pow 0 _).mul
      (aux_sym_301 _ r)) using 1
    omega
  · rw [map_mul, map_mul, map_pow, aux_eq_lem_4173 le_rfl, aux_eq_lem_4173 le_rfl,
      hr]
    simp [aux_sym_3584]

theorem poly_lt_of_mvpoly_lem_3 [DecidableEq K] {Δ Φ : MvPolynomial (Fin 2) K} {D e c μ : ℕ}
    (hΔ : Δ.IsHomogeneous D) (hΦ : Φ.IsHomogeneous e)
    (hR : ∀ h : MvPolynomial (Fin 2) K, h ∣ Δ → h ∣ Φ → h.totalDegree + c < μ)
    (aux_sym_8036 : aux_sym_3584 Δ ≠ 0) :
    (gcd (aux_sym_3584 Φ) (aux_sym_3584 Δ)).natDegree + c < μ := by
  set g := gcd (aux_sym_3584 Φ) (aux_sym_3584 Δ)
  have hg0 : g ≠ 0 := fun h ↦ aux_sym_8036 ((gcd_eq_zero_iff _ _).1 h).2
  have hne' : aux_sym_45 g.natDegree g ≠ 0 := fun h ↦ hg0 <| by
    rw [← aux_eq_lem_4173 (le_refl g.natDegree), h, map_zero]
  have := hR _ (poly_lem_3 hΔ (gcd_dvd_right _ _)) (poly_lem_3 hΦ (gcd_dvd_left _ _))
  rwa [(aux_sym_301 g.natDegree g).totalDegree hne'] at this

end

section

theorem of_mvpoly_ring_hom_lem_14 {R S ι : Type} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) {φ : MvPolynomial ι R} {n : ℕ}
    (h : (MvPolynomial.map f φ).IsHomogeneous n) : φ.IsHomogeneous n :=
  h.of_map hf

end

section

theorem eval_of_mvpoly_lem_5 {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (μ x z : R) :
    MvPolynomial.eval ![μ * x, μ * z] p = μ ^ n * MvPolynomial.eval ![x, z] p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← aux_sym_7882 hp he]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, pow_add]
  ring

theorem mvpoly_lem_119 {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (i : Fin 2) : (MvPolynomial.pderiv i p).IsHomogeneous (n - 1) :=
  hp.pderiv

end

section
variable {R : Type} [CommRing R]

private theorem mvpoly_poly_eq_lem_67 (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p = aux_sym_3584 p :=
  rfl

theorem mvpoly_poly_eq_lem_30 (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e ↦ e 1 = k), p.coeff e := by
  simp_rw [mvpoly_poly_eq_lem_67, coeff_lem_29, Finset.sum_filter, eq_comm]

theorem mvpoly_poly_eq_lem_6 (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e ↦ e 0 = k), p.coeff e := by
  simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two, Finset.sum_filter,
    eq_comm]

theorem eq_of_mvpoly_lem_123 {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) {e e' : Fin 2 →₀ ℕ} (he : e ∈ p.support) (aux_sym_7719 : e' ∈ p.support)
    (i : Fin 2) (h : e i = e' i) : e = e' :=
  aux_sym_7626 hp (aux_sym_7882 hp aux_sym_7719) he i h

theorem coeff_sum_eq_of_mvpoly_lem_14 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    {e : Fin 2 →₀ ℕ} (he : e ∈ p.support) (i : Fin 2) :
    ∑ e' ∈ p.support.filter (fun e' ↦ e' i = e i), p.coeff e' = p.coeff e :=
  Finset.sum_eq_single_of_mem e (Finset.mem_filter.2 ⟨he, rfl⟩) fun _ hb hbe ↦
    absurd (eq_of_mvpoly_lem_123 hp (Finset.mem_filter.1 hb).1 he i
      (Finset.mem_filter.1 hb).2) hbe

theorem aux_sym_3766 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = 0 ∨
      ∃ e, (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = p.coeff e :=
  Or.inr (coeff_eq_of_mvpoly_lem_75 hp k)

theorem mvpoly_poly_eq_lem_76 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff n = p.coeff (Finsupp.single 1 n) := by
  have h := coeff_eq_of_mvpoly_lem_7 hp (Finsupp.single 1 n) (by simp)
  rwa [Finsupp.single_eq_same] at h

theorem mvpoly_poly_ne_zero_lem_15 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    (h0 : p ≠ 0) : MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p ≠ 0 := by
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 h0
  intro hq
  have h := congrArg (coeff · (e 0)) hq
  simp only [coeff_zero, mvpoly_poly_eq_lem_6,
    coeff_sum_eq_of_mvpoly_lem_14 hp (MvPolynomial.mem_support_iff.2 he) 0] at h
  exact he h

theorem mvpoly_poly_le_lem_37 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [mvpoly_poly_eq_lem_6]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [Finset.mem_filter] at he
  have := aux_sym_7882 hp he.1
  omega

end

section

theorem mvpoly_poly_eq_lem_46 {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) (x : K) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → K[X]) p).eval x = MvPolynomial.eval ![x, 1] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

theorem mvpoly_poly_lem_27 {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin 2) R) (x : S) :
    Polynomial.aeval x (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p) =
      MvPolynomial.eval ![1, x] (MvPolynomial.map (algebraMap R S) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

end

end aux_sym_4781
