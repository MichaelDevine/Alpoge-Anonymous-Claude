module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
open MvPolynomial
open scoped Polynomial

namespace PolynomialRingsNs1104

def deriv_eq_zero_of_mvpoly_poly_lem (p : ℝ[X]) : ℝ[X] := Polynomial.X * Polynomial.derivative p

theorem poly_sum_mem_lem_8 {ι : Type*} (s : Finset ι) (e : ι → ℕ) (c : ι → ℝ) (j : ℕ) :
    deriv_eq_zero_of_mvpoly_poly_lem^[j] (∑ i ∈ s, Polynomial.monomial (e i) (c i)) =
      ∑ i ∈ s, Polynomial.monomial (e i) ((e i : ℝ) ^ j * c i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [deriv_eq_zero_of_mvpoly_poly_lem, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.derivative_monomial]
    rcases Nat.eq_zero_or_pos (e i) with h | h
    · simp [h]
    · rw [Polynomial.X_mul_monomial, Nat.sub_add_cancel h]
      congr 1
      ring

theorem polynomial_rings_iff_lem_400 {p : ℝ[X]} (hp : p ≠ 0) {a : ℝ} (ha : a ≠ 0) (k : ℕ) :
    k ≤ p.rootMultiplicity a ↔ ∀ j < k, (deriv_eq_zero_of_mvpoly_poly_lem^[j] p).eval a = 0 := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    by_cases hr : p.IsRoot a
    · have hd : Polynomial.derivative p ≠ 0 := by
        intro h0
        have hc := Polynomial.eq_C_of_natDegree_eq_zero
          (Polynomial.derivative_eq_zero.1 h0)
        apply hp
        rw [hc] at hr ⊢
        simpa using hr
      have hX : deriv_eq_zero_of_mvpoly_poly_lem p ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hd
      have hm : (deriv_eq_zero_of_mvpoly_poly_lem p).rootMultiplicity a = p.rootMultiplicity a - 1 := by
        rw [deriv_eq_zero_of_mvpoly_poly_lem, Polynomial.rootMultiplicity_mul hX,
          Polynomial.derivative_rootMultiplicity_of_root hr,
          Polynomial.rootMultiplicity_eq_zero (by simpa using ha), zero_add]
      have hpos : 0 < p.rootMultiplicity a := (Polynomial.rootMultiplicity_pos hp).2 hr
      constructor
      · intro h j hj
        rcases j with _ | j
        · simpa using hr
        · rw [Function.iterate_succ_apply]
          exact (ih hX).1 (by omega) j (by omega)
      · intro h
        have := (ih hX).2 fun j hj => by
          simpa [Function.iterate_succ_apply] using h (j + 1) (by omega)
        omega
    · rw [Polynomial.rootMultiplicity_eq_zero hr]
      constructor
      · intro h
        omega
      · intro h
        exact absurd (by simpa using h 0 (by omega)) hr

def IsMatrixDetExistsPred2 {ι : Type*} (s : Finset ι) (c e x : ι → ℝ) (k : ℕ) : Prop :=
  ∀ j < k, ∑ i ∈ s, c i * e i ^ j * x i = 0

theorem nat_deg_sum_eq_zero_lem {ι : Type*} {s : Finset ι} {c e x : ι → ℝ} {k : ℕ} :
    IsMatrixDetExistsPred2 s c e x k ↔
      ∀ P : ℝ[X], P.natDegree < k → ∑ i ∈ s, c i * P.eval (e i) * x i = 0 := by
  constructor
  · intro h P hP
    simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn' := h n (by rw [Finset.mem_range] at hn; omega)
    calc ∑ i ∈ s, c i * (P.coeff n * e i ^ n) * x i
        = P.coeff n * ∑ i ∈ s, c i * e i ^ n * x i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hn', mul_zero]
  · intro h j hj
    simpa using h (Polynomial.X ^ j) (by simpa using hj)

theorem polynomial_rings_eq_lem_4568 {ι : Type*} {s : Finset ι} {c e x : ι → ℝ} {k : ℕ}
    (h : IsMatrixDetExistsPred2 s c e x k) (α β : ℝ) : IsMatrixDetExistsPred2 s c (fun i => α * e i + β) x k := by
  rw [nat_deg_sum_eq_zero_lem] at h ⊢
  intro P hP
  have hq : (P.comp (Polynomial.C α * Polynomial.X + Polynomial.C β)).natDegree ≤ P.natDegree := by
    calc _ ≤ P.natDegree * (Polynomial.C α * Polynomial.X + Polynomial.C β).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ Polynomial.natDegree_linear_le
      _ = P.natDegree := mul_one _
  simpa using h _ (lt_of_le_of_lt hq hP)

theorem polynomial_rings_iff_lem_556 {ι : Type*} {s : Finset ι} {c e e' x x' : ι → ℝ} {k : ℕ}
    (he : ∀ i ∈ s, e i = e' i) (hx : ∀ i ∈ s, x i = x' i) :
    IsMatrixDetExistsPred2 s c e x k ↔ IsMatrixDetExistsPred2 s c e' x' k := by
  unfold IsMatrixDetExistsPred2
  have key : ∀ j, ∑ i ∈ s, c i * e i ^ j * x i = ∑ i ∈ s, c i * e' i ^ j * x' i := fun j =>
    Finset.sum_congr rfl fun i hi => by rw [he i hi, hx i hi]
  simp_rw [key]

theorem polynomial_rings_iff_lem_120 {ι : Type*} {s : Finset ι} {c e x : ι → ℝ} {k : ℕ} {K : ℝ}
    (hK : K ≠ 0) : IsMatrixDetExistsPred2 s c e (fun i => K * x i) k ↔ IsMatrixDetExistsPred2 s c e x k := by
  unfold IsMatrixDetExistsPred2
  have key : ∀ j, ∑ i ∈ s, c i * e i ^ j * (K * x i) = K * ∑ i ∈ s, c i * e i ^ j * x i :=
    fun j => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [key, mul_eq_zero, hK, false_or]

theorem poly_sum_iff_lem {ι : Type*} (s : Finset ι) (e : ι → ℕ) (c : ι → ℝ) {a : ℝ}
    (ha : a ≠ 0) (h0 : ∑ i ∈ s, Polynomial.monomial (e i) (c i) ≠ 0) (k : ℕ) :
    k ≤ (∑ i ∈ s, Polynomial.monomial (e i) (c i)).rootMultiplicity a ↔
      IsMatrixDetExistsPred2 s c (fun i => (e i : ℝ)) (fun i => a ^ e i) k := by
  rw [polynomial_rings_iff_lem_400 h0 ha, IsMatrixDetExistsPred2]
  refine forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [poly_sum_mem_lem_8, Polynomial.eval_finsetSum]
  refine Eq.congr_left (Finset.sum_congr rfl fun i _ => ?_)
  rw [Polynomial.eval_monomial]
  ring

theorem supp_sum_ne_zero_of_mvpoly_poly_lem {ι : Type*} {s : Finset ι} (e : ι → ℕ) (c : ι → ℝ)
    (he : Set.InjOn e s) {i₀ : ι} (hi₀ : i₀ ∈ s) (hc : c i₀ ≠ 0) :
    ∑ i ∈ s, Polynomial.monomial (e i) (c i) ≠ 0 := by
  intro h
  apply hc
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff (e i₀)) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single i₀ (fun b hb hb₀ => by
      have coeff_ne_zero_of_val_lem : e b ≠ e i₀ := fun h' => hb₀ (he hb hi₀ h')
      simp [coeff_ne_zero_of_val_lem]) (fun h' => absurd hi₀ h')] at hcoeff
  simpa using hcoeff

theorem core_arithmetic_eq_lem_1960 {ι : Type*} (s : Finset ι) (e : ι → ℕ) (g : ι → ℚ) :
    (∑ i ∈ s, Polynomial.monomial (e i) (g i)).map (algebraMap ℚ ℝ) =
      ∑ i ∈ s, Polynomial.monomial (e i) ((g i : ℝ)) := by
  simp [Polynomial.map_sum]

theorem polynomial_rings_eq_lem_596 (m : Fin 2 →₀ ℕ) :
    Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m 0 = m 1 := by
  simp

theorem polynomial_rings_eq_lem_3720 (m : Fin 2 →₀ ℕ) :
    Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m 1 = m 0 := by
  simp

theorem polynomial_rings_eq_lem_3300 {lam : ℚ} (val_fld_4140 : lam ≠ 0) (m : Fin 2 →₀ ℕ) :
    wt (1 / lam) (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m) = wt lam m / lam := by
  simp only [wt, polynomial_rings_eq_lem_596, polynomial_rings_eq_lem_3720]
  field_simp
  ring

theorem polynomial_rings_eq_lem_4004 {lam : ℚ} (val_fld_4140 : lam ≠ 0) {m m' : Fin 2 →₀ ℕ} (h : wt lam m = wt lam m')
    (matrix_linear_le_lem_662 : m 0 = m' 0 ∨ m 1 = m' 1) : m = m' := by
  simp only [wt] at h
  have key : m 0 = m' 0 ∧ m 1 = m' 1 := by
    rcases matrix_linear_le_lem_662 with h0 | h1
    · refine ⟨h0, ?_⟩
      rw [h0] at h
      exact_mod_cast add_left_cancel h
    · refine ⟨?_, h1⟩
      rw [h1] at h
      exact_mod_cast mul_right_cancel₀ val_fld_4140 (add_right_cancel h)
  ext i
  fin_cases i
  · exact key.1
  · exact key.2

theorem polynomial_rings_prop_lem_672 {f : BinaryPolynomial} {lam μ : ℚ} (h : CoreArithmeticNs54 f lam μ) (val_fld_4140 : 0 < lam) :
    CoreArithmeticNs54 (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) := by
  obtain ⟨hle, m, hm, h_eq_hyp_9392⟩ := h
  rw [CoreArithmeticNs54, support_rename_of_injective (Equiv.injective _)]
  refine ⟨fun m' hm' => ?_, Finsupp.mapDomain (Equiv.swap 0 1) m, Finset.mem_image_of_mem _ hm,
    by rw [polynomial_rings_eq_lem_3300 val_fld_4140.ne', h_eq_hyp_9392]⟩
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hm'
  rw [polynomial_rings_eq_lem_3300 val_fld_4140.ne']
  exact div_le_div_of_nonneg_right (hle m hm) val_fld_4140.le

theorem poly_supp_coeff_mem_lem (f : BinaryPolynomial) {lam : ℚ} (val_fld_4140 : lam ≠ 0) (μ : ℚ) :
    core_arithmetic_eq_lem_258 (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) =
      ∑ m ∈ f.support.filter (fun m => wt lam m = μ), Polynomial.monomial (m 1) (f.coeff m) := by
  unfold core_arithmetic_eq_lem_258
  rw [support_rename_of_injective (Equiv.injective _), Finset.filter_image,
    Finset.sum_image fun m _ m' _ h => Finsupp.mapDomain_injective (Equiv.injective _) h]
  refine Finset.sum_congr (Finset.filter_congr fun m _ => ?_) fun m _ => ?_
  · rw [polynomial_rings_eq_lem_3300 val_fld_4140, div_left_inj' val_fld_4140]
  · rw [coeff_rename_mapDomain _ (Equiv.injective _), polynomial_rings_eq_lem_596]

end PolynomialRingsNs1104

open PolynomialRingsNs1104 in
theorem polynomial_rings_ne_zero_lem_518 : IsPolynomialRingsLtPred18 := by
  intro f lam μ a htop val_fld_4140 ha
  have h_le_hyp_11608 : lam ≠ 0 := val_fld_4140.ne'
  refine ⟨polynomial_rings_prop_lem_672 htop val_fld_4140, ?_⟩
  set S := f.support.filter (fun m => wt lam m = μ)
  have hF : (core_arithmetic_eq_lem_258 f lam μ).map (algebraMap ℚ ℝ) =
      ∑ m ∈ S, Polynomial.monomial (m 0) ((f.coeff m : ℝ)) := core_arithmetic_eq_lem_1960 _ _ _
  have hG : (core_arithmetic_eq_lem_258 (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam)).map (algebraMap ℚ ℝ) =
      ∑ m ∈ S, Polynomial.monomial (m 1) ((f.coeff m : ℝ)) := by
    rw [poly_supp_coeff_mem_lem f h_le_hyp_11608]
    exact core_arithmetic_eq_lem_1960 _ _ _
  have hw : ∀ m ∈ S, (m 1 : ℝ) = μ - m 0 * lam := by
    intro m hm
    have h1 : ((wt lam m : ℚ) : ℝ) = (μ : ℝ) := by rw [(Finset.mem_filter.1 hm).2]
    simp only [wt, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast] at h1
    linarith
  obtain ⟨m₀, hm₀, h_step_hyp_52306⟩ := htop.2
  have h_mem_hyp_3936 : m₀ ∈ S := Finset.mem_filter.2 ⟨hm₀, h_step_hyp_52306⟩
  have hc₀ : (f.coeff m₀ : ℝ) ≠ 0 := by exact_mod_cast (MvPolynomial.mem_support_iff.1 hm₀)
  have hinj : ∀ i : Fin 2, (i = 0 ∨ i = 1) → Set.InjOn (fun m : Fin 2 →₀ ℕ => m i) S := by
    intro i hi m hm m' hm' hmm
    refine polynomial_rings_eq_lem_4004 h_le_hyp_11608
      (((Finset.mem_filter.1 hm).2).trans ((Finset.mem_filter.1 hm').2).symm) ?_
    rcases hi with rfl | rfl
    · exact Or.inl hmm
    · exact Or.inr hmm
  have hF0 := supp_sum_ne_zero_of_mvpoly_poly_lem (fun m : Fin 2 →₀ ℕ => m 0) (fun m => (f.coeff m : ℝ))
    (hinj 0 (Or.inl rfl)) h_mem_hyp_3936 hc₀
  have h_ne_zero_hyp_1506 := supp_sum_ne_zero_of_mvpoly_poly_lem (fun m : Fin 2 →₀ ℕ => m 1) (fun m => (f.coeff m : ℝ))
    (hinj 1 (Or.inr rfl)) h_mem_hyp_3936 hc₀
  have hb : 0 < a ^ (-(1 / lam : ℝ)) := Real.rpow_pos_of_pos ha _
  have h_irred_hyp_62 : ∀ k, k ≤ (∑ m ∈ S, Polynomial.monomial (m 0) ((f.coeff m : ℝ))).rootMultiplicity a ↔
      IsMatrixDetExistsPred2 S (fun m => (f.coeff m : ℝ)) (fun m => (m 0 : ℝ)) (fun m => a ^ m 0) k :=
    poly_sum_iff_lem S (fun m => m 0) _ ha.ne' hF0
  have h_le_hyp_10348 : ∀ k, k ≤ (∑ m ∈ S, Polynomial.monomial (m 1) ((f.coeff m : ℝ))).rootMultiplicity
      (a ^ (-(1 / lam : ℝ))) ↔ IsMatrixDetExistsPred2 S (fun m => (f.coeff m : ℝ)) (fun m => (m 1 : ℝ))
        (fun m => (a ^ (-(1 / lam : ℝ))) ^ m 1) k :=
    poly_sum_iff_lem S (fun m => m 1) _ hb.ne' h_ne_zero_hyp_1506
  have hx : ∀ m ∈ S, (a ^ (-(1 / lam : ℝ))) ^ m 1 = a ^ (-((μ : ℝ) / lam)) * a ^ m 0 := by
    intro m hm
    rw [← Real.rpow_mul_natCast ha.le, ← Real.rpow_natCast a (m 0), ← Real.rpow_add ha, hw m hm]
    congr 1
    field_simp
    ring
  have he : ∀ m ∈ S, (m 1 : ℝ) = -(lam : ℝ) * m 0 + μ := fun m hm => by rw [hw m hm]; ring
  have hK : a ^ (-((μ : ℝ) / lam)) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have key : ∀ k, k ≤ (∑ m ∈ S, Polynomial.monomial (m 1) ((f.coeff m : ℝ))).rootMultiplicity
      (a ^ (-(1 / lam : ℝ))) ↔
      k ≤ (∑ m ∈ S, Polynomial.monomial (m 0) ((f.coeff m : ℝ))).rootMultiplicity a := by
    intro k
    rw [h_le_hyp_10348, h_irred_hyp_62, polynomial_rings_iff_lem_556 he hx, polynomial_rings_iff_lem_120 hK]
    constructor
    · intro h
      refine (polynomial_rings_iff_lem_556 (fun m _ => ?_) (fun _ _ => rfl)).1
        (polynomial_rings_eq_lem_4568 h (-1 / (lam : ℝ)) ((μ : ℝ) / lam))
      field_simp
      ring
    · intro h
      exact polynomial_rings_eq_lem_4568 h _ _
  unfold sumDef_10
  rw [hF, hG]
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

end Arithmetic2.Deduction.BinaryValues
