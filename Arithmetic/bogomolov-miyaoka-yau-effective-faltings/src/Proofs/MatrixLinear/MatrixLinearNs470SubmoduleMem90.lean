import Proofs.MatrixLinear.MatrixLinearNs2656MatrixLinear1586
import Proofs.PolynomialRings.PolynomialRingsDomainNs4DomainMatrixLinearLe
import Proofs.PolynomialRings.PolynomialRingsDomainNsDomainMatrixLinearLe

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.MatrixLinearNs470

open Arithmetic2.MilnorWood.PolynomialRingsNs482 Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsDomainNs2
  Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.MatrixLinearNs2656

variable {K : Type} [Field K]

attribute [local instance 2000] Algebra.toModule

variable {δ : ℕ} {G : PolynomialRingsNs232 K} {X : Fin 3 → K⸨X⸩} {E : ℕ → PolynomialRingsNs232 K}

private lemma submodule_mem_lem_90 (hP : IsCoeffExistsPred28 δ G X) (N a k : ℕ) (hk : k < δ) (c : K) :
    HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) ∈
      Subalgebra.toSubmodule (aeval X : PolynomialRingsNs232 K →ₐ[K] K⸨X⸩).range ⊔
        Subalgebra.toSubmodule (matrixLinearDef_1586 X) ⊔ Submodule.span K (Set.range (submoduleDef_312 δ X)) := by
  have hs : ∀ i : ℕ, HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ i = HahnSeries.single ((i : ℤ) - N) 1 := by
    intro i
    rw [hP.2.2.2.1, HahnSeries.single_pow, HahnSeries.single_mul_single]
    congr 1
    · ring_nf
    · simp
  rcases le_or_gt N a with h | h
  ·
    refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    refine ⟨C c * MvPolynomial.X 0 ^ (a - N) * MvPolynomial.X 2 ^ k, ?_⟩
    have e1 : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) =
        algebraMap K K⸨X⸩ c * (HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ a) * X 2 ^ k := by ring
    rw [e1, hs, show ((a : ℤ) - N) = ((a - N : ℕ) : ℤ) by omega]
    have : HahnSeries.single (((a - N : ℕ) : ℤ)) (1 : K) = X 0 ^ (a - N) := by
      rw [hP.2.2.2.1, HahnSeries.single_pow]; simp
    rw [this]
    simp
  rcases le_or_gt (a + k) N with h' | h'
  ·
    refine Submodule.mem_sup_left (Submodule.mem_sup_right ?_)
    refine ⟨N - a, C c * MvPolynomial.X 2 ^ k * MvPolynomial.X 1 ^ (N - a - k), ?_, ?_⟩
    · have h1 := (isHomogeneous_C (Fin 3) c).mul ((isHomogeneous_X_pow (R := K) 2 k).mul
        (isHomogeneous_X_pow (R := K) 1 (N - a - k)))
      rw [mul_assoc]
      convert h1 using 1
      omega
    · have e1 : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) *
          X 0 ^ (N - a) = algebraMap K K⸨X⸩ c * (HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ (a + (N - a))) *
            X 2 ^ k := by ring
      rw [e1, hs, show ((a + (N - a) : ℕ) : ℤ) - N = 0 by omega]
      simp [hP.2.2.2.2.1]
  ·
    refine Submodule.mem_sup_right ?_
    have hmem : (⟨k, N - a⟩ : (_ : ℕ) × ℕ) ∈ (Finset.range δ).sigma fun k => Finset.Ioo 0 k := by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo]
      omega
    set ι := (absDef_100 δ).symm ⟨_, hmem⟩
    have hι : (absDef_100 δ ι : (_ : ℕ) × ℕ) = ⟨k, N - a⟩ := by simp [ι]
    have : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) =
        algebraMap K K⸨X⸩ c * submoduleDef_312 δ X ι := by
      rw [submoduleDef_312, hι]
      dsimp only
      have e1 : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) =
          algebraMap K K⸨X⸩ c * (HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ a) * X 2 ^ k := by ring
      rw [e1, hs, show ((a : ℤ) - N) = -(((N - a : ℕ) : ℤ)) by omega]
      ring
    rw [this, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self ι))

lemma submodule_le_lem_124 (hP : IsCoeffExistsPred28 δ G X) :
    Subalgebra.toSubmodule (matrixLinearDef_876 X) ≤ Subalgebra.toSubmodule (aeval X : PolynomialRingsNs232 K →ₐ[K] K⸨X⸩).range ⊔
      Subalgebra.toSubmodule (matrixLinearDef_1586 X) ⊔
      Submodule.span K (Set.range (submoduleDef_312 δ X)) := by
  rintro q ⟨N, F, hF⟩
  have hδ : 0 < δ := PolynomialRingsDomainNs4.polynomial_rings_lt_lem_184 hP
  obtain ⟨artinGaloisDef_144, IsPolyCoeffNatDegLePred6, hF0⟩ := PolynomialRingsDomainNs4.witt_subspace_prop_of_prime_spectrum_ideal_lem hP hδ F
  have hF' : aeval X F = q * X 0 ^ N := hF
  have hq : q = HahnSeries.single (-(N : ℤ)) (1 : K) * aeval X artinGaloisDef_144 := by
    rw [hF0, hF', mul_left_comm, matrix_linear_eq_lem_1828 hP, mul_one]
  have hsum : aeval X artinGaloisDef_144 = ∑ m ∈ artinGaloisDef_144.support, algebraMap K K⸨X⸩ (artinGaloisDef_144.coeff m) * X 0 ^ m 0 * X 2 ^ m 2 := by
    conv_lhs => rw [artinGaloisDef_144.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three, hP.2.2.2.2.1, one_pow, mul_one, mul_assoc]
  rw [hq, hsum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  exact submodule_mem_lem_90 hP N (m 0) (m 2) ((degreeOf_lt_iff hδ).mp IsPolyCoeffNatDegLePred6 m hm) _

private lemma coeff_abs_eq_lem (y : K⸨X⸩) (n : ℕ) : (y ^ n).leadingCoeff = y.leadingCoeff ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, HahnSeries.leadingCoeff_mul, ih, pow_succ]

private lemma coeff_abs_eq_lem_6 (y : K⸨X⸩) (n : ℕ) : (y ^ n).coeff (n • y.order) = y.leadingCoeff ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    have h := HahnSeries.coeff_mul_order_add_order (y ^ n) y
    rw [HahnSeries.order_pow] at h
    rw [pow_succ, succ_nsmul, h, coeff_abs_eq_lem, pow_succ]

private lemma coeff_eq_lem_786 (c : K) (x : K⸨X⸩) (a : ℤ) :
    (algebraMap K K⸨X⸩ c * x).coeff a = c * x.coeff a := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  simp

private lemma matrix_linear_eq_lem_13882 {y : K⸨X⸩} (hy : y ≠ 0) (ho : y.order < 0) : ¬ IsIntegral K y := by
  rintro ⟨p, matrix_linear_eq_lem_7668, hpy⟩
  set n := p.natDegree
  have hsum : (Polynomial.aeval y p).coeff (n • y.order) = y.leadingCoeff ^ n := by
    rw [Polynomial.aeval_eq_sum_range,
      Finset.sum_congr rfl (fun i _ => Algebra.smul_def (p.coeff i) (y ^ i)),
      HahnSeries.coeff_sum, Finset.sum_eq_single n]
    · rw [coeff_eq_lem_786, matrix_linear_eq_lem_7668.coeff_natDegree, one_mul, coeff_abs_eq_lem_6]
    · intro i hi core_arithmetic_prop_lem_2620
      have hlt : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) core_arithmetic_prop_lem_2620
      rw [coeff_eq_lem_786, HahnSeries.coeff_eq_zero_of_lt_order, mul_zero]
      rw [HahnSeries.order_pow, nsmul_eq_mul, nsmul_eq_mul]
      have : (i : ℤ) < n := by exact_mod_cast hlt
      nlinarith
    · intro h
      exact absurd (Finset.self_mem_range_succ n) h
  have h0 : (Polynomial.aeval y p) = 0 := hpy
  rw [h0, HahnSeries.coeff_zero] at hsum
  exact pow_ne_zero n (HahnSeries.leadingCoeff_ne_zero.mpr hy) hsum.symm

lemma matrix_linear_not_of_coeff_lem
    (h1 : ∀ c : ℕ →₀ K, (c.sum fun n a => a • IsPolynomialRingsLePred156 δ E n) = 0 →
      ∃ y ∈ lin_indep_eq_lem X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) :
    ¬ Module.Finite K (lin_indep_eq_lem X) := by
  intro hfin
  have h_lin_indep_not_hyp : ¬ LinearIndependent K (fun i : Fin (genus δ + 1) => IsPolynomialRingsLePred156 δ E i) := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨w, hw, i0, matrix_linear_eq_zero_lem_1390⟩ := Fintype.not_linearIndependent_iff.mp h_lin_indep_not_hyp
  let f : ℕ → K := fun n => if h : n < genus δ + 1 then w ⟨n, h⟩ else 0
  have hf : ∀ n, f n ≠ 0 → n ∈ Finset.range (genus δ + 1) := by
    intro n hn
    by_contra h
    exact hn (dif_neg (fun h' => h (Finset.mem_range.mpr h')))
  let c : ℕ →₀ K := Finsupp.onFinset (Finset.range (genus δ + 1)) f hf
  have hc : (c.sum fun n a => a • IsPolynomialRingsLePred156 δ E n) = 0 := by
    rw [show c = Finsupp.onFinset _ f hf from rfl, Finsupp.onFinset_sum (g := fun n (a : K) => a • IsPolynomialRingsLePred156 δ E n) hf (fun _ => zero_smul K _), ← hw,
      ← Fin.sum_univ_eq_sum_range (fun n => f n • IsPolynomialRingsLePred156 δ E n)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, dif_pos i.2, Fin.eta]
  obtain ⟨y, hy, hyc⟩ := h1 c hc
  have hy0 : y.coeff (-((i0 : ℕ) + 1 : ℕ) : ℤ) ≠ 0 := by
    rw [hyc]
    show f i0 ≠ 0
    simpa only [f, dif_pos i0.2] using matrix_linear_eq_zero_lem_1390
  have h_ne_zero_hyp_1830 : y ≠ 0 := fun h => hy0 (by simp [h])
  have ho : y.order < 0 :=
    (HahnSeries.order_le_of_coeff_ne_zero hy0).trans_lt (by omega)
  have hint : IsIntegral K (⟨y, hy⟩ : lin_indep_eq_lem X) := IsIntegral.of_finite K _
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := hint
  refine matrix_linear_eq_lem_13882 h_ne_zero_hyp_1830 ho ⟨p, matrix_linear_eq_lem_7668, ?_⟩
  have h2 : ((Polynomial.aeval (⟨y, hy⟩ : lin_indep_eq_lem X) p : lin_indep_eq_lem X) : K⸨X⸩) = 0 := by
    rw [Polynomial.aeval_def, hp]
    rfl
  rw [Polynomial.aeval_subalgebra_coe] at h2
  exact h2


lemma submodule_mem_lem_182 (hK : IsMvpolyPolySumExistsPred2) (hP : IsCoeffExistsPred28 δ G X) (hE : IsDegExistsPred6 δ X E) (ι : Fin (genus δ))
    (h : submoduleDef_312 δ X ι ∈ submoduleDef_204 X E) :
    Pi.single ι 1 ∈ Submodule.span K (Set.range (IsPolynomialRingsLePred156 δ E)) := by
  have hδ := PolynomialRingsDomainNs4.polynomial_rings_lt_lem_184 hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  obtain ⟨a, ha, p, hp, hap⟩ := Submodule.mem_sup.mp h
  obtain ⟨r, hr, x, hx, hrx⟩ := Submodule.mem_sup.mp ha
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  rw [Subalgebra.mem_toSubmodule] at hr hx
  obtain ⟨n₀, H, hH, hxH⟩ := hx
  have hmem := (absDef_100 δ ι).2
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hmem
  set combinatoricsGraphDef_306 := (absDef_100 δ ι).1.2 with h_step_hyp_38906
  set IsCoreArithmeticLePred110 := (absDef_100 δ ι).1.1 with h_le_hyp_916
  set L := c.support.sup id + δ + 1 with hL
  have h_le_hyp_7124 : ∀ n ∈ c.support, n + 1 ≤ L := fun n hn => by
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  have hsL : ∀ m : ℕ, m ≤ L → HahnSeries.single (-(m : ℤ)) (1 : K) * X 0 ^ L = X 0 ^ (L - m) := by
    intro m hm
    conv_lhs => rw [show L = m + (L - m) by omega]
    rw [pow_add, ← mul_assoc, matrix_linear_eq_lem_1828 hP, one_mul]
  set F : PolynomialRingsNs232 K := MvPolynomial.X 0 ^ (L - combinatoricsGraphDef_306) * MvPolynomial.X 2 ^ IsCoreArithmeticLePred110 -
    ∑ n ∈ c.support, C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n) with hF
  have hsum : (r + x) * X 0 ^ L = aeval X F := by
    rw [hrx, eq_sub_of_add_eq hap]
    rw [hF, map_sub, map_mul, map_pow, map_pow, aeval_X, aeval_X, map_sum, sub_mul, Finsupp.sum,
      Finset.sum_mul, submoduleDef_312, mul_comm (HahnSeries.single _ _) _, mul_assoc, hsL combinatoricsGraphDef_306 (by omega),
      mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hA : algebraMap K K⸨X⸩ (c n) * matrixLinearDef_1578 X E n * X 0 ^ L =
        aeval X (C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n)) := by
      rw [map_mul, aeval_C, map_mul, map_pow, aeval_X, matrixLinearDef_1578, ← hsL (n + 1) (h_le_hyp_7124 n hn)]
      ring
    refine Eq.trans ?_ hA
    congr 1
  have h_le_hyp_9360 : degreeOf 2 F < δ := by
    rw [hF]
    refine lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide : (2 : Fin 3) ≠ 0), zero_add]
      refine lt_of_le_of_lt (degreeOf_pow_le _ _ _) ?_
      rw [degreeOf_X, if_pos rfl, mul_one]
      exact hmem.1
    · refine Finset.sum_induction _ (fun P : PolynomialRingsNs232 K => degreeOf 2 P < δ) (fun a b ha hb =>
        lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
      intro n _
      exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _)
        (PolynomialRingsDomainNs4.mvpoly_poly_deg_lt_lem_2 (hE n).1 _)
  have h_mem_hyp_1406 := fun {j k : ℕ} (hj : 0 < j) (hjk : j < k) (h_lt_hyp_4 : j ≤ L) =>
    PolynomialRingsDomainNs4.polynomial_rings_eq_zero_of_deg_lem hK hP h_le_hyp_9360 hr hH hxH hsum hj hjk h_lt_hyp_4
  rw [Finsupp.mem_span_range_iff_exists_finsupp]
  refine ⟨c, ?_⟩
  funext ι'
  have h_mem_hyp_2002 := (absDef_100 δ ι').2
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at h_mem_hyp_2002
  have h0 := h_mem_hyp_1406 h_mem_hyp_2002.2.1 h_mem_hyp_2002.2.2 (by omega : (absDef_100 δ ι').1.2 ≤ L)
  rw [hF, PolynomialRingsDomainNs4.polynomial_rings_eq_lem_7212, PolynomialRingsDomainNs4.sum_mem_lem_704,
    PolynomialRingsDomainNs4.mvpoly_poly_le_lem_258, X_pow_eq_monomial, PolynomialRingsDomainNs.polynomial_rings_eq_lem_2108,
    sub_eq_zero] at h0
  rw [Finsupp.sum, Finset.sum_apply]
  have key : ∑ n ∈ c.support, suppCoeffSumDef_6 (C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n))
      (L - (absDef_100 δ ι').1.2) (absDef_100 δ ι').1.1 = ∑ n ∈ c.support, (c n • IsPolynomialRingsLePred156 δ E n) ι' := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have := h_le_hyp_7124 n hn
    rw [PolynomialRingsDomainNs4.sum_mem_lem_1456, PolynomialRingsDomainNs4.mvpoly_poly_le_lem_258, Pi.smul_apply,
      smul_eq_mul, IsPolynomialRingsLePred156]
    congr 1
    by_cases hjn : (absDef_100 δ ι').1.2 ≤ n + 1
    · rw [ite_cond_eq_true _ _ (eq_true (by omega)), ite_cond_eq_true _ _ (eq_true hjn)]
      congr 1
      omega
    · rw [ite_cond_eq_false _ _ (eq_false (by omega)), ite_cond_eq_false _ _ (eq_false hjn)]
  rw [← key, ← h0, Pi.single_apply]
  have hiff : ι' = ι ↔ (absDef_100 δ ι').1.2 = combinatoricsGraphDef_306 ∧ (absDef_100 δ ι').1.1 = IsCoreArithmeticLePred110 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h2, h1⟩
      apply (absDef_100 δ).injective
      apply Subtype.ext
      exact Sigma.ext h1 (heq_of_eq (by simpa [h1] using h2))
  by_cases hι : ι' = ι
  · rw [if_pos hι, if_pos (by omega), if_pos (by simp; have := hiff.mp hι; omega)]
  · rw [if_neg hι]
    split_ifs with h3 h4
    · exfalso; apply hι; apply hiff.mpr
      simp at h4
      omega
    · rfl
    · rfl

theorem submodule_eq_of_coeff_lem (hB : PolynomialRingsNs634) (hK : IsMvpolyPolySumExistsPred2) (hP : IsCoeffExistsPred28 δ G X) (hE : IsDegExistsPred6 δ X E)
    (h1 : ∀ c : ℕ →₀ K, (c.sum fun n a => a • IsPolynomialRingsLePred156 δ E n) = 0 →
      ∃ y ∈ lin_indep_eq_lem X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) :
    Submodule.span K (Set.range (IsPolynomialRingsLePred156 δ E)) = ⊤ := by
  have hle := MatrixLinearNs630.matrix_linear_le_of_submodule_lem_44 (Subalgebra.toSubmodule (matrixLinearDef_876 X)) (submoduleDef_204 X E) (lin_indep_eq_lem X)
    (Set.range (submoduleDef_312 δ X)) (Set.finite_range _)
    (by rintro _ ⟨ι, rfl⟩; exact mvpoly_poly_mem_lem_66 hP ι)
    (by
      refine (submodule_le_lem_124 hP).trans (sup_le_sup_right ?_ _)
      exact sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_left))
    (submodule_le_lem_262 hP)
    (fun f hf q hq => matrix_linear_mem_lem_2558 hB hP hf hq)
    (fun f hf q hq => matrix_linear_mem_lem_664 hB hP hE hf hq)
    (fun f hf core_arithmetic_eq_zero_lem_46 q hq => matrix_linear_exists_lem_346 hB hP hf core_arithmetic_eq_zero_lem_46 hq)
    (matrix_linear_not_of_coeff_lem h1)
  rw [eq_top_iff]
  intro v _
  rw [show v = ∑ ι, v ι • Pi.single ι (1 : K) by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  exact Submodule.sum_mem _ fun ι _ => Submodule.smul_mem _ _
    (submodule_mem_lem_182 hK hP hE ι (hle (mvpoly_poly_mem_lem_66 hP ι)))

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.MatrixLinearNs470
