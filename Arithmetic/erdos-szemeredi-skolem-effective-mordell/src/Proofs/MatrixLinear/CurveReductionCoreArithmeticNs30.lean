module
public import Proofs.MatrixLinear.CurveReductionAbelianHeightsExists
public import Proofs.MatrixLinear.CurveReductionProdEq236
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart4

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open NumberField AbcStatement Polynomial ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

section WittSubspaceWeightsNs4

variable {α R : Type} [Fintype α] [CommRing R] {c : ℕ}

private abbrev CoreArithmeticNs30 (n : ℕ) : Type := {p : Fin (n + 1) × Fin n // (p.1 : ℕ) + p.2 ≤ n}

private def mvpolyPolySumDef_44 (l : α → Fin (c + 1)) : MvPolynomial α R :=
  ∑ a, MvPolynomial.C ((l a : ℕ) : R) * MvPolynomial.X a

private def mvpolyPolyDef_832 (la : Fin 3 → α → Fin (c + 1)) (n : ℕ) (p : CoreArithmeticNs30 n) : MvPolynomial α R :=
  mvpolyPolySumDef_44 (la 1) ^ (p.1.1 : ℕ) * mvpolyPolySumDef_44 (la 2) ^ (p.1.2 : ℕ) * mvpolyPolySumDef_44 (la 0) ^ (n - p.1.1 - p.1.2)

private def mvpolyPolyCoeffDef_60 (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) : MvPolynomial α R :=
  ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
    MvPolynomial.C ((q.coeff j).coeff i) * mvpolyPolySumDef_44 (la 1) ^ i * mvpolyPolySumDef_44 (la 2) ^ j * mvpolyPolySumDef_44 (la 0) ^ (d - i - j)

private def mvpolyPolySumDef_16 {n : ℕ} (f : CoreArithmeticNs30 n → R) : R[X][Y] :=
  ∑ p, C (C (f p) * X ^ (p.1.1 : ℕ)) * Y ^ (p.1.2 : ℕ)

private theorem mvpoly_poly_prop_lem_138 (l : α → Fin (c + 1)) :
    (mvpolyPolySumDef_44 l : MvPolynomial α R).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => by
    simpa using (MvPolynomial.isHomogeneous_C α ((l a : ℕ) : R)).mul (MvPolynomial.isHomogeneous_X R a)

private theorem mvpoly_poly_prop_lem_40 (la : Fin 3 → α → Fin (c + 1)) {n : ℕ} (p : CoreArithmeticNs30 n) :
    (mvpolyPolyDef_832 la n p : MvPolynomial α R).IsHomogeneous n := by
  have h := (((mvpoly_poly_prop_lem_138 (R := R) (la 1)).pow p.1.1).mul
    ((mvpoly_poly_prop_lem_138 (la 2)).pow p.1.2)).mul ((mvpoly_poly_prop_lem_138 (la 0)).pow (n - p.1.1 - p.1.2))
  rwa [show 1 * (p.1.1 : ℕ) + 1 * p.1.2 + 1 * (n - p.1.1 - p.1.2) = n by have := p.2; omega] at h

private theorem matrix_linear_prop_lem_1136 (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) :
    (mvpolyPolyCoeffDef_60 la d q).IsHomogeneous d :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => by
    have h := (((MvPolynomial.isHomogeneous_C α ((q.coeff j).coeff i)).mul
      ((mvpoly_poly_prop_lem_138 (R := R) (la 1)).pow i)).mul ((mvpoly_poly_prop_lem_138 (la 2)).pow j)).mul
        ((mvpoly_poly_prop_lem_138 (la 0)).pow (d - i - j))
    rw [Finset.mem_range] at hi hj
    rwa [show 0 + 1 * i + 1 * j + 1 * (d - i - j) = d by omega] at h

private theorem submodule_deg_lt_lem_2 {n : ℕ} (f : CoreArithmeticNs30 n → R) : (mvpolyPolySumDef_16 f).degree < n := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [mem_degreeLT, C_mul_X_pow_eq_monomial]
  exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast p.1.2.2)

private theorem nat_deg_eq_lem_146 {n : ℕ} (f : CoreArithmeticNs30 n → R) : ArtinGaloisNs2758 n (mvpolyPolySumDef_16 f) :=
  ArtinGaloisNs2758.core_arithmetic_prop_lem_8 _ fun p _ => ((coeff_eq_of_nat_deg_lem_2 (natDegree_C_mul_X_pow_le _ _)).mul (deriv_coeff_eq_lem_78.pow _)).mono
    (by have := p.2; simp only [mul_one]; omega)

private theorem matrix_linear_eq_lem_1480 (n : ℕ) : ArtinGaloisNs2758 n (Y ^ n : R[X][Y]) :=
  ((deriv_coeff_eq_lem_78 (R := R)).pow n).mono (by simp)

private theorem matrix_linear_eq_lem_2824 {S : Type} [CommRing S] (φ : R →+* S) {n : ℕ} (f : CoreArithmeticNs30 n → R) :
    (mvpolyPolySumDef_16 f).map (mapRingHom φ) = mvpolyPolySumDef_16 (φ ∘ f) := by
  simp [mvpolyPolySumDef_16, Polynomial.map_sum]

variable {F' K' : Type} [Field F'] [Field K'] [Algebra F' K']

private theorem mvpoly_poly_eq_lem_2464 (φ : R →+* F') (e : α → K') (l : α → Fin (c + 1)) :
    MvPolynomial.aeval e ((mvpolyPolySumDef_44 l : MvPolynomial α R).map φ) = submoduleSumDef e l := by
  simp [mvpolyPolySumDef_44, submoduleSumDef]

private theorem mvpoly_poly_eq_lem_1140 (φ : R →+* F') (e : α → K') (la : Fin 3 → α → Fin (c + 1)) {n : ℕ} (p : CoreArithmeticNs30 n) :
    MvPolynomial.aeval e ((mvpolyPolyDef_832 la n p : MvPolynomial α R).map φ) =
      artinGaloisDef_1340 e la 1 ^ (p.1.1 : ℕ) * artinGaloisDef_1340 e la 2 ^ (p.1.2 : ℕ) * artinGaloisDef_1340 e la 0 ^ (n - p.1.1 - p.1.2) := by
  simp [mvpolyPolyDef_832, mvpoly_poly_eq_lem_2464, artinGaloisDef_1340]

private theorem mvpoly_poly_eq_lem_1584 (φ : R →+* F') (e : α → K') (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) :
    MvPolynomial.aeval e ((mvpolyPolyCoeffDef_60 la d q).map φ) =
      coeffNatDegSumDef_20 d (q.map (mapRingHom φ)) (artinGaloisDef_1340 e la 0) (artinGaloisDef_1340 e la 1) (artinGaloisDef_1340 e la 2) := by
  simp [mvpolyPolyCoeffDef_60, coeffNatDegSumDef_20, mvpoly_poly_eq_lem_2464, artinGaloisDef_1340, Polynomial.coeff_map]

private theorem submodule_mem_of_coeff_lem_2 {n : ℕ} (q : F'[X][Y]) (hq : q.coeff n = 0) (s : Fin 3 → K') :
    coeffNatDegSumDef_20 n q (s 0) (s 1) (s 2) ∈ Submodule.span F' (Set.range fun p : CoreArithmeticNs30 n =>
      s 1 ^ (p.1.1 : ℕ) * s 2 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2)) := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hjn | rfl
  · rw [show algebraMap F' K' ((q.coeff j).coeff i) * s 1 ^ i * s 2 ^ j * s 0 ^ (n - i - j) =
      (q.coeff j).coeff i • (s 1 ^ i * s 2 ^ j * s 0 ^ (n - i - j)) by rw [Algebra.smul_def]; ring]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(⟨i, by omega⟩, ⟨j, hjn⟩), by simp; omega⟩, rfl⟩)
  · simp [hq]

private theorem sum_eq_lem_2630 {n : ℕ} (f : CoreArithmeticNs30 n → F') (s : Fin 3 → K') (h0 : s 0 ≠ 0) :
    s 0 ^ n * aevalAeval (artinGaloisDef_278 s) (artinGaloisDef_1564 s) (mvpolyPolySumDef_16 f) =
      ∑ p, f p • (s 1 ^ (p.1.1 : ℕ) * s 2 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2)) := by
  simp only [mvpolyPolySumDef_16, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hk : s 0 ^ n = s 0 ^ (p.1.1 : ℕ) * s 0 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2) := by
    rw [← pow_add, ← pow_add]; congr 1; have := p.2; omega
  simp only [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, Polynomial.aeval_C, Polynomial.aeval_X, artinGaloisDef_278,
    artinGaloisDef_1564, Algebra.smul_def, hk, div_pow]
  field_simp

private theorem matrix_linear_eq_lem_13776 {K'' : Type} [Field K''] {s : K''} (hs : s ≠ 0) (m : ℕ) (a b : K'') :
    a * (s ^ m * b) = s ^ m * s * (a / s * b) := by
  field_simp

end WittSubspaceWeightsNs4

variable {g d : ℕ} {Ω : Type} {X : Ω → SchemesCurvesNs262 g d} {J : Ω → ℝ} {e : ∀ o, Fin (abelianHeightsDef_646 g d) → (X o).K} {c : ℕ}
  {la : Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (c + 1)}

theorem matrix_linear_eq_lem_13686 (hg : 2 ≤ g) (he : ∀ o, (X o).CoreArithmeticNs10 (J o) (e o))
    (h : ∀ o, ∃ G, (X o).PolynomialRingsNs2092 (e o) la G) :
    ∃ G : (PolynomialRingsNs822 (fun o => (X o).F) J)[X][Y], G.Monic ∧ ArtinGaloisNs2758 (8 * g - 8) G ∧
      ∀ o, (X o).PolynomialRingsNs2092 (e o) la (G.map (mapRingHom (PolynomialRingsNs822.value_2 o))) := by
  classical
  choose G₀ hG₀ using h
  obtain ⟨n, hn⟩ : ∃ n, n = 8 * g - 8 := ⟨_, rfl⟩
  rw [← hn]
  have hs0 : ∀ o, artinGaloisDef_1340 (e o) la 0 ≠ 0 := fun o => (hG₀ o).matrix_linear_ne_zero_lem_18.1
  have log_height_abs_le_lem : ∀ o, (G₀ o).natDegree = n := fun o => hn ▸ (hG₀ o).coeff_nat_deg_eq_lem hg
  have h_le_hyp_7034 : ∀ o, ArtinGaloisNs2758 n (G₀ o) := fun o => hn ▸ (hG₀ o).coeff_nat_deg_le_lem_88 hg
  have hΨ : (-(mvpolyPolySumDef_44 (R := PolynomialRingsNs822 (fun o => (X o).F) J) (la 2) ^ n)).IsHomogeneous n := by
    have := ((mvpoly_poly_prop_lem_138 (R := PolynomialRingsNs822 (fun o => (X o).F) J) (la 2)).pow n).neg
    rwa [one_mul] at this
  obtain ⟨c, hc⟩ := PolynomialRingsNs822.sum_eq_of_mvpoly_poly_lem_68 e (fun o => hn ▸ (he o).val_fld_3600)
    (fun p : CoreArithmeticNs30 n => mvpolyPolyDef_832 la n p) _ (fun p => mvpoly_poly_prop_lem_40 la p) hΨ (fun o => by
      have hP := (hG₀ o).artin_galois_eq_lem_3658
      have hq : (G₀ o - Y ^ n).coeff n = 0 := by
        rw [coeff_sub, coeff_X_pow_self, ← log_height_abs_le_lem o, hP.monic.coeff_natDegree, sub_self]
      have heq : coeffNatDegSumDef_20 n (G₀ o - Y ^ n) (artinGaloisDef_1340 (e o) la 0) (artinGaloisDef_1340 (e o) la 1) (artinGaloisDef_1340 (e o) la 2) =
          -(artinGaloisDef_1340 (e o) la 2 ^ n) := by
        have h0 := hP.aeval_eq_zero
        simp only [artinGaloisDef_278, artinGaloisDef_1564] at h0
        rw [((h_le_hyp_7034 o).core_arithmetic_prop_lem_12 (matrix_linear_eq_lem_1480 n)).coeff_nat_deg_mem_of_poly_lem_4 (hs0 o), map_sub, h0, map_pow, aevalAeval_Y, div_pow, zero_sub, mul_neg,
          mul_div_cancel₀ _ (pow_ne_zero _ (hs0 o))]
      have core_arithmetic_eq_lem_15176 : MvPolynomial.aeval (e o) ((-(mvpolyPolySumDef_44 (R := PolynomialRingsNs822 (fun o => (X o).F) J) (la 2) ^ n)).map (PolynomialRingsNs822.value_2 o)) =
          -(artinGaloisDef_1340 (e o) la 2 ^ n) := by
        simp [mvpoly_poly_eq_lem_2464, artinGaloisDef_1340]
      simp only [mvpoly_poly_eq_lem_1140]
      rw [core_arithmetic_eq_lem_15176, ← heq]
      exact submodule_mem_of_coeff_lem_2 _ hq _)
  refine ⟨Y ^ n + mvpolyPolySumDef_16 c, monic_X_pow_add (submodule_deg_lt_lem_2 c), (matrix_linear_eq_lem_1480 n).add (nat_deg_eq_lem_146 c), fun o => ?_⟩
  have hP := (hG₀ o).artin_galois_eq_lem_3658
  have mvpoly_poly_coeff_eq_lem_106 : (Y ^ n + mvpolyPolySumDef_16 c).map (mapRingHom (PolynomialRingsNs822.value_2 o)) =
      Y ^ n + mvpolyPolySumDef_16 fun p => (c p).1 o := by
    rw [Polynomial.map_add, Polynomial.map_pow, map_X, matrix_linear_eq_lem_2824]
    rfl
  rw [mvpoly_poly_coeff_eq_lem_106]
  convert hG₀ o
  rw [← sub_eq_zero]
  refine hP.artin_galois_eq_zero_of_deg_nat_deg_lem_2 ?_ ?_
  · have coeff_ne_zero_of_val_lem := hP.monic.ne_zero
    have IsPolyCoeffNatDegLePred6 : (G₀ o - Y ^ n).degree < (n : WithBot ℕ) := by
      have := degree_sub_lt_left (p := G₀ o) (q := Y ^ n) (by
        rw [degree_eq_natDegree coeff_ne_zero_of_val_lem, log_height_abs_le_lem o, degree_X_pow]) coeff_ne_zero_of_val_lem
        (by rw [hP.monic.leadingCoeff, leadingCoeff_X_pow])
      rwa [degree_eq_natDegree coeff_ne_zero_of_val_lem, log_height_abs_le_lem o] at this
    rw [log_height_abs_le_lem o, show Y ^ n + mvpolyPolySumDef_16 (fun p => (c p).1 o) - G₀ o =
      mvpolyPolySumDef_16 (fun p => (c p).1 o) - (G₀ o - Y ^ n) by ring]
    exact (degree_sub_le _ _).trans_lt (max_lt (submodule_deg_lt_lem_2 _) IsPolyCoeffNatDegLePred6)
  · have key := sum_eq_lem_2630 (fun p => (c p).1 o) _ (hs0 o)
    have matrix_linear_eq_lem_10524 := hc o
    simp only [map_neg, map_pow, mvpoly_poly_eq_lem_2464, mvpoly_poly_eq_lem_1140] at matrix_linear_eq_lem_10524
    rw [← matrix_linear_eq_lem_10524] at key
    have h1 : artinGaloisDef_1340 (e o) la 0 ^ n * aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) (artinGaloisDef_1564 (artinGaloisDef_1340 (e o) la))
        (Y ^ n + mvpolyPolySumDef_16 fun p => (c p).1 o) = 0 := by
      rw [map_add, mul_add, key, map_pow, aevalAeval_Y, artinGaloisDef_1564, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero _ (hs0 o))]
      simp [artinGaloisDef_1340]
    rw [map_sub, (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (hs0 o)), hP.aeval_eq_zero, sub_zero]

theorem matrix_linear_mem_lem_1816 (hg : 2 ≤ g) (he : ∀ o, (X o).CoreArithmeticNs10 (J o) (e o))
    (h : ∀ o, ∃ G, (X o).PolynomialRingsNs2092 (e o) la G) (a : Fin (abelianHeightsDef_646 g d)) :
    (fun o => e o a / artinGaloisDef_1340 (e o) la 0) ∈ ArtinGaloisNs702 (fun o => (X o).F) J
      (fun o => artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) fun o => artinGaloisDef_1564 (artinGaloisDef_1340 (e o) la) := by
  classical
  obtain ⟨G, -, h_le_hyp_1668, hG⟩ := matrix_linear_eq_lem_13686 hg he h
  obtain ⟨n, hn⟩ : ∃ n, n = 8 * g - 8 := ⟨_, rfl⟩
  rw [← hn] at h_le_hyp_1668
  have hs0 : ∀ o, artinGaloisDef_1340 (e o) la 0 ≠ 0 := fun o => (hG o).matrix_linear_ne_zero_lem_18.1
  have zmodDef_48 : ∀ o, MvPolynomial.aeval (e o) ((MvPolynomial.X a * mvpolyPolyCoeffDef_60 la (n - 1) (derivative G)).map
      (PolynomialRingsNs822.value_2 o)) = artinGaloisDef_1340 (e o) la 0 ^ n * (e o a / artinGaloisDef_1340 (e o) la 0 *
        aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) (artinGaloisDef_1564 (artinGaloisDef_1340 (e o) la))
          (derivative (G.map (mapRingHom (PolynomialRingsNs822.value_2 o))))) := fun o => by
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X]
    rw [mvpoly_poly_eq_lem_1584, ← derivative_map,
      ((h_le_hyp_1668.map _).mvpoly_poly_deriv_mem_lem).coeff_nat_deg_mem_of_poly_lem_4 (hs0 o), ← pow_sub_one_mul (by omega : n ≠ 0)]
    exact matrix_linear_eq_lem_13776 (hs0 o) _ _ _
  have hΨ : (MvPolynomial.X a * mvpolyPolyCoeffDef_60 la (n - 1) (derivative G)).IsHomogeneous n := by
    have := (MvPolynomial.isHomogeneous_X _ a).mul (matrix_linear_prop_lem_1136 la (n - 1) (derivative G))
    rwa [show 1 + (n - 1) = n by omega] at this
  obtain ⟨c, hc⟩ := PolynomialRingsNs822.sum_eq_of_mvpoly_poly_lem_68 e (fun o => hn ▸ (he o).val_fld_3600)
    (fun p : CoreArithmeticNs30 n => mvpolyPolyDef_832 la n p) _ (fun p => mvpoly_poly_prop_lem_40 la p) hΨ (fun o => by
      obtain ⟨A, combinatoricsGraphDef_90, h_le_hyp_8720, hA⟩ := (hG o).mvpoly_poly_exists_lem_32 hg (s := e o a)
        ((he o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩)
      rw [← hn] at combinatoricsGraphDef_90 h_le_hyp_8720
      rw [zmodDef_48, hA]
      simp only [artinGaloisDef_278, artinGaloisDef_1564]
      rw [← h_le_hyp_8720.coeff_nat_deg_mem_of_poly_lem_4 (hs0 o)]
      simpa only [mvpoly_poly_eq_lem_1140, artinGaloisDef_1340] using
        submodule_mem_of_coeff_lem_2 A (coeff_eq_zero_of_degree_lt combinatoricsGraphDef_90) (artinGaloisDef_1340 (e o) la))
  refine ⟨mvpolyPolySumDef_16 c, derivative G, fun o => ⟨?_, ?_⟩⟩
  · rw [core_arithmetic_eq_lem_15256, ← derivative_map]
    exact (hG o).matrix_linear_ne_zero_lem_18.2.1
  · rw [core_arithmetic_eq_lem_15256, core_arithmetic_eq_lem_15256, ← derivative_map]
    refine mul_left_cancel₀ (pow_ne_zero n (hs0 o)) ?_
    rw [← zmodDef_48, hc o, matrix_linear_eq_lem_2824, sum_eq_lem_2630 _ _ (hs0 o)]
    simp only [mvpoly_poly_eq_lem_1140]
    rfl

theorem matrix_linear_mem_lem_2618 (hg : 2 ≤ g) (he : ∀ o, (X o).CoreArithmeticNs10 (J o) (e o))
    (h : ∀ o, ∃ G, (X o).PolynomialRingsNs2092 (e o) la G) {c' : ℕ} (la' : Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (c' + 1)) :
    (fun o => artinGaloisDef_278 (artinGaloisDef_1340 (e o) la')) ∈ ArtinGaloisNs702 (fun o => (X o).F) J
        (fun o => artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) (fun o => artinGaloisDef_1564 (artinGaloisDef_1340 (e o) la)) ∧
      (fun o => artinGaloisDef_1564 (artinGaloisDef_1340 (e o) la')) ∈ ArtinGaloisNs702 (fun o => (X o).F) J
        (fun o => artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) fun o => artinGaloisDef_1564 (artinGaloisDef_1340 (e o) la) := by
  have hs0 : ∀ o, artinGaloisDef_1340 (e o) la 0 ≠ 0 := fun o => (h o).choose_spec.matrix_linear_ne_zero_lem_18.1
  have hw : ∀ k, (fun o => artinGaloisDef_1340 (e o) la' k / artinGaloisDef_1340 (e o) la 0) ∈ ArtinGaloisNs702
      (fun o => (X o).F) J (fun o => artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) (fun o => artinGaloisDef_1564 (artinGaloisDef_1340 (e o) la)) := by
    intro k
    have : (fun o => artinGaloisDef_1340 (e o) la' k / artinGaloisDef_1340 (e o) la 0) =
        ∑ a, ((la' k a : ℕ) : ∀ o, (X o).K) * fun o => e o a / artinGaloisDef_1340 (e o) la 0 := by
      funext o
      simp [artinGaloisDef_1340, submoduleSumDef, Finset.sum_div, mul_div_assoc]
    rw [this]
    exact sum_mem fun a _ => mul_mem (natCast_mem _ _) (matrix_linear_mem_lem_1816 hg he h a)
  have hq : ∀ k k', (fun o => artinGaloisDef_1340 (e o) la' k / artinGaloisDef_1340 (e o) la' k') =
      fun o => artinGaloisDef_1340 (e o) la' k / artinGaloisDef_1340 (e o) la 0 / (artinGaloisDef_1340 (e o) la' k' / artinGaloisDef_1340 (e o) la 0) :=
    fun k k' => funext fun o => (div_div_div_cancel_right₀ (hs0 o) _ _).symm
  exact ⟨by simpa only [artinGaloisDef_278, hq] using ArtinGaloisNs702.core_arithmetic_mem_lem_34 (hw 1) (hw 0),
    by simpa only [artinGaloisDef_1564, hq] using ArtinGaloisNs702.core_arithmetic_mem_lem_34 (hw 2) (hw 0)⟩

end Arithmetic2.CurveReduction
