module
public import Proofs.AbelianHeights.CorollariesMvpolyPoly606

@[expose] public section

namespace Corollaries.PolynomialRingsNs1068

open AbcStatement Real PowerSeries Matrix

def polyDef_18 (n : ℕ) : ℕ := 6 * (3 * n + 1).factorial

noncomputable def polyPolyDef_6 (P : ℕ → Polynomial ℤ) (M : ℕ) : (Polynomial ℤ)⟦X⟧ :=
  PowerSeries.mk fun n => Polynomial.C (((polyDef_18 M / polyDef_18 n) ^ (100 * n) : ℕ) : ℤ) * P n

noncomputable def polyPolyDef_12 (P : ℕ → Polynomial ℤ) (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) :
    (Polynomial ℤ)⟦X⟧ :=
  (C (Polynomial.C j₀) + C (Polynomial.C ((polyDef_18 M : ℤ) ^ 100)) * X) ^ k.1 *
    (C (Polynomial.C j₀) + polyPolyDef_6 P M) ^ k.2

noncomputable def polyPolyDef_10 (P : ℕ → Polynomial ℤ) (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) (m : ℕ) :
    Polynomial ℤ :=
  coeff m (polyPolyDef_12 P M j₀ k)

noncomputable def polyPolyDef_8 (p h : ℕ) (a b : ℤ) (w : Polynomial ℤ) (m : ℕ) :
    Polynomial ℤ :=
  ∑ i ∈ Finset.range (m + 1), Polynomial.C (w.coeff i * (p : ℤ) ^ (h * (m - i))) *
    (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ (2 * h * i)

noncomputable def coeffNormSumDef (m : ℕ) (f : ℂ⟦X⟧) : ℝ :=
  ∑ n ∈ Finset.range (m + 1), ‖coeff n f‖

def IsPolyCoeffNatDegLePred4 (M : ℕ) : ℕ :=
  1728 + polyDef_18 M ^ 100 + (M + 1) ^ 2 * polyDef_18 M ^ (300 * M)

theorem coeff_nat_deg_le_lem_48 {f g : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (hg : ∀ n, (coeff n g).natDegree ≤ n) (n : ℕ) :
    (coeff n (f * g)).natDegree ≤ n := by
  rw [coeff_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  refine (Polynomial.natDegree_mul_le).trans ?_
  have := hf x.1
  have := hg x.2
  omega

theorem coeff_nat_deg_le_of_poly_lem_18 {f g : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (hg : ∀ n, (coeff n g).natDegree ≤ n) (n : ℕ) :
    (coeff n (f + g)).natDegree ≤ n := by
  rw [map_add]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (hf n) (hg n))

theorem coeff_nat_deg_le_of_poly_lem_52 {f : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (k n : ℕ) :
    (coeff n (f ^ k)).natDegree ≤ n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih => rw [pow_succ]; exact coeff_nat_deg_le_lem_48 ih hf n

theorem poly_coeff_nat_deg_le_lem (c : ℤ) (n : ℕ) :
    (coeff n (C (Polynomial.C c) : (Polynomial ℤ)⟦X⟧)).natDegree ≤ n := by
  rw [coeff_C]
  split_ifs <;> simp

theorem poly_coeff_nat_deg_le_lem_6 (c : ℤ) (n : ℕ) :
    (coeff n (C (Polynomial.C c) * X : (Polynomial ℤ)⟦X⟧)).natDegree ≤ n := by
  rw [coeff_C_mul, coeff_X]
  split_ifs <;> simp

theorem nat_deg_le_of_poly_lem_8 (P : ℕ → Polynomial ℤ) (hP : ∀ n, (P n).natDegree ≤ n)
    (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) (m : ℕ) : (polyPolyDef_10 P M j₀ k m).natDegree ≤ m := by
  have hs : ∀ n, (coeff n (polyPolyDef_6 P M)).natDegree ≤ n := fun n => by
    rw [polyPolyDef_6, coeff_mk]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hP n)
  exact coeff_nat_deg_le_lem_48
    (coeff_nat_deg_le_of_poly_lem_52 (coeff_nat_deg_le_of_poly_lem_18 (poly_coeff_nat_deg_le_lem j₀)
      (poly_coeff_nat_deg_le_lem_6 _)) _)
    (coeff_nat_deg_le_of_poly_lem_52 (coeff_nat_deg_le_of_poly_lem_18 (poly_coeff_nat_deg_le_lem j₀) hs) _) m

theorem mvpoly_poly_coeff_eq_lem_80 {K : Type} [Field K] (t r : K) : rescale t (C r) = C r := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem mvpoly_poly_sum_eq_lem_20 {K : Type} [Field K] [CharZero K] (D : ℕ)
    (c : Fin (D + 1) × Fin (D + 1) → ℚ) (x y : K⟦X⟧) :
    MvPolynomial.aeval ![x, y] (mvpolyPolyDef_606 D c) =
      ∑ k, C (c k : K) * x ^ (k.1 : ℕ) * y ^ (k.2 : ℕ) := by
  simp only [mvpolyPolyDef_606, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, PowerSeries.algebraMap_apply]
  rfl

theorem mvpoly_poly_iff_of_coeff_lem (P : ℕ → Polynomial ℤ) (M D : ℕ) (j₀ : ℤ)
    {K : Type} [Field K] [CharZero K] (u : K) (φ : K⟦X⟧)
    (hφ : ∀ n < M, ((polyDef_18 n : ℕ) : K) ^ (100 * n) * coeff n φ = Polynomial.aeval u (P n))
    (c : Fin (D + 1) × Fin (D + 1) → ℚ) :
    (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (mvpolyPolyDef_606 D c) ↔
      ∀ m < M, ∑ k, (c k : K) * Polynomial.aeval u (polyPolyDef_10 P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) = 0 := by
  classical
  have h_lt_hyp_2122 : ((polyDef_18 M : ℕ) : K) ≠ 0 := by
    have : 0 < polyDef_18 M := by unfold polyDef_18; positivity
    exact_mod_cast this.ne'
  set g : K := ((polyDef_18 M : ℕ) : K) ^ 100 with hg
  have hg0 : g ≠ 0 := pow_ne_zero _ h_lt_hyp_2122
  set t : K := g⁻¹ with ht
  have matrix_linear_exists_lem_1318 : t ≠ 0 := inv_ne_zero hg0
  have core_arithmetic_eq_lem_3266 : t * g = 1 := inv_mul_cancel₀ hg0
  have key : ∀ n, t ^ n * ((polyDef_18 M : ℕ) : K) ^ (100 * n) = 1 := by
    intro n
    rw [pow_mul, ← hg, ← mul_pow, core_arithmetic_eq_lem_3266, one_pow]
  set ev : Polynomial ℤ →+* K := (Polynomial.aeval u : Polynomial ℤ →ₐ[ℤ] K).toRingHom with matrix_linear_eq_of_mvpoly_poly_lem_12
  have h_eq_hyp_8762 : ∀ z : ℤ, ev (Polynomial.C z) = (z : K) := by
    intro z; simp [matrix_linear_eq_of_mvpoly_poly_lem_12]
  set ψ : K⟦X⟧ := PowerSeries.map ev (polyPolyDef_6 P M) with hψ
  have h1 : (X : K⟦X⟧) ^ M ∣ φ - rescale t ψ := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, coeff_rescale, hψ, coeff_map, polyPolyDef_6, coeff_mk, map_mul, h_eq_hyp_8762]
    have log_height_le_lem_26 : polyDef_18 n ∣ polyDef_18 M := by
      simp only [polyDef_18]
      exact Nat.mul_dvd_mul_left 6 (Nat.factorial_dvd_factorial (by omega))
    have hcast : ((polyDef_18 M / polyDef_18 n : ℕ) : K) * (polyDef_18 n : K) = polyDef_18 M := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel log_height_le_lem_26]
    have h_step_hyp_15226 : ev (P n) = Polynomial.aeval u (P n) := rfl
    rw [h_step_hyp_15226, ← hφ n hn]
    have hfin : t ^ n * (((polyDef_18 M / polyDef_18 n : ℕ) : K) ^ (100 * n) *
        ((polyDef_18 n : K) ^ (100 * n) * coeff n φ)) = coeff n φ := by
      rw [← mul_assoc (((polyDef_18 M / polyDef_18 n : ℕ) : K) ^ (100 * n)), ← mul_pow, hcast,
        ← mul_assoc,
        key, one_mul]
    simp only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] at hfin ⊢
    rw [hfin, sub_self]
  have h2 : (X : K⟦X⟧) ^ M ∣
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (mvpolyPolyDef_606 D c) -
        MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (mvpolyPolyDef_606 D c) := by
    rw [mvpoly_poly_sum_eq_lem_20, mvpoly_poly_sum_eq_lem_20, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    refine h1.trans ?_
    have := sub_dvd_pow_sub_pow (C (j₀ : K) + φ) (C (j₀ : K) + rescale t ψ) (k.2 : ℕ)
    rwa [add_sub_add_left_eq_sub] at this
  have h3 : (X : K⟦X⟧) ^ M ∣
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (mvpolyPolyDef_606 D c) ↔
      (X : K⟦X⟧) ^ M ∣
        MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (mvpolyPolyDef_606 D c) := by
    constructor
    · intro hb
      have := dvd_sub hb h2
      rwa [sub_sub_cancel] at this
    · intro hc
      have := dvd_add h2 hc
      rwa [sub_add_cancel] at this
  set F : K⟦X⟧ := ∑ k : Fin (D + 1) × Fin (D + 1),
    C (c k : K) * PowerSeries.map ev (polyPolyDef_12 P M j₀ ((k.1 : ℕ), (k.2 : ℕ))) with hF
  have hmono : ∀ k : ℕ × ℕ, PowerSeries.map ev (polyPolyDef_12 P M j₀ k) =
      (C (j₀ : K) + C g * X) ^ k.1 * (C (j₀ : K) + ψ) ^ k.2 := by
    intro k
    simp only [polyPolyDef_12, map_mul, map_pow, map_add, PowerSeries.map_C, PowerSeries.map_X, h_eq_hyp_8762,
      hψ]
    congr 3
    simp [hg]
  have h4 : rescale t F =
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (mvpolyPolyDef_606 D c) := by
    rw [mvpoly_poly_sum_eq_lem_20, hF, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hX : C g * (C t * X) = (X : K⟦X⟧) := by
      rw [← mul_assoc, ← map_mul, mul_comm g t, core_arithmetic_eq_lem_3266, map_one, one_mul]
    rw [hmono]
    simp only [map_mul, map_pow, map_add, mvpoly_poly_coeff_eq_lem_80, rescale_X, hX]
    ring
  rw [h3, ← h4, PowerSeries.X_pow_dvd_iff]
  refine forall₂_congr fun m _ => ?_
  rw [coeff_rescale, hF, map_sum]
  simp only [coeff_C_mul, coeff_map]
  rw [mul_eq_zero, or_iff_right (pow_ne_zero _ matrix_linear_exists_lem_1318)]
  rfl

theorem poly_eq_of_nat_deg_lem_2 {K : Type} [Field K] (p h : ℕ) (a b : ℤ) (w : Polynomial ℤ)
    (m : ℕ) (hw : w.natDegree ≤ m) (θ : K) (hp : (p : K) ≠ 0) :
    (p : K) ^ (h * m) * Polynomial.aeval (((a : K) + b * θ) ^ (2 * h) / (p : K) ^ h) w =
      Polynomial.aeval θ (polyPolyDef_8 p h a b w m) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hw), Finset.mul_sum]
  simp only [polyPolyDef_8, map_sum, map_mul, map_pow, map_add, Polynomial.aeval_X,
    eq_intCast, map_intCast, map_natCast]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have deriv_coeff_nat_deg_le_lem_6 : (p : K) ^ (h * m) = (p : K) ^ (h * (m - i)) * ((p : K) ^ h) ^ i := by
    rw [← pow_mul, ← pow_add]
    congr 1
    rw [← Nat.mul_add, Nat.sub_add_cancel hi']
  have hph : ((p : K) ^ h) ^ i ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp)
  rw [zsmul_eq_mul, deriv_coeff_nat_deg_le_lem_6, div_pow, ← pow_mul, ← pow_mul]
  field_simp

theorem poly_coeff_eq_of_nat_deg_lem {K : Type} [CommRing K] (mp R : Polynomial ℤ)
    (hmp : mp.Monic) (h_nat_deg_hyp_58 : mp.natDegree = 2) (θ : K) (hθ : Polynomial.aeval θ mp = 0) :
    Polynomial.aeval θ R = ((R %ₘ mp).coeff 0 : K) + ((R %ₘ mp).coeff 1 : K) * θ := by
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root hθ]
  have IsPolyCoeffNatDegLePred6 : (R %ₘ mp).degree ≤ 1 := by
    have coeff_ne_zero_of_val_lem : mp ≠ 1 := by
      rintro rfl
      simp at h_nat_deg_hyp_58
    have h1 := Polynomial.natDegree_modByMonic_lt R hmp coeff_ne_zero_of_val_lem
    have h2 : (R %ₘ mp).natDegree ≤ 1 := by omega
    simpa using Polynomial.degree_le_of_natDegree_le h2
  conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_le_one IsPolyCoeffNatDegLePred6]
  simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast]
  ring

theorem poly_coeff_le_of_nat_deg_lem (mp R : Polynomial ℤ) (hmp : mp.Monic)
    (h_nat_deg_hyp_58 : mp.natDegree = 2) (h_step_hyp_11416 : ℂ) (h_cont_hyp_32 : Polynomial.aeval h_step_hyp_11416 mp = 0)
    (h_abs_le_hyp_132 : 1 / 2 ≤ |h_step_hyp_11416.im|) (h_exp_hyp_94 : ‖h_step_hyp_11416‖ = 1) :
    |((R %ₘ mp).coeff 0 : ℝ)| ≤ 3 * ‖Polynomial.aeval h_step_hyp_11416 R‖ ∧
      |((R %ₘ mp).coeff 1 : ℝ)| ≤ 3 * ‖Polynomial.aeval h_step_hyp_11416 R‖ := by
  have key := poly_coeff_eq_of_nat_deg_lem mp R hmp h_nat_deg_hyp_58 h_step_hyp_11416 h_cont_hyp_32
  set z := Polynomial.aeval h_step_hyp_11416 R
  set α := (R %ₘ mp).coeff 0
  set β := (R %ₘ mp).coeff 1
  have core_arithmetic_eq_of_has_deriv_lem : z.im = (β : ℝ) * h_step_hyp_11416.im := by rw [key]; simp
  have hβ : |(β : ℝ)| ≤ 2 * ‖z‖ := by
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    rw [core_arithmetic_eq_of_has_deriv_lem, abs_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_left h_abs_le_hyp_132 (abs_nonneg (β : ℝ))]
  have hα : |(α : ℝ)| ≤ 3 * ‖z‖ := by
    have hz : (α : ℂ) = z - β * h_step_hyp_11416 := by rw [key]; ring
    calc |(α : ℝ)| = ‖(α : ℂ)‖ := (Complex.norm_intCast α).symm
      _ = ‖z - β * h_step_hyp_11416‖ := by rw [hz]
      _ ≤ ‖z‖ + ‖(β : ℂ) * h_step_hyp_11416‖ := norm_sub_le _ _
      _ = ‖z‖ + |(β : ℝ)| := by rw [norm_mul, h_exp_hyp_94, mul_one, Complex.norm_intCast]
      _ ≤ 3 * ‖z‖ := by linarith
  exact ⟨hα, hβ.trans (by linarith [norm_nonneg z])⟩

theorem polynomial_rings_le_lem_50 (m : ℕ) (f g : ℂ⟦X⟧) :
    coeffNormSumDef m (f * g) ≤ coeffNormSumDef m f * coeffNormSumDef m g := by
  unfold coeffNormSumDef
  have hdisj : ((Finset.range (m + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun n => Finset.HasAntidiagonal.antidiagonal n) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxa hxb
    exact hab (hxa.symm.trans hxb)
  calc ∑ n ∈ Finset.range (m + 1), ‖coeff n (f * g)‖
      ≤ ∑ n ∈ Finset.range (m + 1), ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
          ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := by
        gcongr with n hn
        rw [coeff_mul]
        exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => norm_mul _ _))
    _ = ∑ x ∈ (Finset.range (m + 1)).biUnion (fun n => Finset.HasAntidiagonal.antidiagonal n),
          ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ x ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1), ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx
          obtain ⟨n, hn, hx⟩ := hx
          simp only [Finset.mem_product, Finset.mem_range]
          omega
        · intros; positivity
    _ = _ := by rw [Finset.sum_product, Finset.sum_mul_sum]

lemma supp_coeff_le_of_mvpoly_poly_lem_100 {f : Polynomial ℤ} {c : ℝ} (hc : ∀ i, |(f.coeff i : ℝ)| ≤ c)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Polynomial.aeval z f‖ ≤ (f.natDegree + 1) * c := by
  rw [Polynomial.aeval_eq_sum_range]
  calc _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i • z ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), c := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [zsmul_eq_mul, norm_mul, norm_pow]
        calc _ ≤ |(f.coeff i : ℝ)| * 1 := by
              gcongr
              · simp [Complex.norm_intCast]
              · exact pow_le_one₀ (norm_nonneg _) hz
          _ ≤ c := by simpa using hc i
    _ = _ := by simp

noncomputable abbrev IsPolyLePred8 (u : ℂ) : (Polynomial ℤ)⟦X⟧ →+* ℂ⟦X⟧ :=
  PowerSeries.map (Polynomial.aeval u).toRingHom

lemma coeff_norm_le_lem_18 (m : ℕ) (f : ℂ⟦X⟧) : 0 ≤ coeffNormSumDef m f :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma coeff_norm_le_lem {m n : ℕ} (h : n ≤ m) (f : ℂ⟦X⟧) :
    ‖coeff n f‖ ≤ coeffNormSumDef m f :=
  Finset.single_le_sum (f := fun n => ‖coeff n f‖) (fun _ _ => norm_nonneg _)
    (show n ∈ Finset.range (m + 1) from Finset.mem_range.mpr (by omega))

lemma polynomial_rings_le_lem_824 (m : ℕ) (f g : ℂ⟦X⟧) :
    coeffNormSumDef m (f + g) ≤ coeffNormSumDef m f + coeffNormSumDef m g := by
  unfold coeffNormSumDef
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [map_add]; exact norm_add_le _ _

lemma coeff_norm_le_lem_24 (m : ℕ) (a : ℂ) : coeffNormSumDef m (C a) = ‖a‖ := by
  unfold coeffNormSumDef
  rw [Finset.sum_eq_single 0]
  · simp
  · intro n _ hn; simp [coeff_C, hn]
  · intro h; simp at h

lemma coeff_norm_sum_le_lem_2 (m : ℕ) (a : ℂ) : coeffNormSumDef m (C a * X) ≤ ‖a‖ := by
  unfold coeffNormSumDef
  calc _ ≤ ∑ n ∈ Finset.range (m + 2), ‖coeff n (C a * X)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
          fun _ _ _ => norm_nonneg _
    _ = ‖coeff 1 (C a * X)‖ := by
        refine Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)) fun n _ hn => ?_
        simp [coeff_C_mul, coeff_X, hn]
    _ = ‖a‖ := by simp

lemma polynomial_rings_eq_lem_6686 (m : ℕ) : coeffNormSumDef m (1 : ℂ⟦X⟧) = 1 := by
  rw [← map_one (C (R := ℂ)), coeff_norm_le_lem_24, norm_one]

lemma polynomial_rings_le_lem_852 (m : ℕ) (f : ℂ⟦X⟧) (k : ℕ) :
    coeffNormSumDef m (f ^ k) ≤ coeffNormSumDef m f ^ k := by
  induction k with
  | zero => simp [polynomial_rings_eq_lem_6686]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (polynomial_rings_le_lem_50 m _ _).trans
      (mul_le_mul_of_nonneg_right ih (coeff_norm_le_lem_18 m f))

lemma polynomial_rings_le_lem_798 (n : ℕ) : 1 ≤ polyDef_18 n := by
  unfold polyDef_18; have := Nat.factorial_pos (3 * n + 1); omega

lemma polynomial_rings_le_lem_440 {n M : ℕ} (h : n ≤ M) : polyDef_18 n ≤ polyDef_18 M := by
  unfold polyDef_18
  exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))

lemma polynomial_rings_le_lem_364 {n M : ℕ} (hn : n ≤ M) :
    (polyDef_18 M / polyDef_18 n) ^ (100 * n) * ((n + 1) * polyDef_18 n ^ (200 * n)) ≤
      (M + 1) * polyDef_18 M ^ (300 * M) := by
  have hc := polynomial_rings_le_lem_798 M
  calc _ ≤ polyDef_18 M ^ (100 * n) * ((M + 1) * polyDef_18 M ^ (200 * n)) := by
        gcongr
        all_goals first | exact Nat.div_le_self _ _ | omega | exact polynomial_rings_le_lem_440 hn
    _ ≤ polyDef_18 M ^ (100 * M) * ((M + 1) * polyDef_18 M ^ (200 * M)) := by
        gcongr
    _ = (M + 1) * polyDef_18 M ^ (300 * M) := by ring_nf

theorem poly_norm_le_of_coeff_lem (P : ℕ → Polynomial ℤ)
    (hPdeg : ∀ n, (P n).natDegree ≤ n)
    (h_step_hyp_39878 : ∀ n i, ((P n).coeff i).natAbs ≤ polyDef_18 n ^ (200 * n))
    (M : ℕ) (j₀ : ℤ) (prop_fld_236 : |j₀| ≤ 1728) (D : ℕ) (k : ℕ × ℕ) (schemes_curves_mem_lem_272 : k.1 ≤ D) (core_arithmetic_eq_lem_1694 : k.2 ≤ D)
    (m : ℕ) (hm : m < M) (u : ℂ) (hu : ‖u‖ = 1) :
    ‖Polynomial.aeval u (polyPolyDef_10 P M j₀ k m)‖ ≤ (IsPolyCoeffNatDegLePred4 M : ℝ) ^ (2 * D) := by
  have hc1 : (1 : ℝ) ≤ polyDef_18 M := by exact_mod_cast polynomial_rings_le_lem_798 M
  have hc0 : (0 : ℝ) ≤ polyDef_18 M := zero_le_one.trans hc1
  have h_le_hyp_2166 := pow_nonneg hc0 100
  have h_eq_hyp_1496 := pow_nonneg hc0 (300 * M)
  have hB1 : (1 : ℝ) ≤ IsPolyCoeffNatDegLePred4 M := by
    unfold IsPolyCoeffNatDegLePred4; push_cast; nlinarith
  have hj : ‖((j₀ : ℤ) : ℂ)‖ ≤ 1728 := by rw [Complex.norm_intCast]; exact_mod_cast prop_fld_236
  have hg : ∀ a : ℤ, (Polynomial.aeval u).toRingHom (Polynomial.C a) = (a : ℂ) := by
    intro a; simp
  have h1 : coeffNormSumDef m (IsPolyLePred8 u (C (Polynomial.C j₀) +
      C (Polynomial.C ((polyDef_18 M : ℤ) ^ 100)) * X)) ≤ IsPolyCoeffNatDegLePred4 M := by
    rw [map_add, map_mul, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X, hg, hg]
    calc _ ≤ _ := polynomial_rings_le_lem_824 m _ _
      _ ≤ 1728 + (polyDef_18 M : ℝ) ^ 100 := by
          rw [coeff_norm_le_lem_24]
          gcongr
          refine (coeff_norm_sum_le_lem_2 m _).trans (le_of_eq ?_)
          push_cast; rw [norm_pow, Complex.norm_natCast]
      _ ≤ IsPolyCoeffNatDegLePred4 M := by
          unfold IsPolyCoeffNatDegLePred4; push_cast; nlinarith
  have h_abs_hyp_36 : ∀ n ≤ m, ‖coeff n (IsPolyLePred8 u (polyPolyDef_6 P M))‖ ≤
      ((M + 1) * polyDef_18 M ^ (300 * M) : ℕ) := by
    intro n hn
    rw [PowerSeries.coeff_map, polyPolyDef_6, coeff_mk]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, eq_intCast, Int.cast_natCast,
      norm_mul]
    have h_mem_hyp_3346 : ‖Polynomial.aeval u (P n)‖ ≤ (n + 1) * (polyDef_18 n ^ (200 * n) : ℕ) := by
      calc _ ≤ ((P n).natDegree + 1) * ((polyDef_18 n ^ (200 * n) : ℕ) : ℝ) :=
            supp_coeff_le_of_mvpoly_poly_lem_100 (fun i => by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h_step_hyp_39878 n i) hu.le
        _ ≤ _ := by gcongr; exact_mod_cast hPdeg n
    calc _ ≤ (((polyDef_18 M / polyDef_18 n) ^ (100 * n) : ℕ) : ℝ) *
          ((n + 1) * (polyDef_18 n ^ (200 * n) : ℕ)) := by
          gcongr
          all_goals simp [map_natCast]
      _ ≤ _ := by exact_mod_cast polynomial_rings_le_lem_364 (M := M) (n := n) (by omega)
  have h2 : coeffNormSumDef m (IsPolyLePred8 u (C (Polynomial.C j₀) + polyPolyDef_6 P M)) ≤ IsPolyCoeffNatDegLePred4 M := by
    rw [map_add, PowerSeries.map_C, hg]
    calc _ ≤ _ := polynomial_rings_le_lem_824 m _ _
      _ ≤ 1728 + ((M + 1) * ((M + 1) * polyDef_18 M ^ (300 * M) : ℕ) : ℝ) := by
          rw [coeff_norm_le_lem_24]
          gcongr
          unfold coeffNormSumDef
          calc _ ≤ ∑ n ∈ Finset.range (m + 1), (((M + 1) * polyDef_18 M ^ (300 * M) : ℕ) : ℝ) :=
                Finset.sum_le_sum fun n hn => h_abs_hyp_36 n (by simp at hn; omega)
            _ = (m + 1) * (((M + 1) * polyDef_18 M ^ (300 * M) : ℕ) : ℝ) := by simp
            _ ≤ _ := by gcongr
      _ ≤ IsPolyCoeffNatDegLePred4 M := by
          unfold IsPolyCoeffNatDegLePred4; push_cast; nlinarith
  have hF : Polynomial.aeval u (polyPolyDef_10 P M j₀ k m) =
      coeff m (IsPolyLePred8 u (polyPolyDef_12 P M j₀ k)) := by
    rw [PowerSeries.coeff_map]; rfl
  rw [hF, polyPolyDef_12, map_mul (IsPolyLePred8 u), map_pow (IsPolyLePred8 u), map_pow (IsPolyLePred8 u)]
  calc _ ≤ coeffNormSumDef m _ := coeff_norm_le_lem le_rfl _
    _ ≤ _ := polynomial_rings_le_lem_50 m _ _
    _ ≤ (IsPolyCoeffNatDegLePred4 M : ℝ) ^ k.1 * (IsPolyCoeffNatDegLePred4 M : ℝ) ^ k.2 := by
        gcongr
        · exact coeff_norm_le_lem_18 _ _
        · exact (polynomial_rings_le_lem_852 m _ _).trans (pow_le_pow_left₀ (coeff_norm_le_lem_18 _ _) h1 _)
        · exact (polynomial_rings_le_lem_852 m _ _).trans (pow_le_pow_left₀ (coeff_norm_le_lem_18 _ _) h2 _)
    _ ≤ (IsPolyCoeffNatDegLePred4 M : ℝ) ^ D * (IsPolyCoeffNatDegLePred4 M : ℝ) ^ D := by
        gcongr
    _ = _ := by ring

theorem polynomial_rings_le_lem_200 (M D : ℕ) (hM : M ≤ 10 ^ 16) (hD : D ≤ 10 ^ 9) :
    3 * IsPolyCoeffNatDegLePred4 M ^ (2 * D) ≤ 2 ^ 2 ^ 160 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 2 ^ 160 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 3 * 10 ^ 16 + 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = 300 * 10 ^ 16 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = 2 * 10 ^ 9 := ⟨_, rfl⟩
  rw [← hT]
  have hMN : 3 * M + 1 ≤ N := by omega
  have h_exp_hyp_138 : 3 * M + 1 ≤ 2 ^ 55 := by omega
  have hf : (3 * M + 1).factorial ≤ 2 ^ (55 * N) := by
    calc (3 * M + 1).factorial ≤ (3 * M + 1) ^ (3 * M + 1) := Nat.factorial_le_pow _
      _ ≤ (2 ^ 55) ^ (3 * M + 1) := Nat.pow_le_pow_left h_exp_hyp_138 _
      _ ≤ (2 ^ 55) ^ N := Nat.pow_le_pow_right (by positivity) hMN
      _ = 2 ^ (55 * N) := by rw [← pow_mul]
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 3 + 55 * N := ⟨_, rfl⟩
  have hc : polyDef_18 M ≤ 2 ^ E := by
    unfold polyDef_18
    rw [hE, pow_add]
    have core_arithmetic_eq_lem_23628 : (6 : ℕ) ≤ 2 ^ 3 := by norm_num
    exact Nat.mul_le_mul core_arithmetic_eq_lem_23628 hf
  have val_fld_2826 : E * 100 ≤ E * G := Nat.mul_le_mul_left _ (by omega)
  have val_fld_1674 : E * (300 * M) ≤ E * G := Nat.mul_le_mul_left _ (by omega)
  have t1 : polyDef_18 M ^ 100 ≤ 2 ^ (E * G) := by
    calc polyDef_18 M ^ 100 ≤ (2 ^ E) ^ 100 := Nat.pow_le_pow_left hc _
      _ = 2 ^ (E * 100) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) val_fld_2826
  have t2 : polyDef_18 M ^ (300 * M) ≤ 2 ^ (E * G) := by
    calc polyDef_18 M ^ (300 * M) ≤ (2 ^ E) ^ (300 * M) := Nat.pow_le_pow_left hc _
      _ = 2 ^ (E * (300 * M)) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) val_fld_1674
  have matrix_linear_le_lem_2088 : (M + 1) ^ 2 ≤ 2 ^ 108 := by
    have h_step_hyp_42530 : M + 1 ≤ 2 ^ 54 := by omega
    calc (M + 1) ^ 2 ≤ (2 ^ 54) ^ 2 := Nat.pow_le_pow_left h_step_hyp_42530 2
      _ = 2 ^ 108 := by rw [← pow_mul]
  have matrix_linear_lt_lem_352 : (1 : ℕ) ≤ 2 ^ (E * G) := Nat.one_le_two_pow
  have hB : IsPolyCoeffNatDegLePred4 M ≤ 2 ^ (E * G + 110) := by
    unfold IsPolyCoeffNatDegLePred4
    rw [pow_add]
    have matrix_linear_eq_lem_12402 : (M + 1) ^ 2 * polyDef_18 M ^ (300 * M) ≤ 2 ^ 108 * 2 ^ (E * G) :=
      Nat.mul_le_mul matrix_linear_le_lem_2088 t2
    generalize 2 ^ (E * G) = Y at t1 matrix_linear_lt_lem_352 matrix_linear_eq_lem_12402 ⊢
    have h_eq_hyp_1816 : (2 : ℕ) ^ 108 = 324518553658426726783156020576256 := by norm_num
    have h_step_hyp_16598 : (2 : ℕ) ^ 110 = 1298074214633706907132624082305024 := by norm_num
    rw [h_eq_hyp_1816] at matrix_linear_eq_lem_12402
    rw [h_step_hyp_16598]
    omega
  have val_fld_5152 : 2 * D ≤ W := by omega
  have matrix_linear_eq_lem_5150 : 2 + (E * G + 110) * W ≤ T := by
    rw [hT, hE, hN, hG, hW]; norm_num
  calc 3 * IsPolyCoeffNatDegLePred4 M ^ (2 * D) ≤ 2 ^ 2 * (2 ^ (E * G + 110)) ^ W := by
        have h3 : (3 : ℕ) ≤ 2 ^ 2 := by norm_num
        refine Nat.mul_le_mul h3 ?_
        calc IsPolyCoeffNatDegLePred4 M ^ (2 * D) ≤ (2 ^ (E * G + 110)) ^ (2 * D) :=
              Nat.pow_le_pow_left hB _
          _ ≤ _ := Nat.pow_le_pow_right (by positivity) val_fld_5152
    _ = 2 ^ (2 + (E * G + 110) * W) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) matrix_linear_eq_lem_5150

end Corollaries.PolynomialRingsNs1068
