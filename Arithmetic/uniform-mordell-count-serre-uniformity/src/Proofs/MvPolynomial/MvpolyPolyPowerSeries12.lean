module
public import Proofs.NumberField.NumberFieldMvpolyPoly105

@[expose] public section

namespace AuxNs3019.MvpolyPolyNs40

open aux_sym_4157 Real PowerSeries Matrix

def aux_sym_1978 (n : ℕ) : ℕ := 6 * (3 * n + 1).factorial

noncomputable def polyPowerSeriesDef (P : ℕ → Polynomial ℤ) (M : ℕ) : (Polynomial ℤ)⟦X⟧ :=
  PowerSeries.mk fun n => Polynomial.C (((aux_sym_1978 M / aux_sym_1978 n) ^ (100 * n) : ℕ) : ℤ) * P n

noncomputable def polyPowerSeriesDef_2 (P : ℕ → Polynomial ℤ) (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) :
    (Polynomial ℤ)⟦X⟧ :=
  (C (Polynomial.C j₀) + C (Polynomial.C ((aux_sym_1978 M : ℤ) ^ 100)) * X) ^ k.1 *
    (C (Polynomial.C j₀) + polyPowerSeriesDef P M) ^ k.2

noncomputable def polyCoeffDef_48 (P : ℕ → Polynomial ℤ) (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) (m : ℕ) :
    Polynomial ℤ :=
  coeff m (polyPowerSeriesDef_2 P M j₀ k)

noncomputable def polyFinsetCoeffDef_20 (p h : ℕ) (a b : ℤ) (w : Polynomial ℤ) (m : ℕ) :
    Polynomial ℤ :=
  ∑ i ∈ Finset.range (m + 1), Polynomial.C (w.coeff i * (p : ℤ) ^ (h * (m - i))) *
    (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ (2 * h * i)

noncomputable def powerSeriesComplexNormDef (m : ℕ) (f : ℂ⟦X⟧) : ℝ :=
  ∑ n ∈ Finset.range (m + 1), ‖coeff n f‖

def aux_sym_7799 (M : ℕ) : ℕ :=
  1728 + aux_sym_1978 M ^ 100 + (M + 1) ^ 2 * aux_sym_1978 M ^ (300 * M)

theorem poly_coeff_le_lem_27 {f g : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (hg : ∀ n, (coeff n g).natDegree ≤ n) (n : ℕ) :
    (coeff n (f * g)).natDegree ≤ n := by
  rw [coeff_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  refine (Polynomial.natDegree_mul_le).trans ?_
  have := hf x.1
  have := hg x.2
  omega

theorem poly_coeff_le_of_power_series_lem {f g : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (hg : ∀ n, (coeff n g).natDegree ≤ n) (n : ℕ) :
    (coeff n (f + g)).natDegree ≤ n := by
  rw [map_add]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (hf n) (hg n))

theorem poly_coeff_le_of_power_series_lem_2 {f : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (k n : ℕ) :
    (coeff n (f ^ k)).natDegree ≤ n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih => rw [pow_succ]; exact poly_coeff_le_lem_27 ih hf n

theorem poly_power_series_le_lem (c : ℤ) (n : ℕ) :
    (coeff n (C (Polynomial.C c) : (Polynomial ℤ)⟦X⟧)).natDegree ≤ n := by
  rw [coeff_C]
  split_ifs <;> simp

theorem poly_power_series_le_lem_2 (c : ℤ) (n : ℕ) :
    (coeff n (C (Polynomial.C c) * X : (Polynomial ℤ)⟦X⟧)).natDegree ≤ n := by
  rw [coeff_C_mul, coeff_X]
  split_ifs <;> simp

theorem poly_le_lem_145 (P : ℕ → Polynomial ℤ) (hP : ∀ n, (P n).natDegree ≤ n)
    (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) (m : ℕ) : (polyCoeffDef_48 P M j₀ k m).natDegree ≤ m := by
  have hs : ∀ n, (coeff n (polyPowerSeriesDef P M)).natDegree ≤ n := fun n => by
    rw [polyPowerSeriesDef, coeff_mk]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hP n)
  exact poly_coeff_le_lem_27
    (poly_coeff_le_of_power_series_lem_2 (poly_coeff_le_of_power_series_lem (poly_power_series_le_lem j₀)
      (poly_power_series_le_lem_2 _)) _)
    (poly_coeff_le_of_power_series_lem_2 (poly_coeff_le_of_power_series_lem (poly_power_series_le_lem j₀) hs) _) m

theorem aux_eq_lem_5602 {K : Type} [Field K] (t r : K) : rescale t (C r) = C r := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem mvpoly_aeval_of_power_series_lem {K : Type} [Field K] [CharZero K] (D : ℕ)
    (c : Fin (D + 1) × Fin (D + 1) → ℚ) (x y : K⟦X⟧) :
    MvPolynomial.aeval ![x, y] (mvpolySumDef_24 D c) =
      ∑ k, C (c k : K) * x ^ (k.1 : ℕ) * y ^ (k.2 : ℕ) := by
  simp only [mvpolySumDef_24, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, PowerSeries.algebraMap_apply]
  rfl

theorem mvpoly_poly_iff_of_coeff_lem (P : ℕ → Polynomial ℤ) (M D : ℕ) (j₀ : ℤ)
    {K : Type} [Field K] [CharZero K] (u : K) (φ : K⟦X⟧)
    (hφ : ∀ n < M, ((aux_sym_1978 n : ℕ) : K) ^ (100 * n) * coeff n φ = Polynomial.aeval u (P n))
    (c : Fin (D + 1) × Fin (D + 1) → ℚ) :
    (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (mvpolySumDef_24 D c) ↔
      ∀ m < M, ∑ k, (c k : K) * Polynomial.aeval u (polyCoeffDef_48 P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) = 0 := by
  classical
  have h_step_51548 : ((aux_sym_1978 M : ℕ) : K) ≠ 0 := by
    have : 0 < aux_sym_1978 M := by unfold aux_sym_1978; positivity
    exact_mod_cast this.ne'
  set g : K := ((aux_sym_1978 M : ℕ) : K) ^ 100 with hg
  have hg0 : g ≠ 0 := pow_ne_zero _ h_step_51548
  set t : K := g⁻¹ with ht
  have aux_sym_9449 : t ≠ 0 := inv_ne_zero hg0
  have aux_sym_1552 : t * g = 1 := inv_mul_cancel₀ hg0
  have key : ∀ n, t ^ n * ((aux_sym_1978 M : ℕ) : K) ^ (100 * n) = 1 := by
    intro n
    rw [pow_mul, ← hg, ← mul_pow, aux_sym_1552, one_pow]
  set ev : Polynomial ℤ →+* K := (Polynomial.aeval u : Polynomial ℤ →ₐ[ℤ] K).toRingHom with aux_sym_398
  have h_step_50026 : ∀ z : ℤ, ev (Polynomial.C z) = (z : K) := by
    intro z; simp [aux_sym_398]
  set ψ : K⟦X⟧ := PowerSeries.map ev (polyPowerSeriesDef P M) with hψ
  have h1 : (X : K⟦X⟧) ^ M ∣ φ - rescale t ψ := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, coeff_rescale, hψ, coeff_map, polyPowerSeriesDef, coeff_mk, map_mul, h_step_50026]
    have aux_sym_2075 : aux_sym_1978 n ∣ aux_sym_1978 M := by
      simp only [aux_sym_1978]
      exact Nat.mul_dvd_mul_left 6 (Nat.factorial_dvd_factorial (by omega))
    have hcast : ((aux_sym_1978 M / aux_sym_1978 n : ℕ) : K) * (aux_sym_1978 n : K) = aux_sym_1978 M := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel aux_sym_2075]
    have h_step_13452 : ev (P n) = Polynomial.aeval u (P n) := rfl
    rw [h_step_13452, ← hφ n hn]
    have hfin : t ^ n * (((aux_sym_1978 M / aux_sym_1978 n : ℕ) : K) ^ (100 * n) *
        ((aux_sym_1978 n : K) ^ (100 * n) * coeff n φ)) = coeff n φ := by
      rw [← mul_assoc (((aux_sym_1978 M / aux_sym_1978 n : ℕ) : K) ^ (100 * n)), ← mul_pow, hcast,
        ← mul_assoc,
        key, one_mul]
    simp only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] at hfin ⊢
    rw [hfin, sub_self]
  have h2 : (X : K⟦X⟧) ^ M ∣
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (mvpolySumDef_24 D c) -
        MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (mvpolySumDef_24 D c) := by
    rw [mvpoly_aeval_of_power_series_lem, mvpoly_aeval_of_power_series_lem, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    refine h1.trans ?_
    have := sub_dvd_pow_sub_pow (C (j₀ : K) + φ) (C (j₀ : K) + rescale t ψ) (k.2 : ℕ)
    rwa [add_sub_add_left_eq_sub] at this
  have h3 : (X : K⟦X⟧) ^ M ∣
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (mvpolySumDef_24 D c) ↔
      (X : K⟦X⟧) ^ M ∣
        MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (mvpolySumDef_24 D c) := by
    constructor
    · intro hb
      have := dvd_sub hb h2
      rwa [sub_sub_cancel] at this
    · intro hc
      have := dvd_add h2 hc
      rwa [sub_add_cancel] at this
  set F : K⟦X⟧ := ∑ k : Fin (D + 1) × Fin (D + 1),
    C (c k : K) * PowerSeries.map ev (polyPowerSeriesDef_2 P M j₀ ((k.1 : ℕ), (k.2 : ℕ))) with hF
  have hmono : ∀ k : ℕ × ℕ, PowerSeries.map ev (polyPowerSeriesDef_2 P M j₀ k) =
      (C (j₀ : K) + C g * X) ^ k.1 * (C (j₀ : K) + ψ) ^ k.2 := by
    intro k
    simp only [polyPowerSeriesDef_2, map_mul, map_pow, map_add, PowerSeries.map_C, PowerSeries.map_X, h_step_50026,
      hψ]
    congr 3
    simp [hg]
  have h4 : rescale t F =
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (mvpolySumDef_24 D c) := by
    rw [mvpoly_aeval_of_power_series_lem, hF, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hX : C g * (C t * X) = (X : K⟦X⟧) := by
      rw [← mul_assoc, ← map_mul, mul_comm g t, aux_sym_1552, map_one, one_mul]
    rw [hmono]
    simp only [map_mul, map_pow, map_add, aux_eq_lem_5602, rescale_X, hX]
    ring
  rw [h3, ← h4, PowerSeries.X_pow_dvd_iff]
  refine forall₂_congr fun m _ => ?_
  rw [coeff_rescale, hF, map_sum]
  simp only [coeff_C_mul, coeff_map]
  rw [mul_eq_zero, or_iff_right (pow_ne_zero _ aux_sym_9449)]
  rfl

theorem poly_aeval_lem_14 {K : Type} [Field K] (p h : ℕ) (a b : ℤ) (w : Polynomial ℤ)
    (m : ℕ) (hw : w.natDegree ≤ m) (θ : K) (hp : (p : K) ≠ 0) :
    (p : K) ^ (h * m) * Polynomial.aeval (((a : K) + b * θ) ^ (2 * h) / (p : K) ^ h) w =
      Polynomial.aeval θ (polyFinsetCoeffDef_20 p h a b w m) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hw), Finset.mul_sum]
  simp only [polyFinsetCoeffDef_20, map_sum, map_mul, map_pow, map_add, Polynomial.aeval_X,
    eq_intCast, map_intCast, map_natCast]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have aux_sym_5406 : (p : K) ^ (h * m) = (p : K) ^ (h * (m - i)) * ((p : K) ^ h) ^ i := by
    rw [← pow_mul, ← pow_add]
    congr 1
    rw [← Nat.mul_add, Nat.sub_add_cancel hi']
  have hph : ((p : K) ^ h) ^ i ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp)
  rw [zsmul_eq_mul, aux_sym_5406, div_pow, ← pow_mul, ← pow_mul]
  field_simp

theorem poly_coeff_eq_lem_7 {K : Type} [CommRing K] (mp R : Polynomial ℤ)
    (hmp : mp.Monic) (h_step_42562 : mp.natDegree = 2) (θ : K) (hθ : Polynomial.aeval θ mp = 0) :
    Polynomial.aeval θ R = ((R %ₘ mp).coeff 0 : K) + ((R %ₘ mp).coeff 1 : K) * θ := by
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root hθ]
  have aux_sym_8921 : (R %ₘ mp).degree ≤ 1 := by
    have aux_sym_8036 : mp ≠ 1 := by
      rintro rfl
      simp at h_step_42562
    have h1 := Polynomial.natDegree_modByMonic_lt R hmp aux_sym_8036
    have h2 : (R %ₘ mp).natDegree ≤ 1 := by omega
    simpa using Polynomial.degree_le_of_natDegree_le h2
  conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_le_one aux_sym_8921]
  simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast]
  ring

theorem poly_norm_le_of_complex_lem_7 (mp R : Polynomial ℤ) (hmp : mp.Monic)
    (h_step_42562 : mp.natDegree = 2) (h_step_10021 : ℂ) (h_step_5732 : Polynomial.aeval h_step_10021 mp = 0)
    (h_step_24775 : 1 / 2 ≤ |h_step_10021.im|) (h_step_33977 : ‖h_step_10021‖ = 1) :
    |((R %ₘ mp).coeff 0 : ℝ)| ≤ 3 * ‖Polynomial.aeval h_step_10021 R‖ ∧
      |((R %ₘ mp).coeff 1 : ℝ)| ≤ 3 * ‖Polynomial.aeval h_step_10021 R‖ := by
  have key := poly_coeff_eq_lem_7 mp R hmp h_step_42562 h_step_10021 h_step_5732
  set z := Polynomial.aeval h_step_10021 R
  set α := (R %ₘ mp).coeff 0
  set β := (R %ₘ mp).coeff 1
  have aux_sym_6739 : z.im = (β : ℝ) * h_step_10021.im := by rw [key]; simp
  have hβ : |(β : ℝ)| ≤ 2 * ‖z‖ := by
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    rw [aux_sym_6739, abs_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_left h_step_24775 (abs_nonneg (β : ℝ))]
  have hα : |(α : ℝ)| ≤ 3 * ‖z‖ := by
    have hz : (α : ℂ) = z - β * h_step_10021 := by rw [key]; ring
    calc |(α : ℝ)| = ‖(α : ℂ)‖ := (Complex.norm_intCast α).symm
      _ = ‖z - β * h_step_10021‖ := by rw [hz]
      _ ≤ ‖z‖ + ‖(β : ℂ) * h_step_10021‖ := norm_sub_le _ _
      _ = ‖z‖ + |(β : ℝ)| := by rw [norm_mul, h_step_33977, mul_one, Complex.norm_intCast]
      _ ≤ 3 * ‖z‖ := by linarith
  exact ⟨hα, hβ.trans (by linarith [norm_nonneg z])⟩

theorem le_of_power_series_complex_lem (m : ℕ) (f g : ℂ⟦X⟧) :
    powerSeriesComplexNormDef m (f * g) ≤ powerSeriesComplexNormDef m f * powerSeriesComplexNormDef m g := by
  unfold powerSeriesComplexNormDef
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

lemma norm_aeval_le_of_complex_lem_2 {f : Polynomial ℤ} {c : ℝ} (hc : ∀ i, |(f.coeff i : ℝ)| ≤ c)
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

noncomputable abbrev polyPowerSeriesRingHomDef_2 (u : ℂ) : (Polynomial ℤ)⟦X⟧ →+* ℂ⟦X⟧ :=
  PowerSeries.map (Polynomial.aeval u).toRingHom

lemma le_of_power_series_complex_lem_4 (m : ℕ) (f : ℂ⟦X⟧) : 0 ≤ powerSeriesComplexNormDef m f :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma norm_coeff_le_of_power_series_lem {m n : ℕ} (h : n ≤ m) (f : ℂ⟦X⟧) :
    ‖coeff n f‖ ≤ powerSeriesComplexNormDef m f :=
  Finset.single_le_sum (f := fun n => ‖coeff n f‖) (fun _ _ => norm_nonneg _)
    (show n ∈ Finset.range (m + 1) from Finset.mem_range.mpr (by omega))

lemma le_of_power_series_complex_lem_2 (m : ℕ) (f g : ℂ⟦X⟧) :
    powerSeriesComplexNormDef m (f + g) ≤ powerSeriesComplexNormDef m f + powerSeriesComplexNormDef m g := by
  unfold powerSeriesComplexNormDef
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [map_add]; exact norm_add_le _ _

lemma norm_eq_of_complex_lem_38 (m : ℕ) (a : ℂ) : powerSeriesComplexNormDef m (C a) = ‖a‖ := by
  unfold powerSeriesComplexNormDef
  rw [Finset.sum_eq_single 0]
  · simp
  · intro n _ hn; simp [coeff_C, hn]
  · intro h; simp at h

lemma norm_le_of_complex_lem_138 (m : ℕ) (a : ℂ) : powerSeriesComplexNormDef m (C a * X) ≤ ‖a‖ := by
  unfold powerSeriesComplexNormDef
  calc _ ≤ ∑ n ∈ Finset.range (m + 2), ‖coeff n (C a * X)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
          fun _ _ _ => norm_nonneg _
    _ = ‖coeff 1 (C a * X)‖ := by
        refine Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)) fun n _ hn => ?_
        simp [coeff_C_mul, coeff_X, hn]
    _ = ‖a‖ := by simp

lemma power_series_complex_eq_lem_11 (m : ℕ) : powerSeriesComplexNormDef m (1 : ℂ⟦X⟧) = 1 := by
  rw [← map_one (C (R := ℂ)), norm_eq_of_complex_lem_38, norm_one]

lemma le_of_power_series_complex_lem_3 (m : ℕ) (f : ℂ⟦X⟧) (k : ℕ) :
    powerSeriesComplexNormDef m (f ^ k) ≤ powerSeriesComplexNormDef m f ^ k := by
  induction k with
  | zero => simp [power_series_complex_eq_lem_11]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (le_of_power_series_complex_lem m _ _).trans
      (mul_le_mul_of_nonneg_right ih (le_of_power_series_complex_lem_4 m f))

lemma aux_le_lem_4298 (n : ℕ) : 1 ≤ aux_sym_1978 n := by
  unfold aux_sym_1978; have := Nat.factorial_pos (3 * n + 1); omega

lemma aux_le_lem_2432 {n M : ℕ} (h : n ≤ M) : aux_sym_1978 n ≤ aux_sym_1978 M := by
  unfold aux_sym_1978
  exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))

lemma aux_le_lem_1992 {n M : ℕ} (hn : n ≤ M) :
    (aux_sym_1978 M / aux_sym_1978 n) ^ (100 * n) * ((n + 1) * aux_sym_1978 n ^ (200 * n)) ≤
      (M + 1) * aux_sym_1978 M ^ (300 * M) := by
  have hc := aux_le_lem_4298 M
  calc _ ≤ aux_sym_1978 M ^ (100 * n) * ((M + 1) * aux_sym_1978 M ^ (200 * n)) := by
        gcongr
        all_goals first | exact Nat.div_le_self _ _ | omega | exact aux_le_lem_2432 hn
    _ ≤ aux_sym_1978 M ^ (100 * M) * ((M + 1) * aux_sym_1978 M ^ (200 * M)) := by
        gcongr
    _ = (M + 1) * aux_sym_1978 M ^ (300 * M) := by ring_nf

theorem poly_norm_le_of_complex_lem_5 (P : ℕ → Polynomial ℤ)
    (hPdeg : ∀ n, (P n).natDegree ≤ n)
    (h_step_35205 : ∀ n i, ((P n).coeff i).natAbs ≤ aux_sym_1978 n ^ (200 * n))
    (M : ℕ) (j₀ : ℤ) (aux_sym_1391 : |j₀| ≤ 1728) (D : ℕ) (k : ℕ × ℕ) (aux_sym_6640 : k.1 ≤ D) (aux_sym_969 : k.2 ≤ D)
    (m : ℕ) (hm : m < M) (u : ℂ) (hu : ‖u‖ = 1) :
    ‖Polynomial.aeval u (polyCoeffDef_48 P M j₀ k m)‖ ≤ (aux_sym_7799 M : ℝ) ^ (2 * D) := by
  have hc1 : (1 : ℝ) ≤ aux_sym_1978 M := by exact_mod_cast aux_le_lem_4298 M
  have hc0 : (0 : ℝ) ≤ aux_sym_1978 M := zero_le_one.trans hc1
  have h_step_7970 := pow_nonneg hc0 100
  have h_step_8697 := pow_nonneg hc0 (300 * M)
  have hB1 : (1 : ℝ) ≤ aux_sym_7799 M := by
    unfold aux_sym_7799; push_cast; nlinarith
  have hj : ‖((j₀ : ℤ) : ℂ)‖ ≤ 1728 := by rw [Complex.norm_intCast]; exact_mod_cast aux_sym_1391
  have hg : ∀ a : ℤ, (Polynomial.aeval u).toRingHom (Polynomial.C a) = (a : ℂ) := by
    intro a; simp
  have h1 : powerSeriesComplexNormDef m (polyPowerSeriesRingHomDef_2 u (C (Polynomial.C j₀) +
      C (Polynomial.C ((aux_sym_1978 M : ℤ) ^ 100)) * X)) ≤ aux_sym_7799 M := by
    rw [map_add, map_mul, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X, hg, hg]
    calc _ ≤ _ := le_of_power_series_complex_lem_2 m _ _
      _ ≤ 1728 + (aux_sym_1978 M : ℝ) ^ 100 := by
          rw [norm_eq_of_complex_lem_38]
          gcongr
          refine (norm_le_of_complex_lem_138 m _).trans (le_of_eq ?_)
          push_cast; rw [norm_pow, Complex.norm_natCast]
      _ ≤ aux_sym_7799 M := by
          unfold aux_sym_7799; push_cast; nlinarith
  have h_step_12338 : ∀ n ≤ m, ‖coeff n (polyPowerSeriesRingHomDef_2 u (polyPowerSeriesDef P M))‖ ≤
      ((M + 1) * aux_sym_1978 M ^ (300 * M) : ℕ) := by
    intro n hn
    rw [PowerSeries.coeff_map, polyPowerSeriesDef, coeff_mk]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, eq_intCast, Int.cast_natCast,
      norm_mul]
    have h_step_43576 : ‖Polynomial.aeval u (P n)‖ ≤ (n + 1) * (aux_sym_1978 n ^ (200 * n) : ℕ) := by
      calc _ ≤ ((P n).natDegree + 1) * ((aux_sym_1978 n ^ (200 * n) : ℕ) : ℝ) :=
            norm_aeval_le_of_complex_lem_2 (fun i => by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h_step_35205 n i) hu.le
        _ ≤ _ := by gcongr; exact_mod_cast hPdeg n
    calc _ ≤ (((aux_sym_1978 M / aux_sym_1978 n) ^ (100 * n) : ℕ) : ℝ) *
          ((n + 1) * (aux_sym_1978 n ^ (200 * n) : ℕ)) := by
          gcongr
          all_goals simp [map_natCast]
      _ ≤ _ := by exact_mod_cast aux_le_lem_1992 (M := M) (n := n) (by omega)
  have h2 : powerSeriesComplexNormDef m (polyPowerSeriesRingHomDef_2 u (C (Polynomial.C j₀) + polyPowerSeriesDef P M)) ≤ aux_sym_7799 M := by
    rw [map_add, PowerSeries.map_C, hg]
    calc _ ≤ _ := le_of_power_series_complex_lem_2 m _ _
      _ ≤ 1728 + ((M + 1) * ((M + 1) * aux_sym_1978 M ^ (300 * M) : ℕ) : ℝ) := by
          rw [norm_eq_of_complex_lem_38]
          gcongr
          unfold powerSeriesComplexNormDef
          calc _ ≤ ∑ n ∈ Finset.range (m + 1), (((M + 1) * aux_sym_1978 M ^ (300 * M) : ℕ) : ℝ) :=
                Finset.sum_le_sum fun n hn => h_step_12338 n (by simp at hn; omega)
            _ = (m + 1) * (((M + 1) * aux_sym_1978 M ^ (300 * M) : ℕ) : ℝ) := by simp
            _ ≤ _ := by gcongr
      _ ≤ aux_sym_7799 M := by
          unfold aux_sym_7799; push_cast; nlinarith
  have hF : Polynomial.aeval u (polyCoeffDef_48 P M j₀ k m) =
      coeff m (polyPowerSeriesRingHomDef_2 u (polyPowerSeriesDef_2 P M j₀ k)) := by
    rw [PowerSeries.coeff_map]; rfl
  rw [hF, polyPowerSeriesDef_2, map_mul (polyPowerSeriesRingHomDef_2 u), map_pow (polyPowerSeriesRingHomDef_2 u), map_pow (polyPowerSeriesRingHomDef_2 u)]
  calc _ ≤ powerSeriesComplexNormDef m _ := norm_coeff_le_of_power_series_lem le_rfl _
    _ ≤ _ := le_of_power_series_complex_lem m _ _
    _ ≤ (aux_sym_7799 M : ℝ) ^ k.1 * (aux_sym_7799 M : ℝ) ^ k.2 := by
        gcongr
        · exact le_of_power_series_complex_lem_4 _ _
        · exact (le_of_power_series_complex_lem_3 m _ _).trans (pow_le_pow_left₀ (le_of_power_series_complex_lem_4 _ _) h1 _)
        · exact (le_of_power_series_complex_lem_3 m _ _).trans (pow_le_pow_left₀ (le_of_power_series_complex_lem_4 _ _) h2 _)
    _ ≤ (aux_sym_7799 M : ℝ) ^ D * (aux_sym_7799 M : ℝ) ^ D := by
        gcongr
    _ = _ := by ring

theorem aux_le_lem_973 (M D : ℕ) (hM : M ≤ 10 ^ 16) (hD : D ≤ 10 ^ 9) :
    3 * aux_sym_7799 M ^ (2 * D) ≤ 2 ^ 2 ^ 160 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 2 ^ 160 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 3 * 10 ^ 16 + 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = 300 * 10 ^ 16 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = 2 * 10 ^ 9 := ⟨_, rfl⟩
  rw [← hT]
  have hMN : 3 * M + 1 ≤ N := by omega
  have h_step_43775 : 3 * M + 1 ≤ 2 ^ 55 := by omega
  have hf : (3 * M + 1).factorial ≤ 2 ^ (55 * N) := by
    calc (3 * M + 1).factorial ≤ (3 * M + 1) ^ (3 * M + 1) := Nat.factorial_le_pow _
      _ ≤ (2 ^ 55) ^ (3 * M + 1) := Nat.pow_le_pow_left h_step_43775 _
      _ ≤ (2 ^ 55) ^ N := Nat.pow_le_pow_right (by positivity) hMN
      _ = 2 ^ (55 * N) := by rw [← pow_mul]
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 3 + 55 * N := ⟨_, rfl⟩
  have hc : aux_sym_1978 M ≤ 2 ^ E := by
    unfold aux_sym_1978
    rw [hE, pow_add]
    have aux_sym_10106 : (6 : ℕ) ≤ 2 ^ 3 := by norm_num
    exact Nat.mul_le_mul aux_sym_10106 hf
  have aux_sym_4735 : E * 100 ≤ E * G := Nat.mul_le_mul_left _ (by omega)
  have aux_sym_2947 : E * (300 * M) ≤ E * G := Nat.mul_le_mul_left _ (by omega)
  have t1 : aux_sym_1978 M ^ 100 ≤ 2 ^ (E * G) := by
    calc aux_sym_1978 M ^ 100 ≤ (2 ^ E) ^ 100 := Nat.pow_le_pow_left hc _
      _ = 2 ^ (E * 100) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) aux_sym_4735
  have t2 : aux_sym_1978 M ^ (300 * M) ≤ 2 ^ (E * G) := by
    calc aux_sym_1978 M ^ (300 * M) ≤ (2 ^ E) ^ (300 * M) := Nat.pow_le_pow_left hc _
      _ = 2 ^ (E * (300 * M)) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) aux_sym_2947
  have aux_sym_9222 : (M + 1) ^ 2 ≤ 2 ^ 108 := by
    have h_step_37546 : M + 1 ≤ 2 ^ 54 := by omega
    calc (M + 1) ^ 2 ≤ (2 ^ 54) ^ 2 := Nat.pow_le_pow_left h_step_37546 2
      _ = 2 ^ 108 := by rw [← pow_mul]
  have aux_sym_8421 : (1 : ℕ) ≤ 2 ^ (E * G) := Nat.one_le_two_pow
  have hB : aux_sym_7799 M ≤ 2 ^ (E * G + 110) := by
    unfold aux_sym_7799
    rw [pow_add]
    have aux_sym_9739 : (M + 1) ^ 2 * aux_sym_1978 M ^ (300 * M) ≤ 2 ^ 108 * 2 ^ (E * G) :=
      Nat.mul_le_mul aux_sym_9222 t2
    generalize 2 ^ (E * G) = Y at t1 aux_sym_8421 aux_sym_9739 ⊢
    have h_step_10377 : (2 : ℕ) ^ 108 = 324518553658426726783156020576256 := by norm_num
    have h_step_14614 : (2 : ℕ) ^ 110 = 1298074214633706907132624082305024 := by norm_num
    rw [h_step_10377] at aux_sym_9739
    rw [h_step_14614]
    omega
  have aux_sym_8433 : 2 * D ≤ W := by omega
  have aux_sym_4200 : 2 + (E * G + 110) * W ≤ T := by
    rw [hT, hE, hN, hG, hW]; norm_num
  calc 3 * aux_sym_7799 M ^ (2 * D) ≤ 2 ^ 2 * (2 ^ (E * G + 110)) ^ W := by
        have h3 : (3 : ℕ) ≤ 2 ^ 2 := by norm_num
        refine Nat.mul_le_mul h3 ?_
        calc aux_sym_7799 M ^ (2 * D) ≤ (2 ^ (E * G + 110)) ^ (2 * D) :=
              Nat.pow_le_pow_left hB _
          _ ≤ _ := Nat.pow_le_pow_right (by positivity) aux_sym_8433
    _ = 2 ^ (2 + (E * G + 110) * W) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) aux_sym_4200

end AuxNs3019.MvpolyPolyNs40
