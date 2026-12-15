module
public import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisSubstNsSubstSumProdMem
public import Proofs.MatrixLinear.MatrixLinearOneNsCoeffEq6
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoeffSum2Part2

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field CoreArithmeticNs3666

namespace ArtinGaloisNs1002

variable {L : Type} [Field L] [NumberField L]

theorem combinatorics_graph_eq_lem_3242 (x : L) : NumberField.house (-x) = NumberField.house x := by
  simp [NumberField.house]

theorem artin_galois_eq_lem_1448 : NumberField.house (1 : L) = 1 := by
  simpa using NumberField.house_pow (1 : L) 0

def WittSubspaceDegreesNs4 (c : ℝ) (F : (𝓞 L)[X]) : Prop :=
  ∀ n, NumberField.house (algebraMap (𝓞 L) L (F.coeff n)) ≤ c

theorem poly_coeff_le_lem_2 : WittSubspaceDegreesNs4 (L := L) 1 1 := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs
  · simp [artin_galois_eq_lem_1448]
  · simp [NumberField.house]

theorem artin_galois_prop_lem_358 {c H : ℝ} {F : (𝓞 L)[X]} (hF : WittSubspaceDegreesNs4 c F) {a b : 𝓞 L}
    (ha : NumberField.house (algebraMap (𝓞 L) L a) ≤ H) (hb : NumberField.house (algebraMap (𝓞 L) L b) ≤ H) :
    WittSubspaceDegreesNs4 (2 * H * c) ((C a * X + C b) * F) := by
  have hc : 0 ≤ c := le_trans (NumberField.house_nonneg _) (hF 0)
  have hH : 0 ≤ H := le_trans (NumberField.house_nonneg _) ha
  have key : ∀ (x : 𝓞 L) (m : ℕ), NumberField.house (algebraMap (𝓞 L) L x) ≤ H →
      NumberField.house (algebraMap (𝓞 L) L (x * F.coeff m)) ≤ H * c := by
    intro x m hx
    rw [map_mul]
    exact (NumberField.house_mul_le _ _).trans
      (mul_le_mul hx (hF m) (NumberField.house_nonneg _) hH)
  intro n
  rcases n with _ | n
  · have e : ((C a * X + C b) * F).coeff 0 = b * F.coeff 0 := by
      simp [add_mul, mul_assoc, coeff_C_mul]
    rw [e]; nlinarith [key b 0 hb]
  · have e : ((C a * X + C b) * F).coeff (n + 1) = a * F.coeff n + b * F.coeff (n + 1) := by
      simp [add_mul, mul_assoc, coeff_C_mul, coeff_X_mul]
    rw [e, map_add]
    have h1 := key a n ha; have h2 := key b (n + 1) hb
    have := NumberField.house_add_le (algebraMap (𝓞 L) L (a * F.coeff n)) (algebraMap (𝓞 L) L (b * F.coeff (n + 1)))
    linarith

theorem artin_galois_prop_of_matrix_lem_26 {c H : ℝ} {F : (𝓞 L)[X]} (hF : WittSubspaceDegreesNs4 c F) {g : Matrix (Fin 2) (Fin 2) (𝓞 L)}
    {i : Fin 2} (hg : ∀ j, NumberField.house (algebraMap (𝓞 L) L (g i j)) ≤ H) (n : ℕ) :
    WittSubspaceDegreesNs4 ((2 * H) ^ n * c) (ConvexMeasureNs2026.matrixMatrixDef_274 g i ^ n * F) := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    have := artin_galois_prop_lem_358 ih (hg 0) (hg 1)
    have e1 : (2 * H) ^ (n + 1) * c = 2 * H * ((2 * H) ^ n * c) := by ring
    have e2 : ConvexMeasureNs2026.matrixMatrixDef_274 g i ^ (n + 1) * F = (C (g i 0) * X + C (g i 1)) * (ConvexMeasureNs2026.matrixMatrixDef_274 g i ^ n * F) := by
      rw [pow_succ', mul_assoc]
      rfl
    rw [e1, e2]
    exact this

end ArtinGaloisNs1002

namespace ArtinGaloisNs1002

theorem coeff_eq_of_nat_deg_sum_lem {K : Type} [CommRing K] (Q F : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * X ^ (j : ℕ)).coeff r * F.coeff j = (Q * F).coeff r := by
  rw [mul_comm Q F, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => F.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * X ^ j).coeff r * F.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem artin_galois_eq_lem_8186 {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    ConvexMeasureNs2026.matrixCoeffDef_6 Q n n * ConvexMeasureNs2026.matrixCoeffDef_6 R n n = ConvexMeasureNs2026.matrixCoeffDef_6 (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, ConvexMeasureNs2026.matrixCoeffDef_6]
  rw [coeff_eq_of_nat_deg_sum_lem Q (R * X ^ (i : ℕ)) r.2, mul_assoc]

theorem artin_galois_eq_of_coeff_lem_10 {K : Type} [Field K] (Q : K[X]) (hQ : Q.coeff 0 ≠ 0) (n : ℕ) :
    ∃ R : K[X], ConvexMeasureNs2026.matrixCoeffDef_6 Q n n * ConvexMeasureNs2026.matrixCoeffDef_6 R n n = 1 := by
  have hX : IsCoprime (X ^ n : K[X]) Q := by
    apply IsCoprime.pow_left
    rw [Irreducible.coprime_iff_not_dvd irreducible_X, X_dvd_iff]
    exact hQ
  obtain ⟨a, c, hac⟩ := hX
  refine ⟨c, ?_⟩
  rw [artin_galois_eq_lem_8186]
  have matrix_linear_eq_lem_12664 : Q * c = 1 - a * X ^ n := by rw [← hac]; ring
  ext r i
  simp only [ConvexMeasureNs2026.matrixCoeffDef_6, Matrix.one_apply]
  rw [matrix_linear_eq_lem_12664, sub_mul, one_mul, coeff_sub, mul_assoc, ← pow_add, coeff_mul_X_pow', coeff_X_pow]
  have hr : ¬ (n + (i : ℕ) ≤ r) := by omega
  rw [if_neg hr, sub_zero]; simp only [Fin.ext_iff]

variable {L : Type} [Field L] {k m : ℕ}

def core_arithmetic_eq_lem_17920 (f : Fin k → Matrix (Fin m) (Fin m) L) : Matrix (Fin k × Fin m) (Fin k × Fin m) L :=
  Matrix.of fun p p' => if p.1 = p'.1 then f p.1 p.2 p'.2 else 0

theorem sum_mem_lem_1478 (f g : Fin k → Matrix (Fin m) (Fin m) L) : core_arithmetic_eq_lem_17920 f * core_arithmetic_eq_lem_17920 g = core_arithmetic_eq_lem_17920 fun v => f v * g v := by
  ext p p'
  simp only [core_arithmetic_eq_lem_17920, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · by_cases hp : p.1 = p'.1
    · simp [hp, Matrix.mul_apply]
    · simp [hp]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem matrix_eq_lem_250 : core_arithmetic_eq_lem_17920 (fun _ : Fin k => (1 : Matrix (Fin m) (Fin m) L)) = 1 := by
  ext p p'
  simp only [core_arithmetic_eq_lem_17920, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = p'.1 <;> by_cases h2 : p.2 = p'.2 <;> simp [h1, h2]

end ArtinGaloisNs1002

namespace ArtinGaloisNs1002

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

theorem matrix_le_lem_36 (E : h.ArtinGaloisNs1830 k) (v : Fin k) : (E.submoduleZmodDef_2 v)⁻¹ = (E.submoduleZmodDef_2 v).adjugate := by
  rw [Matrix.inv_def, E.one v]
  simp

theorem artin_galois_le_lem_3136 (E : h.ArtinGaloisNs1830 k) (v : Fin k) (i j : Fin 2) :
    NumberField.house (algebraMap (𝓞 L) L (E.submoduleZmodDef_2 v i j)) ≤ (E.H : ℝ) := by
  simpa using E.bound v i j

theorem artin_galois_le_lem_1088 (E : h.ArtinGaloisNs1830 k) (v : Fin k) (i j : Fin 2) :
    NumberField.house (algebraMap (𝓞 L) L ((E.submoduleZmodDef_2 v)⁻¹ i j)) ≤ (E.H : ℝ) := by
  rw [matrix_le_lem_36, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [combinatorics_graph_eq_lem_3242, artin_galois_le_lem_3136]

theorem card_prod_mem_lem_40 (E : h.ArtinGaloisNs1830 k) (b : ℕ) (s : Finset (Fin k)) :
    WittSubspaceDegreesNs4 ((2 * (E.H : ℝ)) ^ (2 * b * s.card)) (∏ w ∈ s, coeffAbsSumDef E w ^ (2 * b)) := by
  induction s using Finset.induction_on with
  | empty => simpa using poly_coeff_le_lem_2 (L := L)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have := artin_galois_prop_of_matrix_lem_26 ih (g := E.submoduleZmodDef_2 a) (i := 0) (fun j => artin_galois_le_lem_3136 E a 0 j) (2 * b)
    rw [show 2 * b * (s.card + 1) = 2 * b + 2 * b * s.card by ring, pow_add]
    exact this

theorem artin_galois_le_lem_210 (E : h.ArtinGaloisNs1830 k) : (1 : ℝ) ≤ 2 * (E.H : ℝ) := by
  have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  linarith

theorem artin_galois_le_lem_1784 (E : h.ArtinGaloisNs1830 k) (b : ℕ) (p : Fin k × Fin (2 * b)) (j : Fin (artin_galois_le_lem_2990 k b)) :
    NumberField.house (algebraMap (𝓞 L) L (ArtinGaloisStruct2 E b p j)) ≤ (2 * (E.H : ℝ)) ^ artin_galois_le_lem_2990 k b := by
  have h1 := artin_galois_prop_of_matrix_lem_26 (poly_coeff_le_lem_2 (L := L)) (g := (E.submoduleZmodDef_2 p.1)⁻¹) (i := 1)
    (fun j => artin_galois_le_lem_1088 E p.1 1 j) (artin_galois_le_lem_2990 k b - 1 - j)
  have h2 := artin_galois_prop_of_matrix_lem_26 h1 (g := (E.submoduleZmodDef_2 p.1)⁻¹) (i := 0) (fun j => artin_galois_le_lem_1088 E p.1 0 j) j
  simp only [mul_one, ← pow_add] at h2
  refine (h2 p.2).trans (pow_le_pow_right₀ (artin_galois_le_lem_210 E) ?_)
  have := j.2; omega

theorem artin_galois_le_lem_1044 (E : h.ArtinGaloisNs1830 k) (b : ℕ) (r : Fin (artin_galois_le_lem_2990 k b)) (p : Fin k × Fin (2 * b)) :
    NumberField.house (algebraMap (𝓞 L) L (polynomialRingsDef_2 E b r p)) ≤ (2 * (E.H : ℝ)) ^ artin_galois_le_lem_2990 k b := by
  have h0 := card_prod_mem_lem_40 E b (Finset.univ.erase p.1)
  have h1 := artin_galois_prop_of_matrix_lem_26 h0 (g := E.submoduleZmodDef_2 p.1) (i := 1) (fun j => artin_galois_le_lem_3136 E p.1 1 j) (2 * b - 1 - p.2)
  have h2 := artin_galois_prop_of_matrix_lem_26 h1 (g := E.submoduleZmodDef_2 p.1) (i := 0) (fun j => artin_galois_le_lem_3136 E p.1 0 j) p.2
  simp only [← mul_assoc, ← pow_add] at h2
  refine (h2 r).trans (pow_le_pow_right₀ (artin_galois_le_lem_210 E) ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h2b := p.2.2; have hk := p.1.2
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold artin_galois_le_lem_2990; simp only [Nat.add_sub_cancel]
  rw [show 2 * (k' + 1) * b = 2 * b * k' + 2 * b by ring]
  generalize 2 * b * k' = t; omega

theorem artin_galois_eq_lem_6760 (E : h.ArtinGaloisNs1830 k) (b : ℕ) :
    (ArtinGaloisSubstNs.matrixDef_344 E b).map (algebraMap (𝓞 L) L) =
      core_arithmetic_eq_lem_17920 fun v => ConvexMeasureNs2026.matrixCoeffDef_6 ((ArtinGaloisSubstNs.matrix_linear_eq_lem_11738 E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  ext p p'
  simp only [ArtinGaloisSubstNs.matrixDef_344, core_arithmetic_eq_lem_17920, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · simp only [ConvexMeasureNs2026.matrixCoeffDef_6, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  · simp

theorem matrix_eq_lem_578 (E : h.ArtinGaloisNs1830 k) (b : ℕ) :
    (toF (ArtinGaloisStruct2 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L) *
      (toF (polynomialRingsDef_2 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L) =
      core_arithmetic_eq_lem_17920 fun v => ConvexMeasureNs2026.matrixCoeffDef_6 ((ArtinGaloisSubstNs.matrix_linear_eq_lem_11738 E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  rw [← Matrix.map_mul, ArtinGaloisSubstNs.matrix_eq_lem_2540, artin_galois_eq_lem_6760]

theorem artin_galois_le_lem_1268 (z : Fin k → h.W.M.F) (b : ℕ) (q : Fin k → L[X]) :
    CoreArithmeticNs170.Sub.map (core_arithmetic_eq_lem_17920 fun v => ConvexMeasureNs2026.matrixCoeffDef_6 (q v) (2 * b) (2 * b)) (primeDef_2 h z b) ≤ primeDef_2 h z b := by
  rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro x hx
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem]
  unfold primeDef_2 at hx ⊢
  rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502] at hx ⊢
  intro p
  rw [matrix_sum_iff_lem_12]
  have e : (fun _ : Unit => ∑ p', (core_arithmetic_eq_lem_17920 fun v => ConvexMeasureNs2026.matrixCoeffDef_6 (q v) (2 * b) (2 * b)) p p' • x p') =
      ∑ p', (core_arithmetic_eq_lem_17920 fun v => ConvexMeasureNs2026.matrixCoeffDef_6 (q v) (2 * b) (2 * b)) p p' • (fun _ : Unit => x p') := by
    funext u; simp [Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun p' _ => ?_
  by_cases hp : p.1 = p'.1 ∧ (p'.2 : ℕ) ≤ p.2
  · refine Submodule.smul_mem _ _ ?_
    have hle : (z p'.1).step ((b : ℝ) - (p'.2 : ℝ)) ≤ (z p.1).step ((b : ℝ) - (p.2 : ℝ)) := by
      rw [hp.1]
      apply (z p'.1).anti
      have : ((p'.2 : ℕ) : ℝ) ≤ (p.2 : ℕ) := by exact_mod_cast hp.2
      linarith
    exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.mp hle (hx p')
  · have h0 : (core_arithmetic_eq_lem_17920 fun v => ConvexMeasureNs2026.matrixCoeffDef_6 (q v) (2 * b) (2 * b)) p p' = 0 := by
      simp only [core_arithmetic_eq_lem_17920, Matrix.of_apply, ConvexMeasureNs2026.matrixCoeffDef_6]
      split_ifs with h1
      · rw [coeff_mul_X_pow', if_neg fun hle => hp ⟨h1, hle⟩]
      · rfl
    rw [h0, zero_smul]; exact Submodule.zero_mem _

def sum_eq_lem_4 (k b : ℕ) : Fin k × Fin (2 * b) ≃ Fin (artin_galois_le_lem_2990 k b) :=
  finProdFinEquiv.trans (finCongr (by unfold artin_galois_le_lem_2990; ring))

theorem matrix_eq_of_coeff_lem (E : h.ArtinGaloisNs1830 k) (b : ℕ) :
    ∃ D : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) L,
      (∀ z : Fin k → h.W.M.F, CoreArithmeticNs170.Sub.map D (primeDef_2 h z b) ≤ primeDef_2 h z b) ∧
      (toF (polynomialRingsDef_2 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L) * D * (toF (ArtinGaloisStruct2 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L) = 1 := by
  choose R hR using fun v => artin_galois_eq_of_coeff_lem_10 ((ArtinGaloisSubstNs.matrix_linear_eq_lem_11738 E b v).map (algebraMap (𝓞 L) L))
    (by rw [Polynomial.coeff_map]; exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (ArtinGaloisSubstNs.poly_coeff_ne_zero_lem_6 E b v))
    (2 * b)
  refine ⟨core_arithmetic_eq_lem_17920 fun v => ConvexMeasureNs2026.matrixCoeffDef_6 (R v) (2 * b) (2 * b), fun z => artin_galois_le_lem_1268 z b R, ?_⟩
  have h1 : (toF (ArtinGaloisStruct2 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L) *
      ((toF (polynomialRingsDef_2 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L) *
        core_arithmetic_eq_lem_17920 fun v => ConvexMeasureNs2026.matrixCoeffDef_6 (R v) (2 * b) (2 * b)) = 1 := by
    rw [← Matrix.mul_assoc, matrix_eq_lem_578, sum_mem_lem_1478]
    simp only [hR]
    exact matrix_eq_lem_250
  exact (Matrix.mul_eq_one_comm_of_equiv (sum_eq_lem_4 k b)).mp h1

theorem artin_galois_eq_of_matrix_det_lem_16 (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) :
    (g.map (algebraMap (𝓞 L) L))⁻¹ = g⁻¹.map (algebraMap (𝓞 L) L) := by
  have h1 : (g.map (algebraMap (𝓞 L) L)).det = 1 := by
    have := RingHom.map_det (algebraMap (𝓞 L) L) g
    rw [hg, map_one] at this
    exact this.symm
  rw [Matrix.inv_def, Matrix.inv_def, h1, hg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

theorem matrix_eq_lem_972 (E : h.ArtinGaloisNs1830 k) (b : ℕ) (x : Fin (artin_galois_le_lem_2990 k b) → h.W.M.W) (p : Fin k × Fin (2 * b))
    (hp : (p.2 : ℕ) < artin_galois_le_lem_2990 k b) :
    arithmeticAction _ (toF (ArtinGaloisStruct2 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L) x p = arithmeticAction _ (ConvexMeasureNs2026.matrixDef_736 (E.g p.1)⁻¹ (artin_galois_le_lem_2990 k b)) x ⟨p.2, hp⟩ := by
  rw [matrix_sum_iff_lem_12, matrix_sum_iff_lem_12]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [E.cast p.1, artin_galois_eq_of_matrix_det_lem_16 _ (E.one p.1), ← ConvexMeasureNs2026.MatrixLinearOneNs.polynomial_rings_eq_of_matrix_lem_174]
  rfl

end ArtinGaloisNs1002

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)
variable {k : ℕ}

theorem artin_galois_le_lem_1768 (E : h.ArtinGaloisNs1830 k) (b : ℕ) (p : Fin k × Fin (2 * b)) (j : Fin (artin_galois_le_lem_2990 k b)) :
    NumberField.house ((ArtinGaloisStruct2 E b p j : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ artin_galois_le_lem_2990 k b := by
  simpa using ArtinGaloisNs1002.artin_galois_le_lem_1784 E b p j

theorem artin_galois_le_lem_906 (E : h.ArtinGaloisNs1830 k) (b : ℕ) (r : Fin (artin_galois_le_lem_2990 k b)) (p : Fin k × Fin (2 * b)) :
    NumberField.house ((polynomialRingsDef_2 E b r p : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ artin_galois_le_lem_2990 k b := by
  simpa using ArtinGaloisNs1002.artin_galois_le_lem_1044 E b r p

theorem matrix_inj_eq_lem_16 (E : h.ArtinGaloisNs1830 k) (b : ℕ) : Function.Injective (toF (ArtinGaloisStruct2 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L).mulVec := by
  obtain ⟨D, -, h_step_hyp_2572⟩ := ArtinGaloisNs1002.matrix_eq_of_coeff_lem E b
  intro x y hxy
  have := congrArg (fun w => Matrix.mulVec ((toF (polynomialRingsDef_2 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L) * D) w) hxy
  simpa [Matrix.mulVec_mulVec, h_step_hyp_2572] using this

theorem artin_galois_eq_lem_2170 (E : h.ArtinGaloisNs1830 k) (z : Fin k → h.W.M.F) (b : ℕ) :
    artinGaloisDef_1432 h E z b = CoreArithmeticNs170.Sub.map (toF (polynomialRingsDef_2 E b)) (primeDef_2 h z b) := by
  obtain ⟨D, hD, h_step_hyp_2572⟩ := ArtinGaloisNs1002.matrix_eq_of_coeff_lem E b
  apply le_antisymm
  · calc artinGaloisDef_1432 h E z b = CoreArithmeticNs170.Sub.map ((toF (polynomialRingsDef_2 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L) * D * (toF (ArtinGaloisStruct2 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L)) (artinGaloisDef_1432 h E z b) := by
          rw [h_step_hyp_2572, CoreArithmeticNs170.Sub.matrix_eq_lem]
      _ = CoreArithmeticNs170.Sub.map (toF (polynomialRingsDef_2 E b)) (CoreArithmeticNs170.Sub.map D (CoreArithmeticNs170.Sub.map (toF (ArtinGaloisStruct2 E b)) (artinGaloisDef_1432 h E z b))) := by
          simp only [CoreArithmeticNs170.Sub.matrix_eq_lem_46, Matrix.mul_assoc]
      _ ≤ CoreArithmeticNs170.Sub.map (toF (polynomialRingsDef_2 E b)) (CoreArithmeticNs170.Sub.map D (primeDef_2 h z b)) :=
          CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (CoreArithmeticNs170.Sub.matrix_iff_lem_18.mpr le_rfl))
      _ ≤ CoreArithmeticNs170.Sub.map (toF (polynomialRingsDef_2 E b)) (primeDef_2 h z b) := CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (hD z)
  · rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18]
    unfold artinGaloisDef_1432
    rw [CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, ← CoreArithmeticNs170.Sub.matrix_iff_lem_18, ArtinGaloisNs1002.matrix_eq_lem_578]
    exact ArtinGaloisNs1002.artin_galois_le_lem_1268 z b _

theorem artin_galois_eq_lem_8622 (E : h.ArtinGaloisNs1830 k) (z : Fin k → h.W.M.F) (b : ℕ) (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) b) :
    artinGaloisDef_1432 h E z b = ⨅ v, artinGaloisDef_408 E z v b (artin_galois_le_lem_2990 k b) := by
  have hnd : ∀ v, artinGaloisDef_408 E z v b (artin_galois_le_lem_2990 k b) = CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixDef_736 (E.g v)⁻¹ (artin_galois_le_lem_2990 k b))
      (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun i : Fin (artin_galois_le_lem_2990 k b) => (z v).step ((b : ℝ) - (i : ℝ))) := by
    intro v
    unfold artinGaloisDef_408
    rw [ConvexMeasureNs2026.MatrixLinearNs2790.matrix_linear_eq_of_det_lem_10 (E.det v)]
    simp only [Int.cast_natCast]
  have htop : ∀ v (i : Fin (artin_galois_le_lem_2990 k b)), 2 * b ≤ (i : ℕ) → (z v).step ((b : ℝ) - (i : ℝ)) = ⊤ := by
    intro v i hi
    apply top_unique
    rw [← (hz v).2.1]
    apply (z v).anti
    have : ((2 * b : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hi
    push_cast at this
    linarith
  apply le_antisymm
  · refine le_iInf fun v => ?_
    rw [hnd v, CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro x hx
    unfold artinGaloisDef_1432 primeDef_2 at hx
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, ConvexMeasureNs2026.matrix_linear_iff_lem_502] at hx ⊢
    intro i
    by_cases hi : (i : ℕ) < 2 * b
    · have := hx (v, ⟨i, hi⟩)
      rw [ArtinGaloisNs1002.matrix_eq_lem_972 E b x (v, ⟨i, hi⟩) i.2] at this
      simpa using this
    · rw [htop v i (by omega), CoreArithmeticNs170.Sub.matrix_linear_eq_lem_212]
      exact Submodule.mem_top
  · rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro x hx
    have core_arithmetic_eq_lem_15176 : ∀ v, x ∈ (artinGaloisDef_408 E z v b (artin_galois_le_lem_2990 k b)).1 := fun v => CoreArithmeticNs170.Sub.convex_measure_iff_lem.mp (iInf_le _ v) hx
    unfold artinGaloisDef_1432 primeDef_2
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, ConvexMeasureNs2026.matrix_linear_iff_lem_502]
    intro p
    have hp : (p.2 : ℕ) < artin_galois_le_lem_2990 k b := by
      have := p.2.2; have := p.1.2; unfold artin_galois_le_lem_2990; nlinarith
    have h3 := core_arithmetic_eq_lem_15176 p.1
    rw [hnd, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, ConvexMeasureNs2026.matrix_linear_iff_lem_502] at h3
    have h4 := h3 ⟨p.2, hp⟩
    rw [ArtinGaloisNs1002.matrix_eq_lem_972 E b x p hp]
    simpa using h4

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048
