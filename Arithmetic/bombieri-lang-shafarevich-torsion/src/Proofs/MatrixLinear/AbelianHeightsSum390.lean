module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrix
public import Proofs.CoreArithmetic.AbelianHeightsMatrix738
public import Proofs.TorusFourier.AbelianHeightsFourierSumEq
public import Proofs.CombinatoricsGraph.AbelianHeightsExpNormEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix MvPolynomial Complex

variable {g : ℕ}

private def sumDef_390 (N : ℕ) (m : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (2 * Real.pi * I * (∑ j, (m j : ℂ) * z j) / N)

private def PolynomialRingsNs2194 (N : ℕ) (f : (Fin g → ℂ) → ℂ) (a : (Fin g → ℤ) → ℂ) : Prop :=
  ∀ z, Summable (fun m => ‖a m * sumDef_390 N m z‖) ∧
    HasSum (fun m => a m * sumDef_390 N m z) (f z)

private lemma matrix_linear_eq_lem_10770 (N : ℕ) (m m' : Fin g → ℤ) (z : Fin g → ℂ) :
    sumDef_390 N (m + m') z = sumDef_390 N m z * sumDef_390 N m' z := by
  rw [sumDef_390, sumDef_390, sumDef_390, ← exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

private lemma matrix_linear_eq_lem_12724 (N : ℕ) (m : Fin g → ℤ) (z w : Fin g → ℂ) :
    sumDef_390 N m (z + w) = sumDef_390 N m z * sumDef_390 N m w := by
  rw [sumDef_390, sumDef_390, sumDef_390, ← exp_add]
  congr 1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private lemma matrix_linear_eq_lem_8684 (N : ℕ) (z : Fin g → ℂ) : sumDef_390 N 0 z = 1 := by
  simp [sumDef_390]

private lemma matrix_linear_eq_lem_4918 (N : ℕ) (m : Fin g → ℤ) : sumDef_390 N m 0 = 1 := by
  simp [sumDef_390]

private lemma matrix_linear_eq_lem_570 (N : ℕ) (s : Fin g → ℤ) (z : Fin g → ℂ) :
    sumDef_390 N (-s) z * sumDef_390 N s z = 1 := by
  rw [← matrix_linear_eq_lem_10770, neg_add_cancel, matrix_linear_eq_lem_8684]

private lemma PolynomialRingsNs2194.convex_measure_mem_lem_14 {N : ℕ} (hN : N ≠ 0) {f : (Fin g → ℂ) → ℂ}
    {a b : (Fin g → ℤ) → ℂ} (ha : PolynomialRingsNs2194 N f a) (hb : PolynomialRingsNs2194 N f b) : a = b := by
  have hsum : Summable fun m => ‖(a - b) m‖ := by
    refine ((ha 0).1.add (hb 0).1).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    simp only [matrix_linear_eq_lem_4918, mul_one, Pi.sub_apply]
    exact norm_sub_le _ _
  have h_mem_hyp_1406 : ∀ t : Fin g → ℝ, HasSum (fun m => (a - b) m *
      exp (2 * Real.pi * I * ((∑ i, (m i : ℝ) * t i : ℝ) : ℂ))) 0 := by
    intro t
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hz : ∀ m, sumDef_390 N m (fun j => (N : ℂ) * t j) =
        exp (2 * Real.pi * I * ((∑ i, (m i : ℝ) * t i : ℝ) : ℂ)) := by
      intro m
      rw [sumDef_390]
      congr 1
      push_cast
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    have h := (ha fun j => (N : ℂ) * t j).2.sub (hb fun j => (N : ℂ) * t j).2
    rw [sub_self] at h
    convert h using 1
    funext m
    rw [Pi.sub_apply, hz, sub_mul]
  exact sub_eq_zero.mp (fourier_eq_lem (Fin g) (a - b) hsum h_mem_hyp_1406)

private lemma matrix_linear_eq_lem_7174 (N : ℕ) : PolynomialRingsNs2194 N (g := g) (fun _ => 0) 0 := by
  intro z
  simp only [Pi.zero_apply, zero_mul, norm_zero]
  exact ⟨summable_zero, hasSum_zero⟩

private lemma matrix_linear_prop_lem_906 (N : ℕ) :
    PolynomialRingsNs2194 N (g := g) (fun _ => 1) (Pi.single 0 1) := by
  intro z
  have h0 : ∀ m, m ≠ 0 → (Pi.single 0 1 : (Fin g → ℤ) → ℂ) m * sumDef_390 N m z = 0 :=
    fun m hm => by simp [hm]
  refine ⟨(hasSum_single (0 : Fin g → ℤ) fun m hm => by rw [h0 m hm, norm_zero]).summable, ?_⟩
  convert hasSum_single (0 : Fin g → ℤ) h0 using 1
  simp [matrix_linear_eq_lem_8684]

private lemma PolynomialRingsNs2194.add {N : ℕ} {f h : (Fin g → ℂ) → ℂ} {a b : (Fin g → ℤ) → ℂ}
    (ha : PolynomialRingsNs2194 N f a) (hb : PolynomialRingsNs2194 N h b) :
    PolynomialRingsNs2194 N (fun z => f z + h z) (a + b) := by
  intro z
  refine ⟨((ha z).1.add (hb z).1).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_, ?_⟩
  · rw [Pi.add_apply, add_mul]
    exact norm_add_le _ _
  · convert (ha z).2.add (hb z).2 using 1
    funext m
    rw [Pi.add_apply, add_mul]

private lemma PolynomialRingsNs2194.sum_mem_lem_8 {N : ℕ} {f : (Fin g → ℂ) → ℂ} {a : (Fin g → ℤ) → ℂ}
    (ha : PolynomialRingsNs2194 N f a) (c : ℂ) : PolynomialRingsNs2194 N (fun z => c * f z) (c • a) := by
  intro z
  refine ⟨((ha z).1.mul_left ‖c‖).congr fun m => ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  · convert (ha z).2.mul_left c using 1
    funext m
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma PolynomialRingsNs2194.mul {N : ℕ} {f h : (Fin g → ℂ) → ℂ} {a b : (Fin g → ℤ) → ℂ}
    (ha : PolynomialRingsNs2194 N f a) (hb : PolynomialRingsNs2194 N h b) :
    PolynomialRingsNs2194 N (fun z => f z * h z) (fun m => ∑' p, a p * b (m - p)) := by
  intro z
  set u : (Fin g → ℤ) → ℂ := fun p => a p * sumDef_390 N p z
  set v : (Fin g → ℤ) → ℂ := fun q => b q * sumDef_390 N q z
  have hu : Summable fun p => ‖u p‖ := (ha z).1
  have core_arithmetic_eq_lem_15176 : Summable fun q => ‖v q‖ := (hb z).1
  let e : (Fin g → ℤ) × (Fin g → ℤ) ≃ (Fin g → ℤ) × (Fin g → ℤ) :=
    { toFun := fun x => (x.2, x.1 - x.2)
      invFun := fun y => (y.1 + y.2, y.1)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  set F : (Fin g → ℤ) × (Fin g → ℤ) → ℂ := fun x => u x.2 * v (x.1 - x.2)
  have h_eq_hyp_8116 : F = (fun y : (Fin g → ℤ) × (Fin g → ℤ) => u y.1 * v y.2) ∘ e := rfl
  have hFn : Summable fun x => ‖F x‖ := by
    have := (e.summable_iff (f := fun y : (Fin g → ℤ) × (Fin g → ℤ) => ‖u y.1 * v y.2‖)).mpr
      (Summable.mul_norm hu core_arithmetic_eq_lem_15176)
    exact this
  have hG : HasSum (fun y : (Fin g → ℤ) × (Fin g → ℤ) => u y.1 * v y.2) (f z * h z) := by
    rw [← (ha z).2.tsum_eq, ← (hb z).2.tsum_eq, tsum_mul_tsum_of_summable_norm hu core_arithmetic_eq_lem_15176]
    exact (summable_mul_of_summable_norm hu core_arithmetic_eq_lem_15176).hasSum
  have hF : HasSum F (f z * h z) := by
    rw [h_eq_hyp_8116]
    exact (e.hasSum_iff).mpr hG
  have h_abs_hyp_36 : ∀ m, (∑' p, a p * b (m - p)) * sumDef_390 N m z = ∑' p, F (m, p) := by
    intro m
    rw [← tsum_mul_right]
    congr 1
    funext p
    have hm : sumDef_390 N m z = sumDef_390 N p z * sumDef_390 N (m - p) z := by
      rw [← matrix_linear_eq_lem_10770, add_sub_cancel]
    simp only [F, u, v, hm]
    ring
  refine ⟨?_, hF.prod_fiberwise fun m => ?_⟩
  · refine hFn.prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    rw [h_abs_hyp_36]
    exact norm_tsum_le_tsum_norm (hFn.prod_factor m)
  · rw [h_abs_hyp_36]
    exact (hFn.of_norm.prod_factor m).hasSum

private lemma sum_exists_lem_170 {N : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin g → ℂ) → ℂ) (hF : ∀ i ∈ s, ∃ a, PolynomialRingsNs2194 N (F i) a) :
    ∃ a, PolynomialRingsNs2194 N (fun z => ∑ i ∈ s, F i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa using matrix_linear_eq_lem_7174 N⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := hF i (Finset.mem_insert_self i s)
    obtain ⟨b, hb⟩ := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    refine ⟨a + b, ?_⟩
    simpa only [Finset.sum_insert hi] using ha.add hb

private lemma prod_exists_lem_34 {N : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin g → ℂ) → ℂ) (hF : ∀ i ∈ s, ∃ a, PolynomialRingsNs2194 N (F i) a) :
    ∃ a, PolynomialRingsNs2194 N (fun z => ∏ i ∈ s, F i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, by simpa using matrix_linear_prop_lem_906 N⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := hF i (Finset.mem_insert_self i s)
    obtain ⟨b, hb⟩ := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    exact ⟨_, by simpa only [Finset.prod_insert hi] using ha.mul hb⟩

private lemma matrix_linear_exists_lem_120 {N : ℕ} {f : (Fin g → ℂ) → ℂ}
    (hf : ∃ a, PolynomialRingsNs2194 N f a) (n : ℕ) : ∃ a, PolynomialRingsNs2194 N (fun z => f z ^ n) a := by
  induction n with
  | zero => exact ⟨_, by simpa using matrix_linear_prop_lem_906 N⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := hf
    exact ⟨_, by simpa only [pow_succ] using ha.mul hb⟩

private lemma matrix_linear_exists_of_matrix_lem_54 {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (c : CoreArithmeticNs3768 g N) :
    ∃ a, PolynomialRingsNs2194 N (fun z => matrixDef_362 N τ z c) a := by
  classical
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  set ι : (Fin g → ℤ) → (Fin g → ℤ) := fun n j => (N : ℤ) * n j + ((c.1 j : ℕ) : ℤ) with hι
  have hinj : Function.Injective ι := by
    intro n n' h
    funext j
    have h1 := congrFun h j
    simp only [ι, add_left_inj] at h1
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hN) h1
  set u : (Fin g → ℤ) → Fin g → ℂ := fun n j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / N with hu
  set t : (Fin g → ℤ) → ℂ := fun n => exp (Real.pi * I * (u n ⬝ᵥ τ *ᵥ u n) +
    2 * Real.pi * I * (u n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / N)) with ht
  have h_abs_hyp_36 : ∀ z n, t n * sumDef_390 N (ι n) z =
      exp (Real.pi * I * (u n ⬝ᵥ τ *ᵥ u n) +
        2 * Real.pi * I * (u n ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N)) := by
    intro z n
    have key : (∑ j, ((ι n j : ℤ) : ℂ) * z j) / N = ∑ j, u n j * z j := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ι, u]
      push_cast
      field_simp
    rw [ht, sumDef_390, ← exp_add, mul_div_assoc, key]
    congr 1
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  have hsum : ∀ z, Summable fun n => ‖t n * sumDef_390 N (ι n) z‖ := by
    intro z
    refine (norm_eq_of_matrix_lem_6 0 hτ (fun j => ((c.1 j : ℕ) : ℝ) / N)
      (fun j => z j + ((c.2 j : ℕ) : ℂ) / N)).congr fun n => ?_
    rw [h_abs_hyp_36]
    simp only [matrixDef_272, Multiset.map_zero, Multiset.prod_zero, one_mul, matrixDef_738,
      Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast, u]
  have hθ : ∀ z, HasSum (fun n => t n * sumDef_390 N (ι n) z) (matrixDef_362 N τ z c) := by
    intro z
    convert (hsum z).of_norm.hasSum using 1
    simp only [matrixDef_362, h_abs_hyp_36, u]
  refine ⟨Function.extend ι t 0, fun z => ?_⟩
  have schemes_curves_eq_lem_3492 : (fun m => Function.extend ι t 0 m * sumDef_390 N m z) =
      Function.extend ι (fun n => t n * sumDef_390 N (ι n) z) 0 := by
    funext m
    by_cases hm : ∃ n, ι n = m
    · obtain ⟨n, rfl⟩ := hm
      rw [hinj.extend_apply, hinj.extend_apply]
    · simp [Function.extend_apply' _ _ _ hm]
  have h_norm_eq_hyp_4 : (fun m => ‖Function.extend ι t 0 m * sumDef_390 N m z‖) =
      Function.extend ι (fun n => ‖t n * sumDef_390 N (ι n) z‖) 0 := by
    funext m
    by_cases hm : ∃ n, ι n = m
    · obtain ⟨n, rfl⟩ := hm
      rw [hinj.extend_apply, hinj.extend_apply]
    · simp [Function.extend_apply' _ _ _ hm]
  exact ⟨h_norm_eq_hyp_4 ▸ (summable_extend_zero hinj).mpr (hsum z),
    schemes_curves_eq_lem_3492 ▸ (hasSum_extend_zero hinj).mpr (hθ z)⟩

private lemma matrix_linear_exists_of_mvpoly_poly_lem_54 {N : ℕ} (hN : N ≠ 0) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (G : MvPolynomial (CoreArithmeticNs3768 g N) ℂ) :
    ∃ a, PolynomialRingsNs2194 N (fun z => eval (matrixMatrixDef_128 N τ z) G) a := by
  have h_eq_hyp_9734 : (fun z => eval (matrixMatrixDef_128 N τ z) G) =
      fun z => ∑ d ∈ G.support, G.coeff d * ∏ c, matrixDef_362 N τ z c ^ d c := by
    funext z
    rw [eval_eq']
    rfl
  rw [h_eq_hyp_9734]
  refine sum_exists_lem_170 _ _ fun d _ => ?_
  obtain ⟨a, ha⟩ := prod_exists_lem_34 Finset.univ
    (fun c z => matrixDef_362 N τ z c ^ d c)
    fun c _ => matrix_linear_exists_lem_120 (matrix_linear_exists_of_matrix_lem_54 hN hτ c) (d c)
  exact ⟨_, ha.sum_mem_lem_8 (G.coeff d)⟩

private lemma mvpoly_poly_eq_lem_864 {σ : Type*} [Finite σ] {G : MvPolynomial σ ℂ}
    {k : ℕ} (hG : G.IsHomogeneous k) (c : ℂ) (x : σ → ℂ) :
    eval (c • x) G = c ^ k * eval x G := by
  have := Fintype.ofFinite σ
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = k := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private lemma matrix_linear_eq_of_matrix_lem_1026 {N : ℕ} (hN : N ≠ 0) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (p : Fin g → ℤ) (z : Fin g → ℂ) (c : CoreArithmeticNs3768 g N) :
    matrixDef_362 N τ (z + matrixMatrixDef_236 τ (fun j => (N : ℤ) * p j) 0) c =
      exp (-(Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
          τ *ᵥ fun j => (((N : ℤ) * p j : ℤ) : ℂ))) -
        2 * Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z)) *
        matrixDef_362 N τ z c := by
  rw [core_arithmetic_eq_lem_23976 g N τ z _ 0 c hτ]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-∑ j, p j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : ∑ j, ((N : ℂ) * (p j : ℂ)) * (((c.2 j : ℕ) : ℂ) / N) =
      ∑ j, (p j : ℂ) * ((c.2 j : ℕ) : ℂ) :=
    Finset.sum_congr rfl fun j _ => by field_simp
  simp only [dotProduct, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
    mul_add, Finset.sum_add_distrib]
  push_cast
  rw [h1]
  ring

private def mvpolyPolyMatrixDef_6 (N k : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ) : ℂ :=
  exp (-(k : ℂ) * (Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
    τ *ᵥ fun j => (((N : ℤ) * p j : ℤ) : ℂ))))

private lemma matrix_linear_eq_of_mvpoly_poly_lem_488 {N k : ℕ} (hN : N ≠ 0) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) {G : MvPolynomial (CoreArithmeticNs3768 g N) ℂ} (hG : G.IsHomogeneous k)
    (p : Fin g → ℤ) (z : Fin g → ℂ) :
    eval (matrixMatrixDef_128 N τ (z + matrixMatrixDef_236 τ (fun j => (N : ℤ) * p j) 0)) G =
      mvpolyPolyMatrixDef_6 N k τ p * sumDef_390 N (-fun j => ((k * N ^ 2 : ℕ) : ℤ) * p j) z *
        eval (matrixMatrixDef_128 N τ z) G := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have abelianHeightsDef_556 : matrixMatrixDef_128 N τ (z + matrixMatrixDef_236 τ (fun j => (N : ℤ) * p j) 0) =
      exp (-(Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
          τ *ᵥ fun j => (((N : ℤ) * p j : ℤ) : ℂ))) -
        2 * Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z)) •
        matrixMatrixDef_128 N τ z := by
    funext c
    rw [Pi.smul_apply, smul_eq_mul]
    exact matrix_linear_eq_of_matrix_lem_1026 hN hτ p z c
  rw [abelianHeightsDef_556, mvpoly_poly_eq_lem_864 hG, ← exp_nat_mul, mvpolyPolyMatrixDef_6, sumDef_390, ← exp_add]
  congr 2
  have h1 : ∑ j, ((-(((k * N ^ 2 : ℕ) : ℤ) * p j) : ℤ) : ℂ) * z j =
      -((k : ℂ) * N ^ 2) * ∑ j, (p j : ℂ) * z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have h2 : ∑ j, (((N : ℤ) * p j : ℤ) : ℂ) * z j = (N : ℂ) * ∑ j, (p j : ℂ) * z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp only [Pi.neg_apply, dotProduct] at *
  rw [h1, h2]
  field_simp
  ring

private lemma PolynomialRingsNs2194.matrix_linear_eq_lem_4510 {N : ℕ} (hN : N ≠ 0) {f : (Fin g → ℂ) → ℂ}
    {a : (Fin g → ℤ) → ℂ} (ha : PolynomialRingsNs2194 N f a) (w : Fin g → ℂ) (c : ℂ)
    (s : Fin g → ℤ) (hf : ∀ z, f (z + w) = c * sumDef_390 N (-s) z * f z) (m : Fin g → ℤ) :
    a m * sumDef_390 N m w = c * a (m + s) := by
  have h1 : PolynomialRingsNs2194 N (fun z => f (z + w)) (fun m => a m * sumDef_390 N m w) := by
    intro z
    have e : ∀ m, a m * sumDef_390 N m w * sumDef_390 N m z =
        a m * sumDef_390 N m (z + w) := fun m => by
      rw [matrix_linear_eq_lem_12724]
      ring
    simp only [e]
    exact ha (z + w)
  have h2 : PolynomialRingsNs2194 N (fun z => f (z + w)) (fun m => c * a (m + s)) := by
    intro z
    have e : ∀ m, c * a (m + s) * sumDef_390 N m z =
        c * sumDef_390 N (-s) z * (a (m + s) * sumDef_390 N (m + s) z) := fun m => by
      rw [matrix_linear_eq_lem_10770]
      linear_combination (-(c * a (m + s) * sumDef_390 N m z)) * matrix_linear_eq_lem_570 N s z
    simp only [e]
    constructor
    · have := ((Equiv.addRight s).summable_iff
        (f := fun m => ‖a m * sumDef_390 N m z‖)).mpr (ha z).1
      exact (this.mul_left ‖c * sumDef_390 N (-s) z‖).congr fun m => by simp
    · rw [hf z]
      exact (((Equiv.addRight s).hasSum_iff
        (f := fun m => a m * sumDef_390 N m z)).mpr (ha z).2).mul_left _
  exact congrFun (h1.convex_measure_mem_lem_14 hN h2) m

private lemma mvpoly_poly_eq_lem_396 {N k : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {f : (Fin g → ℂ) → ℂ}
    (hf : f ∈ Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (CoreArithmeticNs3768 g N) ℂ, G.IsHomogeneous k ∧
        f = fun z => eval (matrixMatrixDef_128 N τ z) G}) :
    ∃ G : MvPolynomial (CoreArithmeticNs3768 g N) ℂ, G.IsHomogeneous k ∧
      f = fun z => eval (matrixMatrixDef_128 N τ z) G := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, isHomogeneous_zero _ _ _, by funext z; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨G, hG, rfl⟩ := hx
    obtain ⟨H, hH, rfl⟩ := hy
    exact ⟨G + H, hG.add hH, by funext z; simp⟩
  | smul r x _ hx =>
    obtain ⟨G, hG, rfl⟩ := hx
    exact ⟨C r * G, hG.C_mul r, by funext z; simp⟩

private lemma matrix_linear_exists_lem_1388 {K : ℕ} (hK : 0 < K) (m : Fin g → ℤ) :
    ∃ (r : Fin g → Fin K) (p : Fin g → ℤ),
      m = (fun j => ((r j : ℕ) : ℤ)) + fun j => (K : ℤ) * p j := by
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  refine ⟨fun j => ⟨(m j % K).toNat, ?_⟩, fun j => m j / K, ?_⟩
  · have h1 := Int.emod_nonneg (m j) hK'.ne'
    have h2 := Int.emod_lt_of_pos (m j) hK'
    omega
  · funext j
    simp only [Pi.add_apply]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hK'.ne')]
    exact (Int.emod_add_mul_ediv (m j) K).symm

private def IsMatrixLinearExistsPred114 (N : ℕ) (f : (Fin g → ℂ) → ℂ) : (Fin g → ℤ) → ℂ := by
  classical
  exact if h : ∃ a, PolynomialRingsNs2194 N f a then h.choose else 0

private lemma matrix_linear_eq_lem_7004 {N : ℕ} (hN : N ≠ 0) {f : (Fin g → ℂ) → ℂ}
    {a : (Fin g → ℤ) → ℂ} (ha : PolynomialRingsNs2194 N f a) : IsMatrixLinearExistsPred114 N f = a := by
  have h : ∃ a, PolynomialRingsNs2194 N f a := ⟨a, ha⟩
  simp only [IsMatrixLinearExistsPred114, h, ↓reduceDIte]
  exact h.choose_spec.convex_measure_mem_lem_14 hN ha

theorem matrix_linear_ne_zero_lem_318 : IsMvpolyPolyFinrankExistsPred114 := by
  classical
  intro g N k τ hN hk hτ
  have val_fld_4070 : N ≠ 0 := hN.ne'
  have hK : 0 < k * N ^ 2 := by positivity
  set V := Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (CoreArithmeticNs3768 g N) ℂ, G.IsHomogeneous k ∧
        f = fun z => eval (matrixMatrixDef_128 N τ z) G} with hV
  have matrix_linear_eq_lem_5150 : ∀ f ∈ V, PolynomialRingsNs2194 N f (IsMatrixLinearExistsPred114 N f) := by
    intro f hf
    obtain ⟨G, -, rfl⟩ := mvpoly_poly_eq_lem_396 hf
    obtain ⟨a, ha⟩ := matrix_linear_exists_of_mvpoly_poly_lem_54 val_fld_4070 hτ G
    rwa [matrix_linear_eq_lem_7004 val_fld_4070 ha]
  let Φ : V →ₗ[ℂ] (Fin g → Fin (k * N ^ 2)) → ℂ :=
    { toFun := fun f r => IsMatrixLinearExistsPred114 N f (fun j => ((r j : ℕ) : ℤ))
      map_add' := fun f h => by
        funext r
        have := matrix_linear_eq_lem_7004 val_fld_4070 ((matrix_linear_eq_lem_5150 f f.2).add (matrix_linear_eq_lem_5150 h h.2))
        change IsMatrixLinearExistsPred114 N
          (fun z => (f : (Fin g → ℂ) → ℂ) z + (h : (Fin g → ℂ) → ℂ) z) _ = _
        rw [this]
        rfl
      map_smul' := fun c f => by
        funext r
        have := matrix_linear_eq_lem_7004 val_fld_4070 ((matrix_linear_eq_lem_5150 f f.2).sum_mem_lem_8 c)
        change IsMatrixLinearExistsPred114 N (fun z => c * (f : (Fin g → ℂ) → ℂ) z) _ = _
        rw [this]
        rfl }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f core_arithmetic_eq_zero_lem_46
    obtain ⟨G, hG, hfG⟩ := mvpoly_poly_eq_lem_396 f.2
    have ha := matrix_linear_eq_lem_5150 f f.2
    have hres : ∀ r : Fin g → Fin (k * N ^ 2),
        IsMatrixLinearExistsPred114 N (f : (Fin g → ℂ) → ℂ) (fun j => ((r j : ℕ) : ℤ)) = 0 :=
      fun r => congrFun core_arithmetic_eq_zero_lem_46 r
    have hqp : ∀ (p : Fin g → ℤ) (z : Fin g → ℂ),
        (f : (Fin g → ℂ) → ℂ) (z + matrixMatrixDef_236 τ (fun j => (N : ℤ) * p j) 0) =
          mvpolyPolyMatrixDef_6 N k τ p * sumDef_390 N (-fun j => ((k * N ^ 2 : ℕ) : ℤ) * p j) z *
            (f : (Fin g → ℂ) → ℂ) z := by
      intro p z
      rw [hfG]
      exact matrix_linear_eq_of_mvpoly_poly_lem_488 val_fld_4070 hτ.1 hG p z
    have witt_subspace_eq_zero_lem_174 : ∀ m, IsMatrixLinearExistsPred114 N (f : (Fin g → ℂ) → ℂ) m = 0 := by
      intro m
      obtain ⟨r, p, rfl⟩ := matrix_linear_exists_lem_1388 hK m
      have h1 := ha.matrix_linear_eq_lem_4510 val_fld_4070 _ _ _ (hqp p) (fun j => ((r j : ℕ) : ℤ))
      rw [hres r, zero_mul] at h1
      have hF : mvpolyPolyMatrixDef_6 N k τ p ≠ 0 := exp_ne_zero _
      exact (mul_eq_zero.mp h1.symm).resolve_left hF
    apply Subtype.ext
    funext z
    have h := (ha z).2
    simp only [witt_subspace_eq_zero_lem_174, zero_mul] at h
    rw [Submodule.coe_zero, Pi.zero_apply]
    exact h.unique hasSum_zero
  calc Module.finrank ℂ V ≤ Module.finrank ℂ ((Fin g → Fin (k * N ^ 2)) → ℂ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = (k * N ^ 2) ^ g := by simp [Module.finrank_fintype_fun_eq_card]

end Arithmetic2.AbelianHeights
