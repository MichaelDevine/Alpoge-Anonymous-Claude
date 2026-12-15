module
public import Proofs.ArtinGalois.CurvesDefsArtinGalois1298

@[expose] public section

noncomputable section
namespace Corollaries.Curves.ArtinGaloisBoundsNs
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128 Finset

section Bounds
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ)

theorem artin_galois_prop_lem_2406 {N N' : ℕ} {x : F} {B B' : ℝ} (h : IsInfPlaceFinPlaceLePred w N x B) (hN : N ≤ N')
    (hB : B ≤ B') (h0 : 0 ≤ B) : IsInfPlaceFinPlaceLePred w N' x B' :=
  ⟨h.1.trans (mul_le_mul (by exact_mod_cast hN) hB h0 (Nat.cast_nonneg _)),
    fun hw => (h.2 hw).trans hB⟩

theorem artin_galois_le_lem_710 {x : F} {B : ℝ} (h : w x ≤ B) : IsInfPlaceFinPlaceLePred w 1 x B :=
  ⟨by simpa using h, fun _ => h⟩

theorem artin_galois_prop_lem_2986 {N : ℕ} {x : F} {B : ℝ} (h : w x ≤ 1) (hN : 1 ≤ N) (hB : 1 ≤ B) :
    IsInfPlaceFinPlaceLePred w N x B :=
  artin_galois_prop_lem_2406 w (artin_galois_le_lem_710 w h) hN hB zero_le_one

theorem artin_galois_prop_lem_2882 {N N' : ℕ} {x y : F} {B B' : ℝ} (hx : IsInfPlaceFinPlaceLePred w N x B)
    (hy : IsInfPlaceFinPlaceLePred w N' y B') : IsInfPlaceFinPlaceLePred w (N * N') (x * y) (B * B') := by
  refine ⟨?_, fun hw => ?_⟩
  · rw [map_mul]
    calc w x * w y ≤ (N * B) * (N' * B') :=
          mul_le_mul hx.1 hy.1 (w.nonneg _) ((w.nonneg _).trans hx.1)
      _ = ((N * N' : ℕ) : ℝ) * (B * B') := by push_cast; ring
  · rw [map_mul]
    exact mul_le_mul (hx.2 hw) (hy.2 hw) (w.nonneg _) ((w.nonneg _).trans (hx.2 hw))

theorem card_sum_mem_lem_54 {ι : Type} (s : Finset ι) {N : ℕ} (x : ι → F) {B : ℝ} (h0 : 0 ≤ B)
    (h : ∀ i ∈ s, IsInfPlaceFinPlaceLePred w N (x i) B) : IsInfPlaceFinPlaceLePred w (s.card * N) (∑ i ∈ s, x i) B := by
  refine ⟨?_, fun hw => ?_⟩
  · calc w (∑ i ∈ s, x i) ≤ ∑ i ∈ s, w (x i) := AbsoluteValue.sum_le w s x
      _ ≤ ∑ _i ∈ s, (N * B : ℝ) := Finset.sum_le_sum fun i hi => (h i hi).1
      _ = ((s.card * N : ℕ) : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
  · classical
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hw _ _).trans (sup_le ((h a (mem_insert_self a s)).2 hw)
        (ih fun i hi => h i (mem_insert_of_mem hi)))

theorem artin_galois_prop_lem_2334 {N : ℕ} {x ρ : F} {B B' : ℝ} (hρ : ρ ≠ 0) (h : IsInfPlaceFinPlaceLePred w N (ρ * x) B')
    (hB : B' = w ρ * B) : IsInfPlaceFinPlaceLePred w N x B := by
  have hp : 0 < w ρ := w.pos hρ
  subst hB
  obtain ⟨h1, h2⟩ := h
  rw [map_mul] at h1 h2
  refine ⟨?_, fun hw => ?_⟩
  · rw [mul_left_comm] at h1
    exact le_of_mul_le_mul_left h1 hp
  · exact le_of_mul_le_mul_left (h2 hw) hp

theorem artin_galois_prop_of_coeff_nat_deg_lem_18 (p : F[X]) {n : ℕ} {z : F} {ν : ℝ} (hn : p.natDegree ≤ n)
    (hp : ∀ j, w (p.coeff j) ≤ ν) (hz : w z ≤ 1) (hν : 0 ≤ ν) : IsInfPlaceFinPlaceLePred w (n + 1) (p.eval z) ν := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  have := card_sum_mem_lem_54 w (Finset.range (n + 1)) (fun i => p.coeff i * z ^ i) hν fun i _ =>
    artin_galois_le_lem_710 w (by
      rw [map_mul, map_pow]
      calc w (p.coeff i) * w z ^ i ≤ ν * 1 :=
            mul_le_mul (hp i) (pow_le_one₀ (w.nonneg _) hz) (by positivity) hν
        _ = ν := mul_one ν)
  simpa using this

theorem artin_galois_prop_lem_2738 {N N₂ : ℕ} {x d u : F} {B B₂ : ℝ} (h : IsInfPlaceFinPlaceLePred w N x (B * w d))
    (hu : IsInfPlaceFinPlaceLePred w N₂ u B₂) (hu0 : u ≠ 0) (hB : 0 ≤ B) :
    IsInfPlaceFinPlaceLePred w (N * N₂) x (B * B₂ * w (d / u)) := by
  have hd : w d = w (d / u) * w u := by rw [← map_mul, div_mul_cancel₀ d hu0]
  rw [hd] at h
  refine ⟨?_, fun hw => ?_⟩
  · calc w x ≤ N * (B * (w (d / u) * w u)) := h.1
      _ ≤ N * (B * (w (d / u) * (N₂ * B₂))) := by gcongr; exact hu.1
      _ = ((N * N₂ : ℕ) : ℝ) * (B * B₂ * w (d / u)) := by push_cast; ring
  · calc w x ≤ B * (w (d / u) * w u) := h.2 hw
      _ ≤ B * (w (d / u) * B₂) := by gcongr; exact hu.2 hw
      _ = B * B₂ * w (d / u) := by ring

theorem artin_galois_eq_lem_6104 {x : F} (hw : IsNonarchimedean w) (hx : w x < 1) : w (x + 1) = 1 := by
  apply le_antisymm
  · exact (hw x 1).trans (sup_le hx.le (by simp))
  · by_contra hlt'
    have hlt := lt_of_not_ge hlt'
    have h1 : w ((x + 1) + -x) ≤ w (x + 1) ⊔ w (-x) := hw _ _
    rw [map_neg_eq_map, add_neg_cancel_comm, map_one] at h1
    exact absurd h1 (not_le.2 (sup_lt_iff.2 ⟨hlt, hx⟩))

theorem card_sum_prop_of_coeff_nat_deg_lem {m n G₃ : ℕ} {ι : Type} [Fintype ι] {z : F} {ν M : ℝ}
    (c : Fin (m + 1) → ι → F[X]) (e : Fin (m + 1) → F) (v : ι → F) (hz : w z ≤ 1) (hν : 1 ≤ ν)
    (hc : ∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν)
    (he : ∀ l, IsInfPlaceFinPlaceLePred w G₃ (e l) (ν ^ G₃)) (core_arithmetic_eq_lem_15176 : ∀ i, w (v i) ≤ M) (hM : 0 ≤ M) :
    IsInfPlaceFinPlaceLePred w ((m + 1) * (Fintype.card ι * ((n + 1) * G₃ * 1))) (∑ l, ∑ i, (c l i).eval z * e l * v i)
      (ν * ν ^ G₃ * M) := by
  have h_lt_hyp_468 : (0 : ℝ) ≤ ν := zero_le_one.trans hν
  have hB : 0 ≤ ν * ν ^ G₃ * M := by positivity
  have := card_sum_mem_lem_54 w univ _ hB fun l _ => card_sum_mem_lem_54 w univ _ hB fun i _ =>
    artin_galois_prop_lem_2882 w (artin_galois_prop_lem_2882 w (artin_galois_prop_of_coeff_nat_deg_lem_18 w (c l i) (hc l i).1 (hc l i).2 hz h_lt_hyp_468) (he l))
      (artin_galois_le_lem_710 w (core_arithmetic_eq_lem_15176 i))
  simpa using this
end Bounds

section Values
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def IsArtinGaloisExistsPred262 (O : points_2 F K) : Prop := ∃ φ : O.1 →+* F, (∀ f : O.1, φ f = value_2 O f) ∧
  (∀ c : F, value_2 O (algebraMap F K c) = c) ∧ ∀ f, value_2 O f ≠ 0 → f⁻¹ ∈ O.1

variable {O : points_2 F K}

theorem schemes_curves_eq_lem_556 (hO : IsArtinGaloisExistsPred262 O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    value_2 O (f + g) = value_2 O f + value_2 O g := by
  obtain ⟨φ, hφ, -⟩ := hO
  have := map_add φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at this
  exact this

theorem core_arithmetic_ne_zero_lem_250 (hO : IsArtinGaloisExistsPred262 O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    value_2 O (f * g) = value_2 O f * value_2 O g := by
  obtain ⟨φ, hφ, -⟩ := hO
  have := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at this
  exact this

theorem artin_galois_eq_lem_1346 (hO : IsArtinGaloisExistsPred262 O) (c : F) : value_2 O (algebraMap F K c) = c := by
  obtain ⟨-, -, h, -⟩ := hO
  exact h c

theorem schemes_curves_iff_lem_130 (hO : IsArtinGaloisExistsPred262 O) : value_2 O 0 = 0 := by
  simpa using artin_galois_eq_lem_1346 hO 0

theorem schemes_curves_eq_lem_3934 (hO : IsArtinGaloisExistsPred262 O) : value_2 O 1 = 1 := by
  simpa using artin_galois_eq_lem_1346 hO 1

theorem core_arithmetic_eq_lem_20810 (hO : IsArtinGaloisExistsPred262 O) {f : K} (hf : f ∈ O.1) (n : ℕ) :
    value_2 O (f ^ n) = value_2 O f ^ n := by
  induction n with
  | zero => simpa using schemes_curves_eq_lem_3934 hO
  | succ n ih => rw [pow_succ, core_arithmetic_ne_zero_lem_250 hO (pow_mem hf n) hf, ih, pow_succ]

theorem sum_eq_lem_2572 (hO : IsArtinGaloisExistsPred262 O) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ value_2 O (∑ i ∈ s, f i) = ∑ i ∈ s, value_2 O (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using schemes_curves_iff_lem_130 hO
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (mem_insert_of_mem hi)
    have matrix_eq_lem_2288 := hf a (mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem matrix_eq_lem_2288 ih'.1, by rw [schemes_curves_eq_lem_556 hO matrix_eq_lem_2288 ih'.1, ih'.2]⟩

theorem schemes_curves_mem_lem_108 (hO : IsArtinGaloisExistsPred262 O) {f : K} (hf : f ∈ O.1) (h : value_2 O f ≠ 0) :
    f⁻¹ ∈ O.1 ∧ value_2 O f⁻¹ = (value_2 O f)⁻¹ := by
  have hi : f⁻¹ ∈ O.1 := by
    obtain ⟨-, -, -, h'⟩ := hO
    exact h' f h
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    exact h (schemes_curves_iff_lem_130 hO)
  refine ⟨hi, ?_⟩
  have := core_arithmetic_ne_zero_lem_250 hO hf hi
  rw [mul_inv_cancel₀ core_arithmetic_eq_zero_lem_46, schemes_curves_eq_lem_3934 hO] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem core_arithmetic_eq_lem_24068 (hO : IsArtinGaloisExistsPred262 O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1)
    (h : value_2 O g ≠ 0) : value_2 O (f / g) = value_2 O f / value_2 O g := by
  obtain ⟨hi, core_arithmetic_eq_lem_15176⟩ := schemes_curves_mem_lem_108 hO hg h
  rw [div_eq_mul_inv, core_arithmetic_ne_zero_lem_250 hO hf hi, core_arithmetic_eq_lem_15176, div_eq_mul_inv]

theorem mvpoly_poly_supp_exists_lem_4 (hO : IsArtinGaloisExistsPred262 O) {x : K} (hx : x ∈ O.1) (p : F[X]) :
    aeval x p ∈ O.1 ∧ value_2 O (aeval x p) = p.eval (value_2 O x) := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · simpa using And.intro (O.2.1 a) (artin_galois_eq_lem_1346 hO a)
  · rw [map_add, eval_add]
    exact ⟨add_mem hp.1 hq.1, by rw [schemes_curves_eq_lem_556 hO hp.1 hq.1, hp.2, hq.2]⟩
  · have e : aeval x (C a * X ^ (n + 1)) = aeval x (C a * X ^ n) * x := by
      simp [pow_succ, mul_assoc]
    have e' : (C a * X ^ (n + 1)).eval (value_2 O x) =
        (C a * X ^ n).eval (value_2 O x) * value_2 O x := by
      simp [pow_succ, mul_assoc]
    rw [e, e']
    exact ⟨mul_mem h.1 hx, by rw [core_arithmetic_ne_zero_lem_250 hO h.1 hx, h.2]⟩

theorem sum_eq_lem_522 (hO : IsArtinGaloisExistsPred262 O) {ι : Type} [Fintype ι] {m : ℕ} {x : K} (hx : x ∈ O.1)
    (c : Fin (m + 1) → ι → F[X]) (e : Fin (m + 1) → K) (v : ι → K) (he : ∀ l, e l ∈ O.1)
    (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ O.1) :
    value_2 O (∑ l, ∑ i, aeval x (c l i) * e l * v i) =
      ∑ l, ∑ i, (c l i).eval (value_2 O x) * value_2 O (e l) * value_2 O (v i) := by
  have h_abs_hyp_36 : ∀ l i, aeval x (c l i) * e l * v i ∈ O.1 ∧
      value_2 O (aeval x (c l i) * e l * v i) =
        (c l i).eval (value_2 O x) * value_2 O (e l) * value_2 O (v i) := by
    intro l i
    have h1 := mvpoly_poly_supp_exists_lem_4 hO hx (c l i)
    refine ⟨mul_mem (mul_mem h1.1 (he l)) (core_arithmetic_eq_lem_15176 i), ?_⟩
    rw [core_arithmetic_ne_zero_lem_250 hO (mul_mem h1.1 (he l)) (core_arithmetic_eq_lem_15176 i), core_arithmetic_ne_zero_lem_250 hO h1.1 (he l), h1.2]
  have artin_galois_le_lem_3434 : ∀ l, (∑ i, aeval x (c l i) * e l * v i) ∈ O.1 ∧
      value_2 O (∑ i, aeval x (c l i) * e l * v i) =
        ∑ i, (c l i).eval (value_2 O x) * value_2 O (e l) * value_2 O (v i) := by
    intro l
    obtain ⟨h1, h2⟩ := sum_eq_lem_2572 hO univ _ fun i _ => (h_abs_hyp_36 l i).1
    exact ⟨h1, by rw [h2]; exact Finset.sum_congr rfl fun i _ => (h_abs_hyp_36 l i).2⟩
  obtain ⟨-, h2⟩ := sum_eq_lem_2572 hO univ _ fun l _ => (artin_galois_le_lem_3434 l).1
  rw [h2]
  exact Finset.sum_congr rfl fun l _ => (artin_galois_le_lem_3434 l).2
end Values

section IsPolynomialRingsEqPred136
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem log_height_le_lem_88 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem artin_galois_le_lem_3560 {x : F} {H : ℝ} (hx : x = 0 ∨ x = 1) (hH : 0 ≤ H) :
    ht x ≤ H := by
  rcases hx with rfl | rfl <;> simpa [ht, Height.logHeight₁_zero, Height.logHeight₁_one] using hH

theorem artin_galois_prop_lem_2054 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : CoreArithmeticNs42 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : CoreArithmeticNs42 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_34548, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_hyp_16512.trans hg,
    fun i j => (h_step_hyp_34548 i j).trans hH, fun j => (hBc j).trans hH, he⟩

theorem artin_galois_exists_lem_984 {t y : K} {g : ℕ} {H : ℝ} (hg : 1 ≤ g) (hH : 0 ≤ H) : CoreArithmeticNs42 F t y g H t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp [hg]
  · apply artin_galois_le_lem_3560 _ hH
    rw [coeff_C]
    split_ifs
    · rw [coeff_X]
      split_ifs <;> simp
    · simp
  · apply artin_galois_le_lem_3560 _ hH
    rw [coeff_one]
    split_ifs <;> simp

theorem artin_galois_prop_lem_1296 {t y : K} {g : ℕ} {H : ℝ} (matrix_linear_exists_lem_1318 : t ≠ 0) {n : ℕ} (hn : n ≤ g)
    (hH : 0 ≤ H) : CoreArithmeticNs42 F t y g H (t ^ n)⁻¹ := by
  refine ⟨1, X ^ n, pow_ne_zero _ X_ne_zero, ⟨by simp, fun i => ?_⟩, by simpa using hn,
    fun i j => ?_, fun j => ?_, by simp [matrix_linear_exists_lem_1318]⟩
  · rw [coeff_one]
    split_ifs <;> simp
  · apply artin_galois_le_lem_3560 _ hH
    rw [coeff_one]
    split_ifs
    · rw [coeff_one]
      split_ifs <;> simp
    · simp
  · apply artin_galois_le_lem_3560 _ hH
    rw [coeff_X_pow]
    split_ifs <;> simp
end IsPolynomialRingsEqPred136

section Point
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem combinatorics_graph_le_lem_2556 (𝓑 : CombinatoricsGraphNs10 F K) {O : points_2 F K} (hO : IsArtinGaloisExistsPred262 O)
    (w : AbsoluteValue F ℝ) {ν : ℝ} (hν : 1 ≤ ν) {n G₃ : ℕ} {x r : K} (hx : x ∈ O.1)
    (hxw : w (value_2 O x) ≤ 1) (hr : r ∈ O.1) (hr0 : value_2 O r ≠ 0) (e : Fin (𝓑.m + 1) → K)
    (he : ∀ l, e l ∈ O.1 ∧ IsInfPlaceFinPlaceLePred w G₃ (value_2 O (e l)) (ν ^ G₃)) (gen v : Option (Fin (𝓑.m + 1)) → K)
    (hgen : ∀ i, gen i ∈ O.1 ∧ 𝓑.D (gen i) ∈ O.1 ∧ IsInfPlaceFinPlaceLePred w G₃ (value_2 O (gen i)) (ν ^ G₃))
    (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ O.1 ∧ w (value_2 O (v i)) = w (value_2 O r) * w (value_2 O (𝓑.D (gen i))))
    (hpos : ∃ i, value_2 O (𝓑.D (gen i)) ≠ 0) (coeff_ne_zero_of_val_lem : ∀ i, 𝓑.D (gen i) ≠ 0 → value_2 O (gen i) ≠ 0)
    (h_eq_hyp_2826 : ∀ a, 𝓑.s a ∈ O.1) (h_det_mem_hyp_6 : ∀ a b, 𝓑.detMatrixDef a b ∈ O.1)
    (hs : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν) ∧
        r * 𝓑.s a = ∑ l, ∑ i, aeval x (c l i) * e l * v i)
    (hW : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
        Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν) ∧
        r ^ 3 * 𝓑.detMatrixDef a b = ∑ l, ∑ i, aeval x (c l i) * e l * artinGaloisDef_1380 v i) :
    ∃ i, 𝓑.D (gen i) ≠ 0 ∧
      (∀ a, IsInfPlaceFinPlaceLePred w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((n + 1) * G₃ * 1)) * G₃) (value_2 O (𝓑.s a))
        (ν ^ (1 + G₃ + G₃) * w (value_2 O (𝓑.D (gen i) / gen i)))) ∧
      (ν = 1 → IsNonarchimedean w → ∃ u, (u = gen i ∨ u = gen i + 1) ∧ w (value_2 O u) = 1 ∧
        𝓑.D u = 𝓑.D (gen i) ∧ ∀ a b, w (value_2 O (𝓑.s a)) ≤ w (value_2 O (𝓑.D u)) ∧
          w (value_2 O (𝓑.detMatrixDef a b)) ≤ w (value_2 O (𝓑.D u)) ^ 3) := by
  classical
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image univ (fun i => w (value_2 O (𝓑.D (gen i)))) univ_nonempty
  obtain ⟨i₁, hi₁⟩ := hpos
  have hM : 0 < w (value_2 O (𝓑.D (gen i₀))) := lt_of_lt_of_le (w.pos hi₁) (hmax i₁ (mem_univ _))
  have hD0 : 𝓑.D (gen i₀) ≠ 0 := by
    intro h
    rw [h, schemes_curves_iff_lem_130 hO, map_zero] at hM
    exact lt_irrefl _ hM
  have hg0 := coeff_ne_zero_of_val_lem i₀ hD0
  have hrw : 0 < w (value_2 O r) := w.pos hr0
  have h_eq_hyp_2232 : ∀ i, w (value_2 O (v i)) ≤ w (value_2 O r) * w (value_2 O (𝓑.D (gen i₀))) := fun i => by
    rw [(core_arithmetic_eq_lem_15176 i).2]
    exact mul_le_mul_of_nonneg_left (hmax i (mem_univ _)) hrw.le
  have h_lt_hyp_468 : (0 : ℝ) ≤ ν := zero_le_one.trans hν
  have sumDef_264 : ∀ a, IsInfPlaceFinPlaceLePred w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((n + 1) * G₃ * 1))) (value_2 O (𝓑.s a))
      (ν * ν ^ G₃ * w (value_2 O (𝓑.D (gen i₀)))) := by
    intro a
    obtain ⟨c, hc, heq⟩ := hs a
    have h2 := card_sum_prop_of_coeff_nat_deg_lem w c (fun l => value_2 O (e l)) (fun i => value_2 O (v i)) hxw hν hc
      (fun l => (he l).2) h_eq_hyp_2232 (by positivity)
    rw [← sum_eq_lem_522 hO hx c e v (fun l => (he l).1) (fun i => (core_arithmetic_eq_lem_15176 i).1), ← heq,
      core_arithmetic_ne_zero_lem_250 hO hr (h_eq_hyp_2826 a), Fintype.card_option, Fintype.card_fin] at h2
    exact artin_galois_prop_lem_2334 w hr0 h2 (by ring)
  refine ⟨i₀, hD0, fun a => ?_, fun h1 hw => ?_⟩
  · have := artin_galois_prop_lem_2738 w (sumDef_264 a) (hgen i₀).2.2 hg0 (by positivity)
    rw [← core_arithmetic_eq_lem_24068 hO (hgen i₀).2.1 (hgen i₀).1 hg0] at this
    have hp : ν ^ (1 + G₃ + G₃) = ν * ν ^ G₃ * ν ^ G₃ := by ring
    rw [hp]
    exact this
  · subst h1
    have h_step_hyp_46626 : w (value_2 O (gen i₀)) ≤ 1 := by simpa using (hgen i₀).2.2.2 hw
    have h_step_hyp_15798 : ∀ a, w (value_2 O (𝓑.s a)) ≤ w (value_2 O (𝓑.D (gen i₀))) := fun a => by
      simpa using (sumDef_264 a).2 hw
    have hwr : ∀ a b, w (value_2 O (𝓑.detMatrixDef a b)) ≤ w (value_2 O (𝓑.D (gen i₀))) ^ 3 := by
      intro a b
      obtain ⟨c, hc, heq⟩ := hW a b
      have hX : 0 ≤ w (value_2 O r) * w (value_2 O (𝓑.D (gen i₀))) := by positivity
      have matrix_linear_mem_lem_1702 : ∀ i, artinGaloisDef_1380 v i ∈ O.1 ∧
          w (value_2 O (artinGaloisDef_1380 v i)) ≤ (w (value_2 O r) * w (value_2 O (𝓑.D (gen i₀)))) ^ 3 := by
        intro i
        have matrix_linear_le_lem_662 := mul_mem (core_arithmetic_eq_lem_15176 i.1).1 (core_arithmetic_eq_lem_15176 i.2.1).1
        refine ⟨mul_mem matrix_linear_le_lem_662 (core_arithmetic_eq_lem_15176 i.2.2).1, ?_⟩
        simp only [artinGaloisDef_1380]
        rw [core_arithmetic_ne_zero_lem_250 hO matrix_linear_le_lem_662 (core_arithmetic_eq_lem_15176 i.2.2).1, core_arithmetic_ne_zero_lem_250 hO (core_arithmetic_eq_lem_15176 i.1).1 (core_arithmetic_eq_lem_15176 i.2.1).1, map_mul,
          map_mul, pow_three, ← mul_assoc]
        exact mul_le_mul (mul_le_mul (h_eq_hyp_2232 _) (h_eq_hyp_2232 _) (w.nonneg _) hX) (h_eq_hyp_2232 _) (w.nonneg _)
          (mul_nonneg hX hX)
      have h2 := card_sum_prop_of_coeff_nat_deg_lem w c (fun l => value_2 O (e l))
        (fun i => value_2 O (artinGaloisDef_1380 v i)) hxw le_rfl hc (fun l => (he l).2)
        (fun i => (matrix_linear_mem_lem_1702 i).2) (by positivity)
      rw [← sum_eq_lem_522 hO hx c e _ (fun l => (he l).1) (fun i => (matrix_linear_mem_lem_1702 i).1), ← heq,
        core_arithmetic_ne_zero_lem_250 hO (pow_mem hr 3) (h_det_mem_hyp_6 a b), core_arithmetic_eq_lem_20810 hO hr] at h2
      exact (artin_galois_prop_lem_2334 w (pow_ne_zero 3 hr0) h2 (B := w (value_2 O (𝓑.D (gen i₀))) ^ 3)
        (by rw [map_pow]; ring)).2 hw
    rcases eq_or_lt_of_le h_step_hyp_46626 with h | h
    · exact ⟨gen i₀, .inl rfl, h, rfl, fun a b => ⟨h_step_hyp_15798 a, hwr a b⟩⟩
    · have hD1 : 𝓑.D (gen i₀ + 1) = 𝓑.D (gen i₀) := by
        rw [map_add, Derivation.map_one_eq_zero, add_zero]
      refine ⟨gen i₀ + 1, .inr rfl, ?_, hD1, fun a b => ?_⟩
      · rw [schemes_curves_eq_lem_556 hO (hgen i₀).1 (one_mem _), schemes_curves_eq_lem_3934 hO]
        exact artin_galois_eq_lem_6104 w hw h
      · rw [hD1]
        exact ⟨h_step_hyp_15798 a, hwr a b⟩
end Point

end Corollaries.Curves.ArtinGaloisBoundsNs
