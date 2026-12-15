import Proofs.ArtinGalois.ArtinGaloisNs304MatrixLinearNs232

noncomputable section

namespace Arithmetic2.ArtinGaloisNs304

open Classical Arithmetic2.CoreArithmeticNs2070 Polynomial IntermediateField Module

namespace ArtinGaloisNs496

def mk (a : ℝ) (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (a, -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def E (x : Γ) (s : ℝ) : ℝ := matrixLinearDef_900 x + IsPolynomialRingsIffPred48 x * s

lemma artin_galois_ne_zero_lem_2 (a : ℝ) (n : ℤ) : mk a n ≠ 0 := WithZero.coe_ne_zero

lemma artin_galois_eq_lem_9110 (a : ℝ) (n : ℤ) : matrixLinearDef_900 (mk a n) = a := by
  simp [matrixLinearDef_900, mk]

lemma artin_galois_ne_zero_lem_282 (a : ℝ) (n : ℤ) : IsPolynomialRingsIffPred48 (mk a n) = n := by
  simp [IsPolynomialRingsIffPred48, mk]

lemma artin_galois_eq_lem_10274 {x : Γ} (hx : x ≠ 0) : x = mk (matrixLinearDef_900 x) (IsPolynomialRingsIffPred48 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, mk, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  congr 1

lemma artin_galois_eq_lem_122 (a b : ℝ) (n m : ℤ) : mk a n * mk b m = mk (a + b) (n + m) := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [neg_add]
  rfl

lemma artin_galois_iff_lem_20 {a b : ℝ} {n m : ℤ} : mk a n ≤ mk b m ↔ a < b ∨ (a = b ∧ m ≤ n) := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex,
    neg_le_neg_iff]

lemma artin_galois_iff_lem_6 {a b : ℝ} {n m : ℤ} : mk a n < mk b m ↔ a < b ∨ (a = b ∧ m < n) := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex,
    neg_lt_neg_iff]

lemma artin_galois_ne_zero_lem_10 : (1 : Γ) = mk 0 0 := by
  simp [mk]; rfl


lemma artin_galois_le_lem_1172 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y := by
  rw [artin_galois_eq_lem_10274 hx, artin_galois_eq_lem_10274 hy, artin_galois_eq_lem_122, artin_galois_eq_lem_9110, artin_galois_eq_lem_9110, artin_galois_eq_lem_9110]

lemma artin_galois_ne_zero_lem_252 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  rw [artin_galois_eq_lem_10274 hx, artin_galois_eq_lem_10274 hy, artin_galois_eq_lem_122, artin_galois_ne_zero_lem_282, artin_galois_ne_zero_lem_282, artin_galois_ne_zero_lem_282]

lemma artin_galois_eq_lem_7408 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (s : ℝ) : E (x * y) s = E x s + E y s := by
  simp only [E, artin_galois_le_lem_1172 hx hy, artin_galois_ne_zero_lem_252 hx hy]; push_cast; ring

lemma artin_galois_ne_zero_lem_100 (a : ℝ) (n : ℤ) : (mk a n)⁻¹ = mk (-a) (-n) := by
  rw [inv_eq_of_mul_eq_one_right]; rw [artin_galois_eq_lem_122, artin_galois_ne_zero_lem_10]; simp

lemma artin_galois_iff_lem_460 {x : Γ} (hx : x ≠ 0) (s : ℝ) : E x⁻¹ s = - E x s := by
  rw [artin_galois_eq_lem_10274 hx, artin_galois_ne_zero_lem_100]; simp only [E, artin_galois_eq_lem_9110, artin_galois_ne_zero_lem_282]; push_cast; ring

lemma log_iff_lem_14 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) : x ≤ y ↔ matrixLinearDef_900 x ≤ matrixLinearDef_900 y := by
  rw [artin_galois_eq_lem_10274 hx, artin_galois_eq_lem_10274 hy, artin_galois_iff_lem_20, artin_galois_eq_lem_9110, artin_galois_eq_lem_9110, h]
  constructor
  · rintro (h | ⟨h, -⟩) <;> linarith
  · intro h'; rcases h'.lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_rfl⟩

lemma artin_galois_iff_lem_324 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) : x < y ↔ matrixLinearDef_900 x < matrixLinearDef_900 y := by
  rw [← not_le, ← not_le, log_iff_lem_14 hy hx h.symm]

lemma artin_galois_iff_lem_308 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) : x = y ↔ matrixLinearDef_900 x = matrixLinearDef_900 y := by
  constructor
  · rintro rfl; rfl
  · intro h'; rw [artin_galois_eq_lem_10274 hx, artin_galois_eq_lem_10274 hy, h, h']

lemma artin_galois_eventually_lem_70 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x < y) :
    ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Iio 0), E x s < E y s := by
  rw [artin_galois_eq_lem_10274 hx, artin_galois_eq_lem_10274 hy, artin_galois_iff_lem_6] at h
  rcases h with h | ⟨h1, h2⟩
  · have hc : Filter.Tendsto (fun s : ℝ => (matrixLinearDef_900 y - matrixLinearDef_900 x) + ((IsPolynomialRingsIffPred48 y : ℝ) - IsPolynomialRingsIffPred48 x) * s)
        (nhds 0) (nhds ((matrixLinearDef_900 y - matrixLinearDef_900 x) + ((IsPolynomialRingsIffPred48 y : ℝ) - IsPolynomialRingsIffPred48 x) * 0)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0)
    have := hc.eventually_const_lt
      (show (0 : ℝ) < matrixLinearDef_900 y - matrixLinearDef_900 x + ((IsPolynomialRingsIffPred48 y : ℝ) - IsPolynomialRingsIffPred48 x) * 0 by simp; linarith)
    filter_upwards [nhdsWithin_le_nhds this] with s hs
    simp only [E]; linarith
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
    simp only [E, h1]
    have : ((IsPolynomialRingsIffPred48 x : ℝ) - IsPolynomialRingsIffPred48 y) * s < 0 :=
      mul_neg_of_pos_of_neg (by exact_mod_cast sub_pos.mpr h2) hs
    nlinarith

lemma log_le_lem_40 {x : Γ} (hx : x ≠ 0) : matrixLinearDef_900 x⁻¹ = - matrixLinearDef_900 x := by
  rw [artin_galois_eq_lem_10274 hx, artin_galois_ne_zero_lem_100, artin_galois_eq_lem_9110, artin_galois_eq_lem_9110]

lemma polynomial_rings_eq_lem_1778 {x : Γ} (hx : x ≠ 0) : IsPolynomialRingsIffPred48 x⁻¹ = - IsPolynomialRingsIffPred48 x := by
  rw [artin_galois_eq_lem_10274 hx, artin_galois_ne_zero_lem_100, artin_galois_ne_zero_lem_282, artin_galois_ne_zero_lem_282]

lemma abs_ne_zero_lem_230 {x : Γ} (hx : x ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (x ^ n) = n * IsPolynomialRingsIffPred48 x := by
  induction n with
  | zero => rw [pow_zero, artin_galois_ne_zero_lem_10, artin_galois_ne_zero_lem_282]; simp
  | succ n ih => rw [pow_succ, artin_galois_ne_zero_lem_252 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

def Val {p : ℕ} [Fact p.Prime] (γ : Γ) : Prop :=
  ∃ t : PadicAlgCl p, t ≠ 0 ∧ matrixLinearDef_900 γ = Real.log ‖t‖

section
variable {p : ℕ} [Fact p.Prime]

lemma log_norm_eq_lem {t : PadicAlgCl p} (ht : t ≠ 0) : Val (p := p) (mk (Real.log ‖t‖) 0) :=
  ⟨t, ht, artin_galois_eq_lem_9110 _ _⟩

lemma tensor_liouville_eq_zero_lem_2 : Val (p := p) 1 := ⟨1, one_ne_zero, by rw [artin_galois_ne_zero_lem_10, artin_galois_eq_lem_9110]; simp⟩

lemma artin_galois_mem_lem_24 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : Val (p := p) x) (h2 : Val (p := p) y) :
    Val (p := p) (x * y) := by
  obtain ⟨t, ht, e⟩ := h1
  obtain ⟨t', ht', e'⟩ := h2
  refine ⟨t * t', mul_ne_zero ht ht', ?_⟩
  rw [artin_galois_le_lem_1172 hx hy, e, e', norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr ht) (norm_ne_zero_iff.mpr ht')]

lemma abs_ne_zero_lem {x : Γ} (hx : x ≠ 0) (h1 : Val (p := p) x) : Val (p := p) x⁻¹ := by
  obtain ⟨t, ht, e⟩ := h1
  exact ⟨t⁻¹, inv_ne_zero ht, by rw [log_le_lem_40 hx, e, norm_inv, Real.log_inv]⟩

lemma artin_galois_eq_zero_lem_8 {x : Γ} (hx : x ≠ 0) (h1 : Val (p := p) x) (n : ℕ) : Val (p := p) (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact tensor_liouville_eq_zero_lem_2
  | succ n ih => rw [pow_succ]; exact artin_galois_mem_lem_24 (pow_ne_zero _ hx) hx ih h1

lemma artin_galois_prop_lem_1236 (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → Γ) (h : ∀ n ∈ s, Val (p := p) (f n)) :
    Val (p := p) (s.sup f) := by
  obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_sup s hs f
  rw [e]; exact h i hi

end

section
variable {p : ℕ} [Fact p.Prime]

lemma prime_norm_lt_lem_2 : 0 < ‖(p : PadicAlgCl p)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

lemma val_norm_lt_lem : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [one_div, NNReal.coe_inv, NNReal.coe_natCast]
  exact inv_lt_one_of_one_lt₀ h1

lemma norm_lt_lem_24 (r : ℝ) (hr : r < 1) :
    ∃ σ : PadicAlgCl p, r < ‖σ‖ ∧ ‖σ‖ < 1 := by
  rcases le_or_gt r 0 with h0 | h0
  · exact ⟨p, lt_of_le_of_lt h0 prime_norm_lt_lem_2, val_norm_lt_lem⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (prime_norm_lt_lem_2 (p := p)) hr
  have val_fld_4070 : N ≠ 0 := by
    rintro rfl; simp at hN; linarith [val_norm_lt_lem (p := p)]
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero val_fld_4070)
  have hn : ‖σ‖ ^ N = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hσ]
  refine ⟨σ, ?_, ?_⟩
  · by_contra h
    rw [not_lt] at h
    have := pow_le_pow_left₀ (norm_nonneg σ) h N
    linarith
  · by_contra h
    rw [not_lt] at h
    have := one_le_pow₀ (n := N) h
    linarith [val_norm_lt_lem (p := p)]

variable (p) in
def FilteredRingGrading : Filter (PadicAlgCl p) := Filter.comap (fun σ => ‖σ‖) (nhdsWithin 1 (Set.Iio 1))

instance : (FilteredRingGrading p).NeBot := by
  refine Filter.comap_neBot fun t ht => ?_
  obtain ⟨r, hr, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  obtain ⟨σ, h1, h2⟩ := norm_lt_lem_24 (p := p) r hr
  exact ⟨σ, hsub ⟨h1, h2⟩⟩

lemma tendsto_log_norm_eventually_lem {c : PadicAlgCl p} (hc : ‖c‖ < 1) : ∀ᶠ σ in FilteredRingGrading p, ‖c‖ < ‖σ‖ ∧ ‖σ‖ < 1 :=
  Filter.Eventually.comap (Ioo_mem_nhdsLT hc) _

lemma tendsto_log_le_lem_10 : Filter.Tendsto (fun σ : PadicAlgCl p => Real.log ‖σ‖) (FilteredRingGrading p)
    (nhdsWithin 0 (Set.Iio 0)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h := (Real.continuousAt_log one_ne_zero).tendsto
    rw [Real.log_one] at h
    exact h.comp (Filter.tendsto_comap.mono_right nhdsWithin_le_nhds)
  · filter_upwards [tendsto_log_norm_eventually_lem (c := (0 : PadicAlgCl p)) (by simp)] with σ hσ
    simp only [norm_zero] at hσ
    exact Real.log_neg hσ.1 hσ.2

lemma poly_iff_lem_26 (P : PadicAlgCl p → Prop) (h : ∀ᶠ σ in FilteredRingGrading p, P σ) :
    ∃ r < 1, ∀ σ, r < ‖σ‖ → ‖σ‖ < 1 → P σ := by
  obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.mp h
  obtain ⟨r, hr, h_step_hyp_7400⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  exact ⟨r, hr, fun σ h1 h2 => hsub (h_step_hyp_7400 ⟨h1, h2⟩)⟩

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}

local notation "ι" => algebraMap (PadicAlgCl p) F

def sum_mem_of_ideal_lem_10 (b : Bool) (c σ : PadicAlgCl p) : PadicAlgCl p := if b then σ else c / σ

def lin_indep_exists_lem (H : CoreArithmeticNs228 D z c) (b : Bool) (σ : PadicAlgCl p) : Valuation F Γ := H.v 0 (sum_mem_of_ideal_lem_10 b c σ)

def convexMeasureDef_636 (b : Bool) (c : PadicAlgCl p) : Γ := if b then mk 0 1 else mk (Real.log ‖c‖) (-1)

lemma artin_galois_prop_of_norm_lem_14 {b : Bool} (hb : b = false → c ≠ 0) {σ : PadicAlgCl p} (h1 : ‖c‖ < ‖σ‖)
    (h2 : ‖σ‖ < 1) : ConvexMeasureNs1540 c 0 (sum_mem_of_ideal_lem_10 b c σ) := by
  have hσ : σ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg c) h1)
  refine ⟨Or.inr rfl, ?_, ?_, ?_⟩
  · cases b
    · exact div_ne_zero (hb rfl) hσ
    · exact hσ
  · cases b
    · simp only [sum_mem_of_ideal_lem_10, Bool.false_eq_true, ite_false, norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hσ)).mpr h1
    · exact h2
  · cases b
    · have hc : 0 < ‖c‖ := norm_pos_iff.mpr (hb rfl)
      simp only [sum_mem_of_ideal_lem_10, Bool.false_eq_true, ite_false, norm_div, norm_zero]
      rw [lt_max_iff]; right
      rw [lt_div_iff₀ (norm_pos_iff.mpr hσ)]
      nlinarith
    · simp only [sum_mem_of_ideal_lem_10, ite_true, norm_zero]
      exact lt_max_of_lt_right h1

lemma log_norm_eq_lem_22 {b : Bool} (hb : b = false → c ≠ 0) {σ : PadicAlgCl p} (h1 : ‖c‖ < ‖σ‖) :
    Real.log ‖sum_mem_of_ideal_lem_10 b c σ‖ = E (convexMeasureDef_636 b c) (Real.log ‖σ‖) := by
  have hσ : σ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg c) h1)
  cases b
  · simp only [sum_mem_of_ideal_lem_10, convexMeasureDef_636, Bool.false_eq_true, ite_false, norm_div, E, artin_galois_eq_lem_9110, artin_galois_ne_zero_lem_282]
    rw [Real.log_div (norm_ne_zero_iff.mpr (hb rfl)) (norm_ne_zero_iff.mpr hσ)]
    push_cast; ring
  · simp [sum_mem_of_ideal_lem_10, convexMeasureDef_636, E, artin_galois_eq_lem_9110, artin_galois_ne_zero_lem_282]

lemma artin_galois_eq_lem_7872 (H : CoreArithmeticNs228 D z c) {ρ : PadicAlgCl p} (hA : ConvexMeasureNs1540 c 0 ρ) : H.v 0 ρ z = H.v 0 ρ (ι ρ) := by
  have h := H.matrix_linear_dvd_of_ideal_prime_lem 0 ρ hA X
  simp only [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_zero,
    sub_zero] at h
  have hρ : H.v 0 ρ (ι ρ) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hA.2.1)
  rw [map_div₀, div_eq_one_iff_eq hρ] at h
  exact h

lemma supp_coeff_eq_lem_20 (H : CoreArithmeticNs228 D z c) {ρ : PadicAlgCl p} (hA : ConvexMeasureNs1540 c 0 ρ) (P : (PadicAlgCl p)[X]) :
    H.v 0 ρ (aeval z P) = P.support.sup fun n => H.v 0 ρ (ι (P.coeff n) * z ^ n) := by
  have hρ : ρ ≠ 0 := hA.2.1
  have h_le_hyp_10960 : (ι ρ) ≠ 0 := (_root_.map_ne_zero _).mpr hρ
  have h := H.matrix_linear_dvd_of_ideal_prime_lem 0 ρ hA (P.comp (C ρ * X))
  have e1 : aeval ((z - ι 0) / ι ρ) (P.comp (C ρ * X)) = aeval z P := by
    rw [aeval_comp]; congr 1
    simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    field_simp
  have e2 : (P.comp (C ρ * X)).support = P.support := by
    ext n; simp [Polynomial.mem_support_iff, comp_C_mul_X_coeff, hρ]
  rw [e1, e2] at h
  rw [h]
  refine Finset.sup_congr rfl fun n _ => ?_
  rw [comp_C_mul_X_coeff, map_mul, map_mul, map_pow, map_mul, map_pow, map_pow, artin_galois_eq_lem_7872 H hA]

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : CoreArithmeticNs228 D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

variable (b) in
def MatrixLinearStruct96 (g : F) (γ : Γ) : Prop :=
  g ≠ 0 ∧ γ ≠ 0 ∧ ∀ᶠ σ in FilteredRingGrading p, matrixLinearDef_900 (lin_indep_exists_lem H b σ g) = E γ (Real.log ‖σ‖)

include H hb in
lemma convex_measure_eventually_lem_62 : ∀ᶠ σ in FilteredRingGrading p, ConvexMeasureNs1540 c 0 (sum_mem_of_ideal_lem_10 b c σ) ∧ ‖c‖ < ‖σ‖ := by
  filter_upwards [tendsto_log_norm_eventually_lem H.thin] with σ hσ
  exact ⟨artin_galois_prop_of_norm_lem_14 hb hσ.1 hσ.2, hσ.1⟩

lemma artin_galois_ne_zero_lem_56 {σ : PadicAlgCl p} {g : F} (hg : g ≠ 0) : lin_indep_exists_lem H b σ g ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr hg

lemma artin_galois_eventually_lem_42 (σ : PadicAlgCl p) (g : F) : IsPolynomialRingsIffPred48 (lin_indep_exists_lem H b σ g) = 0 := H.real _ _ g

lemma artin_galois_eventually_lem_36 {g h : F} {γ γ' : Γ} (hg : MatrixLinearStruct96 H b g γ) (hh : MatrixLinearStruct96 H b h γ')
    (hlt : γ < γ') : ∀ᶠ σ in FilteredRingGrading p, lin_indep_exists_lem H b σ g < lin_indep_exists_lem H b σ h := by
  filter_upwards [hg.2.2, hh.2.2, tendsto_log_le_lem_10.eventually (artin_galois_eventually_lem_70 hg.2.1 hh.2.1 hlt)]
    with σ h1 h2 h3
  rw [artin_galois_iff_lem_324 (artin_galois_ne_zero_lem_56 H hg.1) (artin_galois_ne_zero_lem_56 H hh.1) (by rw [artin_galois_eventually_lem_42, artin_galois_eventually_lem_42]), h1, h2]
  exact h3

lemma artin_galois_eventually_lem_40 {g h : F} {γ : Γ} (hg : MatrixLinearStruct96 H b g γ) (hh : MatrixLinearStruct96 H b h γ) :
    ∀ᶠ σ in FilteredRingGrading p, lin_indep_exists_lem H b σ g = lin_indep_exists_lem H b σ h := by
  filter_upwards [hg.2.2, hh.2.2] with σ h1 h2
  rw [artin_galois_iff_lem_308 (artin_galois_ne_zero_lem_56 H hg.1) (artin_galois_ne_zero_lem_56 H hh.1) (by rw [artin_galois_eventually_lem_42, artin_galois_eventually_lem_42]), h1, h2]

lemma artin_galois_eventually_lem_104 {g h : F} {γ γ' : Γ} (hg : MatrixLinearStruct96 H b g γ) (hh : MatrixLinearStruct96 H b h γ')
    (hle : γ ≤ γ') : ∀ᶠ σ in FilteredRingGrading p, lin_indep_exists_lem H b σ g ≤ lin_indep_exists_lem H b σ h := by
  rcases hle.lt_or_eq with hlt | rfl
  · exact (artin_galois_eventually_lem_36 H hg hh hlt).mono fun _ h => h.le
  · exact (artin_galois_eventually_lem_40 H hg hh).mono fun _ h => h.le

lemma artin_galois_eq_lem_7802 {g : F} {γ γ' : Γ} (h1 : MatrixLinearStruct96 H b g γ) (h2 : MatrixLinearStruct96 H b g γ') :
    γ = γ' := by
  rcases lt_trichotomy γ γ' with h | h | h
  · obtain ⟨σ, hσ⟩ := (artin_galois_eventually_lem_36 H h1 h2 h).exists; exact absurd hσ (lt_irrefl _)
  · exact h
  · obtain ⟨σ, hσ⟩ := (artin_galois_eventually_lem_36 H h2 h1 h).exists; exact absurd hσ (lt_irrefl _)

lemma log_norm_prop_lem {t : PadicAlgCl p} (ht : t ≠ 0) :
    MatrixLinearStruct96 H b (ι t) (mk (Real.log ‖t‖) 0) := by
  refine ⟨(_root_.map_ne_zero _).mpr ht, artin_galois_ne_zero_lem_2 _ _, Filter.Eventually.of_forall fun σ => ?_⟩
  simp only [lin_indep_exists_lem, H.norm, E, artin_galois_eq_lem_9110, artin_galois_ne_zero_lem_282]; simp

include hb in
lemma log_norm_eventually_lem : MatrixLinearStruct96 H b z (convexMeasureDef_636 b c) := by
  have key : ∀ᶠ σ in FilteredRingGrading p, matrixLinearDef_900 (lin_indep_exists_lem H b σ z) = E (convexMeasureDef_636 b c) (Real.log ‖σ‖) := by
    filter_upwards [convex_measure_eventually_lem_62 H hb] with σ hσ
    simp only [lin_indep_exists_lem]; rw [artin_galois_eq_lem_7872 H hσ.1, H.norm, log_norm_eq_lem_22 hb hσ.2]
  refine ⟨?_, by unfold convexMeasureDef_636; split <;> exact artin_galois_ne_zero_lem_2 _ _, key⟩
  rintro rfl
  obtain ⟨σ, hσ⟩ := (convex_measure_eventually_lem_62 H hb).exists
  have := artin_galois_eq_lem_7872 H hσ.1
  rw [map_zero] at this
  exact (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hσ.1.2.1) this.symm

lemma artin_galois_prop_lem_1038 {g h : F} {γ γ' : Γ} (hg : MatrixLinearStruct96 H b g γ) (hh : MatrixLinearStruct96 H b h γ') :
    MatrixLinearStruct96 H b (g * h) (γ * γ') := by
  refine ⟨mul_ne_zero hg.1 hh.1, mul_ne_zero hg.2.1 hh.2.1, ?_⟩
  filter_upwards [hg.2.2, hh.2.2] with σ h1 h2
  rw [map_mul, artin_galois_le_lem_1172 (artin_galois_ne_zero_lem_56 H hg.1) (artin_galois_ne_zero_lem_56 H hh.1), h1, h2, artin_galois_eq_lem_7408 hg.2.1 hh.2.1]

lemma artin_galois_eq_lem_6594 {g : F} {γ : Γ} (hg : MatrixLinearStruct96 H b g γ) : MatrixLinearStruct96 H b g⁻¹ γ⁻¹ := by
  refine ⟨inv_ne_zero hg.1, inv_ne_zero hg.2.1, ?_⟩
  filter_upwards [hg.2.2] with σ h1
  rw [map_inv₀, log_le_lem_40 (artin_galois_ne_zero_lem_56 H hg.1), h1, artin_galois_iff_lem_460 hg.2.1]

lemma artin_galois_eq_lem_2972 : MatrixLinearStruct96 H b 1 1 := by
  refine ⟨one_ne_zero, one_ne_zero, Filter.Eventually.of_forall fun σ => ?_⟩
  rw [map_one, artin_galois_ne_zero_lem_10]; simp [E, artin_galois_eq_lem_9110, artin_galois_ne_zero_lem_282]

lemma abs_eventually_lem_48 {g : F} {γ : Γ} (hg : MatrixLinearStruct96 H b g γ) (n : ℕ) : MatrixLinearStruct96 H b (g ^ n) (γ ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact artin_galois_eq_lem_2972 H
  | succ n ih => simp only [pow_succ]; exact artin_galois_prop_lem_1038 H ih hg

lemma artin_galois_prop_lem_1232 {x : F} (s : Finset ℕ) (hs : s.Nonempty) (y : ℕ → F) (γ : ℕ → Γ)
    (hy : ∀ n ∈ s, MatrixLinearStruct96 H b (y n) (γ n))
    (hx : ∀ᶠ σ in FilteredRingGrading p, lin_indep_exists_lem H b σ x = s.sup fun n => lin_indep_exists_lem H b σ (y n)) :
    MatrixLinearStruct96 H b x (s.sup γ) := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s γ hs
  have hsup : s.sup γ = γ m := le_antisymm (Finset.sup_le hmax) (Finset.le_sup hm)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ σ in FilteredRingGrading p, ∀ n ∈ s, lin_indep_exists_lem H b σ (y n) ≤ lin_indep_exists_lem H b σ (y m) :=
    (Filter.eventually_all_finset s).mpr fun n hn =>
      artin_galois_eventually_lem_104 H (hy n hn) (hy m hm) (hmax n hn)
  have hxm : ∀ᶠ σ in FilteredRingGrading p, lin_indep_exists_lem H b σ x = lin_indep_exists_lem H b σ (y m) := by
    filter_upwards [hx, matrix_linear_eq_of_mvpoly_poly_lem_12] with σ h1 h2
    rw [h1]
    exact le_antisymm (Finset.sup_le h2) (Finset.le_sup (f := fun n => lin_indep_exists_lem H b σ (y n)) hm)
  rw [hsup]
  refine ⟨?_, (hy m hm).2.1, ?_⟩
  · rintro rfl
    obtain ⟨σ, hσ⟩ := hxm.exists
    rw [map_zero] at hσ
    exact artin_galois_ne_zero_lem_56 H (hy m hm).1 hσ.symm
  · filter_upwards [hxm, (hy m hm).2.2] with σ h1 h2
    rw [h1, h2]

lemma artin_galois_ne_zero_lem_878 (hb : b = false → c ≠ 0) : Val (p := p) (convexMeasureDef_636 b c) := by
  cases b
  · exact ⟨c, hb rfl, by simp [convexMeasureDef_636, artin_galois_eq_lem_9110]⟩
  · exact ⟨1, one_ne_zero, by simp [convexMeasureDef_636, artin_galois_eq_lem_9110]⟩

lemma artin_galois_ne_zero_lem_162 : convexMeasureDef_636 b c ≠ 0 := by unfold convexMeasureDef_636; split <;> exact artin_galois_ne_zero_lem_2 _ _

def logSuppCoeffDef (b : Bool) (c : PadicAlgCl p) (P : (PadicAlgCl p)[X]) : Γ :=
  P.support.sup fun n => mk (Real.log ‖P.coeff n‖) 0 * convexMeasureDef_636 b c ^ n

include hb in
lemma poly_supp_coeff_ne_zero_lem {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) : MatrixLinearStruct96 H b (aeval z P) (logSuppCoeffDef b c P) := by
  refine artin_galois_prop_lem_1232 H P.support (nonempty_support_iff.mpr hP) (fun n => ι (P.coeff n) * z ^ n) _
    (fun n hn => artin_galois_prop_lem_1038 H (log_norm_prop_lem H (Polynomial.mem_support_iff.mp hn))
      (abs_eventually_lem_48 H (log_norm_eventually_lem H hb) n)) ?_
  filter_upwards [convex_measure_eventually_lem_62 H hb] with σ hσ
  exact supp_coeff_eq_lem_20 H hσ.1 P

include hb in
lemma poly_supp_exists_lem {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) : Val (p := p) (logSuppCoeffDef b c P) :=
  artin_galois_prop_lem_1236 _ (nonempty_support_iff.mpr hP) _ fun n hn =>
    artin_galois_mem_lem_24 (artin_galois_ne_zero_lem_2 _ _) (pow_ne_zero _ artin_galois_ne_zero_lem_162)
      (log_norm_eq_lem (Polynomial.mem_support_iff.mp hn)) (artin_galois_eq_zero_lem_8 artin_galois_ne_zero_lem_162 (artin_galois_ne_zero_lem_878 hb) n)

include hb in
lemma artin_galois_exists_lem_884 {g : F} (hg : g ≠ 0) : ∃ γ, MatrixLinearStruct96 H b g γ ∧ Val (p := p) γ := by
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  obtain ⟨h_step_hyp_7516, h_le_hyp_11494⟩ := (convex_measure_eventually_lem_62 H hb).exists
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have := h1 0 _ h_le_hyp_11494.1
    rw [h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have := h1 0 _ h_le_hyp_11494.1
    rw [h0, mul_zero, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hP : P ≠ 0 := by rintro rfl; simp at hPz
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQz
  set u := g * aeval z Q / aeval z P with h_step_hyp_27284
  have hu0 : u ≠ 0 := div_ne_zero (mul_ne_zero hg hQz) hPz
  have hu : MatrixLinearStruct96 H b u 1 := by
    refine ⟨hu0, one_ne_zero, ?_⟩
    filter_upwards [convex_measure_eventually_lem_62 H hb] with σ hσ
    have h := h1 0 _ hσ.1
    have e : u = (u - 1) + 1 := by ring
    have h' : lin_indep_exists_lem H b σ u = 1 := by
      simp only [lin_indep_exists_lem]
      rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact h), map_one]
    rw [h', artin_galois_ne_zero_lem_10]; simp [E, artin_galois_eq_lem_9110, artin_galois_ne_zero_lem_282]
  have hg' : g = u * aeval z P * (aeval z Q)⁻¹ := by
    rw [h_step_hyp_27284]; field_simp
  refine ⟨1 * logSuppCoeffDef b c P * (logSuppCoeffDef b c Q)⁻¹, ?_, ?_⟩
  · rw [hg']
    exact artin_galois_prop_lem_1038 H (artin_galois_prop_lem_1038 H hu (poly_supp_coeff_ne_zero_lem H hb hP)) (artin_galois_eq_lem_6594 H (poly_supp_coeff_ne_zero_lem H hb hQ))
  · have hP0 := (poly_supp_coeff_ne_zero_lem H hb hP).2.1
    have h_ne_zero_hyp_604 := (poly_supp_coeff_ne_zero_lem H hb hQ).2.1
    exact artin_galois_mem_lem_24 (mul_ne_zero one_ne_zero hP0) (inv_ne_zero h_ne_zero_hyp_604)
      (artin_galois_mem_lem_24 one_ne_zero hP0 tensor_liouville_eq_zero_lem_2 (poly_supp_exists_lem hb hP)) (abs_ne_zero_lem h_ne_zero_hyp_604 (poly_supp_exists_lem hb hQ))

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : CoreArithmeticNs228 D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

variable (b) in
def matrixLinearDef (g : F) : Γ := if h : ∃ γ, MatrixLinearStruct96 H b g γ then h.choose else 0

include hb in
lemma artin_galois_exists_lem_568 {g : F} (hg : g ≠ 0) : MatrixLinearStruct96 H b g (matrixLinearDef H b g) := by
  have h : ∃ γ, MatrixLinearStruct96 H b g γ := let ⟨γ, h, _⟩ := artin_galois_exists_lem_884 H hb hg; ⟨γ, h⟩
  simp only [matrixLinearDef, h, dite_true]; exact h.choose_spec

lemma zmod_eq_lem_756 : matrixLinearDef H b 0 = 0 := by
  have : ¬ ∃ γ, MatrixLinearStruct96 H b 0 γ := fun ⟨_, h⟩ => h.1 rfl
  simp only [matrixLinearDef, this, dite_false]

include hb in
lemma artin_galois_eventually_lem_66 {g : F} {γ : Γ} (h : MatrixLinearStruct96 H b g γ) : matrixLinearDef H b g = γ :=
  artin_galois_eq_lem_7802 H (artin_galois_exists_lem_568 H hb h.1) h

include hb in
lemma artin_galois_le_lem_1292 {x y : F} (h : ∀ᶠ σ in FilteredRingGrading p, lin_indep_exists_lem H b σ x ≤ lin_indep_exists_lem H b σ y) :
    matrixLinearDef H b x ≤ matrixLinearDef H b y := by
  by_cases hx : x = 0
  · rw [hx, zmod_eq_lem_756]; exact zero_le
  by_cases hy : y = 0
  · subst hy
    obtain ⟨σ, hσ⟩ := h.exists
    rw [map_zero, le_zero_iff] at hσ
    exact absurd hσ (artin_galois_ne_zero_lem_56 H hx)
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, h1, h2⟩ := (h.and (artin_galois_eventually_lem_36 H (artin_galois_exists_lem_568 H hb hy) (artin_galois_exists_lem_568 H hb hx) hc)).exists
  exact absurd h1 (not_le.mpr h2)

include hb in
lemma artin_galois_lt_lem_464 {x y : F} (h : ∀ᶠ σ in FilteredRingGrading p, lin_indep_exists_lem H b σ x < lin_indep_exists_lem H b σ y) :
    matrixLinearDef H b x < matrixLinearDef H b y := by
  by_cases hy : y = 0
  · subst hy
    obtain ⟨σ, hσ⟩ := h.exists
    rw [map_zero] at hσ
    exact absurd hσ not_lt_zero
  by_cases hx : x = 0
  · rw [hx, zmod_eq_lem_756]; exact zero_lt_iff.mpr (artin_galois_exists_lem_568 H hb hy).2.1
  by_contra hc
  rw [not_lt] at hc
  obtain ⟨σ, h1, h2⟩ := (h.and (artin_galois_eventually_lem_104 H (artin_galois_exists_lem_568 H hb hy) (artin_galois_exists_lem_568 H hb hx) hc)).exists
  exact absurd h1 (not_lt.mpr h2)

include hb in
lemma artin_galois_eventually_lem_8 {x y : F} (h : matrixLinearDef H b x ≤ matrixLinearDef H b y) :
    ∀ᶠ σ in FilteredRingGrading p, lin_indep_exists_lem H b σ x ≤ lin_indep_exists_lem H b σ y := by
  by_cases hx : x = 0
  · subst hx; exact Filter.Eventually.of_forall fun σ => by rw [map_zero]; exact zero_le
  by_cases hy : y = 0
  · subst hy; rw [zmod_eq_lem_756, le_zero_iff] at h; exact absurd h (artin_galois_exists_lem_568 H hb hx).2.1
  exact artin_galois_eventually_lem_104 H (artin_galois_exists_lem_568 H hb hx) (artin_galois_exists_lem_568 H hb hy) h

variable (b) in
include hb in
def IsMvpolyPolyLtPred22 : Valuation F Γ where
  toFun := matrixLinearDef H b
  map_zero' := zmod_eq_lem_756 H
  map_one' := artin_galois_eventually_lem_66 H hb (artin_galois_eq_lem_2972 H)
  map_mul' g h := by
    by_cases hg : g = 0
    · simp [hg, zmod_eq_lem_756]
    by_cases hh : h = 0
    · simp [hh, zmod_eq_lem_756]
    exact artin_galois_eventually_lem_66 H hb (artin_galois_prop_lem_1038 H (artin_galois_exists_lem_568 H hb hg) (artin_galois_exists_lem_568 H hb hh))
  map_add_le_max' g h := by
    rcases le_total (matrixLinearDef H b g) (matrixLinearDef H b h) with hgh | hgh
    · refine le_trans (artin_galois_le_lem_1292 H hb ?_) (le_max_right _ _)
      filter_upwards [artin_galois_eventually_lem_8 H hb hgh] with σ hσ
      exact le_trans (Valuation.map_add _ _ _) (max_le hσ le_rfl)
    · refine le_trans (artin_galois_le_lem_1292 H hb ?_) (le_max_left _ _)
      filter_upwards [artin_galois_eventually_lem_8 H hb hgh] with σ hσ
      exact le_trans (Valuation.map_add _ _ _) (max_le le_rfl hσ)

lemma log_norm_ne_zero_lem_4 (g : F) : IsMvpolyPolyLtPred22 H b hb g = matrixLinearDef H b g := rfl

lemma log_norm_eq_lem_30 {t : PadicAlgCl p} (ht : t ≠ 0) : IsMvpolyPolyLtPred22 H b hb (ι t) = mk (Real.log ‖t‖) 0 :=
  artin_galois_eventually_lem_66 H hb (log_norm_prop_lem H ht)

lemma supp_coeff_ne_zero_lem : IsMvpolyPolyLtPred22 H b hb z = convexMeasureDef_636 b c := artin_galois_eventually_lem_66 H hb (log_norm_eventually_lem H hb)

lemma supp_coeff_eq_lem_12 {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) :
    IsMvpolyPolyLtPred22 H b hb (aeval z P) = P.support.sup fun n => IsMvpolyPolyLtPred22 H b hb (ι (P.coeff n)) * IsMvpolyPolyLtPred22 H b hb z ^ n := by
  rw [log_norm_ne_zero_lem_4, artin_galois_eventually_lem_66 H hb (poly_supp_coeff_ne_zero_lem H hb hP), logSuppCoeffDef]
  refine Finset.sup_congr rfl fun n hn => ?_
  rw [log_norm_eq_lem_30 H hb (Polynomial.mem_support_iff.mp hn), supp_coeff_ne_zero_lem]

lemma artin_galois_exists_lem_696 : IsPolynomialRingsIffPred48 (convexMeasureDef_636 b c) ≠ 0 := by
  unfold convexMeasureDef_636; split <;> simp [artin_galois_ne_zero_lem_282]

lemma artin_galois_exists_lem_594 {P Q : (PadicAlgCl p)[X]} (hQ : Q ≠ 0)
    (hle : IsMvpolyPolyLtPred22 H b hb (aeval z P) ≤ IsMvpolyPolyLtPred22 H b hb (aeval z Q)) :
    ∃ t, IsMvpolyPolyLtPred22 H b hb (aeval z P - ι t * aeval z Q) < IsMvpolyPolyLtPred22 H b hb (aeval z Q) := by
  set W := IsMvpolyPolyLtPred22 H b hb with hW
  have h_eq_hyp_1146 : W (aeval z Q) ≠ 0 := by
    rw [hW, log_norm_ne_zero_lem_4, artin_galois_eventually_lem_66 H hb (poly_supp_coeff_ne_zero_lem H hb hQ)]; exact (poly_supp_coeff_ne_zero_lem H hb hQ).2.1
  rcases hle.lt_or_eq with hlt | heq
  · exact ⟨0, by simpa using hlt⟩
  have hz : W z ≠ 0 := by rw [hW, supp_coeff_ne_zero_lem]; exact artin_galois_ne_zero_lem_162
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Q.support
    (fun n => W (ι (Q.coeff n)) * W z ^ n) (nonempty_support_iff.mpr hQ)
  have h_step_hyp_55480 : W (aeval z Q) = W (ι (Q.coeff j)) * W z ^ j := by
    rw [hW, supp_coeff_eq_lem_12 H hb hQ]
    exact le_antisymm (Finset.sup_le hmax)
      (Finset.le_sup (f := fun n => W (ι (Q.coeff n)) * W z ^ n) hj)
  have supp_tot_deg_le_of_mvpoly_poly_lem_4 : ∀ R : (PadicAlgCl p)[X], ∀ n,
      W (ι (R.coeff n)) * W z ^ n ≤ W (aeval z R) := by
    intro R n
    by_cases hn : R.coeff n = 0
    · rw [hn, map_zero, map_zero, zero_mul]; exact zero_le
    have hR : R ≠ 0 := by rintro rfl; simp at hn
    rw [hW, supp_coeff_eq_lem_12 H hb hR]
    exact Finset.le_sup (f := fun n => W (ι (R.coeff n)) * W z ^ n)
      (Polynomial.mem_support_iff.mpr hn)
  have h_le_hyp_13556 : Q.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hpos : ∀ n : ℕ, 0 < W z ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero _ hz)
  have matrix_linear_eq_lem_12664 : 0 < W (ι (Q.coeff j)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr h_le_hyp_13556))
  set t := P.coeff j / Q.coeff j with h_step_hyp_29808
  have ht : W (ι t) ≤ 1 := by
    have h1 := supp_tot_deg_le_of_mvpoly_poly_lem_4 P j
    rw [heq, h_step_hyp_55480, mul_le_mul_iff_left₀ (hpos j)] at h1
    have e : ι (P.coeff j) = ι t * ι (Q.coeff j) := by
      rw [← map_mul, h_step_hyp_29808, div_mul_cancel₀ _ h_le_hyp_13556]
    rw [e, map_mul] at h1
    have h2 : W (ι t) * W (ι (Q.coeff j)) ≤ 1 * W (ι (Q.coeff j)) := by rwa [one_mul]
    exact (mul_le_mul_iff_left₀ matrix_linear_eq_lem_12664).mp h2
  set R := P - C t * Q with h_step_hyp_48382
  have h_norm_le_hyp_36 : aeval z R = aeval z P - ι t * aeval z Q := by
    simp [h_step_hyp_48382, map_sub, map_mul, aeval_C]
  refine ⟨t, ?_⟩
  rw [← h_norm_le_hyp_36]
  by_cases h_step_hyp_14068 : R = 0
  · rw [h_step_hyp_14068, map_zero, map_zero]; exact zero_lt_iff.mpr h_eq_hyp_1146
  have h_abs_hyp_36 : ∀ n ∈ R.support, W (ι (R.coeff n)) * W z ^ n < W (aeval z Q) := by
    intro n hn
    have hn' : R.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
    have h_step_hyp_40776 : ι (R.coeff n) = ι (P.coeff n) - ι t * ι (Q.coeff n) := by
      rw [h_step_hyp_48382, coeff_sub, coeff_C_mul, map_sub, map_mul]
    have hnj : n ≠ j := by
      rintro rfl; apply hn'
      rw [h_step_hyp_48382, coeff_sub, coeff_C_mul, h_step_hyp_29808, div_mul_cancel₀ _ h_le_hyp_13556, sub_self]
    have hA : W (ι (P.coeff n)) * W z ^ n ≤ W (aeval z Q) := heq ▸ supp_tot_deg_le_of_mvpoly_poly_lem_4 P n
    have hB : W (ι t * ι (Q.coeff n)) * W z ^ n ≤ W (aeval z Q) := by
      rw [map_mul, mul_assoc]; exact le_trans (mul_le_of_le_one_left' ht) (supp_tot_deg_le_of_mvpoly_poly_lem_4 Q n)
    have hle' : W (ι (R.coeff n)) * W z ^ n ≤ W (aeval z Q) := by
      rw [h_step_hyp_40776]
      rcases le_total (W (ι (P.coeff n))) (W (ι t * ι (Q.coeff n))) with h | h
      · exact le_trans ((mul_le_mul_iff_left₀ (hpos n)).mpr
          (le_trans (Valuation.map_sub _ _ _) (max_le h le_rfl))) hB
      · exact le_trans ((mul_le_mul_iff_left₀ (hpos n)).mpr
          (le_trans (Valuation.map_sub _ _ _) (max_le le_rfl h))) hA
    refine lt_of_le_of_ne hle' fun h => hnj ?_
    have hc0 : W (ι (R.coeff n)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hn')
    have matrix_linear_eq_lem_1488 := congrArg IsPolynomialRingsIffPred48 h
    rw [h_step_hyp_55480, artin_galois_ne_zero_lem_252 hc0 (pow_ne_zero _ hz), artin_galois_ne_zero_lem_252 matrix_linear_eq_lem_12664.ne' (pow_ne_zero _ hz),
      abs_ne_zero_lem_230 hz, abs_ne_zero_lem_230 hz, hW, log_norm_eq_lem_30 H hb hn', log_norm_eq_lem_30 H hb h_le_hyp_13556, artin_galois_ne_zero_lem_282, artin_galois_ne_zero_lem_282,
      supp_coeff_ne_zero_lem] at matrix_linear_eq_lem_1488
    have := artin_galois_exists_lem_696 (b := b) (c := c)
    simp only [zero_add] at matrix_linear_eq_lem_1488
    exact_mod_cast mul_right_cancel₀ this matrix_linear_eq_lem_1488
  obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup R.support (nonempty_support_iff.mpr h_step_hyp_14068)
    (fun n => W (ι (R.coeff n)) * W z ^ n)
  rw [hW, supp_coeff_eq_lem_12 H hb h_step_hyp_14068, ← hW, e]
  exact h_abs_hyp_36 m hm

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : CoreArithmeticNs228 D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

lemma artin_galois_le_lem_1628 {x y : F} (h : ∀ᶠ σ in FilteredRingGrading p, lin_indep_exists_lem H b σ x ≤ lin_indep_exists_lem H b σ y) :
    IsMvpolyPolyLtPred22 H b hb x ≤ IsMvpolyPolyLtPred22 H b hb y := artin_galois_le_lem_1292 H hb h

lemma artin_galois_eventually_lem_28 {x y : F} (h : IsMvpolyPolyLtPred22 H b hb x ≤ IsMvpolyPolyLtPred22 H b hb y) :
    ∀ᶠ σ in FilteredRingGrading p, lin_indep_exists_lem H b σ x ≤ lin_indep_exists_lem H b σ y := artin_galois_eventually_lem_8 H hb h

lemma InjValStruct2 (g : F) (hg1 : IsMvpolyPolyLtPred22 H b hb g ≤ 1) : ∃ t, IsMvpolyPolyLtPred22 H b hb (g - ι t) < 1 := by
  set W := IsMvpolyPolyLtPred22 H b hb with hW
  by_cases hg : g = 0
  · exact ⟨0, by rw [hg, map_zero, sub_zero, map_zero]; exact zero_lt_one' Γ⟩
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  obtain ⟨h_step_hyp_7516, h_le_hyp_11494⟩ := (convex_measure_eventually_lem_62 H hb).exists
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have := h1 0 _ h_le_hyp_11494.1
    rw [h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have := h1 0 _ h_le_hyp_11494.1
    rw [h0, mul_zero, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQz
  set u := g * aeval z Q / aeval z P with h_step_hyp_27284
  have hu1 : W (u - 1) < 1 := by
    have := artin_galois_lt_lem_464 H hb (x := u - 1) (y := 1)
      (by filter_upwards [convex_measure_eventually_lem_62 H hb] with σ hσ; rw [map_one]; exact h1 0 _ hσ.1)
    exact lt_of_lt_of_eq this (artin_galois_eventually_lem_66 H hb (artin_galois_eq_lem_2972 H))
  have hu : W u = 1 := by
    have e : u = (u - 1) + 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [map_one]), map_one]
  have hg' : g = u * (aeval z P / aeval z Q) := by rw [h_step_hyp_27284]; field_simp
  have hPQ : W (aeval z P / aeval z Q) ≤ 1 := by rwa [hg', map_mul, hu, one_mul] at hg1
  have h_eq_hyp_1146 : 0 < W (aeval z Q) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hQz)
  have hle : W (aeval z P) ≤ W (aeval z Q) := by
    rw [map_div₀] at hPQ
    have := (mul_le_mul_iff_left₀ h_eq_hyp_1146).mpr hPQ
    rwa [div_mul_cancel₀ _ h_eq_hyp_1146.ne', one_mul] at this
  obtain ⟨t, ht⟩ := artin_galois_exists_lem_594 H hb hQ hle
  refine ⟨t, ?_⟩
  have e : g - ι t = (u - 1) * (aeval z P / aeval z Q) +
      (aeval z P - ι t * aeval z Q) * (aeval z Q)⁻¹ := by
    rw [hg']; field_simp; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hPQ) hu1
  · rw [map_mul, map_inv₀, mul_inv_lt_iff₀ h_eq_hyp_1146, one_mul]; exact ht

end

end ArtinGaloisNs496


theorem ArtinGaloisNs496 : ConvexMeasureStruct48 := by
  intro p _ F _ _ D l z c H b hb
  refine ⟨ArtinGaloisNs496.IsMvpolyPolyLtPred22 H.toCoreArithmeticNs228 b hb, ⟨hb, ?_⟩, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨r, hr, hP⟩ := ArtinGaloisNs496.poly_iff_lem_26 _
      ((ArtinGaloisNs496.artin_galois_exists_lem_568 H.toCoreArithmeticNs228 hb hg).2.2.and (ArtinGaloisNs496.convex_measure_eventually_lem_62 H.toCoreArithmeticNs228 hb))
    refine ⟨r, hr, fun ρ hA h_exp_norm_lt_hyp => ?_⟩
    have h_norm_le_hyp_98 : ‖c‖ < ‖ρ‖ := by
      have := hA.2.2.2; rwa [norm_zero, max_eq_right (norm_nonneg ρ)] at this
    have h_lt_hyp_894 : ρ ≠ 0 := hA.2.1
    have hσ1 : ‖if b then ρ else c / ρ‖ < 1 := by
      cases b
      · simp only [Bool.false_eq_true, ite_false, norm_div]
        exact (div_lt_one (norm_pos_iff.mpr h_lt_hyp_894)).mpr h_norm_le_hyp_98
      · exact hA.2.2.1
    have e : ArtinGaloisNs496.sum_mem_of_ideal_lem_10 b c (if b then ρ else c / ρ) = ρ := by
      cases b
      · simp [ArtinGaloisNs496.sum_mem_of_ideal_lem_10, div_div_cancel₀ (hb rfl)]
      · simp [ArtinGaloisNs496.sum_mem_of_ideal_lem_10]
    have h := (hP _ h_exp_norm_lt_hyp hσ1).1
    simp only [ArtinGaloisNs496.lin_indep_exists_lem, e] at h
    rw [h]; rfl
  · have hap : ∀ᶠ σ in ArtinGaloisNs496.FilteredRingGrading p,
        ConvexMeasureNs14 p (ArtinGaloisNs496.lin_indep_exists_lem H.toCoreArithmeticNs228 b σ) (H.δ 0) := by
      filter_upwards [ArtinGaloisNs496.convex_measure_eventually_lem_62 H.toCoreArithmeticNs228 hb] with σ hσ
      exact H.ap 0 _ hσ.1
    refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
    · rcases le_total (ArtinGaloisNs496.IsMvpolyPolyLtPred22 H.toCoreArithmeticNs228 b hb g) (ArtinGaloisNs496.IsMvpolyPolyLtPred22 H.toCoreArithmeticNs228 b hb h)
        with hgh | hgh
      · rw [max_eq_right hgh, ← map_mul]
        refine ArtinGaloisNs496.artin_galois_le_lem_1628 H.toCoreArithmeticNs228 hb ?_
        filter_upwards [hap, ArtinGaloisNs496.artin_galois_eventually_lem_28 H.toCoreArithmeticNs228 hb hgh] with σ hA hσ
        have := hA.add g h
        rwa [max_eq_right hσ, ← map_mul] at this
      · rw [max_eq_left hgh, ← map_mul]
        refine ArtinGaloisNs496.artin_galois_le_lem_1628 H.toCoreArithmeticNs228 hb ?_
        filter_upwards [hap, ArtinGaloisNs496.artin_galois_eventually_lem_28 H.toCoreArithmeticNs228 hb hgh] with σ hA hσ
        have := hA.add g h
        rwa [max_eq_left hσ, ← map_mul] at this
    · rw [← map_mul, ← map_mul]
      refine ArtinGaloisNs496.artin_galois_le_lem_1628 H.toCoreArithmeticNs228 hb ?_
      filter_upwards [hap] with σ hA
      have := hA.mul g h
      rwa [← map_mul, ← map_mul] at this
    · rw [← map_mul]
      refine ArtinGaloisNs496.artin_galois_le_lem_1628 H.toCoreArithmeticNs228 hb ?_
      filter_upwards [hap] with σ hA
      have := hA.prime
      rwa [← map_mul] at this
  · intro g
    by_cases hg : g = 0
    · refine ⟨0, ?_, by simp [hg]⟩
      rw [hg, map_zero]; simp [matrixLinearDef_900]
    · obtain ⟨γ, hγ, t, ht, e⟩ := ArtinGaloisNs496.artin_galois_exists_lem_884 H.toCoreArithmeticNs228 hb hg
      refine ⟨t, ?_, by simp [ht, hg]⟩
      rw [ArtinGaloisNs496.log_norm_ne_zero_lem_4, ArtinGaloisNs496.artin_galois_eventually_lem_66 H.toCoreArithmeticNs228 hb hγ, e]
  · exact fun g hg => ArtinGaloisNs496.InjValStruct2 H.toCoreArithmeticNs228 hb g hg

end Arithmetic2.ArtinGaloisNs304
