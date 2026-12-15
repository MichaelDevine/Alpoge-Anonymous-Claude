import Proofs.CoreArithmetic.LevelSevenCoreArithmeticNs2976

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304
open Classical

namespace PolynomialRingsNs630

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

lemma artin_galois_eq_lem_10274 (x : Γ) (hx : x ≠ 0) : x = mk (matrixLinearDef_900 x) (-IsPolynomialRingsIffPred48 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp [mk, matrixLinearDef_900, IsPolynomialRingsIffPred48]

lemma artin_galois_iff_lem_486 (r r' : ℝ) (n n' : ℤ) : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

lemma artin_galois_eq_lem_122 (r r' : ℝ) (n n' : ℤ) : mk r n * mk r' n' = mk (r + r') (n + n') := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

lemma polynomial_rings_eq_zero_lem_2 : mk 0 0 = 1 := rfl

lemma schemes_curves_eq_of_matrix_lem (x : Γ) (hx : x ≠ 0) (h1 : matrixLinearDef_900 x = 0) (h2 : IsPolynomialRingsIffPred48 x = 0) : x = 1 := by
  rw [artin_galois_eq_lem_10274 x hx, h1, h2]; rfl

lemma core_arithmetic_le_lem_3400 {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (m : Γ) (ha : w (a ^ 2) ≤ m)
    (hb : w (b ^ 2) ≤ m) : w ((a + b) ^ 2) ≤ m := by
  rw [map_pow] at *
  rcases le_total (w a) (w b) with h | h
  · exact le_trans (pow_le_pow_left' (le_trans (w.map_add a b) (max_le h le_rfl)) 2) hb
  · exact le_trans (pow_le_pow_left' (le_trans (w.map_add a b) (max_le le_rfl h)) 2) ha

lemma combinatorics_graph_le_lem_3158 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h

structure SchemesCurvesNs116 (F : Type) where
  A : F
  B : F
  C : F

section
variable {F : Type} [Field F] (t : F)

def val (x : SchemesCurvesNs116 F) : F := x.A ^ 2 + t * x.B ^ 2 + 2 * x.C
def polynomial_rings_le_lem_4 (x y : SchemesCurvesNs116 F) : SchemesCurvesNs116 F := ⟨x.A * y.A + t * x.B * y.B, x.A * y.B + y.A * x.B,
  -(2 * (t * x.A * y.A * x.B * y.B)) + x.C * (y.A ^ 2 + t * y.B ^ 2) + y.C * (x.A ^ 2 + t * x.B ^ 2)
    + 2 * (x.C * y.C)⟩
def polynomial_rings_le_lem_990 (x y : SchemesCurvesNs116 F) : SchemesCurvesNs116 F := ⟨x.A + y.A, x.B + y.B, x.C + y.C - x.A * y.A - t * x.B * y.B⟩
def Le (w : Valuation F Γ) (x : SchemesCurvesNs116 F) (m : Γ) : Prop :=
  w (x.A ^ 2) ≤ m ∧ w (t * x.B ^ 2) ≤ m ∧ w x.C ≤ m

lemma artin_galois_mem_lem_24 (x y : SchemesCurvesNs116 F) : val t (polynomial_rings_le_lem_4 t x y) = val t x * val t y := by
  unfold val polynomial_rings_le_lem_4; ring
lemma artin_galois_mem_lem_22 (x y : SchemesCurvesNs116 F) : val t (polynomial_rings_le_lem_990 t x y) = val t x + val t y := by
  unfold val polynomial_rings_le_lem_990; ring

variable {t}

lemma polynomial_rings_le_lem_56 (w : Valuation F Γ) (a b : F) : w ((a * b) ^ 2) = w (a ^ 2) * w (b ^ 2) := by
  rw [mul_pow, map_mul]

lemma polynomial_rings_le_lem_622 (w : Valuation F Γ) (a b : F) (m : Γ) (ha : w (t * a ^ 2) ≤ m)
    (hb : w (t * b ^ 2) ≤ m) : w (t * (a + b) ^ 2) ≤ m := by
  rw [map_mul, map_pow] at *
  rcases le_total (w a) (w b) with h | h
  · exact le_trans (mul_le_mul_right
      (pow_le_pow_left' (le_trans (w.map_add a b) (max_le h le_rfl)) 2) _) hb
  · exact le_trans (mul_le_mul_right
      (pow_le_pow_left' (le_trans (w.map_add a b) (max_le le_rfl h)) 2) _) ha

lemma core_arithmetic_le_lem_110 (w : Valuation F Γ) (h2 : w 2 ≤ 1) (x y : SchemesCurvesNs116 F) (m n : Γ) (hx : Le t w x m)
    (hy : Le t w y n) : Le t w (polynomial_rings_le_lem_4 t x y) (m * n) := by
  obtain ⟨xa, coreArithmeticDef_2134, wittSubspaceDef_1026⟩ := hx
  obtain ⟨wittSubspaceDef_750, yb, absDef_186⟩ := hy
  have e1 : w ((x.A * y.A) ^ 2) ≤ m * n := by rw [polynomial_rings_le_lem_56]; exact mul_le_mul' xa wittSubspaceDef_750
  have e2 : w ((t * x.B * y.B) ^ 2) ≤ m * n := by
    have : (t * x.B * y.B) ^ 2 = (t * x.B ^ 2) * (t * y.B ^ 2) := by ring
    rw [this, map_mul]; exact mul_le_mul' coreArithmeticDef_2134 yb
  have matrix_linear_eq_lem_9940 : w (t * (x.A * y.B) ^ 2) ≤ m * n := by
    have : t * (x.A * y.B) ^ 2 = x.A ^ 2 * (t * y.B ^ 2) := by ring
    rw [this, map_mul]; exact mul_le_mul' xa yb
  have matrix_linear_eq_lem_662 : w (t * (y.A * x.B) ^ 2) ≤ m * n := by
    have : t * (y.A * x.B) ^ 2 = (t * x.B ^ 2) * y.A ^ 2 := by ring
    rw [this, map_mul]; exact mul_le_mul' coreArithmeticDef_2134 wittSubspaceDef_750
  have matrix_linear_eq_lem_8308 : w (t * x.A * y.A * x.B * y.B) ≤ m * n := by
    have h : w (t * x.A * y.A * x.B * y.B) ^ 2 ≤ (m * n) ^ 2 := by
      have : (t * x.A * y.A * x.B * y.B) ^ 2 =
          x.A ^ 2 * (t * x.B ^ 2) * (y.A ^ 2 * (t * y.B ^ 2)) := by
        ring
      rw [← map_pow, this, Valuation.map_mul w (x.A ^ 2 * (t * x.B ^ 2)),
        Valuation.map_mul w (x.A ^ 2),
        Valuation.map_mul w (y.A ^ 2), mul_pow, sq m, sq n]
      exact mul_le_mul' (mul_le_mul' xa coreArithmeticDef_2134) (mul_le_mul' wittSubspaceDef_750 yb)
    exact combinatorics_graph_le_lem_3158 h
  have two : ∀ e : F, w (2 * e) ≤ w e := fun e => by
    rw [map_mul]; exact mul_le_of_le_one_left' h2
  refine ⟨core_arithmetic_le_lem_3400 w _ _ _ e1 e2, polynomial_rings_le_lem_622 w _ _ _ matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662, ?_⟩
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [Valuation.map_neg]; exact le_trans (two _) matrix_linear_eq_lem_8308
  · rw [map_mul]; exact mul_le_mul' wittSubspaceDef_1026 (w.map_add_le wittSubspaceDef_750 yb)
  · rw [map_mul, mul_comm m n]; exact mul_le_mul' absDef_186 (w.map_add_le xa coreArithmeticDef_2134)
  · exact le_trans (two _) (by rw [map_mul]; exact mul_le_mul' wittSubspaceDef_1026 absDef_186)

lemma core_arithmetic_le_lem_86 (w : Valuation F Γ) (_h2 : w 2 ≤ 1) (x y : SchemesCurvesNs116 F) (m : Γ) (hx : Le t w x m)
    (hy : Le t w y m) : Le t w (polynomial_rings_le_lem_990 t x y) m := by
  obtain ⟨xa, coreArithmeticDef_2134, wittSubspaceDef_1026⟩ := hx
  obtain ⟨wittSubspaceDef_750, yb, absDef_186⟩ := hy
  refine ⟨core_arithmetic_le_lem_3400 w _ _ _ xa wittSubspaceDef_750, polynomial_rings_le_lem_622 w _ _ _ coreArithmeticDef_2134 yb, ?_⟩
  have hA : w (x.A * y.A) ≤ m := by
    have h : w (x.A * y.A) ^ 2 ≤ m ^ 2 := by
      rw [← map_pow, mul_pow, Valuation.map_mul w (x.A ^ 2), sq m]; exact mul_le_mul' xa wittSubspaceDef_750
    exact combinatorics_graph_le_lem_3158 h
  have hB : w (t * x.B * y.B) ≤ m := by
    have h : w (t * x.B * y.B) ^ 2 ≤ m ^ 2 := by
      have : (t * x.B * y.B) ^ 2 = (t * x.B ^ 2) * (t * y.B ^ 2) := by ring
      rw [← map_pow, this, Valuation.map_mul w (t * x.B ^ 2), sq m]; exact mul_le_mul' coreArithmeticDef_2134 yb
    exact combinatorics_graph_le_lem_3158 h
  show w (x.C + y.C - x.A * y.A - t * x.B * y.B) ≤ m
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine w.map_add_le (w.map_add_le (w.map_add_le wittSubspaceDef_1026 absDef_186) ?_) ?_
  · rw [Valuation.map_neg]; exact hA
  · rw [Valuation.map_neg]; exact hB

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : CoreArithmeticNs228 D z c)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

lemma log_norm_ne_zero_lem_8 (a ρ s : K) (hs : s ≠ 0) : H.v a ρ (ι s) = mk (Real.log ‖s‖) 0 := by
  have h0 : H.v a ρ (ι s) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).mpr hs
  rw [artin_galois_eq_lem_10274 _ h0, H.norm, H.real, neg_zero]

lemma polynomial_rings_ne_zero_of_norm_lem_4 (a ρ s s' : K) (h : ‖s‖ ≤ ‖s'‖) : H.v a ρ (ι s) ≤ H.v a ρ (ι s') := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]; exact zero_le
  have hs' : s' ≠ 0 := by
    intro h'; rw [h', norm_zero] at h; exact hs (norm_le_zero_iff.mp h)
  rw [log_norm_ne_zero_lem_8 H a ρ s hs, log_norm_ne_zero_lem_8 H a ρ s' hs', artin_galois_iff_lem_486]
  rcases (Real.log_le_log (norm_pos_iff.mpr hs) h).lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, le_rfl⟩

lemma polynomial_rings_ne_zero_of_norm_lem (a ρ s s' : K) (h : ‖s‖ < ‖s'‖) : H.v a ρ (ι s) < H.v a ρ (ι s') := by
  have hs' : s' ≠ 0 := by
    rintro rfl; rw [norm_zero] at h; exact absurd h (not_lt.mpr (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    have coeff_ne_zero_of_val_lem : H.v a ρ (ι s') ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap K F)).mpr hs')
    exact zero_lt_iff.mpr coeff_ne_zero_of_val_lem
  rw [log_norm_ne_zero_lem_8 H a ρ s hs, log_norm_ne_zero_lem_8 H a ρ s' hs']
  apply lt_of_not_ge
  rw [artin_galois_iff_lem_486]
  have := Real.log_lt_log (norm_pos_iff.mpr hs) h
  rintro (h1 | ⟨h1, -⟩) <;> linarith

lemma norm_le_lem_730 (a ρ s : K) (h : ‖s‖ ≤ 1) : H.v a ρ (ι s) ≤ 1 := by
  simpa using polynomial_rings_ne_zero_of_norm_lem_4 H a ρ s 1 (by simpa using h)

lemma norm_lt_lem_42 (a ρ s : K) (h : ‖s‖ < 1) : H.v a ρ (ι s) < 1 := by
  simpa using polynomial_rings_ne_zero_of_norm_lem H a ρ s 1 (by simpa using h)

lemma polynomial_rings_ne_zero_of_norm_lem_8 (a ρ s : K) (h : ‖s‖ = 1) : H.v a ρ (ι s) = 1 := by
  have hs : s ≠ 0 := by rintro rfl; simp at h
  rw [log_norm_ne_zero_lem_8 H a ρ s hs, h, Real.log_one, polynomial_rings_eq_zero_lem_2]

lemma polynomial_rings_eq_lem_5112 (a ρ : K) (hA : ConvexMeasureNs1540 c a ρ) : H.v a ρ ((z - ι a) / ι ρ) = 1 := by
  have := H.matrix_linear_dvd_of_ideal_prime_lem a ρ hA Polynomial.X
  rwa [Polynomial.aeval_X, Polynomial.support_X (R := PadicAlgCl p), Finset.sup_singleton,
    Polynomial.coeff_X_one,
    map_one, map_one] at this

lemma polynomial_rings_ne_zero_lem_68 (a ρ : K) (hA : ConvexMeasureNs1540 c a ρ) : H.v a ρ (z - ι a) = H.v a ρ (ι ρ) := by
  have hρ : (ι ρ) ≠ 0 := (map_ne_zero _).mpr hA.2.1
  rw [← mul_div_cancel₀ (z - ι a) hρ, map_mul, polynomial_rings_eq_lem_5112 H a ρ hA, mul_one]

lemma polynomial_rings_le_lem_938 (a ρ r : K) (hA : ConvexMeasureNs1540 c a ρ) :
    H.v a ρ (ι (a - r)) ≤ H.v a ρ (z - ι r) ∧ H.v a ρ (ι ρ) ≤ H.v a ρ (z - ι r) := by
  have hρ : (ι ρ) ≠ 0 := (map_ne_zero _).mpr hA.2.1
  set P : Polynomial K := Polynomial.C ρ * Polynomial.X + Polynomial.C (a - r) with h_step_hyp_50862
  have hP : Polynomial.aeval ((z - ι a) / ι ρ) P = z - ι r := by
    simp only [h_step_hyp_50862, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_sub]
    rw [mul_div_cancel₀ _ hρ]; ring
  have hg := H.matrix_linear_dvd_of_ideal_prime_lem a ρ hA P
  rw [hP] at hg
  have c0 : P.coeff 0 = a - r := by simp [h_step_hyp_50862]
  have c1 : P.coeff 1 = ρ := by simp [h_step_hyp_50862]
  constructor
  · by_cases h0 : a - r = 0
    · rw [h0, map_zero, map_zero]; exact zero_le
    have := Finset.le_sup (f := fun n => H.v a ρ (ι (P.coeff n)))
      ((Polynomial.mem_support_iff (p := P)).mpr (by rw [c0]; exact h0))
    rw [hg]; simp only [c0] at this; exact this
  · have := Finset.le_sup (f := fun n => H.v a ρ (ι (P.coeff n)))
      ((Polynomial.mem_support_iff (p := P)).mpr (by rw [c1]; exact hA.2.1))
    rw [hg]; simp only [c1] at this; exact this

lemma polynomial_rings_le_lem_1118 (b : K) (hb : ArtinGaloisNs846 c b) (s : K) (hs : s ≠ 0) : H.u b (ι s) = 1 :=
  schemes_curves_eq_of_matrix_lem _ (by rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).mpr hs)
    ((H.place b hb).1.1 _) ((H.place b hb).1.2 s)

lemma polynomial_rings_eq_zero_lem_262 (b : K) (hb : ArtinGaloisNs846 c b) (s : K) : H.u b (ι s) ≤ 1 := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]; exact zero_le
  · exact (polynomial_rings_le_lem_1118 H b hb s hs).le

lemma combinatorics_graph_eq_zero_lem_506 : IsPolynomialRingsIffPred48 (0 : Γ) = 0 := by simp [IsPolynomialRingsIffPred48]

lemma polynomial_rings_eq_lem_4248 (b : K) (hb : ArtinGaloisNs846 c b) : H.u b (z - ι b) = mk 0 (-1) := by
  have h1 := (H.place b hb).2
  have h0 : H.u b (z - ι b) ≠ 0 := by
    intro h; rw [h, combinatorics_graph_eq_zero_lem_506] at h1; exact absurd h1 (by norm_num)
  rw [artin_galois_eq_lem_10274 _ h0, (H.place b hb).1.1, h1]

lemma abs_le_lem_702 (b : K) (hb : ArtinGaloisNs846 c b) : H.u b (z - ι b) < 1 := by
  rw [polynomial_rings_eq_lem_4248 H b hb, ← polynomial_rings_eq_zero_lem_2]
  apply lt_of_not_ge
  rw [artin_galois_iff_lem_486]
  rintro (h | ⟨-, h⟩) <;> norm_num at h

lemma polynomial_rings_le_lem_1438 (b : K) (hb : ArtinGaloisNs846 c b) : H.u b z ≤ 1 := by
  have := (H.u b).map_add_le (abs_le_lem_702 H b hb).le (polynomial_rings_eq_zero_lem_262 H b hb b)
  rwa [sub_add_cancel] at this

lemma polynomial_rings_eq_lem_1410 (b : K) (hb : ArtinGaloisNs846 c b) (r : K) (hr : r ≠ b) : H.u b (z - ι r) = 1 := by
  have : z - ι r = (z - ι b) + ι (b - r) := by rw [map_sub]; ring
  rw [this, (H.u b).map_add_eq_of_lt_right, polynomial_rings_le_lem_1118 H b hb _ (sub_ne_zero.mpr hr.symm)]
  rw [polynomial_rings_le_lem_1118 H b hb _ (sub_ne_zero.mpr hr.symm)]
  exact abs_le_lem_702 H b hb

lemma polynomial_rings_ne_zero_lem_420 (b : K) (hb : ArtinGaloisNs846 c b) (B : F) (h : H.u b ((z - ι b) * B ^ 2) ≤ 1) : H.u b B ≤ 1 := by
  by_cases hB : B = 0
  · rw [hB, map_zero]; exact zero_le
  have h0 : H.u b B ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hB
  rw [map_mul, map_pow, polynomial_rings_eq_lem_4248 H b hb, artin_galois_eq_lem_10274 _ h0, (H.place b hb).1.1, sq, artin_galois_eq_lem_122, artin_galois_eq_lem_122,
    ← polynomial_rings_eq_zero_lem_2, artin_galois_iff_lem_486] at h
  rw [artin_galois_eq_lem_10274 _ h0, (H.place b hb).1.1, ← polynomial_rings_eq_zero_lem_2, artin_galois_iff_lem_486]
  rcases h with h | ⟨-, h⟩
  · norm_num at h
  · right; constructor
    · rfl
    · omega


lemma norm_le_lem_304 : ‖(2 : K)‖ ≤ 1 := by
  have := IsUltrametricDist.norm_natCast_le_one K 2
  simpa using this

lemma polynomial_rings_le_lem_84 (a ρ : K) : H.v a ρ 2 ≤ 1 := by
  have := norm_le_lem_730 H a ρ 2 norm_le_lem_304
  rwa [map_ofNat] at this

lemma polynomial_rings_le_lem_1488 (b : K) (hb : ArtinGaloisNs846 c b) : H.u b 2 ≤ 1 := by
  have := polynomial_rings_eq_zero_lem_262 H b hb 2
  rwa [map_ofNat] at this

def polynomialRingsDef_862 (h : F) : SchemesCurvesNs116 F := ⟨h, 0, 0⟩

lemma polynomial_rings_eq_lem_2646 (t h : F) : val t (polynomialRingsDef_862 h) = h ^ 2 := by simp [val, polynomialRingsDef_862]

lemma polynomial_rings_lt_lem_134 (t : F) (w : Valuation F Γ) (h : F) : Le t w (polynomialRingsDef_862 h) (w (h ^ 2)) := by
  refine ⟨le_rfl, ?_, ?_⟩ <;> simp [polynomialRingsDef_862]

def CoreArithmeticNs3170 (a : K) (schemes_curves_prop_lem_1272 : Set K) (y : F) : Prop := ∃ x : SchemesCurvesNs116 F, val (z - ι a) x = y ∧
  (∀ ρ, ConvexMeasureNs1540 c a ρ → Le (z - ι a) (H.v a ρ) x (H.v a ρ y)) ∧
  (ArtinGaloisNs846 c a → Le (z - ι a) (H.u a) x (H.u a y)) ∧
  ∀ b, ArtinGaloisNs846 c b → b ∉ schemes_curves_prop_lem_1272 → Le (z - ι a) (H.u b) x 1

lemma abelian_heights_prop_lem_482 (a : K) (schemes_curves_prop_lem_1272 h_step_hyp_35836 : Set K) (hb : schemes_curves_prop_lem_1272 ⊆ h_step_hyp_35836) (y : F) (h : CoreArithmeticNs3170 H a schemes_curves_prop_lem_1272 y) :
    CoreArithmeticNs3170 H a h_step_hyp_35836 y := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  exact ⟨x, h1, h2, h3, fun b hb1 hb2 => h4 b hb1 (fun h' => hb2 (hb h'))⟩

lemma artin_galois_eventually_lem_132 (a : K) (schemes_curves_prop_lem_1272 : Set K) (y y' : F) (h : CoreArithmeticNs3170 H a schemes_curves_prop_lem_1272 y) (h' : CoreArithmeticNs3170 H a schemes_curves_prop_lem_1272 y') :
    CoreArithmeticNs3170 H a schemes_curves_prop_lem_1272 (y * y') := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  obtain ⟨x', h_eq_hyp_8490, h2', h_eq_hyp_9622, h_eq_hyp_1048⟩ := h'
  refine ⟨polynomial_rings_le_lem_4 (z - ι a) x x', by rw [artin_galois_mem_lem_24, h1, h_eq_hyp_8490], fun ρ hρ => ?_, fun ha => ?_,
    fun b hb hb' => ?_⟩
  · rw [map_mul]; exact core_arithmetic_le_lem_110 _ (polynomial_rings_le_lem_84 H a ρ) _ _ _ _ (h2 ρ hρ) (h2' ρ hρ)
  · rw [map_mul]; exact core_arithmetic_le_lem_110 _ (polynomial_rings_le_lem_1488 H a ha) _ _ _ _ (h3 ha) (h_eq_hyp_9622 ha)
  · rw [← one_mul (1 : Γ)]; exact core_arithmetic_le_lem_110 _ (polynomial_rings_le_lem_1488 H b hb) _ _ _ _ (h4 b hb hb') (h_eq_hyp_1048 b hb hb')

lemma abelian_heights_le_lem_1082 (a : K) (schemes_curves_prop_lem_1272 : Set K) (h : F) (hh : ∀ b, ArtinGaloisNs846 c b → b ∉ schemes_curves_prop_lem_1272 → H.u b h ≤ 1) :
    CoreArithmeticNs3170 H a schemes_curves_prop_lem_1272 (h ^ 2) := by
  refine ⟨polynomialRingsDef_862 h, polynomial_rings_eq_lem_2646 _ _, fun ρ _ => polynomial_rings_lt_lem_134 _ _ _, fun _ => polynomial_rings_lt_lem_134 _ _ _,
    fun b hb hb' => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [polynomialRingsDef_862]; rw [map_pow]; exact pow_le_one' (hh b hb hb') 2
  · simp [polynomialRingsDef_862]
  · simp [polynomialRingsDef_862]

lemma artin_galois_eq_lem_9084 (a s : K) : CoreArithmeticNs3170 H a ∅ (ι s) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq s two_pos
  have : ι s = (ι r) ^ 2 := by rw [← map_pow, hr]
  rw [this]; exact abelian_heights_le_lem_1082 H a ∅ (ι r) (fun b hb _ => polynomial_rings_eq_zero_lem_262 H b hb r)

lemma poly_coeff_lt_lem (a : K) (schemes_curves_prop_lem_1272 : Set K) : CoreArithmeticNs3170 H a schemes_curves_prop_lem_1272 1 := by
  have := abelian_heights_le_lem_1082 H a schemes_curves_prop_lem_1272 1 (fun b _ _ => by rw [map_one])
  rwa [one_pow] at this

lemma polynomial_rings_eq_lem_604 (a r : K) : CoreArithmeticNs3170 H a ∅ (z - ι r) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a - r) two_pos
  refine ⟨⟨ι s, 1, 0⟩, ?_, ?_, ?_, ?_⟩
  · simp only [val]; rw [← map_pow, hs, map_sub]; ring
  · intro ρ hρ
    obtain ⟨h1, h2⟩ := polynomial_rings_le_lem_938 H a ρ r hρ
    refine ⟨?_, ?_, ?_⟩
    · show H.v a ρ ((ι s) ^ 2) ≤ _
      rw [← map_pow, hs]; exact h1
    · show H.v a ρ ((z - ι a) * 1 ^ 2) ≤ _
      rw [one_pow, mul_one, polynomial_rings_ne_zero_lem_68 H a ρ hρ]; exact h2
    · show H.v a ρ 0 ≤ _
      rw [map_zero]; exact zero_le
  · intro ha
    by_cases hra : r = a
    · subst hra
      refine ⟨?_, ?_, ?_⟩
      · show H.u r ((ι s) ^ 2) ≤ _
        rw [← map_pow, hs, sub_self, map_zero, map_zero]; exact zero_le
      · show H.u r ((z - ι r) * 1 ^ 2) ≤ _
        rw [one_pow, mul_one]
      · show H.u r 0 ≤ _
        rw [map_zero]; exact zero_le
    · rw [polynomial_rings_eq_lem_1410 H a ha r hra]
      refine ⟨?_, ?_, ?_⟩
      · show H.u a ((ι s) ^ 2) ≤ _
        rw [← map_pow]; exact polynomial_rings_eq_zero_lem_262 H a ha _
      · show H.u a ((z - ι a) * 1 ^ 2) ≤ _
        rw [one_pow, mul_one]; exact (abs_le_lem_702 H a ha).le
      · show H.u a 0 ≤ _
        rw [map_zero]; exact zero_le
  · intro b hb _
    refine ⟨?_, ?_, ?_⟩
    · show H.u b ((ι s) ^ 2) ≤ _
      rw [← map_pow]; exact polynomial_rings_eq_zero_lem_262 H b hb _
    · show H.u b ((z - ι a) * 1 ^ 2) ≤ _
      rw [one_pow, mul_one]; exact (H.u b).map_sub_le (polynomial_rings_le_lem_1438 H b hb) (polynomial_rings_eq_zero_lem_262 H b hb a)
    · show H.u b 0 ≤ _
      rw [map_zero]; exact zero_le

lemma artin_galois_prop_lem_1800 (a r : K) (hz : z - ι r ≠ 0) : CoreArithmeticNs3170 H a {r} (z - ι r)⁻¹ := by
  have := artin_galois_eventually_lem_132 H a {r} _ _ (abelian_heights_prop_lem_482 H a ∅ {r} (Set.empty_subset _) _ (polynomial_rings_eq_lem_604 H a r))
    (abelian_heights_le_lem_1082 H a {r} (z - ι r)⁻¹ (fun b hb h_step_hyp_47926 => by
      rw [map_inv₀, polynomial_rings_eq_lem_1410 H b hb r (fun h => h_step_hyp_47926 (by rw [h]; rfl)), inv_one]))
  rwa [sq, ← mul_assoc, mul_inv_cancel₀ hz, one_mul] at this

lemma polynomial_rings_prop_lem_1200 (a : K) (schemes_curves_prop_lem_1272 : Set K) (m : Multiset F) (hm : ∀ y ∈ m, CoreArithmeticNs3170 H a schemes_curves_prop_lem_1272 y) :
    CoreArithmeticNs3170 H a schemes_curves_prop_lem_1272 m.prod :=
  Multiset.prod_induction _ m (fun y y' h h' => artin_galois_eventually_lem_132 H a schemes_curves_prop_lem_1272 y y' h h') (poly_coeff_lt_lem H a schemes_curves_prop_lem_1272) hm

lemma polynomial_rings_eq_of_mvpoly_poly_lem_968 (P : Polynomial K) : Polynomial.aeval z P =
    ι P.leadingCoeff * (P.roots.map (fun r => z - ι r)).prod := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun r _ => ?_
  simp

lemma matrix_linear_iff_of_mvpoly_poly_lem_10 (a : K) (P : Polynomial K) : CoreArithmeticNs3170 H a ∅ (Polynomial.aeval z P) := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_968]
  refine artin_galois_eventually_lem_132 H a ∅ _ _ (artin_galois_eq_lem_9084 H a _) (polynomial_rings_prop_lem_1200 H a ∅ _ fun y hy => ?_)
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hy
  exact polynomial_rings_eq_lem_604 H a r

lemma poly_abs_mem_lem_6 (a : K) (Q : Polynomial K) (hz : ∀ r, z - ι r ≠ 0) :
    CoreArithmeticNs3170 H a {r | r ∈ Q.roots} (Polynomial.aeval z Q)⁻¹ := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_968, mul_inv, ← map_inv₀, ← Multiset.prod_map_inv]
  refine artin_galois_eventually_lem_132 H a _ _ _ (abelian_heights_prop_lem_482 H a ∅ _ (Set.empty_subset _) _ (artin_galois_eq_lem_9084 H a _))
    (polynomial_rings_prop_lem_1200 H a _ _ fun y hy => ?_)
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
  exact abelian_heights_prop_lem_482 H a {r} _ (by simpa using hr) _ (artin_galois_prop_lem_1800 H a r (hz r))

section
variable {w : Valuation F Γ}

lemma polynomial_rings_lt_lem_176 {a b a' b' : F} (ha : w a ≤ 1) (hb' : w b' ≤ 1) (h1 : w (a - a') < 1)
    (h2 : w (b - b') < 1) : w (a * b - a' * b') < 1 := by
  have : a * b - a' * b' = a * (b - b') + b' * (a - a') := by ring
  rw [this]
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_left ha _) (by rw [one_mul]; exact h2)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_left hb' _) (by rw [one_mul]; exact h1)

lemma polynomial_rings_eq_of_mvpoly_poly_lem_644 {a b : F} (ha : w a ≤ 1) (hb : w b ≤ 1) (h : w (a - b) < 1) (n : ℕ) :
    w (a ^ n - b ^ n) < 1 := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self, map_zero]; exact zero_lt_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact polynomial_rings_lt_lem_176 (by rw [map_pow]; exact pow_le_one' ha n) hb ih h

lemma prod_lt_lem_36 (X Y : Fin 3 → F) (hX : ∀ i, w (X i) ≤ 1) (hY : ∀ i, w (Y i) ≤ 1)
    (h : ∀ i, w (X i - Y i) < 1) (e : Fin 3 → ℕ) :
    w (∏ i, X i ^ e i - ∏ i, Y i ^ e i) < 1 := by
  simp only [Fin.prod_univ_three]
  have p1 : ∀ i, w (X i ^ e i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hX i) _
  have p2 : ∀ i, w (Y i ^ e i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hY i) _
  have d : ∀ i, w (X i ^ e i - Y i ^ e i) < 1 := fun i => polynomial_rings_eq_of_mvpoly_poly_lem_644 (hX i) (hY i) (h i) _
  refine polynomial_rings_lt_lem_176 (by rw [map_mul]; exact mul_le_one' (p1 0) (p1 1)) (p2 2) ?_ (d 2)
  exact polynomial_rings_lt_lem_176 (p1 0) (p2 1) (d 0) (d 1)

lemma sum_eq_lem_2100 {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (X : Fin 3 → F) (y : Fin 3 → K) (hX : ∀ i, w (X i) ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (h : ∀ i, w (X i - ι (y i)) < 1) (hw : ∀ s : K, ‖s‖ ≤ 1 → w (ι s) ≤ 1) :
    w (∑ j ∈ s, ι (cf j) * ∏ i, X i ^ e j i - ι (∑ j ∈ s, cf j * ∏ i, y i ^ e j i)) < 1 := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply w.map_sum_lt' zero_lt_one
  intro j _
  rw [map_mul, map_prod, ← mul_sub, map_mul]
  simp only [map_pow]
  refine lt_of_le_of_lt (mul_le_mul_left (hw _ (hc j)) _) ?_
  rw [one_mul]
  exact prod_lt_lem_36 X (fun i => ι (y i)) hX (fun i => hw _ (hy i)) h (e j)

lemma sum_prod_le_of_norm_lem {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (X : Fin 3 → F) (hX : ∀ i, w (X i) ≤ 1) (hw : ∀ s : K, ‖s‖ ≤ 1 → w (ι s) ≤ 1) :
    w (∑ j ∈ s, ι (cf j) * ∏ i, X i ^ e j i) ≤ 1 := by
  apply w.map_sum_le
  intro j _
  rw [map_mul, map_prod]
  exact mul_le_one' (hw _ (hc j)) (Finset.prod_le_one fun i _ => by
    rw [map_pow]; exact pow_le_one' (hX i) _)
end

lemma card_tot_deg_sum_le_lem_2 {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (y : Fin 3 → K) (hy : ∀ i, ‖y i‖ < 1) (hs : ∀ j ∈ s, ‖cf j‖ < 1 ∨ e j ≠ 0) :
    ‖∑ j ∈ s, cf j * ∏ i, y i ^ e j i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · simp
  obtain ⟨j, hj, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty coeff_ne_zero_of_val_lem
    (fun j => cf j * ∏ i, y i ^ e j i)
  refine lt_of_le_of_lt hle ?_
  rw [norm_mul, norm_prod]
  simp only [norm_pow]
  have h_val_hyp_138 : ∀ t : Finset (Fin 3), ∏ i ∈ t, ‖y i‖ ^ e j i ≤ 1 := fun t =>
    Finset.prod_le_one₀ (fun i _ => pow_nonneg (norm_nonneg _) _)
      (fun i _ => pow_le_one₀ (norm_nonneg _) (hy i).le)
  have hnn : ∀ t : Finset (Fin 3), 0 ≤ ∏ i ∈ t, ‖y i‖ ^ e j i := fun t =>
    Finset.prod_nonneg (fun i _ => pow_nonneg (norm_nonneg _) _)
  rcases hs j hj with h | h
  · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h (h_val_hyp_138 _)
  · obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := Function.ne_iff.mp h
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    refine mul_lt_one_of_nonneg_of_lt_one_right (hc j)
      (mul_nonneg (pow_nonneg (norm_nonneg _) _) (hnn _)) ?_
    exact mul_lt_one_of_nonneg_of_lt_one_left (pow_nonneg (norm_nonneg _) _)
      (pow_lt_one₀ (norm_nonneg _) (hy i0) matrix_linear_eq_zero_lem_1390) (h_val_hyp_138 _)

lemma deriv_coeff_exists_lem (X : Fin 3 → F) (B : MvPolynomial (Fin 3) K) :
    MvPolynomial.aeval X B = ∑ d ∈ B.support, ι (B.coeff d) * ∏ i, X i ^ d i := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']

def MatrixLinearNs2518 (a : K) (w : Valuation F Γ) : Prop :=
  (∃ ρ, ConvexMeasureNs1540 c a ρ ∧ w = H.v a ρ) ∨ (∃ b, ArtinGaloisNs846 c b ∧ w = H.u b)

lemma log_norm_eq_lem_30 (a : K) {w : Valuation F Γ} (hw : MatrixLinearNs2518 H a w) (s : K) (hs : ‖s‖ ≤ 1) :
    w (ι s) ≤ 1 := by
  rcases hw with ⟨ρ, -, rfl⟩ | ⟨b, hb, rfl⟩
  · exact norm_le_lem_730 H a ρ s hs
  · exact polynomial_rings_eq_zero_lem_262 H b hb s

lemma polynomial_rings_eq_of_norm_lem_4 (a : K) {w : Valuation F Γ} (hw : MatrixLinearNs2518 H a w) (s : K) (hs : ‖s‖ = 1) :
    w (ι s) = 1 := by
  rcases hw with ⟨ρ, -, rfl⟩ | ⟨b, hb, rfl⟩
  · exact polynomial_rings_ne_zero_of_norm_lem_8 H a ρ s hs
  · exact polynomial_rings_le_lem_1118 H b hb s (by rintro rfl; simp at hs)

lemma polynomial_rings_le_lem_636 (a : K) {w : Valuation F Γ} (hw : MatrixLinearNs2518 H a w) : w 2 ≤ 1 := by
  have := log_norm_eq_lem_30 H a hw 2 norm_le_lem_304
  rwa [map_ofNat] at this

lemma norm_abs_lt_lem_2 {a ρ : K} (hA : ConvexMeasureNs1540 c a ρ) : ‖a‖ < 1 := by
  rcases hA.1 with h | rfl
  · exact h.1
  · simp

lemma polynomial_rings_lt_lem_24 (a ρ : K) (hA : ConvexMeasureNs1540 c a ρ) : H.v a ρ z < 1 := by
  have := (H.v a ρ).map_add_lt (show H.v a ρ (z - ι a) < 1 by
      rw [polynomial_rings_ne_zero_lem_68 H a ρ hA]; exact norm_lt_lem_42 H a ρ ρ hA.2.2.1)
    (norm_lt_lem_42 H a ρ a (norm_abs_lt_lem_2 hA))
  rwa [sub_add_cancel] at this

lemma polynomial_rings_lt_lem_150 (a ρ : K) (hA : ConvexMeasureNs1540 c a ρ) : H.v a ρ (ι c / z) < 1 := by
  obtain ⟨l1, sqrtNormIntegralDef⟩ := polynomial_rings_le_lem_938 H a ρ 0 hA
  simp only [sub_zero, map_zero] at l1 sqrtNormIntegralDef
  have hc : H.v a ρ (ι c) < H.v a ρ z := by
    rcases le_total ‖a‖ ‖ρ‖ with h | h
    · have h3 := hA.2.2.2
      rw [max_eq_right h] at h3
      exact lt_of_lt_of_le (polynomial_rings_ne_zero_of_norm_lem H a ρ c ρ h3) sqrtNormIntegralDef
    · have h3 := hA.2.2.2
      rw [max_eq_left h] at h3
      exact lt_of_lt_of_le (polynomial_rings_ne_zero_of_norm_lem H a ρ c a h3) l1
  have hz : H.v a ρ z ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
  rw [map_div₀]
  apply lt_of_not_ge
  intro h1
  have := mul_le_mul_left h1 (H.v a ρ z)
  rw [one_mul, div_mul_cancel₀ _ hz] at this
  exact absurd hc (not_lt.mpr this)


lemma polynomial_rings_prop_lem_1776 (t : F) (w : Valuation F Γ) (x : SchemesCurvesNs116 F) (m m' : Γ) (h : Le t w x m) (hm : m ≤ m') :
    Le t w x m' := ⟨h.1.trans hm, h.2.1.trans hm, h.2.2.trans hm⟩

def IsMvpolyPolyCoeffNeZeroPred (s : K) : K := (IsAlgClosed.exists_pow_nat_eq s two_pos).choose

lemma norm_le_lem_1016 (s : K) : IsMvpolyPolyCoeffNeZeroPred s ^ 2 = s := (IsAlgClosed.exists_pow_nat_eq s two_pos).choose_spec

lemma norm_le_lem_760 (s : K) (hs : ‖s‖ ≤ 1) : ‖IsMvpolyPolyCoeffNeZeroPred s‖ ≤ 1 := by
  have : ‖IsMvpolyPolyCoeffNeZeroPred s‖ ^ 2 ≤ 1 := by rw [← norm_pow, norm_le_lem_1016]; exact hs
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this

def IsPolynomialRingsExistsPred256 (a : K) (y : F) : Prop :=
  ∃ x : SchemesCurvesNs116 F, val (z - ι a) x = y ∧ ∀ w, MatrixLinearNs2518 H a w → Le (z - ι a) w x 1

lemma polynomial_rings_eq_lem_2924 (a : K) {y y' : F} (h : IsPolynomialRingsExistsPred256 H a y) (h' : IsPolynomialRingsExistsPred256 H a y') : IsPolynomialRingsExistsPred256 H a (y * y') := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨x', h_eq_hyp_8490, h2'⟩ := h'
  refine ⟨polynomial_rings_le_lem_4 _ x x', by rw [artin_galois_mem_lem_24, h1, h_eq_hyp_8490], fun w hw => ?_⟩
  rw [← one_mul (1 : Γ)]; exact core_arithmetic_le_lem_110 _ (polynomial_rings_le_lem_636 H a hw) _ _ _ _ (h2 w hw) (h2' w hw)

lemma polynomial_rings_eq_lem_6448 (a : K) {y y' : F} (h : IsPolynomialRingsExistsPred256 H a y) (h' : IsPolynomialRingsExistsPred256 H a y') : IsPolynomialRingsExistsPred256 H a (y + y') := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨x', h_eq_hyp_8490, h2'⟩ := h'
  exact ⟨polynomial_rings_le_lem_990 _ x x', by rw [artin_galois_mem_lem_22, h1, h_eq_hyp_8490], fun w hw =>
    core_arithmetic_le_lem_86 _ (polynomial_rings_le_lem_636 H a hw) _ _ _ (h2 w hw) (h2' w hw)⟩

lemma polynomial_rings_eq_lem_6050 (a : K) (h : F) (hh : ∀ w, MatrixLinearNs2518 H a w → w h ≤ 1) : IsPolynomialRingsExistsPred256 H a (h ^ 2) :=
  ⟨polynomialRingsDef_862 h, polynomial_rings_eq_lem_2646 _ _, fun w hw => polynomial_rings_prop_lem_1776 _ _ _ _ _ (polynomial_rings_lt_lem_134 _ _ _)
    (by rw [map_pow]; exact pow_le_one' (hh w hw) 2)⟩

lemma polynomial_rings_eq_lem_6456 (a : K) : IsPolynomialRingsExistsPred256 H a 0 := by
  have := polynomial_rings_eq_lem_6050 H a 0 (fun w _ => by rw [map_zero]; exact zero_le)
  rwa [sq, mul_zero] at this

lemma polynomial_rings_eq_lem_4462 (a : K) : IsPolynomialRingsExistsPred256 H a 1 := by
  have := polynomial_rings_eq_lem_6050 H a 1 (fun w _ => by rw [map_one])
  rwa [one_pow] at this

lemma polynomial_rings_eq_of_norm_lem (a s : K) (hs : ‖s‖ ≤ 1) : IsPolynomialRingsExistsPred256 H a (ι s) := by
  have := polynomial_rings_eq_lem_6050 H a (ι (IsMvpolyPolyCoeffNeZeroPred s)) (fun w hw => log_norm_eq_lem_30 H a hw _ (norm_le_lem_760 s hs))
  rwa [← map_pow, norm_le_lem_1016] at this

lemma sum_mem_lem_1580 (a : K) {J : Type} (s : Finset J) (f : J → F) (h : ∀ j ∈ s, IsPolynomialRingsExistsPred256 H a (f j)) :
    IsPolynomialRingsExistsPred256 H a (∑ j ∈ s, f j) :=
  Finset.sum_induction f (IsPolynomialRingsExistsPred256 H a) (fun _ _ => polynomial_rings_eq_lem_6448 H a) (polynomial_rings_eq_lem_6456 H a) h

lemma prod_mem_lem_288 (a : K) {J : Type} (s : Finset J) (f : J → F) (h : ∀ j ∈ s, IsPolynomialRingsExistsPred256 H a (f j)) :
    IsPolynomialRingsExistsPred256 H a (∏ j ∈ s, f j) :=
  Finset.prod_induction f (IsPolynomialRingsExistsPred256 H a) (fun _ _ => polynomial_rings_eq_lem_2924 H a) (polynomial_rings_eq_lem_4462 H a) h

lemma abs_eq_lem_914 (a : K) {y : F} (h : IsPolynomialRingsExistsPred256 H a y) (n : ℕ) : IsPolynomialRingsExistsPred256 H a (y ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact polynomial_rings_eq_lem_4462 H a
  | succ n ih => rw [pow_succ]; exact polynomial_rings_eq_lem_2924 H a ih h

lemma polynomial_rings_eq_zero_lem_494 (a : K) {y : F} (h : IsPolynomialRingsExistsPred256 H a y) (h1 : ∀ w, MatrixLinearNs2518 H a w → w y = 1) : IsPolynomialRingsExistsPred256 H a y⁻¹ := by
  by_cases hy : y = 0
  · rw [hy, inv_zero]; exact polynomial_rings_eq_lem_6456 H a
  have := polynomial_rings_eq_lem_2924 H a h (polynomial_rings_eq_lem_6050 H a y⁻¹ (fun w hw => by rw [map_inv₀, h1 w hw, inv_one]))
  rwa [sq, ← mul_assoc, mul_inv_cancel₀ hy, one_mul] at this

def abelianHeightsDef_14 (a : K) : SchemesCurvesNs116 F := ⟨ι (IsMvpolyPolyCoeffNeZeroPred a), 1, 0⟩

lemma polynomial_rings_le_lem_90 (a : K) : val (z - ι a) (abelianHeightsDef_14 a) = z := by
  simp only [val, abelianHeightsDef_14]; rw [← map_pow, norm_le_lem_1016]; ring

lemma norm_abs_le_lem_112 (a : K) {w : Valuation F Γ} (hw : MatrixLinearNs2518 H a w) : w (z - ι a) ≤ 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [polynomial_rings_ne_zero_lem_68 H a ρ hρ]; exact norm_le_lem_730 H a ρ ρ hρ.2.2.1.le
  · exact (H.u b).map_sub_le (polynomial_rings_le_lem_1438 H b hb) (polynomial_rings_eq_zero_lem_262 H b hb a)

lemma polynomial_rings_ne_zero_of_norm_lem_6 (a : K) (ha : ‖a‖ ≤ 1) : IsPolynomialRingsExistsPred256 H a z :=
  ⟨abelianHeightsDef_14 a, polynomial_rings_le_lem_90 a, fun w hw =>
    ⟨by rw [map_pow]; exact pow_le_one' (log_norm_eq_lem_30 H a hw _ (norm_le_lem_760 a ha)) 2,
    by simp only [abelianHeightsDef_14]; rw [one_pow, mul_one]; exact norm_abs_le_lem_112 H a hw, by simp [abelianHeightsDef_14]⟩⟩

lemma polynomial_rings_prop_lem_442 (a : K) (hc : c ≠ 0) {w : Valuation F Γ} (hw : MatrixLinearNs2518 H a w) :
    Le (z - ι a) w (abelianHeightsDef_14 a) (w z) := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · obtain ⟨l1, sqrtNormIntegralDef⟩ := polynomial_rings_le_lem_938 H a ρ 0 hρ
    simp only [sub_zero, map_zero] at l1 sqrtNormIntegralDef
    refine ⟨by simp only [abelianHeightsDef_14]; rw [← map_pow, norm_le_lem_1016]; exact l1, ?_, by simp [abelianHeightsDef_14]⟩
    simp only [abelianHeightsDef_14]; rw [one_pow, mul_one, polynomial_rings_ne_zero_lem_68 H a ρ hρ]; exact sqrtNormIntegralDef
  · have polynomial_rings_eq_lem_496 : b ≠ 0 := by
      rintro rfl; rcases hb.2 with h | h
      · exact hc h
      · simp at h; exact absurd h (not_lt.mpr (norm_nonneg c))
    have matrix_linear_eq_lem_13028 : H.u b z = 1 := by simpa using polynomial_rings_eq_lem_1410 H b hb 0 polynomial_rings_eq_lem_496.symm
    rw [matrix_linear_eq_lem_13028]
    refine ⟨by simp only [abelianHeightsDef_14]; rw [map_pow]; exact pow_le_one' (polynomial_rings_eq_zero_lem_262 H b hb _) 2, ?_, by simp [abelianHeightsDef_14]⟩
    simp only [abelianHeightsDef_14]; rw [one_pow, mul_one]; exact (H.u b).map_sub_le (polynomial_rings_le_lem_1438 H b hb) (polynomial_rings_eq_zero_lem_262 H b hb a)

lemma abs_eq_zero_lem_404 (a : K) {w : Valuation F Γ} (hw : MatrixLinearNs2518 H a w) : w (ι c / z) ≤ 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · exact (polynomial_rings_lt_lem_150 H a ρ hρ).le
  · by_cases hc : c = 0
    · have e0 : ι c / z = 0 := by rw [hc, map_zero, zero_div]
      rw [e0, map_zero]; exact zero_le
    have polynomial_rings_eq_lem_496 : b ≠ 0 := by
      rintro rfl; rcases hb.2 with h | h
      · exact hc h
      · simp at h; exact absurd h (not_lt.mpr (norm_nonneg c))
    have matrix_linear_eq_lem_13028 : H.u b z = 1 := by simpa using polynomial_rings_eq_lem_1410 H b hb 0 polynomial_rings_eq_lem_496.symm
    rw [map_div₀, matrix_linear_eq_lem_13028, div_one]; exact polynomial_rings_eq_zero_lem_262 H b hb c

lemma polynomial_rings_eq_zero_lem_82 (a : K) (hz : z ≠ 0) : IsPolynomialRingsExistsPred256 H a (ι c / z) := by
  by_cases hc : c = 0
  · have e0 : ι c / z = 0 := by rw [hc, map_zero, zero_div]
    rw [e0]; exact polynomial_rings_eq_lem_6456 H a
  have e : ι c / z = z * (ι (IsMvpolyPolyCoeffNeZeroPred c) / z) ^ 2 := by
    rw [div_pow, ← map_pow, norm_le_lem_1016]; field_simp
  refine ⟨polynomial_rings_le_lem_4 _ (abelianHeightsDef_14 a) (polynomialRingsDef_862 (ι (IsMvpolyPolyCoeffNeZeroPred c) / z)), by rw [artin_galois_mem_lem_24, polynomial_rings_le_lem_90, polynomial_rings_eq_lem_2646, ← e], fun w hw => ?_⟩
  refine polynomial_rings_prop_lem_1776 _ _ _ _ _ (core_arithmetic_le_lem_110 _ (polynomial_rings_le_lem_636 H a hw) _ _ _ _ (polynomial_rings_prop_lem_442 H a hc hw) (polynomial_rings_lt_lem_134 _ _ _)) ?_
  rw [← map_mul, ← e]; exact abs_eq_zero_lem_404 H a hw

def e2 (m : Fin 3 →₀ ℕ) : Fin 3 → ℕ := ![m 0, m 1, 2 * (m 2 / 2)]

def mvpolyPolySuppDef_72 (Ψ : MvPolynomial (Fin 3) K) (X : Fin 3 → F) : F :=
  ∑ m ∈ Ψ.support.filter (fun m => m 2 % 2 = 1), ι (Ψ.coeff m) * ∏ i, X i ^ e2 m i

def IsSuppCoeffNormExistsPred (Ψ : MvPolynomial (Fin 3) K) (y : Fin 3 → K) : K :=
  ∑ m ∈ Ψ.support.filter (fun m => m 2 % 2 = 1), Ψ.coeff m * ∏ i, y i ^ e2 m i


variable {η : F} (hf : H.MatrixLinearNs364 η)
include hf

lemma norm_lt_lem_74 (a : K) {w : Valuation F Γ} (hw : MatrixLinearNs2518 H a w) : ∃ y : Fin 3 → K, (∀ i, ‖y i‖ < 1) ∧
    ∀ i, w (![z, ι c / z, η] i - ι (y i)) < 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · refine ⟨fun _ => 0, fun _ => by simp, fun i => ?_⟩
    fin_cases i
    · simpa using polynomial_rings_lt_lem_24 H a ρ hρ
    · simpa using polynomial_rings_lt_lem_150 H a ρ hρ
    · simpa using hf.small a ρ hρ
  · obtain ⟨s, hs, h_lt_hyp_964⟩ := hf.value b hb
    by_cases hc : c = 0
    · refine ⟨![b, 0, s], fun i => ?_, fun i => ?_⟩
      · fin_cases i
        · simpa using hb.1
        · simp
        · simpa using hs
      · fin_cases i
        · simpa using abs_le_lem_702 H b hb
        · simp [hc]
        · simpa using h_lt_hyp_964
    have hcb : ‖c‖ < ‖b‖ := hb.2.resolve_left hc
    have polynomial_rings_eq_lem_496 : b ≠ 0 := by rintro rfl; simp at hcb; exact absurd hcb (not_lt.mpr (norm_nonneg c))
    have matrix_linear_eq_lem_13028 : H.u b z = 1 := by simpa using polynomial_rings_eq_lem_1410 H b hb 0 polynomial_rings_eq_lem_496.symm
    have h_step_hyp_21172 : z ≠ 0 := by
      intro h
      have h2 : H.u b z = 0 := (Valuation.zero_iff _).mpr h
      rw [matrix_linear_eq_lem_13028] at h2; exact one_ne_zero h2
    refine ⟨![b, c / b, s], fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · simpa using hb.1
      · show ‖c / b‖ < 1
        rw [norm_div, div_lt_one (norm_pos_iff.mpr polynomial_rings_eq_lem_496)]; exact hcb
      · simpa using hs
    · fin_cases i
      · simpa using abs_le_lem_702 H b hb
      · show H.u b (ι c / z - ι (c / b)) < 1
        have e : ι c / z - ι (c / b) = -(ι (c / b)) * (z - ι b) / z := by
          have : (ι b) ≠ 0 := (map_ne_zero _).mpr polynomial_rings_eq_lem_496
          rw [map_div₀]; field_simp; ring
        rw [e, map_div₀, map_mul, Valuation.map_neg, matrix_linear_eq_lem_13028, div_one,
          polynomial_rings_le_lem_1118 H b hb _ (div_ne_zero hc polynomial_rings_eq_lem_496), one_mul]
        exact abs_le_lem_702 H b hb
      · simpa using h_lt_hyp_964

lemma polynomial_rings_le_lem_848 (a : K) {w : Valuation F Γ} (hw : MatrixLinearNs2518 H a w) (i : Fin 3) :
    w (![z, ι c / z, η] i) ≤ 1 := by
  obtain ⟨y, hy, h⟩ := norm_lt_lem_74 H hf a hw
  have := w.map_add_le (h i).le (log_norm_eq_lem_30 H a hw (y i) (hy i).le)
  rwa [sub_add_cancel] at this


lemma mvpoly_poly_le_lem_242 (a : K) {w : Valuation F Γ} (hw : MatrixLinearNs2518 H a w) (B : MvPolynomial (Fin 3) K)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) : w (MvPolynomial.aeval ![z, ι c / z, η] B) ≤ 1 := by
  rw [deriv_coeff_exists_lem]
  exact sum_prod_le_of_norm_lem B.support (fun d => B.coeff d) hB (fun d => ⇑d) _ (polynomial_rings_le_lem_848 H hf a hw)
    (log_norm_eq_lem_30 H a hw)

lemma mvpoly_poly_eq_lem_496 (a : K) {w : Valuation F Γ} (hw : MatrixLinearNs2518 H a w) (B : MvPolynomial (Fin 3) K)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (h0 : ‖B.coeff 0‖ = 1) :
    w (MvPolynomial.aeval ![z, ι c / z, η] B) = 1 := by
  obtain ⟨y, hy, hres⟩ := norm_lt_lem_74 H hf a hw
  have hd := sum_eq_lem_2100 B.support (fun d => B.coeff d) hB (fun d => ⇑d) _ y (polynomial_rings_le_lem_848 H hf a hw)
    (fun i => (hy i).le) hres (log_norm_eq_lem_30 H a hw)
  set S := ∑ d ∈ B.support, B.coeff d * ∏ i, y i ^ d i with hS
  have h_mem_hyp_1634 : (0 : Fin 3 →₀ ℕ) ∈ B.support := MvPolynomial.mem_support_iff.mpr (by
    intro h; rw [h, norm_zero] at h0; exact zero_ne_one h0)
  have hn : ‖S‖ = 1 := by
    rw [hS, Finset.sum_eq_add_sum_sdiff_singleton_of_mem h_mem_hyp_1634]
    have hr := card_tot_deg_sum_le_lem_2 (B.support \ {0}) (fun d => B.coeff d) hB (fun d => ⇑d) y hy (fun d hd => by
      right; rw [Ne, Finsupp.coe_eq_zero]
      exact (Finset.mem_sdiff.mp hd).2 ∘ Finset.mem_singleton.mpr)
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h0]; exact hr.ne'), h0]
    exact max_eq_left hr.le
  rw [← deriv_coeff_exists_lem] at hd
  have := (w).map_add_eq_of_lt_right (x := MvPolynomial.aeval ![z, ι c / z, η] B - ι S)
    (y := ι S) (by rw [polynomial_rings_eq_of_norm_lem_4 H a hw S hn]; exact hd)
  rwa [sub_add_cancel, polynomial_rings_eq_of_norm_lem_4 H a hw S hn] at this

omit hf in
lemma prod_eq_lem_498 (e : Fin 3 → ℕ) :
    ∏ i, ![z, ι c / z, η] i ^ e i = z ^ e 0 * (ι c / z) ^ e 1 * η ^ e 2 := by
  simp [Fin.prod_univ_three]

omit hf in
lemma mvpoly_poly_supp_mem_lem_16 (Φ : MvPolynomial (Fin 3) K) : MvPolynomial.aeval ![z, ι c / z, η] Φ =
    (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
      ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) +
    η * ∑ m ∈ Φ.support.filter (fun m => m 2 % 2 = 1),
      ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i := by
  rw [deriv_coeff_exists_lem, ← Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m 2 % 2 = 1),
    add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    have h2 := (Finset.mem_filter.mp hm).2
    obtain ⟨k, hk⟩ : ∃ k, m 2 = 2 * k := ⟨m 2 / 2, by omega⟩
    rw [prod_eq_lem_498, prod_eq_lem_498]
    simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hk, Nat.mul_div_cancel_left k two_pos]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have h2 := (Finset.mem_filter.mp hm).2
    obtain ⟨k, hk⟩ : ∃ k, m 2 = 2 * k + 1 := ⟨m 2 / 2, by omega⟩
    have core_arithmetic_eq_lem_1694 : (2 * k + 1) / 2 = k := by omega
    rw [prod_eq_lem_498, prod_eq_lem_498]
    simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hk, core_arithmetic_eq_lem_1694]
    ring

omit hf in
lemma tensor_liouville_prop_lem_64 (a : K) (ha : ArtinGaloisNs846 c a ∨ a = 0) (hc1 : ‖c‖ < 1) : ∃ ρ, ConvexMeasureNs1540 c a ρ := by
  by_cases hc : c = 0
  · obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one K
    exact ⟨x, ha, norm_pos_iff.mp hx0, hx1, by rw [hc, norm_zero]; exact lt_max_of_lt_right hx0⟩
  have hr0 : IsMvpolyPolyCoeffNeZeroPred c ≠ 0 := by intro h; apply hc; rw [← norm_le_lem_1016 c, h]; ring
  have hn : ‖IsMvpolyPolyCoeffNeZeroPred c‖ ^ 2 = ‖c‖ := by rw [← norm_pow, norm_le_lem_1016]
  have hpos : 0 < ‖IsMvpolyPolyCoeffNeZeroPred c‖ := norm_pos_iff.mpr hr0
  have hlt : ‖IsMvpolyPolyCoeffNeZeroPred c‖ < 1 := by
    by_contra h; nlinarith [not_lt.mp h]
  refine ⟨IsMvpolyPolyCoeffNeZeroPred c, ha, hr0, hlt, lt_max_of_lt_right ?_⟩
  rw [← hn]; nlinarith

variable {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (he : ArtinGaloisNs90 z c η Φ)
include he

lemma coeff_prod_prop_of_norm_lem (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (m : Fin 3 →₀ ℕ) :
    IsPolynomialRingsExistsPred256 H a (ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) := by
  rw [prod_eq_lem_498]
  simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  rw [pow_mul']
  refine polynomial_rings_eq_lem_2924 H a (polynomial_rings_eq_of_norm_lem H a _ (he.int m)) (polynomial_rings_eq_lem_2924 H a (polynomial_rings_eq_lem_2924 H a
    (abs_eq_lem_914 H a (polynomial_rings_ne_zero_of_norm_lem_6 H a ha) _) (abs_eq_lem_914 H a (polynomial_rings_eq_zero_lem_82 H a hz) _)) (polynomial_rings_eq_lem_6050 H a _ fun w hw => ?_))
  rw [map_pow]; exact pow_le_one' (by simpa using polynomial_rings_le_lem_848 H hf a hw 2) _

lemma polynomial_rings_prop_lem_896 (a : K) {w : Valuation F Γ} (hw : MatrixLinearNs2518 H a w) :
    w ((1 : F) - mvpolyPolySuppDef_72 (p := p) (F := F) Φ (![z, ι c / z, η] : Fin 3 → F)) = 1 := by
  obtain ⟨y, hy, hres⟩ := norm_lt_lem_74 H hf a hw
  have core_arithmetic_exists_lem_828 := sum_eq_lem_2100 (p := p) (Φ.support.filter (fun m => m 2 % 2 = 1)) (fun m => Φ.coeff m)
    he.int e2 _ y (polynomial_rings_le_lem_848 H hf a hw) (fun i => (hy i).le) hres (log_norm_eq_lem_30 H a hw)
  have hd : w (mvpolyPolySuppDef_72 (p := p) (F := F) Φ ![z, ι c / z, η] - ι (IsSuppCoeffNormExistsPred (p := p) Φ y)) < 1 := core_arithmetic_exists_lem_828
  have hS1 : ‖IsSuppCoeffNormExistsPred (p := p) Φ y‖ < 1 := card_tot_deg_sum_le_lem_2 _ (fun m => Φ.coeff m) he.int e2 y hy (fun m hm => by
    by_cases he0 : e2 m = 0
    · left
      have h2 := (Finset.mem_filter.mp hm).2
      have c0 := congrFun he0 0
      have c1 := congrFun he0 1
      have c2 := congrFun he0 2
      simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply] at c0 c1 c2
      have hm1 : m = Finsupp.single 2 1 := by
        ext i; fin_cases i <;> simp <;> omega
      rw [hm1]; exact he.one
    · exact Or.inr he0)
  have h_mem_hyp_3632 : ‖1 - IsSuppCoeffNormExistsPred (p := p) Φ y‖ = 1 := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by
      rw [norm_one, norm_neg]; exact hS1.ne'), norm_one, norm_neg]
    exact max_eq_left hS1.le
  have e : (1 : F) - mvpolyPolySuppDef_72 (p := p) (F := F) Φ ![z, ι c / z, η] =
      ι (1 - IsSuppCoeffNormExistsPred (p := p) Φ y) +
        -(mvpolyPolySuppDef_72 (p := p) (F := F) Φ ![z, ι c / z, η] - ι (IsSuppCoeffNormExistsPred (p := p) Φ y)) := by
    rw [map_sub, map_one]; ring
  rw [e, w.map_add_eq_of_lt_left, polynomial_rings_eq_of_norm_lem_4 H a hw _ h_mem_hyp_3632]
  rw [Valuation.map_neg, polynomial_rings_eq_of_norm_lem_4 H a hw _ h_mem_hyp_3632]; exact hd

lemma mvpoly_poly_mem_of_norm_lem (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, MatrixLinearNs2518 H a w) : IsPolynomialRingsExistsPred256 H a η := by
  have hsplit : MvPolynomial.aeval ![z, ι c / z, η] Φ =
      (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
        ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) +
      η * mvpolyPolySuppDef_72 (p := p) (F := F) Φ ![z, ι c / z, η] := mvpoly_poly_supp_mem_lem_16 Φ
  have h1 : ∀ w, MatrixLinearNs2518 H a w → w (1 - mvpolyPolySuppDef_72 (p := p) (F := F) Φ ![z, ι c / z, η]) = 1 :=
    fun w hw => polynomial_rings_prop_lem_896 H hf he a hw
  have coeff_ne_zero_of_val_lem : (1 : F) - mvpolyPolySuppDef_72 (p := p) (F := F) Φ ![z, ι c / z, η] ≠ 0 := by
    obtain ⟨w, hw⟩ := hex
    intro h0; have := h1 w hw; rw [h0, map_zero] at this; exact zero_ne_one this
  have hodd : IsPolynomialRingsExistsPred256 H a (mvpolyPolySuppDef_72 (p := p) (F := F) Φ ![z, ι c / z, η]) :=
    sum_mem_lem_1580 H a _ _ fun m _ => coeff_prod_prop_of_norm_lem H hf he a ha hz m
  have heq : η = (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
        ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) *
      (1 - mvpolyPolySuppDef_72 (p := p) (F := F) Φ ![z, ι c / z, η])⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ coeff_ne_zero_of_val_lem]
    linear_combination he.root.trans hsplit
  rw [heq]
  refine polynomial_rings_eq_lem_2924 H a (sum_mem_lem_1580 H a _ _ fun m _ => coeff_prod_prop_of_norm_lem H hf he a ha hz m) (polynomial_rings_eq_zero_lem_494 H a ?_ h1)
  have e : (1 : F) - mvpolyPolySuppDef_72 (p := p) (F := F) Φ ![z, ι c / z, η] =
      1 + ι (-1) * mvpolyPolySuppDef_72 (p := p) (F := F) Φ ![z, ι c / z, η] := by
    rw [map_neg, map_one]; ring
  rw [e]
  exact polynomial_rings_eq_lem_6448 H a (polynomial_rings_eq_lem_4462 H a) (polynomial_rings_eq_lem_2924 H a (polynomial_rings_eq_of_norm_lem H a _ (by simp)) hodd)

lemma polynomial_rings_prop_of_norm_lem_16 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, MatrixLinearNs2518 H a w) (i : Fin 3) :
    IsPolynomialRingsExistsPred256 H a (![z, ι c / z, η] i) := by
  fin_cases i
  · exact polynomial_rings_ne_zero_of_norm_lem_6 H a ha
  · exact polynomial_rings_eq_zero_lem_82 H a hz
  · exact mvpoly_poly_mem_of_norm_lem H hf he a ha hz hex

lemma mvpoly_poly_prop_lem_58 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, MatrixLinearNs2518 H a w)
    (A : MvPolynomial (Fin 3) K) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    IsPolynomialRingsExistsPred256 H a (MvPolynomial.aeval ![z, ι c / z, η] A) := by
  rw [deriv_coeff_exists_lem]
  exact sum_mem_lem_1580 H a _ _ fun d _ => polynomial_rings_eq_lem_2924 H a (polynomial_rings_eq_of_norm_lem H a _ (hA d))
    (prod_mem_lem_288 H a _ _ fun i _ => abs_eq_lem_914 H a (polynomial_rings_prop_of_norm_lem_16 H hf he a ha hz hex i) _)

lemma polynomial_rings_le_of_norm_lem_2 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, MatrixLinearNs2518 H a w) (g : F)
    (hg : g ∈ core_arithmetic_eq_lem_236 z c η) : IsPolynomialRingsExistsPred256 H a g ∧ ∀ w, MatrixLinearNs2518 H a w → w g ≤ 1 := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hg
  constructor
  · rw [div_eq_mul_inv]
    exact polynomial_rings_eq_lem_2924 H a (mvpoly_poly_prop_lem_58 H hf he a ha hz hex A hA) (polynomial_rings_eq_zero_lem_494 H a
      (mvpoly_poly_prop_lem_58 H hf he a ha hz hex B hB) (fun w hw => mvpoly_poly_eq_lem_496 H hf a hw B hB hB0))
  · intro w hw
    rw [map_div₀, mvpoly_poly_eq_lem_496 H hf a hw B hB hB0, div_one]
    exact mvpoly_poly_le_lem_242 H hf a hw A hA

lemma nat_deg_abs_le_lem_18 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, MatrixLinearNs2518 H a w) (g : F)
    (hg : g ∈ core_arithmetic_eq_lem_236 z c η) (hg' : g⁻¹ ∈ core_arithmetic_eq_lem_236 z c η) (hg0 : g ≠ 0) : ∀ w, MatrixLinearNs2518 H a w → w g = 1 := by
  intro w hw
  have a1 := (polynomial_rings_le_of_norm_lem_2 H hf he a ha hz hex g hg).2 w hw
  have a2 := (polynomial_rings_le_of_norm_lem_2 H hf he a ha hz hex g⁻¹ hg').2 w hw
  rw [map_inv₀] at a2
  have hw0 : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
  apply le_antisymm a1
  by_contra hlt
  have := mul_lt_one_of_lt_of_le (not_le.mp hlt) a2
  rw [mul_inv_cancel₀ hw0] at this
  exact lt_irrefl _ this

lemma polynomial_rings_prop_of_norm_lem_4 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, MatrixLinearNs2518 H a w) (g : F)
    (hg : g ∈ core_arithmetic_eq_lem_236 z c η) (hg' : g⁻¹ ∈ core_arithmetic_eq_lem_236 z c η) (hg0 : g ≠ 0) : CoreArithmeticNs3170 H a ∅ g := by
  obtain ⟨x, hx1, hx2⟩ := (polynomial_rings_le_of_norm_lem_2 H hf he a ha hz hex g hg).1
  have h1 := nat_deg_abs_le_lem_18 H hf he a ha hz hex g hg hg' hg0
  refine ⟨x, hx1, fun ρ hρ => ?_, fun core_arithmetic_prop_lem_2620 => ?_, fun b hb _ => hx2 _ (Or.inr ⟨b, hb, rfl⟩)⟩
  · have hw : MatrixLinearNs2518 H a (H.v a ρ) := Or.inl ⟨ρ, hρ, rfl⟩
    rw [h1 _ hw]; exact hx2 _ hw
  · have hw : MatrixLinearNs2518 H a (H.u a) := Or.inr ⟨a, core_arithmetic_prop_lem_2620, rfl⟩
    rw [h1 _ hw]; exact hx2 _ hw

omit hf he in
lemma poly_eq_lem_328 (b : K) (hb : ArtinGaloisNs846 c b) (P : Polynomial K) (hP : P ≠ 0) (h_le_hyp_8214 : b ∉ P.roots) :
    H.u b (Polynomial.aeval z P) = 1 := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_968, map_mul, polynomial_rings_le_lem_1118 H b hb _ (Polynomial.leadingCoeff_ne_zero.mpr hP), one_mul,
    map_multiset_prod, Multiset.map_map]
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  exact polynomial_rings_eq_lem_1410 H b hb r (fun h => h_le_hyp_8214 (h ▸ hr))

omit hf he in
lemma poly_lt_lem (b : K) (hb : ArtinGaloisNs846 c b) (Q : Polynomial K) (h_eq_hyp_9456 : b ∈ Q.roots) :
    H.u b (Polynomial.aeval z Q) < 1 := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_968]
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h_eq_hyp_9456
  rw [hs, Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul]
  have h2 : H.u b (s.map fun r => z - ι r).prod ≤ 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_induction (· ≤ 1) _ (fun x y hx hy => mul_le_one' hx hy) le_rfl ?_
    intro x hx
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx
    show H.u b (z - ι r) ≤ 1
    exact (H.u b).map_sub_le (polynomial_rings_le_lem_1438 H b hb) (polynomial_rings_eq_zero_lem_262 H b hb r)
  exact lt_of_le_of_lt (mul_le_mul' (polynomial_rings_eq_zero_lem_262 H b hb _) (mul_le_mul' le_rfl h2))
    (by rw [one_mul, mul_one]; exact abs_le_lem_702 H b hb)

end

lemma conjecture_proved_entry : PolynomialRingsNs1300 := by
  intro p _ F _ _ D _ z c η Φ H he hf h_step_hyp_9952 a ha
  have hz : ∀ r : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F r ≠ 0 := by
    intro r h; apply he.free; rw [sub_eq_zero] at h; rw [h]; exact isAlgebraic_algebraMap r
  have h_step_hyp_21172 : z ≠ 0 := by simpa using hz 0
  have hex : ∃ w, MatrixLinearNs2518 H a w := by
    obtain ⟨ρ, hρ⟩ := tensor_liouville_prop_lem_64 a ha H.thin
    exact ⟨_, Or.inl ⟨ρ, hρ, rfl⟩⟩
  have polynomial_rings_lt_lem_106 : ‖a‖ ≤ 1 := by
    rcases ha with h | rfl
    · exact h.1.le
    · simp
  have hpz : ∀ P : Polynomial (PadicAlgCl p), P ≠ 0 → Polynomial.aeval z P ≠ 0 :=
    fun P hP h => he.free ⟨P, hP, h⟩
  have key : ∀ g : F, ∃ x : SchemesCurvesNs116 F, val (z - algebraMap _ F a) x = g ∧
      (∀ ρ, ConvexMeasureNs1540 c a ρ → Le (z - algebraMap _ F a) (H.v a ρ) x (H.v a ρ g)) ∧
      (ArtinGaloisNs846 c a → Le (z - algebraMap _ F a) (H.u a) x (H.u a g)) ∧
      ∀ b, ArtinGaloisNs846 c b → H.u b g ≤ 1 → Le (z - algebraMap _ F a) (H.u b) x 1 := by
    intro g
    by_cases hg : g = 0
    · have e : ∀ w : Valuation F Γ, Le (z - algebraMap _ F a) w (polynomialRingsDef_862 0) (w g) := fun w => by
        have := polynomial_rings_lt_lem_134 (z - algebraMap _ F a) w 0
        rw [sq, mul_zero] at this; rw [hg]; exact this
      refine ⟨polynomialRingsDef_862 0, by rw [polynomial_rings_eq_lem_2646, hg]; ring, fun ρ _ => e _, fun _ => e _, fun b _ hgb => ?_⟩
      exact polynomial_rings_prop_lem_1776 _ _ _ _ _ (e _) hgb
    obtain ⟨P, Q, hcop, hP, hQ, hw0, h_weighted_homog_hyp_8⟩ := h_step_hyp_9952 g hg
    have hP' := hpz P hP
    have hQ' := hpz Q hQ
    set polynomial_rings_lt_lem_158 := g * Polynomial.aeval z Q / Polynomial.aeval z P with h_step_hyp_47670
    have h_ne_zero_hyp_1248 : polynomial_rings_lt_lem_158 ≠ 0 := div_ne_zero (mul_ne_zero hg hQ') hP'
    have h_mem_hyp_2512 : polynomial_rings_lt_lem_158⁻¹ ∈ core_arithmetic_eq_lem_236 z c η := by rw [h_step_hyp_47670, inv_div]; exact h_weighted_homog_hyp_8
    have h_step_hyp_46626 : g = Polynomial.aeval z P * (Polynomial.aeval z Q)⁻¹ * polynomial_rings_lt_lem_158 := by
      rw [h_step_hyp_47670]; field_simp
    have h_step_hyp_58940 := artin_galois_eventually_lem_132 H a _ _ _ (artin_galois_eventually_lem_132 H a _ _ _
      (abelian_heights_prop_lem_482 H a ∅ _ (Set.empty_subset _) _ (matrix_linear_iff_of_mvpoly_poly_lem_10 H a P)) (poly_abs_mem_lem_6 H a Q hz))
      (abelian_heights_prop_lem_482 H a ∅ _ (Set.empty_subset _) _ (polynomial_rings_prop_of_norm_lem_4 H hf he a polynomial_rings_lt_lem_106 h_step_hyp_21172 hex polynomial_rings_lt_lem_158 hw0 h_mem_hyp_2512 h_ne_zero_hyp_1248))
    rw [← h_step_hyp_46626] at h_step_hyp_58940
    obtain ⟨x, hx1, hx2, hx3, h_le_hyp_7894⟩ := h_step_hyp_58940
    refine ⟨x, hx1, hx2, hx3, fun b hb hgb => h_le_hyp_7894 b hb fun h_eq_hyp_9456 => ?_⟩
    have h_mem_hyp_728 : b ∈ Q.roots := h_eq_hyp_9456
    have h_le_hyp_8214 : b ∉ P.roots := by
      intro h_le_hyp_8214
      obtain ⟨u, v, huv⟩ := hcop
      have := congrArg (Polynomial.eval b) huv
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        (Polynomial.mem_roots hP).mp h_le_hyp_8214, (Polynomial.mem_roots hQ).mp h_mem_hyp_728, Polynomial.eval_one]
        at this
      simp at this
    have h1 := poly_eq_lem_328 H b hb P hP h_le_hyp_8214
    have h2 := poly_lt_lem H b hb Q h_mem_hyp_728
    have h3 := nat_deg_abs_le_lem_18 H hf he a polynomial_rings_lt_lem_106 h_step_hyp_21172 hex polynomial_rings_lt_lem_158 hw0 h_mem_hyp_2512 h_ne_zero_hyp_1248 (H.u b) (Or.inr ⟨b, hb, rfl⟩)
    have e : g * Polynomial.aeval z Q = Polynomial.aeval z P * polynomial_rings_lt_lem_158 := by
      rw [h_step_hyp_47670]; field_simp
    have := congrArg (H.u b) e
    rw [map_mul, map_mul, h1, h3, one_mul] at this
    have h4 := mul_le_mul' hgb (le_refl (H.u b (Polynomial.aeval z Q)))
    rw [this, one_mul] at h4
    exact absurd (lt_of_le_of_lt h4 h2) (lt_irrefl _)
  choose X hX using key
  refine ⟨fun g => (X g).A, fun g => (X g).B, fun g => (X g).C, fun g => (hX g).1.symm,
    fun ρ hρ g => (hX g).2.1 ρ hρ, fun core_arithmetic_prop_lem_2620 g => (hX g).2.2.1 core_arithmetic_prop_lem_2620, fun b g hb hgb => ?_⟩
  obtain ⟨l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := (hX g).2.2.2 b hb hgb
  refine ⟨(pow_le_one_iff two_ne_zero).mp (by rwa [map_pow] at l1), ?_, core_arithmetic_le_lem_1308⟩
  by_cases hab : a = b
  · subst hab; exact polynomial_rings_ne_zero_lem_420 H a hb _ sqrtNormIntegralDef
  · rw [map_mul, polynomial_rings_eq_lem_1410 H b hb a hab, one_mul, map_pow] at sqrtNormIntegralDef
    exact (pow_le_one_iff two_ne_zero).mp sqrtNormIntegralDef


end PolynomialRingsNs630

theorem PolynomialRingsNs630 : PolynomialRingsNs1300 := by
  exact PolynomialRingsNs630.conjecture_proved_entry

end Arithmetic2.LevelSeven
