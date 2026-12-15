import Proofs.ArtinGalois.ArtinGaloisNs304MatrixLinearNs232

noncomputable section

namespace Arithmetic2.ArtinGaloisNs304

open Classical Arithmetic2.CoreArithmeticNs2070 Polynomial IntermediateField Module

namespace ArtinGaloisNs2140

def mk (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem polynomial_rings_ne_zero_lem_152 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem artin_galois_eq_lem_122 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem artin_galois_iff_lem_486 {x y : ℝ} {k j : ℤ} : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem artin_galois_eq_lem_10274 {γ : Γ} (h : γ ≠ 0) : γ = mk (matrixLinearDef_900 γ) (-IsPolynomialRingsIffPred48 γ) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [mk, matrixLinearDef_900, IsPolynomialRingsIffPred48]

theorem IsCombinatoricsGraphIffPred2 {p : ℕ} {F : Type} [Field F] (w : Valuation F Γ) (δ δ' : F → F)
    (h : ConvexMeasureNs14 p w δ') (hd : ∀ g, w (δ g - δ' g) ≤ w p * w g)
    (hp : w (δ p - p) ≤ w p * w p) : ConvexMeasureNs14 p w δ where
  add g h' := by
    have e : δ (g + h') - δ g - δ h' = (δ' (g + h') - δ' g - δ' h')
        + (δ (g + h') - δ' (g + h')) - (δ g - δ' g) - (δ h' - δ' h') := by ring
    rw [e]
    have hm : w (g + h') ≤ max (w g) (w h') := w.map_add g h'
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (h.add g h') ?_)) ?_)) ?_)
    · exact (hd _).trans (mul_le_mul_right hm _)
    · exact (hd g).trans (mul_le_mul_right (le_max_left _ _) _)
    · exact (hd h').trans (mul_le_mul_right (le_max_right _ _) _)
  mul g h' := by
    have e : δ (g * h') - g * δ h' - h' * δ g = (δ' (g * h') - g * δ' h' - h' * δ' g)
        + (δ (g * h') - δ' (g * h')) - g * (δ h' - δ' h') - h' * (δ g - δ' g) := by ring
    rw [e]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (h.mul g h') ?_)) ?_)) ?_)
    · exact (hd _).trans (le_of_eq (by rw [w.map_mul]))
    · rw [w.map_mul]
      calc w g * w (δ h' - δ' h') ≤ w g * (w p * w h') := mul_le_mul_right (hd h') _
        _ = w p * (w g * w h') := mul_left_comm _ _ _
    · rw [w.map_mul]
      calc w h' * w (δ g - δ' g) ≤ w h' * (w p * w g) := mul_le_mul_right (hd g) _
        _ = w p * (w g * w h') := by rw [mul_left_comm, mul_comm (w h') (w g)]
  prime := hp

end ArtinGaloisNs2140

namespace ArtinGaloisNs2140

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem nat_deg_val_le_lem_2 (v : Valuation F Γ) (hr : ∀ g, IsPolynomialRingsIffPred48 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, matrixLinearDef_900 (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (ht : t ≠ 0) : v (algebraMap _ F t) = mk (Real.log ‖t‖) 0 := by
  have h0 : v (algebraMap _ F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr ht
  rw [artin_galois_eq_lem_10274 h0, hn, hr, neg_zero]

theorem polynomial_rings_le_of_poly_coeff_lem (v : Valuation F Γ) (hr : ∀ g, IsPolynomialRingsIffPred48 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, matrixLinearDef_900 (v (algebraMap _ F t)) = Real.log ‖t‖) (x t : PadicAlgCl p)
    (h : ‖x‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖ * ‖t‖) :
    v (algebraMap _ F x) ≤ v (p : F) * v (algebraMap _ F t) := by
  by_cases hx : x = 0
  · simp [hx]
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ht : t ≠ 0 := by
    rintro rfl
    simp at h
    exact hx h
  have h_step_hyp_43114 : (p : F) = algebraMap _ F ((p : ℕ) : PadicAlgCl p) := (map_natCast _ p).symm
  rw [h_step_hyp_43114, nat_deg_val_le_lem_2 v hr hn hx, nat_deg_val_le_lem_2 v hr hn hp0, nat_deg_val_le_lem_2 v hr hn ht, artin_galois_eq_lem_122, artin_galois_iff_lem_486]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle : Real.log ‖x‖ ≤ Real.log ‖((p : ℕ) : PadicAlgCl p)‖ + Real.log ‖t‖ := by
    rw [← Real.log_mul (norm_ne_zero_iff.mpr hp0) (norm_ne_zero_iff.mpr ht)]
    exact Real.log_le_log hxpos h
  rcases hle.lt_or_eq with hl | hl
  · exact Or.inl hl
  · exact Or.inr ⟨hl, le_rfl⟩

theorem core_arithmetic_prop_of_exp_lem_8 (l : PadicAlgCl p → PadicAlgCl p) (z : F)
    (hz : Transcendental (PadicAlgCl p) z) (a : PadicAlgCl p) (v : Valuation F Γ)
    (hr : ∀ g, IsPolynomialRingsIffPred48 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, matrixLinearDef_900 (v (algebraMap _ F t)) = Real.log ‖t‖)
    (hl : ‖l p - 1‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖) (δ' : F → F) (h : ConvexMeasureNs14 p v δ')
    (hc : ∀ t, v (δ' (algebraMap _ F t) - algebraMap _ F (t * l t)) ≤
      v (p : F) * v (algebraMap _ F t))
    (h_step_hyp_21172 : v (δ' (z - algebraMap _ F a)) ≤ v (p : F) * v (z - algebraMap _ F a)) :
    ∃ δ : F → F, ConvexMeasureNs14 p v δ ∧ δ (z - algebraMap _ F a) = 0 ∧
      ∀ t, δ (algebraMap _ F t) = algebraMap _ F (t * l t) := by
  classical
  let δ : F → F := fun g => if hg : ∃ t, algebraMap (PadicAlgCl p) F t = g then
      algebraMap _ F (hg.choose * l hg.choose)
    else if g = z - algebraMap _ F a then 0 else δ' g
  have hcst : ∀ t, δ (algebraMap _ F t) = algebraMap _ F (t * l t) := by
    intro t
    have hg : ∃ s, algebraMap (PadicAlgCl p) F s = algebraMap _ F t := ⟨t, rfl⟩
    have hs : hg.choose = t := (algebraMap (PadicAlgCl p) F).injective hg.choose_spec
    simp [δ]
  have hnot : ¬ ∃ t, algebraMap (PadicAlgCl p) F t = z - algebraMap _ F a := by
    rintro ⟨t, ht⟩
    apply hz
    have : z = algebraMap (PadicAlgCl p) F (t + a) := by
      rw [map_add, ht]; ring
    rw [this]
    exact isAlgebraic_algebraMap _
  have h_diff_hyp_86 : δ (z - algebraMap _ F a) = 0 := by
    simp [δ, hnot]
  refine ⟨δ, IsCombinatoricsGraphIffPred2 v δ δ' h ?_ ?_, h_diff_hyp_86, hcst⟩
  · intro g
    by_cases hg : ∃ t, algebraMap (PadicAlgCl p) F t = g
    · obtain ⟨t, rfl⟩ := hg
      rw [hcst, Valuation.map_sub_swap]
      exact hc t
    · by_cases hg2 : g = z - algebraMap _ F a
      · subst hg2
        rw [h_diff_hyp_86, zero_sub, Valuation.map_neg]
        exact h_step_hyp_21172
      · simp [δ, hg, hg2]
  · have h_step_hyp_43114 : (p : F) = algebraMap _ F ((p : ℕ) : PadicAlgCl p) := (map_natCast _ p).symm
    rw [h_step_hyp_43114, hcst, ← map_sub]
    rw [← h_step_hyp_43114]
    have := polynomial_rings_le_of_poly_coeff_lem v hr hn (((p : ℕ) : PadicAlgCl p) * l p - ((p : ℕ) : PadicAlgCl p))
      ((p : ℕ) : PadicAlgCl p) (by
        rw [← mul_sub_one, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hl (norm_nonneg _))
    rw [← h_step_hyp_43114] at this
    exact this

end ArtinGaloisNs2140

namespace ArtinGaloisNs2140

abbrev MatrixLinearNs770 (p : ℕ) [Fact p.Prime] := PadicAlgCl p

def ex {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (P : (MatrixLinearNs770 p)[X]) : (MatrixLinearNs770 p)[X] := P.comp (X + C a)

def matrixLinearDef_1624 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (t : Bool) (s : ℝ) (k : ℤ) (P : (MatrixLinearNs770 p)[X]) : Γ :=
  (ex a P).support.sup fun n =>
    mk ((if t then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))

def IsPrimeNormPrimeNeZeroPred (p : ℕ) [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) : Prop :=
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : MatrixLinearNs770 p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : MatrixLinearNs770 p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : MatrixLinearNs770 p)‖

def primePrimeDef_32 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (b : MatrixLinearNs770 p) (P : (MatrixLinearNs770 p)[X]) : (MatrixLinearNs770 p)[X] :=
  ((ex b P).sum fun n c => C (c * l c) * X ^ n).comp (X - C b)

theorem prime_norm_sum_le_lem_4 {p : ℕ} [Fact p.Prime] (x y : MatrixLinearNs770 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem norm_sum_le_of_prime_lem_12 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → MatrixLinearNs770 p)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (prime_norm_sum_le_lem_4 _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem artin_galois_eq_of_prime_lem_144 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (A B : (MatrixLinearNs770 p)[X]) :
    ex b (A + B) = ex b A + ex b B := by simp [ex, add_comp]

theorem artin_galois_eq_of_prime_lem_14 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (A B : (MatrixLinearNs770 p)[X]) :
    ex b (A - B) = ex b A - ex b B := by simp [ex, sub_comp]

theorem artin_galois_eq_of_prime_lem_108 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (A B : (MatrixLinearNs770 p)[X]) :
    ex b (A * B) = ex b A * ex b B := by simp [ex, mul_comp]

theorem coeff_eq_of_prime_lem_18 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (b : MatrixLinearNs770 p)
    (P : (MatrixLinearNs770 p)[X]) (n : ℕ) :
    (ex b (primePrimeDef_32 l b P)).coeff n = (ex b P).coeff n * l ((ex b P).coeff n) := by
  have h1 : ex b (primePrimeDef_32 l b P) = (ex b P).sum fun n c => C (c * l c) * X ^ n := by
    simp only [ex, primePrimeDef_32, comp_assoc]
    simp
  rw [h1, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h]; simp

theorem artin_galois_eq_of_prime_lem_154 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (b c : MatrixLinearNs770 p) :
    primePrimeDef_32 l b (C c) = C (c * l c) := by
  simp only [primePrimeDef_32, ex, C_comp]
  rw [Polynomial.sum_C_index (by simp)]
  simp

theorem abs_le_lem_730 {x y : ℝ} (k : ℤ) (h : x ≤ y) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem log_prime_norm_ne_zero_lem (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem log_norm_eq_of_prime_lem_22 {p : ℕ} [Fact p.Prime] (b c : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) (hc : c ≠ 0) :
    matrixLinearDef_1624 b true s k (C c) = mk (Real.log ‖c‖) 0 := by
  simp [matrixLinearDef_1624, ex, C_comp, Polynomial.support_C hc]

theorem log_coeff_le_of_prime_lem {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) (P : (MatrixLinearNs770 p)[X])
    (n : ℕ) (hn : (ex b P).coeff n ≠ 0) :
    mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ matrixLinearDef_1624 b true s k P := by
  unfold matrixLinearDef_1624
  exact Finset.le_sup (f := fun n =>
    mk ((if true then Real.log ‖(ex b P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ)))
    (Polynomial.mem_support_iff.mpr hn)

theorem artin_galois_le_of_log_prime_lem_12 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) (P : (MatrixLinearNs770 p)[X])
    (T : Γ) (h : ∀ n, (ex b P).coeff n ≠ 0 →
      mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ T) :
    matrixLinearDef_1624 b true s k P ≤ T := by
  unfold matrixLinearDef_1624
  refine Finset.sup_le fun n hn => ?_
  simpa using h n (Polynomial.mem_support_iff.mp hn)

theorem log_norm_le_of_prime_lem_12 {p : ℕ} [Fact p.Prime] (s : ℝ) (k : ℤ) (n : ℕ) (e a : MatrixLinearNs770 p)
    (he : e ≠ 0) (ha : a ≠ 0) (h : ‖e‖ ≤ ‖(p : MatrixLinearNs770 p)‖ * ‖a‖) :
    mk (Real.log ‖e‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤
      mk (Real.log ‖(p : MatrixLinearNs770 p)‖) 0 * mk (Real.log ‖a‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  have hp : (p : MatrixLinearNs770 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [log_prime_norm_ne_zero_lem, zero_add]
  apply abs_le_lem_730
  have := Real.log_le_log (norm_pos_iff.mpr he) h
  rw [Real.log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr ha)] at this
  linarith

theorem artin_galois_iff_lem_594 {p : ℕ} [Fact p.Prime] {e a : MatrixLinearNs770 p} {c : ℝ} (he : e ≠ 0)
    (h : ‖e‖ ≤ c * ‖a‖) : a ≠ 0 := by
  rintro rfl
  rw [norm_zero, mul_zero] at h
  exact he (norm_le_zero_iff.mp h)

theorem norm_sum_le_of_prime_lem_16 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) {ι : Type*}
    (s : Finset ι) (f : ι → MatrixLinearNs770 p) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : MatrixLinearNs770 p)‖ * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mul_nonneg (norm_nonneg _) hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hl.2.1 (f a) (∑ i ∈ s, f i)
    have h2 := ih fun i hi => h i (by simp [hi])
    have h3 : ‖∑ i ∈ s, f i‖ ≤ r := norm_sum_le_of_prime_lem_12 s f r hr fun i hi => h i (by simp [hi])
    have h4 : ‖f a‖ ≤ r := h a (by simp)
    have e : (f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) -
        (f a * l (f a) + ∑ i ∈ s, f i * l (f i)) =
        ((f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) - f a * l (f a) -
          (∑ i ∈ s, f i) * l (∑ i ∈ s, f i)) +
        ((∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)) := by ring
    rw [e]
    refine (prime_norm_sum_le_lem_4 _ _).trans (max_le (h1.trans ?_) h2)
    exact mul_le_mul_of_nonneg_left (max_le h4 h3) (norm_nonneg _)

theorem log_norm_le_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p)
    (s : ℝ) (k : ℤ) (A B : (MatrixLinearNs770 p)[X]) :
    matrixLinearDef_1624 b true s k (primePrimeDef_32 l b (A + B) - primePrimeDef_32 l b A - primePrimeDef_32 l b B) ≤
      mk (Real.log ‖(p : MatrixLinearNs770 p)‖) 0 * max (matrixLinearDef_1624 b true s k A) (matrixLinearDef_1624 b true s k B) := by
  refine artin_galois_le_of_log_prime_lem_12 b s k _ _ fun n hn => ?_
  have hc : (ex b (primePrimeDef_32 l b (A + B) - primePrimeDef_32 l b A - primePrimeDef_32 l b B)).coeff n =
      ((ex b A).coeff n + (ex b B).coeff n) * l ((ex b A).coeff n + (ex b B).coeff n) -
        (ex b A).coeff n * l ((ex b A).coeff n) - (ex b B).coeff n * l ((ex b B).coeff n) := by
    simp only [artin_galois_eq_of_prime_lem_14, coeff_sub, coeff_eq_of_prime_lem_18, artin_galois_eq_of_prime_lem_144, coeff_add]
  rw [hc] at hn ⊢
  have hb := hl.2.1 ((ex b A).coeff n) ((ex b B).coeff n)
  rcases le_total ‖(ex b A).coeff n‖ ‖(ex b B).coeff n‖ with h | h
  · rw [max_eq_right h] at hb
    have hB : (ex b B).coeff n ≠ 0 := artin_galois_iff_lem_594 hn hb
    refine (log_norm_le_of_prime_lem_12 s k n _ _ hn hB hb).trans ?_
    exact mul_le_mul_right ((log_coeff_le_of_prime_lem b s k B n hB).trans (le_max_right _ _)) _
  · rw [max_eq_left h] at hb
    have hA : (ex b A).coeff n ≠ 0 := artin_galois_iff_lem_594 hn hb
    refine (log_norm_le_of_prime_lem_12 s k n _ _ hn hA hb).trans ?_
    exact mul_le_mul_right ((log_coeff_le_of_prime_lem b s k A n hA).trans (le_max_left _ _)) _

theorem norm_sum_exists_of_prime_lem {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l)
    (a h : ℕ → MatrixLinearNs770 p) (n : ℕ) :
    ∃ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖(∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2) *
          l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2)
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * (h y.2 * l (h y.2))
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * l (a y.1) * h y.2‖ ≤
        ‖(p : MatrixLinearNs770 p)‖ * ‖a x.1 * h x.2‖ := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (Finset.HasAntidiagonal.antidiagonal n)
    (fun y => ‖a y.1 * h y.2‖) ⟨(0, n), by simp⟩
  refine ⟨x, hx, ?_⟩
  set S := Finset.HasAntidiagonal.antidiagonal n
  have e : (∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2)
        - ∑ y ∈ S, a y.1 * (h y.2 * l (h y.2)) - ∑ y ∈ S, a y.1 * l (a y.1) * h y.2 =
      ((∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2) -
        ∑ y ∈ S, a y.1 * h y.2 * l (a y.1 * h y.2)) +
      ∑ y ∈ S, a y.1 * h y.2 * (l (a y.1 * h y.2) - l (a y.1) - l (h y.2)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e1 : ∀ y ∈ S, a y.1 * (h y.2 * l (h y.2)) = a y.1 * h y.2 * l (h y.2) := fun _ _ => by ring
    have e2 : ∀ y ∈ S, a y.1 * l (a y.1) * h y.2 = a y.1 * h y.2 * l (a y.1) := fun _ _ => by ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    ring
  rw [e]
  have hr : 0 ≤ ‖a x.1 * h x.2‖ := norm_nonneg _
  refine (prime_norm_sum_le_lem_4 _ _).trans (max_le ?_ ?_)
  · exact norm_sum_le_of_prime_lem_16 l hl S (fun y => a y.1 * h y.2) _ hr hmax
  · refine norm_sum_le_of_prime_lem_12 S _ _ (mul_nonneg (norm_nonneg _) hr) fun y hy => ?_
    by_cases h0 : a y.1 = 0
    · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    by_cases h1 : h y.2 = 0
    · simp only [h1, mul_zero, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hl.1 _ _ h0 h1) (hmax y hy) (norm_nonneg _) (norm_nonneg _)

theorem log_norm_le_of_prime_lem_14 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p)
    (s : ℝ) (k : ℤ) (A H : (MatrixLinearNs770 p)[X]) :
    matrixLinearDef_1624 b true s k (primePrimeDef_32 l b (A * H) - A * primePrimeDef_32 l b H - primePrimeDef_32 l b A * H) ≤
      mk (Real.log ‖(p : MatrixLinearNs770 p)‖) 0 * (matrixLinearDef_1624 b true s k A * matrixLinearDef_1624 b true s k H) := by
  refine artin_galois_le_of_log_prime_lem_12 b s k _ _ fun n hn => ?_
  have hc : (ex b (primePrimeDef_32 l b (A * H) - A * primePrimeDef_32 l b H - primePrimeDef_32 l b A * H)).coeff n =
      (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2) *
        l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2)
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 *
          ((ex b H).coeff y.2 * l ((ex b H).coeff y.2))
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * l ((ex b A).coeff y.1) *
          (ex b H).coeff y.2 := by
    simp only [artin_galois_eq_of_prime_lem_14, coeff_sub, coeff_eq_of_prime_lem_18, artin_galois_eq_of_prime_lem_108, coeff_mul]
  rw [hc] at hn ⊢
  obtain ⟨x, hx, hb⟩ := norm_sum_exists_of_prime_lem l hl (fun i => (ex b A).coeff i)
    (fun i => (ex b H).coeff i) n
  have h_le_hyp_2816 : (ex b A).coeff x.1 * (ex b H).coeff x.2 ≠ 0 := artin_galois_iff_lem_594 hn hb
  have hA : (ex b A).coeff x.1 ≠ 0 := left_ne_zero_of_mul h_le_hyp_2816
  have hH : (ex b H).coeff x.2 ≠ 0 := right_ne_zero_of_mul h_le_hyp_2816
  refine (log_norm_le_of_prime_lem_12 s k n _ _ hn h_le_hyp_2816 hb).trans ?_
  refine mul_le_mul_right ?_ _
  have hn' : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have e : mk (Real.log ‖(ex b A).coeff x.1 * (ex b H).coeff x.2‖ + (n : ℝ) * s) (k * (n : ℤ)) =
      mk (Real.log ‖(ex b A).coeff x.1‖ + (x.1 : ℝ) * s) (k * (x.1 : ℤ)) *
        mk (Real.log ‖(ex b H).coeff x.2‖ + (x.2 : ℝ) * s) (k * (x.2 : ℤ)) := by
    rw [log_prime_norm_ne_zero_lem, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hA)
      (norm_ne_zero_iff.mpr hH), ← hn']
    push_cast
    congr 1 <;> ring
  rw [e]
  exact mul_le_mul' (log_coeff_le_of_prime_lem b s k A _ hA) (log_coeff_le_of_prime_lem b s k H _ hH)

end ArtinGaloisNs2140

namespace ArtinGaloisNs2140

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem mvpoly_poly_le_lem_140 {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : CoreArithmeticNs228 D z c) {a ρ : PadicAlgCl p} (hA : ConvexMeasureNs1540 c a ρ) (P : (PadicAlgCl p)[X]) :
    H.v a ρ (aeval z P) = matrixLinearDef_1624 a true (Real.log ‖ρ‖) 0 P := by
  have hρ : ρ ≠ 0 := hA.2.1
  have h_step_hyp_6338 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ
  set x := (z - algebraMap _ F a) / algebraMap _ F ρ with hx
  have hz : algebraMap _ F ρ * x + algebraMap _ F a = z := by
    rw [hx, mul_div_cancel₀ _ h_step_hyp_6338]; ring
  have e : aeval z P = aeval x ((ex a P).comp (C ρ * X)) := by
    rw [aeval_comp, ex, aeval_comp]
    simp [hz]
  rw [e, H.matrix_linear_dvd_of_ideal_prime_lem a ρ hA]
  have hsupp : ((ex a P).comp (C ρ * X)).support = (ex a P).support := by
    ext n
    simp only [Polynomial.mem_support_iff, comp_C_mul_X_coeff, ne_eq, mul_eq_zero, not_or]
    exact ⟨fun h => h.1, fun h => ⟨h, pow_ne_zero _ hρ⟩⟩
  unfold matrixLinearDef_1624
  rw [hsupp]
  refine Finset.sup_congr rfl fun n hn => ?_
  have hc : (ex a P).coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
  rw [comp_C_mul_X_coeff, nat_deg_val_le_lem_2 (H.v a ρ) (H.real a ρ) (H.norm a ρ)
    (mul_ne_zero hc (pow_ne_zero _ hρ)), norm_mul, norm_pow,
    Real.log_mul (norm_ne_zero_iff.mpr hc) (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ)),
    Real.log_pow]
  simp

theorem log_norm_eq_lem_4 {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : CoreArithmeticNs228 D z c) (a ρ : PadicAlgCl p) :
    H.v a ρ (p : F) = mk (Real.log ‖((p : ℕ) : PadicAlgCl p)‖) 0 := by
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← map_natCast (algebraMap (PadicAlgCl p) F) p, nat_deg_val_le_lem_2 _ (H.real a ρ) (H.norm a ρ) hp0]

def mvpoly_poly_tot_deg_le_lem_236 (l : PadicAlgCl p → PadicAlgCl p) (a : PadicAlgCl p) (z : F) (P : (PadicAlgCl p)[X]) : F :=
  aeval z (primePrimeDef_32 l a P)

theorem artin_galois_le_lem_3512 {l : PadicAlgCl p → PadicAlgCl p} (hl : IsNormNeZeroPred12 p l)
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : CoreArithmeticNs228 D z c) {a ρ : PadicAlgCl p} (hA : ConvexMeasureNs1540 c a ρ) (A B : (PadicAlgCl p)[X]) :
    H.v a ρ (mvpoly_poly_tot_deg_le_lem_236 l a z (A + B) - mvpoly_poly_tot_deg_le_lem_236 l a z A - mvpoly_poly_tot_deg_le_lem_236 l a z B) ≤
      H.v a ρ (p : F) * max (H.v a ρ (aeval z A)) (H.v a ρ (aeval z B)) := by
  have e : mvpoly_poly_tot_deg_le_lem_236 l a z (A + B) - mvpoly_poly_tot_deg_le_lem_236 l a z A - mvpoly_poly_tot_deg_le_lem_236 l a z B =
      aeval z (primePrimeDef_32 l a (A + B) - primePrimeDef_32 l a A - primePrimeDef_32 l a B) := by
    simp [mvpoly_poly_tot_deg_le_lem_236, map_sub]
  rw [e, mvpoly_poly_le_lem_140 H hA, mvpoly_poly_le_lem_140 H hA, mvpoly_poly_le_lem_140 H hA, log_norm_eq_lem_4 H a ρ]
  exact log_norm_le_of_prime_lem_2 l hl a _ 0 A B

theorem artin_galois_le_lem_468 {l : PadicAlgCl p → PadicAlgCl p} (hl : IsNormNeZeroPred12 p l)
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : CoreArithmeticNs228 D z c) {a ρ : PadicAlgCl p} (hA : ConvexMeasureNs1540 c a ρ) (A B : (PadicAlgCl p)[X]) :
    H.v a ρ (mvpoly_poly_tot_deg_le_lem_236 l a z (A * B) - aeval z A * mvpoly_poly_tot_deg_le_lem_236 l a z B - mvpoly_poly_tot_deg_le_lem_236 l a z A * aeval z B) ≤
      H.v a ρ (p : F) * (H.v a ρ (aeval z A) * H.v a ρ (aeval z B)) := by
  have e : mvpoly_poly_tot_deg_le_lem_236 l a z (A * B) - aeval z A * mvpoly_poly_tot_deg_le_lem_236 l a z B - mvpoly_poly_tot_deg_le_lem_236 l a z A * aeval z B =
      aeval z (primePrimeDef_32 l a (A * B) - A * primePrimeDef_32 l a B - primePrimeDef_32 l a A * B) := by
    simp [mvpoly_poly_tot_deg_le_lem_236, map_sub, map_mul]
  rw [e, mvpoly_poly_le_lem_140 H hA, mvpoly_poly_le_lem_140 H hA, mvpoly_poly_le_lem_140 H hA, log_norm_eq_lem_4 H a ρ]
  exact log_norm_le_of_prime_lem_14 l hl a _ 0 A B

theorem artin_galois_eq_lem_1540 (l : PadicAlgCl p → PadicAlgCl p) (a t : PadicAlgCl p) (z : F) :
    mvpoly_poly_tot_deg_le_lem_236 l a z (C t) = algebraMap _ F (t * l t) := by
  simp [mvpoly_poly_tot_deg_le_lem_236, artin_galois_eq_of_prime_lem_154]

end ArtinGaloisNs2140

namespace ArtinGaloisNs2140

abbrev coreArithmeticDef_2528 (p : ℕ) [Fact p.Prime] := RatFunc (PadicAlgCl p)

theorem log_norm_eq_of_prime_lem_12 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) (w : Valuation (coreArithmeticDef_2528 p) Γ)
    (hw : ∀ P, w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) = matrixLinearDef_1624 b true s k P) :
    w (p : coreArithmeticDef_2528 p) = mk (Real.log ‖(p : MatrixLinearNs770 p)‖) 0 := by
  have hp : (p : MatrixLinearNs770 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : coreArithmeticDef_2528 p) = algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (C (p : MatrixLinearNs770 p)) := by simp
  rw [e, hw, log_norm_eq_of_prime_lem_22 b _ s k hp]


def matrixDef_2 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (b : MatrixLinearNs770 p) (g : coreArithmeticDef_2528 p) : coreArithmeticDef_2528 p :=
  (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b g.num) -
    algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b g.denom)) /
    algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom ^ 2

def primePrimeDef_24 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (b : MatrixLinearNs770 p) (A B : (MatrixLinearNs770 p)[X]) : coreArithmeticDef_2528 p :=
  (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) B * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b A) -
    algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) A * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b B)) /
    algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) B ^ 2

theorem artin_galois_eq_of_prime_lem_158 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (b : MatrixLinearNs770 p) (g : coreArithmeticDef_2528 p) :
    matrixDef_2 l b g = primePrimeDef_24 l b g.num g.denom := rfl

theorem combinatorics_graph_prop_of_matrix_lem_18 {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t y z : F)
    (h : v e ≤ c * v t) (hz : t / y = z) : v (e / y) ≤ c * v z := by
  rw [← hz, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_left h _


theorem artin_galois_eq_lem_3114 {F : Type*} [Field F] (x y h derivDef_58 matrix_exists_lem_224 polynomialRingsDef_188 h_step_hyp_49458 h_step_hyp_1376 : F) (hy : y ≠ 0)
    (hh : h ≠ 0) :
    (y * h * h_step_hyp_49458 - x * h * h_step_hyp_1376) / (y * h) ^ 2 - (y * derivDef_58 - x * matrix_exists_lem_224) / y ^ 2 =
      (h_step_hyp_49458 - x * polynomialRingsDef_188 - derivDef_58 * h) / (y * h) - x * (h_step_hyp_1376 - y * polynomialRingsDef_188 - matrix_exists_lem_224 * h) / (y * (y * h)) := by
  field_simp
  ring

theorem artin_galois_le_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p) (s : ℝ)
    (k : ℤ) (w : Valuation (coreArithmeticDef_2528 p) Γ)
    (hw : ∀ P, w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) = matrixLinearDef_1624 b true s k P)
    (X Y H : (MatrixLinearNs770 p)[X]) (hY : Y ≠ 0) (hH : H ≠ 0) :
    w (primePrimeDef_24 l b (X * H) (Y * H) - primePrimeDef_24 l b X Y) ≤
      w (p : coreArithmeticDef_2528 p) *
        w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) X / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) Y) := by
  have hY' : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) Y ≠ 0 := by simpa using hY
  have h_lt_hyp_1960 : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) H ≠ 0 := by simpa using hH
  have hm := log_norm_le_of_prime_lem_14 l hl b s k
  simp only [← hw, map_sub, map_mul] at hm
  unfold primePrimeDef_24
  rw [map_mul, map_mul, artin_galois_eq_lem_3114 _ _ _ _ _ _ _ _ hY' h_lt_hyp_1960]
  refine Valuation.map_sub_le _ ?_ ?_
  · refine combinatorics_graph_prop_of_matrix_lem_18 _ _ _ (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) X * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) H)
      _ _ ?_ (by field_simp)
    rw [log_norm_eq_of_prime_lem_12 b s k w hw, map_mul]
    exact hm X H
  · refine combinatorics_graph_prop_of_matrix_lem_18 _ _ _ (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) X *
      (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) Y * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) H)) _ _ ?_ (by field_simp)
    rw [log_norm_eq_of_prime_lem_12 b s k w hw, map_mul, map_mul]
    calc _ ≤ w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) X) * (mk (Real.log ‖(p : MatrixLinearNs770 p)‖) 0 *
          (w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) Y) *
            w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) H))) := mul_le_mul_right (hm Y H) _
      _ = _ := by rw [map_mul]; exact mul_left_comm _ _ _

theorem artin_galois_le_lem_3390 {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t1 t2 y matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 : F)
    (h : v e ≤ c * max (v t1) (v t2)) (h1 : t1 / y = matrix_linear_mem_lem_1776) (h2 : t2 / y = matrix_linear_ne_zero_lem_38) :
    v (e / y) ≤ c * max (v matrix_linear_mem_lem_1776) (v matrix_linear_ne_zero_lem_38) := by
  rcases le_total (v t1) (v t2) with h' | h'
  · rw [max_eq_right h'] at h
    exact (combinatorics_graph_prop_of_matrix_lem_18 v c e t2 y matrix_linear_ne_zero_lem_38 h h2).trans (mul_le_mul_right (le_max_right _ _) _)
  · rw [max_eq_left h'] at h
    exact (combinatorics_graph_prop_of_matrix_lem_18 v c e t1 y matrix_linear_mem_lem_1776 h h1).trans (mul_le_mul_right (le_max_left _ _) _)

theorem artin_galois_le_of_prime_lem_40 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p) (s : ℝ)
    (k : ℤ) (w : Valuation (coreArithmeticDef_2528 p) Γ)
    (hw : ∀ P, w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) = matrixLinearDef_1624 b true s k P) (A B : (MatrixLinearNs770 p)[X]) (hB : B ≠ 0) :
    w (primePrimeDef_24 l b A B -
        matrixDef_2 l b (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) A / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) B)) ≤
      w (p : coreArithmeticDef_2528 p) *
        w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) A / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) B) := by
  have hM := RatFunc.denom_ne_zero (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) A / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) B)
  have hB' : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) B ≠ 0 := by simpa using hB
  have h_eq_hyp_3928 := RatFunc.num_div_denom
    (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) A / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) B)
  set g := algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) A / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) B with hg
  have hM' : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom ≠ 0 := by simpa using hM
  have h_step_hyp_10702 : A * g.denom = g.num * B := by
    apply IsFractionRing.injective (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)
    rw [map_mul, map_mul]
    rw [hg, div_eq_div_iff hM' hB'] at h_eq_hyp_3928
    exact h_eq_hyp_3928.symm
  have e : primePrimeDef_24 l b A B - matrixDef_2 l b g =
      -(primePrimeDef_24 l b (A * g.denom) (B * g.denom) - primePrimeDef_24 l b A B) +
        (primePrimeDef_24 l b (g.num * B) (g.denom * B) - primePrimeDef_24 l b g.num g.denom) := by
    rw [artin_galois_eq_of_prime_lem_158, h_step_hyp_10702, mul_comm B g.denom]
    ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact artin_galois_le_of_prime_lem_4 l hl b s k w hw A B g.denom hB hM
  · have := artin_galois_le_of_prime_lem_4 l hl b s k w hw g.num g.denom B hM hB
    rwa [h_eq_hyp_3928] at this

theorem artin_galois_eq_lem_9038 {F : Type*} [Field F] (a matrix_det_ne_zero_of_lin_indep_lem_4 c e artin_galois_eq_lem_276 cont_sum_eq_lem_2 supp_coeff_eq_lem_16 de sum_eq_of_has_deriv_lem h_step_hyp_32890 h_eq_hyp_9446 h_step_hyp_1408 : F)
    (hb : matrix_det_ne_zero_of_lin_indep_lem_4 ≠ 0) (he : e ≠ 0) :
    ((matrix_det_ne_zero_of_lin_indep_lem_4 * e) * sum_eq_of_has_deriv_lem - (a * e + c * matrix_det_ne_zero_of_lin_indep_lem_4) * h_step_hyp_1408) / (matrix_det_ne_zero_of_lin_indep_lem_4 * e) ^ 2 - (matrix_det_ne_zero_of_lin_indep_lem_4 * artin_galois_eq_lem_276 - a * cont_sum_eq_lem_2) / matrix_det_ne_zero_of_lin_indep_lem_4 ^ 2 -
        (e * supp_coeff_eq_lem_16 - c * de) / e ^ 2 =
      (sum_eq_of_has_deriv_lem - h_step_hyp_32890 - h_eq_hyp_9446) / (matrix_det_ne_zero_of_lin_indep_lem_4 * e) + (h_step_hyp_32890 - a * de - artin_galois_eq_lem_276 * e) / (matrix_det_ne_zero_of_lin_indep_lem_4 * e) +
        (h_eq_hyp_9446 - c * cont_sum_eq_lem_2 - supp_coeff_eq_lem_16 * matrix_det_ne_zero_of_lin_indep_lem_4) / (matrix_det_ne_zero_of_lin_indep_lem_4 * e) -
        (a * e + c * matrix_det_ne_zero_of_lin_indep_lem_4) * (h_step_hyp_1408 - matrix_det_ne_zero_of_lin_indep_lem_4 * de - cont_sum_eq_lem_2 * e) / ((matrix_det_ne_zero_of_lin_indep_lem_4 * e) * (matrix_det_ne_zero_of_lin_indep_lem_4 * e)) := by
  field_simp
  ring

theorem artin_galois_eq_lem_5092 {F : Type*} [Field F] (a matrix_det_ne_zero_of_lin_indep_lem_4 c e artin_galois_eq_lem_276 cont_sum_eq_lem_2 supp_coeff_eq_lem_16 de h_step_hyp_33146 h_step_hyp_1408 : F)
    (hb : matrix_det_ne_zero_of_lin_indep_lem_4 ≠ 0) (he : e ≠ 0) :
    ((matrix_det_ne_zero_of_lin_indep_lem_4 * e) * h_step_hyp_33146 - (a * c) * h_step_hyp_1408) / (matrix_det_ne_zero_of_lin_indep_lem_4 * e) ^ 2 - a / matrix_det_ne_zero_of_lin_indep_lem_4 * ((e * supp_coeff_eq_lem_16 - c * de) / e ^ 2) -
        c / e * ((matrix_det_ne_zero_of_lin_indep_lem_4 * artin_galois_eq_lem_276 - a * cont_sum_eq_lem_2) / matrix_det_ne_zero_of_lin_indep_lem_4 ^ 2) =
      (h_step_hyp_33146 - a * supp_coeff_eq_lem_16 - artin_galois_eq_lem_276 * c) / (matrix_det_ne_zero_of_lin_indep_lem_4 * e) -
        (a * c) * (h_step_hyp_1408 - matrix_det_ne_zero_of_lin_indep_lem_4 * de - cont_sum_eq_lem_2 * e) / ((matrix_det_ne_zero_of_lin_indep_lem_4 * e) * (matrix_det_ne_zero_of_lin_indep_lem_4 * e)) := by
  field_simp
  ring

theorem artin_galois_prop_of_prime_lem {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p)
    (s : ℝ) (k : ℤ) (w : Valuation (coreArithmeticDef_2528 p) Γ)
    (hw : ∀ P, w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) = matrixLinearDef_1624 b true s k P) (x : coreArithmeticDef_2528 p) (X H : (MatrixLinearNs770 p)[X]) :
    w (x * (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b (X * H)) -
        algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) X * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b H) -
        algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b X) * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) H)) ≤
      w (p : coreArithmeticDef_2528 p) *
        w (x * (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) X * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) H)) := by
  have hm := log_norm_le_of_prime_lem_14 l hl b s k X H
  simp only [← hw, map_sub, map_mul] at hm
  rw [log_norm_eq_of_prime_lem_12 b s k w hw, map_mul, map_mul]
  calc _ ≤ w x * (mk (Real.log ‖(p : MatrixLinearNs770 p)‖) 0 *
        (w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) X) *
          w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) H))) := mul_le_mul_right hm _
    _ = _ := by
      rw [Valuation.map_mul (w) (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) X)]
      exact mul_left_comm _ _ _

theorem artin_galois_le_of_prime_lem_22 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p)
    (s : ℝ) (k : ℤ) (w : Valuation (coreArithmeticDef_2528 p) Γ)
    (hw : ∀ P, w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) = matrixLinearDef_1624 b true s k P) (X H : (MatrixLinearNs770 p)[X]) :
    w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b (X + H)) -
        algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b X) - algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b H)) ≤
      w (p : coreArithmeticDef_2528 p) * max (w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) X))
        (w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) H)) := by
  have ha := log_norm_le_of_prime_lem_2 l hl b s k X H
  simp only [← hw, map_sub] at ha
  rwa [log_norm_eq_of_prime_lem_12 b s k w hw]

theorem artin_galois_le_of_prime_lem_70 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p)
    (s : ℝ) (k : ℤ) (w : Valuation (coreArithmeticDef_2528 p) Γ)
    (hw : ∀ P, w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) = matrixLinearDef_1624 b true s k P) (g h : coreArithmeticDef_2528 p) :
    w (matrixDef_2 l b (g + h) - matrixDef_2 l b g - matrixDef_2 l b h) ≤
      w (p : coreArithmeticDef_2528 p) * max (w g) (w h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom ≠ 0 := by simpa using hB
  have h_exp_le_hyp_114 : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.denom ≠ 0 := by simpa using hE
  have hsum : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (g.num * h.denom + h.num * g.denom) /
      algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (g.denom * h.denom) = g + h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_add, map_mul]; field_simp
  have hR := artin_galois_le_of_prime_lem_40 l hl b s k w hw (g.num * h.denom + h.num * g.denom) (g.denom * h.denom)
    (mul_ne_zero hB hE)
  rw [hsum] at hR
  have e : matrixDef_2 l b (g + h) - matrixDef_2 l b g - matrixDef_2 l b h =
      -(primePrimeDef_24 l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) - matrixDef_2 l b (g + h)) +
        (primePrimeDef_24 l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) -
          primePrimeDef_24 l b g.num g.denom - primePrimeDef_24 l b h.num h.denom) := by
    rw [artin_galois_eq_of_prime_lem_158 l b g, artin_galois_eq_of_prime_lem_158 l b h]; ring
  rw [e]
  have hmax : w (g + h) ≤ max (w g) (w h) :=
    Valuation.map_add _ _ _
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR.trans (mul_le_mul_right hmax _)
  simp only [primePrimeDef_24]
  rw [map_mul (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)) g.denom h.denom,
    map_add (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)) (g.num * h.denom) (h.num * g.denom),
    map_mul (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)) g.num h.denom,
    map_mul (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)) h.num g.denom,
    artin_galois_eq_lem_9038 _ _ _ _ _ _ _ _ _ (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b (g.num * h.denom)))
      (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b (h.num * g.denom))) _ hB' h_exp_le_hyp_114]
  have h_mem_hyp_4080 : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.denom /
      (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.denom) = g := by
    conv_rhs => rw [← hg]
    field_simp
  have h_step_hyp_22656 : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.num * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom /
      (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.denom) = h := by
    conv_rhs => rw [← hh]
    field_simp
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · have ha := artin_galois_le_of_prime_lem_22 l hl b s k w hw (g.num * h.denom) (h.num * g.denom)
    rw [map_mul (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)) g.num h.denom,
      map_mul (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)) h.num g.denom] at ha
    exact artin_galois_le_lem_3390 _ _ _ _ _ _ _ _ ha h_mem_hyp_4080 h_step_hyp_22656
  · have hm := artin_galois_prop_of_prime_lem l hl b s k w hw 1 g.num h.denom
    rw [one_mul, one_mul] at hm
    exact (combinatorics_graph_prop_of_matrix_lem_18 _ _ _ _ _ _ hm h_mem_hyp_4080).trans (mul_le_mul_right (le_max_left _ _) _)
  · have hm := artin_galois_prop_of_prime_lem l hl b s k w hw 1 h.num g.denom
    rw [one_mul, one_mul] at hm
    exact (combinatorics_graph_prop_of_matrix_lem_18 _ _ _ _ _ _ hm h_step_hyp_22656).trans (mul_le_mul_right (le_max_right _ _) _)
  · have hm := artin_galois_prop_of_prime_lem l hl b s k w hw
      (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.denom +
        algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.num * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom) g.denom h.denom
    refine (combinatorics_graph_prop_of_matrix_lem_18 _ _ _ _ _ (g + h) hm ?_).trans (mul_le_mul_right hmax _)
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem artin_galois_le_of_prime_lem_12 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p)
    (s : ℝ) (k : ℤ) (w : Valuation (coreArithmeticDef_2528 p) Γ)
    (hw : ∀ P, w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) = matrixLinearDef_1624 b true s k P) (g h : coreArithmeticDef_2528 p) :
    w (matrixDef_2 l b (g * h) - g * matrixDef_2 l b h - h * matrixDef_2 l b g) ≤
      w (p : coreArithmeticDef_2528 p) * (w g * w h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom ≠ 0 := by simpa using hB
  have h_exp_le_hyp_114 : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.denom ≠ 0 := by simpa using hE
  have mvpoly_poly_tot_deg_le_lem_206 : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (g.num * h.num) /
      algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (g.denom * h.denom) = g * h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_mul]; field_simp
  have hR := artin_galois_le_of_prime_lem_40 l hl b s k w hw (g.num * h.num) (g.denom * h.denom) (mul_ne_zero hB hE)
  rw [mvpoly_poly_tot_deg_le_lem_206] at hR
  rw [← Valuation.map_mul (w) g h]
  have e : matrixDef_2 l b (g * h) - g * matrixDef_2 l b h - h * matrixDef_2 l b g =
      -(primePrimeDef_24 l b (g.num * h.num) (g.denom * h.denom) - matrixDef_2 l b (g * h)) +
        (primePrimeDef_24 l b (g.num * h.num) (g.denom * h.denom) -
          algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom *
            primePrimeDef_24 l b h.num h.denom -
          algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.num / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.denom *
            primePrimeDef_24 l b g.num g.denom) := by
    rw [hg, hh, artin_galois_eq_of_prime_lem_158 l b g, artin_galois_eq_of_prime_lem_158 l b h]; ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR
  simp only [primePrimeDef_24]
  rw [map_mul (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)) g.denom h.denom,
    map_mul (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)) g.num h.num,
    artin_galois_eq_lem_5092 _ _ _ _ _ _ _ _ _ _ hB' h_exp_le_hyp_114]
  refine Valuation.map_sub_le _ ?_ ?_
  · have hm := artin_galois_prop_of_prime_lem l hl b s k w hw 1 g.num h.num
    rw [one_mul, one_mul] at hm
    refine combinatorics_graph_prop_of_matrix_lem_18 _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp
  · have hm := artin_galois_prop_of_prime_lem l hl b s k w hw
      (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.num) g.denom h.denom
    refine combinatorics_graph_prop_of_matrix_lem_18 _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem artin_galois_le_of_prime_lem_46 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p)
    (s : ℝ) (k : ℤ) (w : Valuation (coreArithmeticDef_2528 p) Γ)
    (hw : ∀ P, w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) = matrixLinearDef_1624 b true s k P) :
    w (matrixDef_2 l b (p : coreArithmeticDef_2528 p) - p) ≤
      w (p : coreArithmeticDef_2528 p) * w (p : coreArithmeticDef_2528 p) := by
  have hp0 : (p : MatrixLinearNs770 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (C (p : MatrixLinearNs770 p)) / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) 1 =
      (p : coreArithmeticDef_2528 p) := by simp
  have hR := artin_galois_le_of_prime_lem_40 l hl b s k w hw (C (p : MatrixLinearNs770 p)) 1 one_ne_zero
  rw [hp] at hR
  have hQ : primePrimeDef_24 l b (C (p : MatrixLinearNs770 p)) 1 - (p : coreArithmeticDef_2528 p) =
      algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (C ((p : MatrixLinearNs770 p) * (l p - 1 - l 1))) := by
    unfold primePrimeDef_24
    rw [← C_1, artin_galois_eq_of_prime_lem_154, artin_galois_eq_of_prime_lem_154]
    simp only [map_one, one_mul, one_pow, div_one, mul_sub, mul_one, map_sub, map_mul]
    simp
    ring
  have e : matrixDef_2 l b (p : coreArithmeticDef_2528 p) - p =
      -(primePrimeDef_24 l b (C (p : MatrixLinearNs770 p)) 1 - matrixDef_2 l b (p : coreArithmeticDef_2528 p)) +
        (primePrimeDef_24 l b (C (p : MatrixLinearNs770 p)) 1 - p) := by ring
  rw [e]
  refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact hR) ?_
  rw [hQ, hw, log_norm_eq_of_prime_lem_12 b s k w hw]
  have h1 : ‖l 1‖ ≤ ‖(p : MatrixLinearNs770 p)‖ := by
    have := hl.1 1 1 one_ne_zero one_ne_zero
    rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
  have h2 : ‖l p - 1 - l 1‖ ≤ ‖(p : MatrixLinearNs770 p)‖ := by
    rw [sub_eq_add_neg (l p - 1)]
    exact (prime_norm_sum_le_lem_4 _ _).trans (max_le hl.2.2 (by rwa [norm_neg]))
  by_cases he : (p : MatrixLinearNs770 p) * (l p - 1 - l 1) = 0
  · rw [he, C_0]
    simp [matrixLinearDef_1624, ex]
  rw [log_norm_eq_of_prime_lem_22 b _ s k he]
  have hb : ‖(p : MatrixLinearNs770 p) * (l p - 1 - l 1)‖ ≤ ‖(p : MatrixLinearNs770 p)‖ * ‖(p : MatrixLinearNs770 p)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  simpa using log_norm_le_of_prime_lem_12 s k 0 _ _ he hp0 hb

theorem artin_galois_prop_of_prime_lem_28 (p : ℕ) [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p) (s : ℝ)
    (k : ℤ) (w : Valuation (coreArithmeticDef_2528 p) Γ)
    (hw : ∀ P, w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) = matrixLinearDef_1624 b true s k P) : ConvexMeasureNs14 p (w) (matrixDef_2 l b) :=
  ⟨artin_galois_le_of_prime_lem_70 l hl b s k w hw, artin_galois_le_of_prime_lem_12 l hl b s k w hw, artin_galois_le_of_prime_lem_46 l hl b s k w hw⟩


end ArtinGaloisNs2140

namespace ArtinGaloisNs2140

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem artin_galois_le_lem_3592 {z : F} (hz : Transcendental (PadicAlgCl p) z) :
    nonZeroDivisors (PadicAlgCl p)[X] ≤
      Submonoid.comap (aeval (R := PadicAlgCl p) z) (nonZeroDivisors F) := by
  intro P hP
  have hP0 : P ≠ 0 := nonZeroDivisors.ne_zero hP
  refine mem_nonZeroDivisors_of_ne_zero ?_
  intro h0
  exact hP0 (transcendental_iff.mp hz P h0)

def matrixDetDef_42 {z : F} (hz : Transcendental (PadicAlgCl p) z) : coreArithmeticDef_2528 p →ₐ[PadicAlgCl p] F :=
  RatFunc.liftAlgHom (aeval z) (artin_galois_le_lem_3592 hz)

theorem artin_galois_eq_lem_6572 {z : F} (hz : Transcendental (PadicAlgCl p) z) (P : (PadicAlgCl p)[X]) :
    matrixDetDef_42 hz (algebraMap (PadicAlgCl p)[X] (coreArithmeticDef_2528 p) P) = aeval z P := by
  have := RatFunc.liftAlgHom_apply_div (aeval z) (artin_galois_le_lem_3592 hz) P 1
  simpa [matrixDetDef_42] using this

theorem artin_galois_prop_lem_502 {l : PadicAlgCl p → PadicAlgCl p} (hl : IsNormNeZeroPred12 p l)
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : CoreArithmeticNs228 D z c) (hz : Transcendental (PadicAlgCl p) z) {a ρ : PadicAlgCl p}
    (hA : ConvexMeasureNs1540 c a ρ) :
    ConvexMeasureNs14 p ((H.v a ρ).comap (matrixDetDef_42 hz).toRingHom) (matrixDef_2 l a) :=
  artin_galois_prop_of_prime_lem_28 p l hl a (Real.log ‖ρ‖) 0 _ (fun P => by
    rw [Valuation.comap_apply]
    exact (congrArg (H.v a ρ) (artin_galois_eq_lem_6572 hz P)).trans (mvpoly_poly_le_lem_140 H hA P))

end ArtinGaloisNs2140

namespace ArtinGaloisNs2140

theorem artin_galois_lt_lem_20 {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    {a b c d : Γ₀} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) :
    a * c < b * d :=
  (mul_le_mul' le_rfl h2).trans_lt (mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hd))


def artinGaloisDef_802 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) : Γ₀ :=
  P.support.sup fun n => φ (P.coeff n) * g ^ n

theorem coeff_le_lem_26 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) (n : ℕ) :
    φ (P.coeff n) * g ^ n ≤ artinGaloisDef_802 φ g P := by
  by_cases hn : n ∈ P.support
  · exact Finset.le_sup (f := fun n => φ (P.coeff n) * g ^ n) hn
  · rw [Polynomial.notMem_support_iff.1 hn, φ.map_zero, zero_mul]
    exact zero_le

theorem artin_galois_ne_zero_lem_348 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    {P : R[X]} (hP : P ≠ 0) : artinGaloisDef_802 φ g P ≠ 0 := by
  intro h
  have h1 := coeff_le_lem_26 φ g P P.natDegree
  rw [h, le_zero_iff, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact Polynomial.leadingCoeff_ne_zero.2 hP ((Valuation.zero_iff φ).1 h1)
  · exact pow_ne_zero _ hg h1

theorem artin_galois_eq_zero_lem_424 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) :
    artinGaloisDef_802 φ g 0 = 0 := by
  simp only [artinGaloisDef_802, Polynomial.support_zero, Finset.sup_empty]
  exact le_antisymm bot_le zero_le

theorem coeff_exists_lem_104 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P : R[X]) (hP : P ≠ 0) : ∃ n, φ (P.coeff n) * g ^ n = artinGaloisDef_802 φ g P ∧
      ∀ m < n, φ (P.coeff m) * g ^ m < artinGaloisDef_802 φ g P := by
  obtain ⟨n0, core_arithmetic_le_lem_1142, he⟩ := Finset.exists_mem_eq_sup P.support
    (Polynomial.support_nonempty.2 hP) fun n => φ (P.coeff n) * g ^ n
  let S := P.support.filter fun n => φ (P.coeff n) * g ^ n = artinGaloisDef_802 φ g P
  have hS : S.Nonempty := ⟨n0, Finset.mem_filter.2 ⟨core_arithmetic_le_lem_1142, he.symm⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.1 (S.min'_mem hS)).2, fun m hm => ?_⟩
  refine lt_of_le_of_ne (coeff_le_lem_26 φ g P m) fun h => ?_
  have hm0 : m ∈ P.support := by
    rw [Polynomial.mem_support_iff]
    intro h0
    rw [h0, φ.map_zero, zero_mul] at h
    exact artin_galois_ne_zero_lem_348 φ hg hP h.symm
  exact absurd (S.min'_le m (Finset.mem_filter.2 ⟨hm0, h⟩)) (not_le.2 hm)

theorem artin_galois_le_lem_2520 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P Q : R[X]) :
    artinGaloisDef_802 φ g (P + Q) ≤ max (artinGaloisDef_802 φ g P) (artinGaloisDef_802 φ g Q) := by
  refine Finset.sup_le fun n _ => ?_
  rw [Polynomial.coeff_add]
  refine (mul_le_mul' (φ.map_add _ _) le_rfl).trans ?_
  rcases le_total (φ (P.coeff n)) (φ (Q.coeff n)) with h | h
  · rw [max_eq_right h]
    exact (coeff_le_lem_26 φ g Q n).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (coeff_le_lem_26 φ g P n).trans (le_max_left _ _)

theorem artin_galois_le_lem_1610 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    artinGaloisDef_802 φ g (P * Q) ≤ artinGaloisDef_802 φ g P * artinGaloisDef_802 φ g Q := by
  refine Finset.sup_le fun n _ => ?_
  have hgn : 0 < g ^ n := zero_lt_iff.2 (pow_ne_zero _ hg)
  rw [← le_mul_inv_iff₀ hgn, Polynomial.coeff_mul]
  refine φ.map_sum_le fun x hx => ?_
  rw [le_mul_inv_iff₀ hgn, φ.map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, pow_add,
    mul_mul_mul_comm]
  exact mul_le_mul' (coeff_le_lem_26 φ g P x.1) (coeff_le_lem_26 φ g Q x.2)

theorem artin_galois_eq_lem_5540 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    artinGaloisDef_802 φ g (P * Q) = artinGaloisDef_802 φ g P * artinGaloisDef_802 φ g Q := by
  by_cases hP : P = 0
  · simp [hP, artin_galois_eq_zero_lem_424]
  by_cases hQ : Q = 0
  · simp [hQ, artin_galois_eq_zero_lem_424]
  refine le_antisymm (artin_galois_le_lem_1610 φ hg P Q) ?_
  obtain ⟨i, hi, hi'⟩ := coeff_exists_lem_104 φ hg P hP
  obtain ⟨j, hj, hj'⟩ := coeff_exists_lem_104 φ hg Q hQ
  have hA := artin_galois_ne_zero_lem_348 φ hg hP
  have hB := artin_galois_ne_zero_lem_348 φ hg hQ
  have hgn : 0 < g ^ (i + j) := zero_lt_iff.2 (pow_ne_zero _ hg)
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ x y : ℕ, φ (P.coeff x * Q.coeff y) * g ^ (x + y) =
      (φ (P.coeff x) * g ^ x) * (φ (Q.coeff y) * g ^ y) := fun x y => by
    rw [φ.map_mul, pow_add, mul_mul_mul_comm]
  have key : φ ((P * Q).coeff (i + j)) = φ (P.coeff i * Q.coeff j) := by
    rw [Polynomial.coeff_mul]
    refine φ.map_sum_eq_of_lt (f := fun x => P.coeff x.1 * Q.coeff x.2) (j := (i, j))
      (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx1
    refine lt_of_mul_lt_mul_right ?_ (zero_le (a := g ^ (i + j)))
    show φ (P.coeff x.1 * Q.coeff x.2) * g ^ (i + j) < φ (P.coeff i * Q.coeff j) * g ^ (i + j)
    rw [← hs, mvpoly_poly_tot_deg_le_lem_206, hs, mvpoly_poly_tot_deg_le_lem_206, hi, hj]
    rcases lt_trichotomy x.1 i with h | h | h
    · exact artin_galois_lt_lem_20 (hi' _ h) (coeff_le_lem_26 φ g Q _) hB
    · exfalso
      refine hx2 (Finset.mem_singleton.2 (Prod.ext h ?_))
      simp only
      omega
    · rw [mul_comm, mul_comm (artinGaloisDef_802 φ g P)]
      exact artin_galois_lt_lem_20 (hj' _ (by omega)) (coeff_le_lem_26 φ g P _) hA
  calc artinGaloisDef_802 φ g P * artinGaloisDef_802 φ g Q
      = φ ((P * Q).coeff (i + j)) * g ^ (i + j) := by rw [key, mvpoly_poly_tot_deg_le_lem_206, hi, hj]
    _ ≤ artinGaloisDef_802 φ g (P * Q) := coeff_le_lem_26 φ g _ _

def artinGaloisDef_866 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0) :
    Valuation R[X] Γ₀ where
  toFun := artinGaloisDef_802 φ g
  map_zero' := artin_galois_eq_zero_lem_424 φ g
  map_one' := by
    show artinGaloisDef_802 φ g 1 = 1
    rw [artinGaloisDef_802, ← Polynomial.C_1, Polynomial.support_C one_ne_zero, Finset.sup_singleton]
    simp
  map_mul' := artin_galois_eq_lem_5540 φ hg
  map_add_le_max' := artin_galois_le_lem_2520 φ g


end ArtinGaloisNs2140

namespace ArtinGaloisNs2140

def IsMatrixLinearExistsPred212 {p : ℕ} [Fact p.Prime] (c : MatrixLinearNs770 p) (A : MvPolynomial (Fin 3) (MatrixLinearNs770 p)) : (coreArithmeticDef_2528 p)[X] :=
  MvPolynomial.aeval ![Polynomial.C (RatFunc.X : coreArithmeticDef_2528 p),
    Polynomial.C (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) c / RatFunc.X), Polynomial.X] A

def mvpoly_poly_tot_deg_le_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (j : coreArithmeticDef_2528 p →+* F) (δ0 : coreArithmeticDef_2528 p → coreArithmeticDef_2528 p)
    (η s : F) (E : (coreArithmeticDef_2528 p)[X]) : F :=
  (E.sum fun n e => j (δ0 e) * η ^ n) + (derivative E).eval₂ j η * s

structure ArtinGaloisStruct276 (p : ℕ) {F S : Type} [Field F] [CommRing S] (w : Valuation F Γ)
    (ev : S →+* F) (N : S → Γ) (Δ : S → F) : Prop where
  card_norm_le_of_coeff_lem : ∀ E, w (ev E) ≤ N E
  core_arithmetic_eq_lem_10904 : N 0 = 0
  prop_fld_440 : ∀ E G, N (E - G) ≤ max (N E) (N G)
  N_add : ∀ E G, N (E + G) ≤ max (N E) (N G)
  prop_fld_2236 : ∀ E G, N (E * G) = N E * N G
  add : ∀ E G, w (Δ (E + G) - Δ E - Δ G) ≤ w (p : F) * max (N E) (N G)
  mul : ∀ E G, w (Δ (E * G) - ev E * Δ G - ev G * Δ E) ≤ w (p : F) * (N E * N G)
  ker : ∀ E, ev E = 0 → w (Δ E) ≤ w (p : F) * N E

def submoduleMatrixMatrixDef_2 {F S : Type} [Field F] [CommRing S] (ev : S →+* F) (Δ : S → F) (E E' : S) : F :=
  (ev E' * Δ E - ev E * Δ E') / ev E' ^ 2

theorem poly_eq_lem_50 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (e : R) : artinGaloisDef_802 φ 1 (Polynomial.C e) = φ e := by
  by_cases he : e = 0
  · rw [he, map_zero, artin_galois_eq_zero_lem_424, φ.map_zero]
  · rw [artinGaloisDef_802, Polynomial.support_C he, Finset.sup_singleton]
    simp

namespace ArtinGaloisNs1878

theorem artin_galois_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : CoreArithmeticNs228 D z c)
    {α : PadicAlgCl p} (hα : ArtinGaloisNs846 c α) :
    (∀ t : PadicAlgCl p, t ≠ 0 → H.u α (algebraMap (PadicAlgCl p) F t) = 1) ∧
      H.u α (z - algebraMap (PadicAlgCl p) F α) < 1 := by
  obtain ⟨⟨hlg, matrix_linear_eq_lem_1488⟩, h1⟩ := H.place α hα
  have one : (1 : Γ) = mk 0 0 := rfl
  constructor
  · intro t ht
    have coeff_ne_zero_of_val_lem : H.u α (algebraMap (PadicAlgCl p) F t) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]; simpa using ht
    rw [artin_galois_eq_lem_10274 coeff_ne_zero_of_val_lem, hlg, matrix_linear_eq_lem_1488, one, neg_zero]
  · have coeff_ne_zero_of_val_lem : H.u α (z - algebraMap (PadicAlgCl p) F α) ≠ 0 := by
      intro h; rw [h] at h1; simp [IsPolynomialRingsIffPred48] at h1
    rw [artin_galois_eq_lem_10274 coeff_ne_zero_of_val_lem, hlg, h1, one]
    refine lt_of_not_ge fun h => ?_
    rw [artin_galois_iff_lem_486] at h
    rcases h with h | ⟨-, h⟩
    · exact lt_irrefl _ h
    · omega

theorem artin_galois_ne_zero_of_prime_norm_lem {p : ℕ} [Fact p.Prime] {t : PadicAlgCl p} (ht : ‖t‖ < 1) :
    (1 + t : PadicAlgCl p) ≠ 0 := by
  intro e
  have : t = -1 := by linear_combination e
  rw [this, norm_neg, norm_one] at ht
  exact lt_irrefl _ ht

theorem coprime_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (hz : Transcendental (PadicAlgCl p) z) (H : CoreArithmeticNs228 D z c) (g : F) (hg : g ≠ 0) :
    ∃ P Q : (PadicAlgCl p)[X], IsCoprime P Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧
      (∀ a ρ, ConvexMeasureNs1540 c a ρ → H.v a ρ (g * aeval z Q / aeval z P) = 1) ∧
      ∀ a, ArtinGaloisNs846 c a → H.u a (g * aeval z Q / aeval z P) = 1 := by
  obtain ⟨P, Q, core_arithmetic_eq_lem_15176, hu⟩ := H.split g hg
  have key : ∀ h : F, (∀ a ρ, ConvexMeasureNs1540 c a ρ → H.v a ρ (h - 1) < 1) →
      (∀ a, ArtinGaloisNs846 c a → ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
        H.u a (h - 1 - algebraMap (PadicAlgCl p) F t) < 1) →
      (∀ a ρ, ConvexMeasureNs1540 c a ρ → H.v a ρ h = 1) ∧ ∀ a, ArtinGaloisNs846 c a → H.u a h = 1 := by
    intro h core_arithmetic_eq_lem_15176 hu
    refine ⟨fun a ρ hA => ?_, fun a ha => ?_⟩
    · have := Valuation.map_eq_of_sub_lt (H.v a ρ) (x := 1) (y := h)
        (by rw [map_one]; exact core_arithmetic_eq_lem_15176 a ρ hA)
      simpa using this
    · obtain ⟨t, ht, htu⟩ := hu a ha
      have zmodDef_48 := (artin_galois_ne_zero_of_prime_lem H ha).1 _ (artin_galois_ne_zero_of_prime_norm_lem ht)
      have e : h - algebraMap (PadicAlgCl p) F (1 + t)
          = h - 1 - algebraMap (PadicAlgCl p) F t := by
        rw [map_add, map_one]; ring
      rw [← zmodDef_48]
      exact Valuation.map_eq_of_sub_lt _ (by rw [e, zmodDef_48]; exact htu)
  by_cases hPQ : P ≠ 0 ∧ Q ≠ 0
  · obtain ⟨hP, hQ⟩ := hPQ
    have hd : gcd P Q ≠ 0 := fun h => hQ (zero_dvd_iff.mp (h ▸ gcd_dvd_right P Q))
    have coreArithmeticDef_660 : P = gcd P Q * (P / gcd P Q) :=
      (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left P Q)).symm
    have coreArithmeticDef_482 : Q = gcd P Q * (Q / gcd P Q) :=
      (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right P Q)).symm
    have hP' : P / gcd P Q ≠ 0 := fun h => hP (by rw [coreArithmeticDef_660, h, mul_zero])
    have hQ' : Q / gcd P Q ≠ 0 := fun h => hQ (by rw [coreArithmeticDef_482, h, mul_zero])
    have h_norm_lt_hyp_44 : aeval z (gcd P Q) ≠ 0 := fun h => hz ⟨_, hd, h⟩
    have statement_type_bridge : g * aeval z (Q / gcd P Q) / aeval z (P / gcd P Q)
        = g * aeval z Q / aeval z P := by
      have absAbsDef_14 : aeval z P = aeval z (gcd P Q) * aeval z (P / gcd P Q) := by
        rw [← map_mul, ← coreArithmeticDef_660]
      have aQ : aeval z Q = aeval z (gcd P Q) * aeval z (Q / gcd P Q) := by
        rw [← map_mul, ← coreArithmeticDef_482]
      rw [absAbsDef_14, aQ, mul_left_comm, mul_div_mul_left _ _ h_norm_lt_hyp_44]
    refine ⟨P / gcd P Q, Q / gcd P Q, isCoprime_div_gcd_div_gcd hQ, hP', hQ', ?_⟩
    rw [statement_type_bridge]
    exact key _ core_arithmetic_eq_lem_15176 hu
  · refine ⟨1, 1, isCoprime_one_left, one_ne_zero, one_ne_zero, ?_⟩
    have h0 : g * aeval z Q / aeval z P = 0 := by
      rcases not_and_or.mp hPQ with h | h <;> simp [not_not.mp h]
    refine ⟨fun a ρ hA => ?_, fun a ha => ?_⟩
    · exfalso
      have := core_arithmetic_eq_lem_15176 a ρ hA
      rw [h0, zero_sub, Valuation.map_neg, map_one] at this
      exact lt_irrefl _ this
    · exfalso
      obtain ⟨t, ht, htu⟩ := hu a ha
      have zmodDef_48 := (artin_galois_ne_zero_of_prime_lem H ha).1 _ (artin_galois_ne_zero_of_prime_norm_lem ht)
      have e : (0 : F) - 1 - algebraMap (PadicAlgCl p) F t
          = -algebraMap (PadicAlgCl p) F (1 + t) := by
        rw [map_add, map_one]; ring
      rw [h0, e, Valuation.map_neg, zmodDef_48] at htu
      exact lt_irrefl _ htu

theorem coeff_norm_le_of_mvpoly_poly_lem_16 {p : ℕ} [Fact p.Prime]
    {A B : MvPolynomial (Fin 3) (PadicAlgCl p)} (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (m : Fin 3 →₀ ℕ) : ‖(A * B).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hA _) (norm_nonneg _) (hB _)

theorem coeff_norm_le_of_mvpoly_poly_lem_6 {p : ℕ} [Fact p.Prime]
    {A B : MvPolynomial (Fin 3) (PadicAlgCl p)} (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (m : Fin 3 →₀ ℕ) : ‖(A + B).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA m) (hB m))

theorem coeff_norm_eq_of_mvpoly_poly_lem {p : ℕ} [Fact p.Prime]
    {A B : MvPolynomial (Fin 3) (PadicAlgCl p)} (hA : ‖A.coeff 0‖ = 1) (hB : ‖B.coeff 0‖ = 1) :
    ‖(A * B).coeff 0‖ = 1 := by
  rw [← MvPolynomial.constantCoeff_eq, map_mul, norm_mul, MvPolynomial.constantCoeff_eq,
    MvPolynomial.constantCoeff_eq, hA, hB, one_mul]

theorem artin_galois_mem_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {a b : F}
    (ha : a ∈ core_arithmetic_eq_lem_236 z c η) (hb : b ∈ core_arithmetic_eq_lem_236 z c η) : a * b ∈ core_arithmetic_eq_lem_236 z c η := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := ha
  obtain ⟨A', B', hA', hB', h_deg_ne_hyp, rfl⟩ := hb
  refine ⟨A * A', B * B', coeff_norm_le_of_mvpoly_poly_lem_16 hA hA', coeff_norm_le_of_mvpoly_poly_lem_16 hB hB',
    coeff_norm_eq_of_mvpoly_poly_lem hB0 h_deg_ne_hyp, ?_⟩
  rw [map_mul, map_mul, mul_div_mul_comm]

theorem artin_galois_mem_of_prime_lem_62 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {a b : F}
    (ha : a ∈ core_arithmetic_eq_lem_236 z c η) (hb : b ∈ core_arithmetic_eq_lem_236 z c η) : a + b ∈ core_arithmetic_eq_lem_236 z c η := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := ha
  obtain ⟨A', B', hA', hB', h_deg_ne_hyp, rfl⟩ := hb
  by_cases h1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B = 0
  · rw [h1, div_zero, zero_add]; exact ⟨A', B', hA', hB', h_deg_ne_hyp, rfl⟩
  by_cases h2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B' = 0
  · rw [h2, div_zero, add_zero]; exact ⟨A, B, hA, hB, hB0, rfl⟩
  refine ⟨A * B' + B * A', B * B', coeff_norm_le_of_mvpoly_poly_lem_6 (coeff_norm_le_of_mvpoly_poly_lem_16 hA hB')
    (coeff_norm_le_of_mvpoly_poly_lem_16 hB hA'), coeff_norm_le_of_mvpoly_poly_lem_16 hB hB',
    coeff_norm_eq_of_mvpoly_poly_lem hB0 h_deg_ne_hyp, ?_⟩
  rw [div_add_div _ _ h1 h2, map_add, map_mul, map_mul, map_mul]

theorem mvpoly_poly_mem_lem_56 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A ∈ core_arithmetic_eq_lem_236 z c η := by
  refine ⟨A, 1, hA, fun m => ?_, by rw [MvPolynomial.coeff_zero_one, norm_one],
    by rw [map_one, div_one]⟩
  rw [MvPolynomial.coeff_one]
  split_ifs <;> simp

theorem artin_galois_mem_of_prime_norm_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} (t : PadicAlgCl p)
    (ht : ‖t‖ ≤ 1) : algebraMap (PadicAlgCl p) F t ∈ core_arithmetic_eq_lem_236 z c η := by
  have h := mvpoly_poly_mem_lem_56 (z := z) (c := c) (η := η) (MvPolynomial.C t) fun m => by
    rw [MvPolynomial.coeff_C]; split_ifs <;> simp [ht]
  rwa [MvPolynomial.aeval_C] at h

theorem artin_galois_mem_of_prime_lem_18 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} : z ∈ core_arithmetic_eq_lem_236 z c η := by
  have h := mvpoly_poly_mem_lem_56 (z := z) (c := c) (η := η) (MvPolynomial.X 0) fun m => by
    rw [MvPolynomial.coeff_X']; split_ifs <;> simp
  simpa using h

theorem artin_galois_mem_of_prime_lem_30 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} : η ∈ core_arithmetic_eq_lem_236 z c η := by
  have h := mvpoly_poly_mem_lem_56 (z := z) (c := c) (η := η) (MvPolynomial.X 2) fun m => by
    rw [MvPolynomial.coeff_X']; split_ifs <;> simp
  simpa using h

theorem artin_galois_mem_of_prime_norm_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} (α : PadicAlgCl p)
    (hα : ‖α‖ ≤ 1) : z - algebraMap (PadicAlgCl p) F α ∈ core_arithmetic_eq_lem_236 z c η := by
  rw [sub_eq_add_neg, ← map_neg]
  exact artin_galois_mem_of_prime_lem_62 artin_galois_mem_of_prime_lem_18
    (artin_galois_mem_of_prime_norm_lem_2 _ (by rwa [norm_neg]))

theorem artin_galois_mem_of_prime_lem_36 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {s : List (PadicAlgCl p)}
    (hs : ∀ α ∈ s, ArtinGaloisNs846 c α) :
    (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod ∈ core_arithmetic_eq_lem_236 z c η := by
  induction s with
  | nil =>
    have h := artin_galois_mem_of_prime_norm_lem_2 (z := z) (c := c) (η := η) (1 : PadicAlgCl p) (by simp)
    simpa using h
  | cons a s ih =>
    rw [List.map_cons, List.prod_cons]
    exact artin_galois_mem_of_prime_lem_8 (artin_galois_mem_of_prime_norm_lem_4 a (hs a (by simp)).1.le)
      (ih fun α h => hs α (by simp [h]))

theorem mvpoly_poly_le_of_prime_norm_lem {p : ℕ} [Fact p.Prime] (b : PadicAlgCl p) (i : Fin 3)
    (hb : ‖b‖ ≤ 1) :
    (∀ m, ‖(1 - MvPolynomial.C b * MvPolynomial.X i : MvPolynomial (Fin 3) _).coeff m‖ ≤ 1) ∧
      ‖(1 - MvPolynomial.C b * MvPolynomial.X i : MvPolynomial (Fin 3) _).coeff 0‖ = 1 := by
  constructor
  · intro m
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X']
    split_ifs with h0 h1 h1
    · subst h0; exact absurd h1 (Finsupp.single_ne_zero.mpr one_ne_zero)
    · simp
    · simpa using hb
    · simp
  · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X', if_pos rfl, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero)]
    simp

def IsPrimePropPred30 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z : F) (c : PadicAlgCl p) (η : F) (x : F) : Prop :=
  ∃ (C : PadicAlgCl p) (s : List (PadicAlgCl p)), C ≠ 0 ∧ (∀ α ∈ s, ArtinGaloisNs846 c α) ∧
    algebraMap (PadicAlgCl p) F C * (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod * x
      ∈ core_arithmetic_eq_lem_236 z c η

theorem artin_galois_prop_of_prime_lem_10 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {x : F}
    (hx : x ∈ core_arithmetic_eq_lem_236 z c η) : IsPrimePropPred30 z c η x :=
  ⟨1, [], one_ne_zero, by simp, by simpa using hx⟩

theorem artin_galois_prop_of_prime_lem_52 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} (t : PadicAlgCl p) :
    IsPrimePropPred30 z c η (algebraMap (PadicAlgCl p) F t) := by
  by_cases ht : t = 0
  · subst ht
    exact artin_galois_prop_of_prime_lem_10 (artin_galois_mem_of_prime_norm_lem_2 0 (by simp))
  refine ⟨t⁻¹, [], inv_ne_zero ht, by simp, ?_⟩
  rw [List.map_nil, List.prod_nil, mul_one, ← map_mul, inv_mul_cancel₀ ht]
  exact artin_galois_mem_of_prime_norm_lem_2 1 (by simp)

theorem artin_galois_prop_of_prime_lem_14 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {x y : F}
    (hx : IsPrimePropPred30 z c η x) (hy : IsPrimePropPred30 z c η y) :
    IsPrimePropPred30 z c η (x * y) := by
  obtain ⟨C, s, hC, hs, hx⟩ := hx
  obtain ⟨C', s', hC', hs', hy⟩ := hy
  refine ⟨C * C', s ++ s', mul_ne_zero hC hC',
    fun α h => (List.mem_append.mp h).elim (hs α) (hs' α), ?_⟩
  rw [List.map_append, List.prod_append, map_mul]
  convert artin_galois_mem_of_prime_lem_8 hx hy using 1
  ring

theorem artin_galois_prop_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {x y : F}
    (hx : IsPrimePropPred30 z c η x) (hy : IsPrimePropPred30 z c η y) :
    IsPrimePropPred30 z c η (x + y) := by
  obtain ⟨C, s, hC, hs, hx⟩ := hx
  obtain ⟨C', s', hC', hs', hy⟩ := hy
  have hP := artin_galois_mem_of_prime_lem_36 (z := z) (η := η) hs
  have hP' := artin_galois_mem_of_prime_lem_36 (z := z) (η := η) hs'
  have core_arithmetic_eq_lem_7230 : ∀ α ∈ s ++ s', ArtinGaloisNs846 c α := fun α h => (List.mem_append.mp h).elim (hs α) (hs' α)
  rcases le_total ‖C‖ ‖C'‖ with h | h
  · refine ⟨C, s ++ s', hC, core_arithmetic_eq_lem_7230, ?_⟩
    have hcc : algebraMap (PadicAlgCl p) F (C / C') * algebraMap (PadicAlgCl p) F C' =
        algebraMap (PadicAlgCl p) F C := by rw [← map_mul, div_mul_cancel₀ _ hC']
    have hq : ‖C / C'‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    rw [List.map_append, List.prod_append]
    convert artin_galois_mem_of_prime_lem_62 (artin_galois_mem_of_prime_lem_8 (artin_galois_mem_of_prime_lem_8
      (artin_galois_mem_of_prime_norm_lem_2 _ hq) hP) hy) (artin_galois_mem_of_prime_lem_8 hP' hx) using 1
    linear_combination (-((s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod *
      (s'.map fun α => z - algebraMap (PadicAlgCl p) F α).prod * y)) * hcc
  · refine ⟨C', s ++ s', hC', core_arithmetic_eq_lem_7230, ?_⟩
    have hcc : algebraMap (PadicAlgCl p) F (C' / C) * algebraMap (PadicAlgCl p) F C =
        algebraMap (PadicAlgCl p) F C' := by rw [← map_mul, div_mul_cancel₀ _ hC]
    have hq : ‖C' / C‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    rw [List.map_append, List.prod_append]
    convert artin_galois_mem_of_prime_lem_62 (artin_galois_mem_of_prime_lem_8 (artin_galois_mem_of_prime_lem_8
      (artin_galois_mem_of_prime_norm_lem_2 _ hq) hP') hx) (artin_galois_mem_of_prime_lem_8 hP hy) using 1
    linear_combination (-((s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod *
      (s'.map fun α => z - algebraMap (PadicAlgCl p) F α).prod * x)) * hcc

theorem artin_galois_prop_of_prime_lem_76 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    (hz : Transcendental (PadicAlgCl p) z) (β : PadicAlgCl p) :
    IsPrimePropPred30 z c η (z - algebraMap (PadicAlgCl p) F β)⁻¹ := by
  have coeff_ne_zero_of_val_lem : ∀ t : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F t ≠ 0 := fun t h =>
    hz (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  have h_step_hyp_21172 : z ≠ 0 := by simpa using coeff_ne_zero_of_val_lem 0
  by_cases hIn : ArtinGaloisNs846 c β
  · refine ⟨1, [β], one_ne_zero, by simpa using hIn, ?_⟩
    rw [List.map_singleton, List.prod_singleton, map_one, one_mul, mul_inv_cancel₀ (coeff_ne_zero_of_val_lem β)]
    simpa using artin_galois_mem_of_prime_norm_lem_2 (z := z) (c := c) (η := η) (1 : PadicAlgCl p) (by simp)
  by_cases hb : 1 ≤ ‖β‖
  · have hβ : β ≠ 0 := by rintro rfl; rw [norm_zero] at hb; linarith
    have hβ' : algebraMap (PadicAlgCl p) F β ≠ 0 := (_root_.map_ne_zero _).mpr hβ
    refine ⟨-β, [], neg_ne_zero.mpr hβ, by simp, ?_⟩
    obtain ⟨hu, hu0⟩ := mvpoly_poly_le_of_prime_norm_lem β⁻¹ 0
      (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hb)
    refine ⟨1, 1 - MvPolynomial.C β⁻¹ * MvPolynomial.X 0, fun m => ?_, hu, hu0, ?_⟩
    · rw [MvPolynomial.coeff_one]; split_ifs <;> simp
    · have hd : 1 - (algebraMap (PadicAlgCl p) F β)⁻¹ * z =
          -(algebraMap (PadicAlgCl p) F β)⁻¹ * (z - algebraMap (PadicAlgCl p) F β) := by
        field_simp; ring
      simp only [map_one, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        map_inv₀, map_neg, List.map_nil, List.prod_nil, Matrix.cons_val_zero]
      rw [hd]
      field_simp
  · have hlt : ‖β‖ < 1 := lt_of_not_ge hb
    have hc0 : c ≠ 0 := by rintro rfl; exact hIn ⟨hlt, Or.inl rfl⟩
    have h_step_hyp_61750 : ‖β‖ ≤ ‖c‖ := le_of_not_gt fun h => hIn ⟨hlt, Or.inr h⟩
    have hc' : algebraMap (PadicAlgCl p) F c ≠ 0 := (_root_.map_ne_zero _).mpr hc0
    refine ⟨c, [], hc0, by simp, ?_⟩
    obtain ⟨hu, hu0⟩ := mvpoly_poly_le_of_prime_norm_lem (β / c) 1
      (by rw [norm_div]; exact div_le_one_of_le₀ h_step_hyp_61750 (norm_nonneg _))
    refine ⟨MvPolynomial.X 1, 1 - MvPolynomial.C (β / c) * MvPolynomial.X 1, fun m => ?_, hu,
      hu0, ?_⟩
    · rw [MvPolynomial.coeff_X']; split_ifs <;> simp
    · have hd : 1 - algebraMap (PadicAlgCl p) F β / algebraMap (PadicAlgCl p) F c *
          (algebraMap (PadicAlgCl p) F c / z) = (z - algebraMap (PadicAlgCl p) F β) / z := by
        field_simp
      simp only [map_one, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        map_div₀, List.map_nil, List.prod_nil, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hd]
      field_simp [coeff_ne_zero_of_val_lem β]

theorem mvpoly_poly_coeff_ne_zero_lem_34 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : ArtinGaloisNs90 z c η Φ) :
    (X - MvPolynomial.aeval ![C z, C (algebraMap (PadicAlgCl p) F c / z), X] Φ : F[X]).coeff 1
      ≠ 0 := by
  intro h0
  have coeff_ne_zero_of_val_lem : ∀ t : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F t ≠ 0 := fun t h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  have h_step_hyp_21172 : z ≠ 0 := by simpa using coeff_ne_zero_of_val_lem 0
  set w := algebraMap (PadicAlgCl p) F c / z with hw
  set S1 := Φ.support.filter (fun m => m 2 = 1) with hS1
  have h_step_hyp_40776 : (X - MvPolynomial.aeval ![C z, C w, X] Φ : F[X]).coeff 1 =
      1 - ∑ m ∈ S1, algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 * w ^ m 1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, MvPolynomial.aeval_def,
      MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff, hS1, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_three]
    have e : (algebraMap (PadicAlgCl p) F[X]) (Φ.coeff m) *
        (![C z, C w, X] 0 ^ m 0 * ![C z, C w, X] 1 ^ m 1 * ![C z, C w, X] 2 ^ m 2) =
        C (algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 * w ^ m 1) * X ^ m 2 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Polynomial.algebraMap_apply, Polynomial.C_mul,
        Polynomial.C_pow]
      ring
    rw [e, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m 2 = 1
    · rw [if_pos hm.symm, if_pos hm]
    · rw [if_neg (Ne.symm hm), if_neg hm]
  rw [h_step_hyp_40776, sub_eq_zero] at h0
  set N := S1.sup fun m => m 1 with hN
  have hQ : ∀ m ∈ S1, z ^ N * (algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 * w ^ m 1) =
      Polynomial.aeval z
        (C (Φ.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1)) : (PadicAlgCl p)[X]) := by
    intro m hm
    have hle : m 1 ≤ N := Finset.le_sup (f := fun m : Fin 3 →₀ ℕ => m 1) hm
    have h_le_hyp_13008 : z ^ N = z ^ (N - m 1) * z ^ m 1 := by rw [← pow_add, Nat.sub_add_cancel hle]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [h_le_hyp_13008, hw, div_pow, pow_add]
    field_simp
  have witt_subspace_eq_zero_lem_174 : Polynomial.aeval z (X ^ N - ∑ m ∈ S1, C (Φ.coeff m * c ^ m 1) *
      X ^ (m 0 + (N - m 1)) : (PadicAlgCl p)[X]) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, map_sum, ← Finset.sum_congr rfl hQ,
      ← Finset.mul_sum, ← h0, mul_one, sub_self]
  have matrix_linear_eq_of_mvpoly_poly_lem_444 := (transcendental_iff.mp hE.free) _ witt_subspace_eq_zero_lem_174
  have h_le_hyp_2026 := Polynomial.ext_iff.mp matrix_linear_eq_of_mvpoly_poly_lem_444 N
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.finsetSum_coeff,
    Polynomial.coeff_zero, sub_eq_zero] at h_le_hyp_2026
  simp only [Polynomial.coeff_C_mul_X_pow] at h_le_hyp_2026
  have hlt : ‖∑ m ∈ S1, (if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)‖ < 1 := by
    rcases S1.eq_empty_or_nonempty with he | hne1
    · rw [he, Finset.sum_empty, norm_zero]; exact zero_lt_one
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le S1
      (fun m => if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)
    have hi' := hi hne1
    refine lt_of_le_of_lt hle ?_
    have norm_le_lem_352 : i 2 = 1 := (Finset.mem_filter.mp hi').2
    split_ifs with h_step_hyp_28792
    · have hle' : i 1 ≤ N := Finset.le_sup (f := fun m : Fin 3 →₀ ℕ => m 1) hi'
      have matrix_linear_le_lem_662 : i 0 = i 1 := by omega
      rw [norm_mul, norm_pow]
      rcases Nat.eq_zero_or_pos (i 1) with h1 | h1
      · have hs : i = Finsupp.single 2 1 := by
          ext j; fin_cases j <;> simp [h1, matrix_linear_le_lem_662, norm_le_lem_352]
        rw [h1, pow_zero, mul_one, hs]
        exact hE.one
      · exact mul_lt_one_of_nonneg_of_lt_one_right (hE.int i) (pow_nonneg (norm_nonneg _) _)
          (pow_lt_one₀ (norm_nonneg _) hE.thin h1.ne')
    · rw [norm_zero]; exact zero_lt_one
  rw [← h_le_hyp_2026, norm_one] at hlt
  exact lt_irrefl _ hlt

theorem artin_galois_exists_of_mvpoly_poly_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : ArtinGaloisNs90 z c η Φ) (x : F) :
    ∃ (n : F) (C : PadicAlgCl p) (s : List (PadicAlgCl p)), n ∈ core_arithmetic_eq_lem_236 z c η ∧ C ≠ 0 ∧
      (∀ α ∈ s, ArtinGaloisNs846 c α) ∧
      x = n / (algebraMap (PadicAlgCl p) F C *
        (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod) := by
  have hz := hE.free
  let S : Subalgebra (PadicAlgCl p) F :=
    { carrier := {x | IsPrimePropPred30 z c η x}
      mul_mem' := fun ha hb => artin_galois_prop_of_prime_lem_14 ha hb
      add_mem' := fun ha hb => artin_galois_prop_of_prime_lem_8 ha hb
      algebraMap_mem' := fun t => artin_galois_prop_of_prime_lem_52 t }
  have h_step_hyp_3496 : z ∈ S := artin_galois_prop_of_prime_lem_10 artin_galois_mem_of_prime_lem_18
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ P : (PadicAlgCl p)[X], Polynomial.aeval z P ∈ S := fun P =>
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr h_step_hyp_3496)
      (Polynomial.aeval_mem_adjoin_singleton _ _)
  have hinv : ∀ Q : (PadicAlgCl p)[X], (Polynomial.aeval z Q)⁻¹ ∈ S := by
    intro Q
    rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := Q))]
    simp only [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map,
      Function.comp_def, map_sub, Polynomial.aeval_X, mul_inv]
    rw [← Multiset.prod_map_inv]
    refine S.mul_mem ?_ (Subalgebra.multiset_prod_mem _ fun y hy => ?_)
    · rw [← map_inv₀]; exact S.algebraMap_mem _
    · obtain ⟨β, -, rfl⟩ := Multiset.mem_map.mp hy
      exact artin_galois_prop_of_prime_lem_76 hz β
  have h_val_ne_zero_hyp_18 : ∀ y ∈ (PadicAlgCl p)⟮z⟯, y ∈ S := by
    intro y hy
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).mp hy
    rw [div_eq_mul_inv]
    exact S.mul_mem (matrix_linear_eq_of_mvpoly_poly_lem_444 r) (hinv s)
  have IsPolyCoeffNatDegLePred6 := Polynomial.le_natDegree_of_ne_zero (mvpoly_poly_coeff_ne_zero_lem_34 hE)
  rw [hE.least] at IsPolyCoeffNatDegLePred6
  have : Module.Finite (PadicAlgCl p)⟮z⟯ F := Module.finite_of_finrank_pos IsPolyCoeffNatDegLePred6
  have halg : IsAlgebraic (PadicAlgCl p)⟮z⟯ η := (IsIntegral.of_finite _ η).isAlgebraic
  have hx1 : x ∈ IntermediateField.restrictScalars (PadicAlgCl p) ((PadicAlgCl p)⟮z⟯⟮η⟯) := by
    rw [IntermediateField.adjoin_simple_adjoin_simple, hE.gen]; trivial
  have hx2 : x ∈ ((PadicAlgCl p)⟮z⟯⟮η⟯).toSubalgebra := hx1
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg] at hx2
  let S' : Subalgebra (PadicAlgCl p)⟮z⟯ F :=
    { S.toSubsemiring with algebraMap_mem' := fun r => h_val_ne_zero_hyp_18 r r.2 }
  have h_mem_hyp_4296 : η ∈ S' := artin_galois_prop_of_prime_lem_10 artin_galois_mem_of_prime_lem_30
  obtain ⟨C, s, hC, hs, hn⟩ : IsPrimePropPred30 z c η x :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr h_mem_hyp_4296) hx2
  have coeff_ne_zero_of_val_lem : ∀ t : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F t ≠ 0 := fun t h =>
    hz (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  refine ⟨_, C, s, hn, hC, hs, (mul_div_cancel_left₀ x (mul_ne_zero
    ((_root_.map_ne_zero _).mpr hC) (List.prod_ne_zero fun h => ?_))).symm⟩
  obtain ⟨α, -, hα⟩ := List.mem_map.mp h
  exact coeff_ne_zero_of_val_lem α hα

theorem mvpoly_poly_ideal_exists_lem_18 {R : Type} [CommRing R] (A : MvPolynomial (Fin 3) R)
    (q : Fin 3 → R) :
    ∃ (c : R) (S : Fin 3 → MvPolynomial (Fin 3) R),
      A = MvPolynomial.C c + ∑ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * S i ∧
      ∀ i, (S i).coeff 0 - A.coeff (Finsupp.single i 1) ∈ Ideal.span (Set.range q) := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a, 0, by simp, fun i => ?_⟩
    have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single i 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [MvPolynomial.coeff_C, h0]
  | add A B hA hB =>
    obtain ⟨c, S, hS, hc⟩ := hA
    obtain ⟨d, T, hT, hd⟩ := hB
    refine ⟨c + d, S + T, ?_, fun i => ?_⟩
    · rw [Finset.sum_congr rfl (fun i _ => by rw [Pi.add_apply, mul_add]),
        Finset.sum_add_distrib, map_add]
      conv_lhs => rw [hS, hT]
      ring
    · have h := Ideal.add_mem _ (hc i) (hd i)
      convert h using 1
      simp only [Pi.add_apply, MvPolynomial.coeff_add]
      ring
  | mul_X A j hA =>
    obtain ⟨c, S, hS, hc⟩ := hA
    refine ⟨c * q j, fun i => S i * MvPolynomial.X j + if i = j then MvPolynomial.C c else 0,
      ?_, fun i => ?_⟩
    · simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      have e : ∀ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * (S i * MvPolynomial.X j) =
          (MvPolynomial.X i - MvPolynomial.C (q i)) * S i * MvPolynomial.X j :=
        fun i => (mul_assoc _ _ _).symm
      simp only [e, ← Finset.sum_mul]
      conv_lhs => rw [hS]
      rw [map_mul]
      ring
    · by_cases hij : i = j
      · subst hij
        have h0 := congrArg MvPolynomial.constantCoeff hS
        simp only [map_add, map_sum, map_mul, map_sub, MvPolynomial.constantCoeff_C,
          MvPolynomial.constantCoeff_X] at h0
        have key : c - A.coeff 0 = ∑ x, q x * MvPolynomial.constantCoeff (S x) := by
          rw [← MvPolynomial.constantCoeff_eq, h0]
          simp only [zero_sub, neg_mul, Finset.sum_neg_distrib]
          ring
        have e : (S i * MvPolynomial.X i + if i = i then MvPolynomial.C c else 0).coeff 0 -
            (A * MvPolynomial.X i).coeff (Finsupp.single i 1) = c - A.coeff 0 := by
          rw [if_pos rfl, MvPolynomial.coeff_add, MvPolynomial.coeff_mul_X',
            MvPolynomial.coeff_mul_X', MvPolynomial.coeff_C]
          simp
        rw [e, key]
        exact Ideal.sum_mem _ fun x _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨x, rfl⟩)
      · have e : (S i * MvPolynomial.X j + if i = j then MvPolynomial.C c else 0).coeff 0 -
            (A * MvPolynomial.X j).coeff (Finsupp.single i 1) = 0 := by
          rw [if_neg hij, add_zero, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
          simp only [Finsupp.mem_support_iff, Finsupp.single_apply]
          simp [hij]
        rw [e]
        exact zero_mem _

theorem mvpoly_poly_coeff_le_lem_54 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (q : Fin 3 → PadicAlgCl p) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (hq : ∀ i, ‖q i‖ ≤ 1) :
    ∃ S : Fin 3 → MvPolynomial (Fin 3) (PadicAlgCl p), (∀ i m, ‖(S i).coeff m‖ ≤ 1) ∧
      A = MvPolynomial.C (MvPolynomial.eval q A) +
        ∑ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * S i ∧
      ((∀ i, ‖q i‖ < 1) → ∀ i, ‖(S i).coeff 0 - A.coeff (Finsupp.single i 1)‖ < 1) := by
  classical
  set R := (Valued.v : Valuation (PadicAlgCl p) NNReal).integer with hR
  have val_fld_892 : ∀ x : PadicAlgCl p, x ∈ R ↔ ‖x‖ ≤ 1 := fun x => by
    rw [hR, Valuation.mem_integer_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
    simp
  let f : R →+* PadicAlgCl p := R.subtype
  let A' : MvPolynomial (Fin 3) R :=
    ∑ m ∈ A.support, MvPolynomial.monomial m ⟨A.coeff m, (val_fld_892 _).2 (hA m)⟩
  have hA' : MvPolynomial.map f A' = A := by
    simp only [A', map_sum, MvPolynomial.map_monomial]
    exact MvPolynomial.support_sum_monomial_coeff A
  let q' : Fin 3 → R := fun i => ⟨q i, (val_fld_892 _).2 (hq i)⟩
  obtain ⟨c, S', hS, hc⟩ := mvpoly_poly_ideal_exists_lem_18 A' q'
  have mvpoly_poly_coeff_eq_lem_106 := congrArg (MvPolynomial.map f) hS
  simp only [map_add, map_sum, map_mul, map_sub, MvPolynomial.map_C, MvPolynomial.map_X,
    hA'] at mvpoly_poly_coeff_eq_lem_106
  have hq' : ∀ i, f (q' i) = q i := fun _ => rfl
  simp only [hq'] at mvpoly_poly_coeff_eq_lem_106
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : MvPolynomial.eval q A = f c := by
    conv_lhs => rw [mvpoly_poly_coeff_eq_lem_106]
    simp
  refine ⟨fun i => MvPolynomial.map f (S' i), fun i m => ?_, ?_, fun hlt i => ?_⟩
  · rw [MvPolynomial.coeff_map]
    exact (val_fld_892 _).1 ((S' i).coeff m).2
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
    exact mvpoly_poly_coeff_eq_lem_106
  · have e : (MvPolynomial.map f (S' i)).coeff 0 - A.coeff (Finsupp.single i 1) =
        f ((S' i).coeff 0 - A'.coeff (Finsupp.single i 1)) := by
      rw [map_sub, ← MvPolynomial.coeff_map, ← MvPolynomial.coeff_map, hA']
    rw [e]
    have key : ∀ x ∈ Ideal.span (Set.range q'), ‖f x‖ < 1 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x h =>
        obtain ⟨j, rfl⟩ := h
        exact hlt j
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
      | smul a x _ hx =>
        rw [smul_eq_mul, map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) ((val_fld_892 _).1 a.2)).trans_lt hx
    exact key _ (hc i)

theorem coeff_norm_le_of_mvpoly_poly_lem_4 {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P * Q).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_mul]
  refine norm_sum_le_of_prime_lem_12 _ _ 1 zero_le_one fun y _ => ?_
  rw [norm_mul]
  simpa using mul_le_mul (hP y.1) (hQ y.2) (norm_nonneg _) zero_le_one

theorem coeff_norm_le_of_mvpoly_poly_lem_2 {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P + Q).coeff m‖ ≤ 1 :=
  fun m => by rw [MvPolynomial.coeff_add]; exact (prime_norm_sum_le_lem_4 _ _).trans (max_le (hP m) (hQ m))

theorem coeff_norm_le_of_mvpoly_poly_lem_8 {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P - Q).coeff m‖ ≤ 1 :=
  fun m => by
    rw [MvPolynomial.coeff_sub, sub_eq_add_neg]
    exact (prime_norm_sum_le_lem_4 _ _).trans (max_le (hP m) (by rw [norm_neg]; exact hQ m))

theorem mvpoly_poly_le_of_prime_norm_lem_2 {p : ℕ} [Fact p.Prime] {e : PadicAlgCl p} (he : ‖e‖ ≤ 1) :
    ∀ m, ‖(MvPolynomial.C e : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := fun m => by
  rw [MvPolynomial.coeff_C]; split_ifs <;> simp [he]

theorem mvpoly_poly_le_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (i : Fin 3) :
    ∀ m, ‖(MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := fun m => by
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial]; split_ifs <;> simp

theorem norm_eq_of_prime_lem_46 {p : ℕ} [Fact p.Prime] {s : PadicAlgCl p} (hs : ‖s‖ < 1) :
    ‖1 - s‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [sub_eq_add_neg]
    exact (prime_norm_sum_le_lem_4 _ _).trans (max_le (by simp) (by rw [norm_neg]; exact hs.le))
  · by_contra h
    have h2 := prime_norm_sum_le_lem_4 (1 - s) s
    rw [sub_add_cancel, norm_one] at h2
    exact lt_irrefl _ (h2.trans_lt (max_lt (lt_of_not_ge h) hs))

theorem mvpoly_poly_coeff_lt_lem {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (q : Fin 3 → PadicAlgCl p) (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hq : ∀ i, ‖q i‖ < 1) :
    ‖MvPolynomial.eval q P - P.coeff 0‖ < 1 := by
  obtain ⟨S, hS, h_step_hyp_36616, -⟩ := mvpoly_poly_coeff_le_lem_54 P q hP fun i => (hq i).le
  have h0 := congrArg MvPolynomial.constantCoeff h_step_hyp_36616
  simp only [map_add, map_mul, map_sub, MvPolynomial.constantCoeff_C,
    MvPolynomial.constantCoeff_X, Fin.sum_univ_three] at h0
  have e : MvPolynomial.eval q P - P.coeff 0 = q 0 * MvPolynomial.constantCoeff (S 0) +
      q 1 * MvPolynomial.constantCoeff (S 1) + q 2 * MvPolynomial.constantCoeff (S 2) := by
    rw [← MvPolynomial.constantCoeff_eq, h0]; ring
  have t : ∀ i, ‖q i * MvPolynomial.constantCoeff (S i)‖ < 1 := fun i => by
    have := hS i 0
    rw [← MvPolynomial.constantCoeff_eq] at this
    rw [norm_mul]
    nlinarith [norm_nonneg (q i), norm_nonneg (MvPolynomial.constantCoeff (S i)), hq i]
  rw [e]
  exact (prime_norm_sum_le_lem_4 _ _).trans_lt
    (max_lt ((prime_norm_sum_le_lem_4 _ _).trans_lt (max_lt (t 0) (t 1))) (t 2))

theorem mvpoly_poly_le_lem_278 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x : Fin 3 → F)
    (hc : ∀ a : PadicAlgCl p, v (algebraMap (PadicAlgCl p) F a) ≤ 1) (hx : ∀ i, v (x i) ≤ 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) : v (MvPolynomial.aeval x P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact hc a
  | add P Q hP hQ => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hP hQ)
  | mul_X P i hP =>
    rw [map_mul, MvPolynomial.aeval_X, Valuation.map_mul]
    exact (mul_le_of_le_one_right' (hx i)).trans hP

theorem mvpoly_poly_prop_lem_128 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p)
    (hc : ∀ a : PadicAlgCl p, v (algebraMap (PadicAlgCl p) F a) ≤ 1) (hx : ∀ i, v (x i) ≤ 1)
    (hxq : ∀ i, v (x i - algebraMap (PadicAlgCl p) F (q i)) < 1) (hq : ∀ i, ‖q i‖ ≤ 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (hP : ∀ m, ‖P.coeff m‖ ≤ 1) :
    v (MvPolynomial.aeval x P - algebraMap (PadicAlgCl p) F (MvPolynomial.eval q P)) < 1 := by
  obtain ⟨S, -, h_step_hyp_36616, -⟩ := mvpoly_poly_coeff_le_lem_54 P q hP hq
  have h := congrArg (MvPolynomial.aeval x) h_step_hyp_36616
  simp only [map_add, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Fin.sum_univ_three] at h
  rw [h, add_sub_cancel_left]
  have t : ∀ i, v ((x i - algebraMap (PadicAlgCl p) F (q i)) *
      MvPolynomial.aeval x (S i)) < 1 := fun i => by
    rw [Valuation.map_mul]
    exact (mul_le_of_le_one_right' (mvpoly_poly_le_lem_278 v x hc hx _)).trans_lt (hxq i)
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (t 0) (t 1)) (t 2)

theorem mvpoly_poly_eq_lem_2124 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p)
    (hc : ∀ a : PadicAlgCl p, a ≠ 0 → v (algebraMap (PadicAlgCl p) F a) = 1)
    (hx : ∀ i, v (x i) ≤ 1) (hxq : ∀ i, v (x i - algebraMap (PadicAlgCl p) F (q i)) < 1)
    (hq : ∀ i, ‖q i‖ < 1) (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (h0 : ‖P.coeff 0‖ = 1) : v (MvPolynomial.aeval x P) = 1 := by
  have hc' : ∀ a : PadicAlgCl p, v (algebraMap (PadicAlgCl p) F a) ≤ 1 := fun a => by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hc a ha).le
  have hr := mvpoly_poly_prop_lem_128 v x q hc' hx hxq (fun i => (hq i).le) P hP
  have he := mvpoly_poly_coeff_lt_lem P q hP hq
  have coeff_ne_zero_of_val_lem : MvPolynomial.eval q P ≠ 0 := by
    intro h; rw [h, zero_sub, norm_neg, h0] at he; exact lt_irrefl _ he
  have h1 := hc _ coeff_ne_zero_of_val_lem
  rw [← sub_add_cancel (MvPolynomial.aeval x P)
    (algebraMap (PadicAlgCl p) F (MvPolynomial.eval q P)),
    Valuation.map_add_eq_of_lt_right _ (by rw [h1]; exact hr), h1]

theorem artin_galois_ne_zero_of_mvpoly_poly_lem_38 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : ArtinGaloisNs90 z c η Φ) (H : CoreArithmeticNs228 D z c)
    (hF : H.MatrixLinearNs364 η) {n : F} (hn : n ∈ core_arithmetic_eq_lem_236 z c η) {α : PadicAlgCl p} (hα : ArtinGaloisNs846 c α)
    (hu : H.u α n < 1) :
    ∃ e : PadicAlgCl p, e ≠ 0 ∧
      algebraMap (PadicAlgCl p) F e * n / (z - algebraMap (PadicAlgCl p) F α) ∈ core_arithmetic_eq_lem_236 z c η := by
  classical
  obtain ⟨hcst, IsConvexMeasureExistsPred82⟩ := artin_galois_ne_zero_of_prime_lem H hα
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hn
  obtain ⟨t, ht, h_step_hyp_27462⟩ := hF.value α hα
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → F, x = ![z, algebraMap (PadicAlgCl p) F c / z, η] :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin 3 → PadicAlgCl p, q = ![α, c / α, t] := ⟨_, rfl⟩
  rw [← hx] at hu
  have hx0 : x 0 = z := by rw [hx]; rfl
  have hx1 : x 1 = algebraMap (PadicAlgCl p) F c / z := by rw [hx]; rfl
  have hx2 : x 2 = η := by rw [hx]; rfl
  have polynomial_rings_eq_lem_1442 : q 0 = α := by rw [hq]; rfl
  have polynomial_rings_eq_lem_774 : q 1 = c / α := by rw [hq]; rfl
  have norm_le_lem_540 : q 2 = t := by rw [hq]; rfl
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : η = MvPolynomial.aeval x Φ := by rw [hx]; exact hE.root
  have hZne : z - algebraMap (PadicAlgCl p) F α ≠ 0 := fun h =>
    hE.free ⟨Polynomial.X - Polynomial.C α, Polynomial.X_sub_C_ne_zero α, by simpa using h⟩
  have hα0 : c ≠ 0 → α ≠ 0 := fun hc0 h => by
    rcases hα.2 with h' | h'
    · exact hc0 h'
    · rw [h, norm_zero] at h'; exact absurd h' (not_lt.mpr (norm_nonneg c))
  obtain ⟨e, he⟩ : ∃ e : PadicAlgCl p, e = if c = 0 then 1 else α := ⟨_, rfl⟩
  have he0 : e ≠ 0 := by
    rw [he]; split_ifs with hc0
    · exact one_ne_zero
    · exact hα0 hc0
  have h_le_hyp_10852 : ‖e‖ ≤ 1 := by
    rw [he]; split_ifs
    · simp
    · exact hα.1.le
  have h_norm_lt_hyp_58 : ‖c / α‖ < 1 := by
    by_cases hc0 : c = 0
    · simp [hc0]
    · rw [norm_div, div_lt_one (norm_pos_iff.mpr (hα0 hc0))]
      exact hα.2.resolve_left hc0
  have matrix_linear_lt_lem_254 : ∀ i, ‖q i‖ < 1 := by
    intro i; fin_cases i
    · show ‖q 0‖ < 1; rw [polynomial_rings_eq_lem_1442]; exact hα.1
    · show ‖q 1‖ < 1; rw [polynomial_rings_eq_lem_774]; exact h_norm_lt_hyp_58
    · show ‖q 2‖ < 1; rw [norm_le_lem_540]; exact ht
  have h_step_hyp_56714 : ∀ i, ‖q i‖ ≤ 1 := fun i => (matrix_linear_lt_lem_254 i).le
  have hw : algebraMap (PadicAlgCl p) F e * (x 1 - algebraMap (PadicAlgCl p) F (q 1)) =
      -x 1 * (z - algebraMap (PadicAlgCl p) F α) := by
    rw [hx1, polynomial_rings_eq_lem_774, he]
    split_ifs with hc0
    · simp [hc0]
    · have ha : algebraMap (PadicAlgCl p) F α ≠ 0 := (_root_.map_ne_zero _).mpr (hα0 hc0)
      have h_step_hyp_21172 : z ≠ 0 := fun h => hE.free ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h]⟩
      rw [map_div₀]
      field_simp
      ring
  have hcle : ∀ a : PadicAlgCl p, H.u α (algebraMap (PadicAlgCl p) F a) ≤ 1 := fun a => by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hcst a ha).le
  have h_step_hyp_52898 : H.u α (x 1 - algebraMap (PadicAlgCl p) F (q 1)) < 1 := by
    by_cases hc0 : c = 0
    · rw [hx1, polynomial_rings_eq_lem_774]; subst hc0; simp
    · have hα' := hα0 hc0
      have matrix_linear_eq_lem_13028 : H.u α z = 1 := by
        have e1 := Valuation.map_add_eq_of_lt_right (H.u α)
          (show H.u α (z - algebraMap (PadicAlgCl p) F α) <
            H.u α (algebraMap (PadicAlgCl p) F α) by rw [hcst α hα']; exact IsConvexMeasureExistsPred82)
        rwa [sub_add_cancel, hcst α hα'] at e1
      have hw1 : H.u α (x 1) ≤ 1 := by
        rw [hx1, Valuation.map_div, hcst c hc0, matrix_linear_eq_lem_13028, div_one]
      have h := congrArg (H.u α) hw
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_neg, hcst e he0, one_mul] at h
      rw [h]
      exact (mul_le_of_le_one_left' hw1).trans_lt IsConvexMeasureExistsPred82
  have hxq : ∀ i, H.u α (x i - algebraMap (PadicAlgCl p) F (q i)) < 1 := by
    intro i; fin_cases i
    · show H.u α (x 0 - algebraMap (PadicAlgCl p) F (q 0)) < 1; rw [hx0, polynomial_rings_eq_lem_1442]; exact IsConvexMeasureExistsPred82
    · exact h_step_hyp_52898
    · show H.u α (x 2 - algebraMap (PadicAlgCl p) F (q 2)) < 1; rw [hx2, norm_le_lem_540]; exact h_step_hyp_27462
  have h_le_hyp_15230 : ∀ i, H.u α (x i) ≤ 1 := fun i => by
    rw [← sub_add_cancel (x i) (algebraMap (PadicAlgCl p) F (q i))]
    exact (Valuation.map_add _ _ _).trans (max_le (hxq i).le (hcle _))
  have h_ne_zero_hyp_2002 := mvpoly_poly_eq_lem_2124 (H.u α) x q hcst h_le_hyp_15230 hxq matrix_linear_lt_lem_254 B hB hB0
  have h_exists_hyp_30 : MvPolynomial.aeval x B ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at h_ne_zero_hyp_2002; exact zero_ne_one h_ne_zero_hyp_2002
  rw [Valuation.map_div, h_ne_zero_hyp_2002, div_one] at hu
  have h_ne_zero_hyp_1368 : MvPolynomial.eval q A = 0 := by
    by_contra h
    have h2 := Valuation.map_sub_lt _ hu (mvpoly_poly_prop_lem_128 _ x q hcle h_le_hyp_15230 hxq h_step_hyp_56714 A hA)
    rw [sub_sub_cancel, hcst _ h] at h2
    exact lt_irrefl _ h2
  have h_eventually_hyp_172 : MvPolynomial.eval q Φ = t := by
    have h1 := mvpoly_poly_prop_lem_128 _ x q hcle h_le_hyp_15230 hxq h_step_hyp_56714 Φ hE.int
    rw [← witt_subspace_prop_of_mvpoly_poly_lem_138] at h1
    have h2 : H.u α (x 2 - algebraMap (PadicAlgCl p) F (q 2)) < 1 := hxq 2
    rw [hx2, norm_le_lem_540] at h2
    have h3 := Valuation.map_sub_lt _ h2 h1
    rw [sub_sub_sub_cancel_left, ← map_sub] at h3
    by_contra h
    rw [hcst _ (sub_ne_zero.mpr h)] at h3
    exact lt_irrefl _ h3
  obtain ⟨S, hS, h_step_hyp_146, -⟩ := mvpoly_poly_coeff_le_lem_54 A q hA h_step_hyp_56714
  obtain ⟨T, hT, h_mem_hyp_2332, val_fld_2864⟩ := mvpoly_poly_coeff_le_lem_54 Φ q hE.int h_step_hyp_56714
  have val_fld_6406 : ‖(T 2).coeff 0‖ < 1 := by
    have h := val_fld_2864 matrix_linear_lt_lem_254 2
    rw [← sub_add_cancel ((T 2).coeff 0) (Φ.coeff (Finsupp.single 2 1))]
    exact (prime_norm_sum_le_lem_4 _ _).trans_lt (max_lt h hE.one)
  have eA := congrArg (MvPolynomial.aeval x) h_step_hyp_146
  have val_fld_2292 := congrArg (MvPolynomial.aeval x) h_mem_hyp_2332
  simp only [map_add, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Fin.sum_univ_three, h_ne_zero_hyp_1368, h_eventually_hyp_172, map_zero, zero_add] at eA val_fld_2292
  rw [← witt_subspace_prop_of_mvpoly_poly_lem_138] at val_fld_2292
  rw [hx0, polynomial_rings_eq_lem_1442, hx2, norm_le_lem_540] at eA val_fld_2292
  have h_ideal_le_hyp_20 : ∀ m, ‖(MvPolynomial.C 1 - T 2).coeff m‖ ≤ 1 :=
    coeff_norm_le_of_mvpoly_poly_lem_8 (mvpoly_poly_le_of_prime_norm_lem_2 (by simp)) (hT 2)
  have h_norm_hyp_32 : ‖(MvPolynomial.C 1 - T 2).coeff 0‖ = 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_pos rfl]
    exact norm_eq_of_prime_lem_46 val_fld_6406
  have h_eq_hyp_734 := mvpoly_poly_eq_lem_2124 (H.u α) x q hcst h_le_hyp_15230 hxq matrix_linear_lt_lem_254 _ h_ideal_le_hyp_20 h_norm_hyp_32
  have hUne : MvPolynomial.aeval x (MvPolynomial.C 1 - T 2) ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at h_eq_hyp_734; exact zero_ne_one h_eq_hyp_734
  refine ⟨e, he0, (MvPolynomial.C 1 - T 2) *
      (MvPolynomial.C e * S 0 - MvPolynomial.X 1 * S 1) +
      S 2 * (MvPolynomial.C e * T 0 - MvPolynomial.X 1 * T 1),
    B * (MvPolynomial.C 1 - T 2), ?_, coeff_norm_le_of_mvpoly_poly_lem_4 hB h_ideal_le_hyp_20, ?_, ?_⟩
  · exact coeff_norm_le_of_mvpoly_poly_lem_2
      (coeff_norm_le_of_mvpoly_poly_lem_4 h_ideal_le_hyp_20 (coeff_norm_le_of_mvpoly_poly_lem_8 (coeff_norm_le_of_mvpoly_poly_lem_4 (mvpoly_poly_le_of_prime_norm_lem_2 h_le_hyp_10852)
        (hS 0)) (coeff_norm_le_of_mvpoly_poly_lem_4 (mvpoly_poly_le_of_prime_lem_4 1) (hS 1))))
      (coeff_norm_le_of_mvpoly_poly_lem_4 (hS 2) (coeff_norm_le_of_mvpoly_poly_lem_8 (coeff_norm_le_of_mvpoly_poly_lem_4 (mvpoly_poly_le_of_prime_norm_lem_2 h_le_hyp_10852)
        (hT 0)) (coeff_norm_le_of_mvpoly_poly_lem_4 (mvpoly_poly_le_of_prime_lem_4 1) (hT 1))))
  · have h : (B * (MvPolynomial.C 1 - T 2)).coeff 0 =
        B.coeff 0 * (MvPolynomial.C 1 - T 2).coeff 0 :=
      map_mul MvPolynomial.constantCoeff B _
    rw [h, norm_mul, hB0, h_norm_hyp_32, one_mul]
  · rw [← hx]
    simp only [map_add, map_mul, map_sub, map_one, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X] at hUne ⊢
    rw [mul_div_assoc', div_div, div_eq_div_iff (mul_ne_zero h_exists_hyp_30 hZne) (mul_ne_zero h_exists_hyp_30 hUne)]
    linear_combination (MvPolynomial.aeval x B) *
      (algebraMap (PadicAlgCl p) F e * (1 - MvPolynomial.aeval x (T 2)) * eA +
        (1 - MvPolynomial.aeval x (T 2)) * MvPolynomial.aeval x (S 1) * hw +
        algebraMap (PadicAlgCl p) F e * MvPolynomial.aeval x (S 2) * val_fld_2292 +
        MvPolynomial.aeval x (S 2) * MvPolynomial.aeval x (T 1) * hw)

theorem artin_galois_mem_of_ideal_lem_40 {R : Type} [CommRing R] (I : Ideal R) {Q d y : R} (hQ : Q ∈ I)
    (N : ℕ) (hy : y ∈ I ^ N) (h : (1 - Q) * d = y) : d ∈ I ^ N := by
  have key : ∀ k, k ≤ N → d ∈ I ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hd : d = y + Q * d := by rw [← h]; ring
      rw [hd]
      refine Ideal.add_mem _ (Ideal.pow_le_pow_right hk hy) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul hQ (ih (by omega))
  exact key N le_rfl

theorem ideal_exists_lem_16 {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (c x : R) (h : ∀ N : ℕ, x ∈ Ideal.span {c} ⊔ I ^ N) :
    ∃ r ∈ I, (1 - r) * x ∈ Ideal.span {c} := by
  set J := Ideal.span {c}
  have hmem : (Ideal.Quotient.mk J x : R ⧸ J) ∈
      ⨅ i : ℕ, I ^ i • (⊤ : Submodule R (R ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro i
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h i)
    have hx : (Ideal.Quotient.mk J x : R ⧸ J) = b • (1 : R ⧸ J) := by
      rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, Algebra.smul_def,
        mul_one, Ideal.Quotient.algebraMap_eq]
    rw [hx]
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff I _).mp hmem
  refine ⟨r, r.2, ?_⟩
  have h2 : Ideal.Quotient.mk J ((r : R) * x) = Ideal.Quotient.mk J x := by
    rw [map_mul]
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] at hr
    exact hr
  have h3 := Ideal.Quotient.eq.mp h2
  have e : (1 - (r : R)) * x = -((r : R) * x - x) := by ring
  rw [e]
  exact J.neg_mem h3

namespace ArtinGaloisNs1936

def primeDef_34 {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Subring (PadicAlgCl p) where
  carrier := {x | x ∈ L ∧ ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨L.mul_mem ha.1 hb.1, by
    rw [norm_mul]; exact (mul_le_mul ha.2 hb.2 (norm_nonneg _) zero_le_one).trans (by norm_num)⟩
  one_mem' := ⟨L.one_mem, by simp⟩
  add_mem' {a b} ha hb := ⟨L.add_mem ha.1 hb.1,
    (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨L.zero_mem, by simp⟩
  neg_mem' {a} ha := ⟨L.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

theorem finrank_norm_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L]
    {x : PadicAlgCl p} (hx : x ∈ L) (h0 : x ≠ 0) :
    ∃ m : ℤ, ‖x‖ ^ (finrank ℚ_[p] L).factorial = (p : ℝ) ^ m := by
  have hint : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have hn : (minpoly ℚ_[p] x).natDegree ≤ finrank ℚ_[p] L := by
    have h := minpoly.natDegree_le (A := ℚ_[p]) (⟨x, hx⟩ : L)
    rwa [IntermediateField.minpoly_eq] at h
  have hpos : 0 < (minpoly ℚ_[p] x).natDegree := minpoly.natDegree_pos hint
  have hc : (minpoly ℚ_[p] x).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint h0
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hpos hn
  have deriv_coeff_nat_deg_le_lem_6 : ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
    rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
      Real.rpow_inv_natCast_pow (norm_nonneg _) hpos.ne']
  refine ⟨-((minpoly ℚ_[p] x).coeff 0).valuation * k, ?_⟩
  rw [hk, pow_mul, deriv_coeff_nat_deg_le_lem_6, Padic.norm_eq_zpow_neg_valuation hc, ← zpow_natCast, ← zpow_mul]

theorem artin_galois_exists_of_prime_norm_lem {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p))
    {x y : PadicAlgCl p} (hx : x ∈ primeDef_34 L) (hy : y ∈ primeDef_34 L)
    (h0 : y ≠ 0) (hxy : ‖x‖ ≤ ‖y‖) : ∃ w ∈ primeDef_34 L, x = y * w := by
  refine ⟨x * y⁻¹, ⟨L.mul_mem hx.1 (L.inv_mem hy.1), ?_⟩, by field_simp⟩
  rw [norm_mul, norm_inv]
  exact mul_inv_le_one_of_le₀ hxy (norm_nonneg _)

theorem ideal_prop_of_prime_lem_4 {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L] :
    IsPrincipalIdealRing (primeDef_34 L) := by
  classical
  constructor
  intro I
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_isPrincipal
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hN : (finrank ℚ_[p] L).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hneg : ∀ (x : primeDef_34 L) (m : ℤ),
      ‖(x : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial = (p : ℝ) ^ m → m ≤ 0 := by
    intro x m hm
    have h1 : (p : ℝ) ^ m ≤ 1 := hm ▸ pow_le_one₀ (norm_nonneg _) x.2.2
    by_contra h
    exact absurd h1 (not_le.mpr (one_lt_zpow₀ hp1 (lt_of_not_ge h)))
  have hex : ∃ k : ℕ, ∃ y ∈ I, y ≠ 0 ∧
      ‖(y : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial = (p : ℝ) ^ (-(k : ℤ)) := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨m, hm⟩ := finrank_norm_eq_of_prime_lem_2 L y.2.1 (fun h => hy0 (Subtype.ext h))
    have hle := hneg y m hm
    exact ⟨(-m).toNat, y, hy, hy0, by rw [hm]; congr 1; omega⟩
  obtain ⟨y, hy, hy0, hyk⟩ := Nat.find_spec hex
  refine ⟨y, le_antisymm ?_ ?_⟩
  · intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    obtain ⟨m, hm⟩ := finrank_norm_eq_of_prime_lem_2 L x.2.1 (fun h => hx0 (Subtype.ext h))
    have hle := hneg x m hm
    have artin_galois_exists_of_submodule_matrix_lem := Nat.find_min' hex (m := (-m).toNat) ⟨x, hx, hx0, by rw [hm]; congr 1; omega⟩
    have hxy : ‖(x : PadicAlgCl p)‖ ≤ ‖(y : PadicAlgCl p)‖ := by
      have h2 : ‖(x : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial ≤
          ‖(y : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial := by
        rw [hm, hyk]; exact zpow_le_zpow_right₀ hp1.le (by omega)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hN).mp h2
    obtain ⟨w, hw, hxw⟩ := artin_galois_exists_of_prime_norm_lem L x.2 y.2
      (fun h => hy0 (Subtype.ext h)) hxy
    rw [Submodule.mem_span_singleton]
    exact ⟨⟨w, hw⟩, Subtype.ext (by simp [hxw, mul_comm])⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hy

theorem norm_exists_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (S : Finset (PadicAlgCl p)) :
    ∃ O : Subring (PadicAlgCl p), IsNoetherianRing O ∧ (∀ s ∈ S, ‖s‖ ≤ 1 → s ∈ O) ∧
      (∀ x ∈ O, ‖x‖ ≤ 1) ∧ ∀ x ∈ O, ∀ y ∈ O, y ≠ 0 → ‖x‖ ≤ ‖y‖ → ∃ w ∈ O, x = y * w := by
  classical
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (S : Set (PadicAlgCl p))) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have := ideal_prop_of_prime_lem_4 (IntermediateField.adjoin ℚ_[p] (S : Set (PadicAlgCl p)))
  refine ⟨primeDef_34 (IntermediateField.adjoin ℚ_[p] (S : Set (PadicAlgCl p))),
    inferInstance, fun s hs h1 => ⟨IntermediateField.subset_adjoin _ _ hs, h1⟩,
    fun x hx => hx.2, fun x hx y hy h0 hxy => artin_galois_exists_of_prime_norm_lem _ hx hy h0 hxy⟩

theorem prod_lt_lem_62 {A Γ₀ : Type*} [CommRing A] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation A Γ₀) {ι : Type*} (s : Finset ι) (a b : ι → A) (ha : ∀ i, v (a i) ≤ 1)
    (hb : ∀ i, v (b i) ≤ 1) (hab : ∀ i, v (a i - b i) < 1) :
    v (∏ i ∈ s, a i - ∏ i ∈ s, b i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [e]
    have hB : v (∏ i ∈ s, b i) ≤ 1 := by
      rw [map_prod]; exact Finset.prod_le_one fun i _ => hb i
    refine Valuation.map_add_lt v ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (ha j)) ih
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hB) (hab j)

theorem mvpoly_poly_lt_lem_16 {A Γ₀ R : Type*} [CommRing A]
    [LinearOrderedCommGroupWithZero Γ₀] [CommRing R] (v : Valuation A Γ₀) (f : R →+* A)
    (P : MvPolynomial (Fin 3) R) (hP : ∀ m, v (f (P.coeff m)) ≤ 1) (x y : Fin 3 → A)
    (hx : ∀ i, v (x i) ≤ 1) (hy : ∀ i, v (y i) ≤ 1) (hxy : ∀ i, v (x i - y i) < 1) :
    v (MvPolynomial.eval₂ f x P - MvPolynomial.eval₂ f y P) < 1 := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt v one_ne_zero fun d _ => ?_
  rw [← mul_sub, map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hP d)) ?_
  refine prod_lt_lem_62 v Finset.univ (fun i => x i ^ d i) (fun i => y i ^ d i)
    (fun i => by rw [map_pow]; exact pow_le_one' (hx i) _)
    (fun i => by rw [map_pow]; exact pow_le_one' (hy i) _) fun i => ?_
  show v (x i ^ d i - y i ^ d i) < 1
  induction d i with
  | zero => simp
  | succ n ih =>
    have e : x i ^ (n + 1) - y i ^ (n + 1) = x i ^ n * (x i - y i) + (x i ^ n - y i ^ n) * y i :=
      by ring
    rw [e]
    refine Valuation.map_add_lt v ?_ ?_
    · rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one' (hx i) _)) (hxy i)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hy i)) ih

theorem mvpoly_poly_prime_le_lem {p : ℕ} [Fact p.Prime] (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (prime_norm_sum_le_lem_4 _ _).trans (max_le ih (by simp))

theorem mvpoly_poly_norm_lt_lem_2 {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (h0 : ‖P.coeff 0‖ < 1) (x : Fin 3 → PadicAlgCl p)
    (hx : ∀ i, ‖x i‖ < 1) : ‖MvPolynomial.eval x P‖ < 1 := by
  classical
  rw [MvPolynomial.eval_eq']
  have term : ∀ d, ‖P.coeff d * ∏ i, x i ^ d i‖ < 1 := by
    intro d
    rw [norm_mul, norm_prod]
    by_cases hd : d = 0
    · subst hd; simpa using h0
    · obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
        by_contra h; exact hd (Finsupp.ext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
      have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, ‖x i ^ d i‖ < 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have h1 : ‖x j ^ d j‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (hx j) hj
        have h2 : ∏ i ∈ Finset.univ.erase j, ‖x i ^ d i‖ ≤ 1 := by
          refine Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ?_
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx i).le
        calc ‖x j ^ d j‖ * ∏ i ∈ Finset.univ.erase j, ‖x i ^ d i‖ ≤ ‖x j ^ d j‖ * 1 :=
              mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ < 1 := by rw [mul_one]; exact h1
      calc ‖P.coeff d‖ * ∏ i, ‖x i ^ d i‖ ≤ 1 * ∏ i, ‖x i ^ d i‖ :=
            mul_le_mul_of_nonneg_right (hP d) (Finset.prod_nonneg fun i _ => norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact mvpoly_poly_tot_deg_le_lem_206
  by_cases hs : P.support = ∅
  · rw [hs]; simp
  · have coeff_ne_zero_of_val_lem : P.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    set C := P.support.sup' coeff_ne_zero_of_val_lem fun d => ‖P.coeff d * ∏ i, x i ^ d i‖ with hC
    have val_fld_5610 : C < 1 := (Finset.sup'_lt_iff coeff_ne_zero_of_val_lem).mpr fun d _ => term d
    have val_fld_5594 : 0 ≤ C := le_trans (norm_nonneg _)
      (Finset.le_sup' (fun d => ‖P.coeff d * ∏ i, x i ^ d i‖) coeff_ne_zero_of_val_lem.choose_spec)
    exact lt_of_le_of_lt (norm_sum_le_of_prime_lem_12 _ _ C val_fld_5594 fun d hd =>
      Finset.le_sup' (fun d => ‖P.coeff d * ∏ i, x i ^ d i‖) hd) val_fld_5610

theorem mvpoly_poly_deriv_lt_lem_28 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : ArtinGaloisNs90 z (0 : PadicAlgCl p) η Φ)
    (H : CoreArithmeticNs228 D z 0) (hF : H.MatrixLinearNs364 η) :
    ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ MvPolynomial.eval ![0, 0, t] Φ = t ∧
      ‖1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)‖ = 1 := by
  classical
  set ι := algebraMap (PadicAlgCl p) F with hι
  have hIn : ArtinGaloisNs846 (0 : PadicAlgCl p) 0 := ⟨by simp, Or.inl rfl⟩
  obtain ⟨t, ht, hη⟩ := hF.value 0 hIn
  obtain ⟨hc, hz⟩ := artin_galois_ne_zero_of_prime_lem H hIn
  rw [map_zero, sub_zero] at hz
  have hc1 : ∀ s : PadicAlgCl p, H.u 0 (ι s) ≤ 1 := by
    intro s
    by_cases hs : s = 0
    · rw [hs, map_zero, Valuation.map_zero]; exact zero_le
    · exact (hc s hs).le
  have h_le_hyp_12562 : H.u 0 η ≤ 1 := by
    have e : η = (η - ι t) + ι t := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hη.le (hc1 t))
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : η = MvPolynomial.eval₂ ι ![z, 0, η] Φ := by
    have := hE.root
    rw [map_zero, zero_div, MvPolynomial.aeval_def] at this
    exact this
  have zmodDef_48 : ι (MvPolynomial.eval ![0, 0, t] Φ) =
      MvPolynomial.eval₂ ι (ι ∘ ![0, 0, t]) Φ := by
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
    rfl
  have hdiff : H.u 0 (η - ι (MvPolynomial.eval ![0, 0, t] Φ)) < 1 := by
    rw [zmodDef_48]
    conv_lhs => rw [witt_subspace_prop_of_mvpoly_poly_lem_138]
    refine mvpoly_poly_lt_lem_16 (H.u 0) ι Φ (fun m => hc1 _) _ _ ?_ ?_ ?_
    · intro i; fin_cases i
      · exact hz.le
      · simp
      · exact h_le_hyp_12562
    · intro i; exact hc1 _
    · intro i; fin_cases i
      · simpa using hz
      · simp
      · simpa using hη
  have hfix : MvPolynomial.eval ![0, 0, t] Φ = t := by
    by_contra coeff_ne_zero_of_val_lem
    have hne' : t - MvPolynomial.eval ![0, 0, t] Φ ≠ 0 := sub_ne_zero.mpr (Ne.symm coeff_ne_zero_of_val_lem)
    have h1 := hc _ hne'
    have e : ι (t - MvPolynomial.eval ![0, 0, t] Φ) =
        (η - ι (MvPolynomial.eval ![0, 0, t] Φ)) - (η - ι t) := by
      rw [map_sub]; ring
    rw [e] at h1
    have h2 := Valuation.map_sub (H.u 0) (η - ι (MvPolynomial.eval ![0, 0, t] Φ)) (η - ι t)
    rw [h1] at h2
    exact absurd (lt_of_le_of_lt h2 (max_lt hdiff hη)) (lt_irrefl 1)
  refine ⟨t, ht, hfix, ?_⟩
  have h_step_hyp_47216 : ‖MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)‖ < 1 := by
    refine mvpoly_poly_norm_lt_lem_2 _ (fun m => ?_) ?_ _ ?_
    · rw [MvPolynomial.coeff_pderiv, norm_mul]
      refine (mul_le_mul_of_nonneg_right (hE.int _) (norm_nonneg _)).trans ?_
      rw [one_mul]; exact_mod_cast mvpoly_poly_prime_le_lem _
    · rw [MvPolynomial.coeff_pderiv]
      simpa using hE.one
    · intro i; fin_cases i <;> simp [ht]
  set e := MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)
  apply le_antisymm
  · have := prime_norm_sum_le_lem_4 (1 : PadicAlgCl p) (-e)
    rw [← sub_eq_add_neg, norm_neg, norm_one] at this
    exact this.trans (max_le le_rfl h_step_hyp_47216.le)
  · have := prime_norm_sum_le_lem_4 (1 - e) e
    rw [sub_add_cancel, norm_one] at this
    by_contra hlt
    rw [not_le] at hlt
    exact absurd (this.trans_lt (max_lt hlt h_step_hyp_47216)) (lt_irrefl 1)

theorem mvpoly_poly_deriv_eq_lem_204 {R B : Type} [CommRing R] [CommRing B] (ι : R →+* B)
    (a b : B) (P : MvPolynomial (Fin 3) R) :
    derivative (MvPolynomial.eval₂ (C.comp ι) ![C a, C b, (X : B[X])] P) =
      MvPolynomial.eval₂ (C.comp ι) ![C a, C b, (X : B[X])] (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, derivative_mul, ih, Derivation.leibniz,
      MvPolynomial.pderiv_X]
    fin_cases i <;> simp <;> ring

theorem mvpoly_poly_eq_lem_866 {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R)
    (E : R[X]) :
    eval E (MvPolynomial.eval₂ (C.comp C) ![C X, C 0, (X : R[X][X])] P) =
      MvPolynomial.eval₂ C ![X, 0, E] P := by
  rw [← coe_evalRingHom, MvPolynomial.hom_eval₂]
  congr 1
  · ext r
    simp
  · funext i
    fin_cases i <;> simp

theorem mvpoly_poly_coeff_eq_lem_208 {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R)
    {E : R[X]} {t : R} (hE : E.coeff 0 = t) :
    (MvPolynomial.eval₂ C ![X, 0, E] P).coeff 0 = MvPolynomial.eval ![0, 0, t] P := by
  rw [← constantCoeff_apply, MvPolynomial.hom_eval₂]
  have h1 : (constantCoeff : R[X] →+* R).comp C = RingHom.id R := by
    ext r
    simp
  have h2 : (fun i => constantCoeff (![X, 0, E] i)) = ![(0 : R), 0, t] := by
    funext i
    fin_cases i <;> simp [hE]
  rw [h1, h2]
  rfl

theorem mvpoly_poly_coeff_dvd_lem_2 {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R)
    {t w : R} (h0 : MvPolynomial.eval ![0, 0, t] P = t)
    (hu : w * (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 P)) = 1) :
    ∃ E : ℕ → R[X], ∀ N, (E N).coeff 0 = t ∧
      X ^ (N + 1) ∣ MvPolynomial.eval₂ C ![X, 0, E N] P - E N ∧
      X ^ (N + 1) ∣ E (N + 1) - E N := by
  set G : R[X] → R[X] := fun E => MvPolynomial.eval₂ C ![X, 0, E] P - E with hG
  set Ψ : R[X][X] := MvPolynomial.eval₂ (C.comp C) ![C X, C 0, (X : R[X][X])] P with hΨ
  have hg : ∀ E, (Ψ - X).eval E = G E := by
    intro E
    rw [eval_sub, eval_X, hΨ, mvpoly_poly_eq_lem_866]
  have hd : ∀ E, (derivative (Ψ - X)).eval E =
      MvPolynomial.eval₂ C ![X, 0, E] (MvPolynomial.pderiv 2 P) - 1 := by
    intro E
    rw [derivative_sub, derivative_X, hΨ, mvpoly_poly_deriv_eq_lem_204, eval_sub, eval_one,
      mvpoly_poly_eq_lem_866]
  let E : ℕ → R[X] := fun N => Nat.rec (C t) (fun _ e => e + C w * G e) N
  have h_step_hyp_4904 : E 0 = C t := rfl
  have h_log_sum_mem_hyp_16 : ∀ N, E (N + 1) = E N + C w * G (E N) := fun _ => rfl
  have key : ∀ N, (E N).coeff 0 = t ∧ X ^ (N + 1) ∣ G (E N) := by
    intro N
    induction N with
    | zero =>
      refine ⟨by simp [h_step_hyp_4904], ?_⟩
      rw [zero_add, pow_one, X_dvd_iff, h_step_hyp_4904, hG]
      simp only
      rw [coeff_sub, mvpoly_poly_coeff_eq_lem_208 P (coeff_C_zero), h0, coeff_C_zero, sub_self]
    | succ N ih =>
      obtain ⟨hc, h_step_hyp_42908⟩ := ih
      have hX : X ∣ G (E N) := (dvd_pow_self X (Nat.succ_ne_zero N)).trans h_step_hyp_42908
      have h_step_hyp_61424 : (G (E N)).coeff 0 = 0 := X_dvd_iff.mp hX
      refine ⟨?_, ?_⟩
      · rw [h_log_sum_mem_hyp_16, coeff_add, coeff_C_mul, h_step_hyp_61424, mul_zero, add_zero, hc]
      · obtain ⟨Q, hQ⟩ := h_step_hyp_42908
        have hL : X ∣ 1 + (derivative (Ψ - X)).eval (E N) * C w := by
          rw [X_dvd_iff, hd, coeff_add, coeff_one_zero, mul_comm, coeff_C_mul, coeff_sub,
            coeff_one_zero, mvpoly_poly_coeff_eq_lem_208 (MvPolynomial.pderiv 2 P) hc]
          linear_combination -hu
        obtain ⟨L, hL⟩ := hL
        obtain ⟨k, hk⟩ := binomExpansion (Ψ - X) (E N) (C w * G (E N))
        rw [hg, hg, ← h_log_sum_mem_hyp_16] at hk
        rw [hk, hQ]
        exact ⟨Q * L + k * C w ^ 2 * X ^ N * Q ^ 2, by linear_combination (X ^ (N + 1) * Q) * hL⟩
  refine ⟨E, fun N => ⟨(key N).1, (key N).2, ?_⟩⟩
  rw [h_log_sum_mem_hyp_16, add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (key N).2 _

theorem mvpoly_poly_eq_lem_1664 {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (P : MvPolynomial (Fin 3) O) (E : O[X]) :
    MvPolynomial.aeval ![X, 0, E.map O.subtype] (MvPolynomial.map O.subtype P) =
      (MvPolynomial.eval₂ C ![X, 0, E] P).map O.subtype := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← coe_mapRingHom, MvPolynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun x => by simp
  · funext i
    fin_cases i <;> simp

theorem mvpoly_poly_eq_lem_2504 {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (P : MvPolynomial (Fin 3) O) (x : O) :
    MvPolynomial.eval ![0, 0, (x : PadicAlgCl p)] (MvPolynomial.map O.subtype P) =
      O.subtype (MvPolynomial.eval ![0, 0, x] P) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.hom_eval₂]
  congr 1
  funext i
  fin_cases i <;> simp


theorem mvpoly_poly_coeff_exists_lem_30 {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hΦ : ∀ m, Φ.coeff m ∈ O) {t w : PadicAlgCl p}
    (ht : t ∈ O) (hw : w ∈ O) (h0 : MvPolynomial.eval ![0, 0, t] Φ = t)
    (hu : w * (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)) = 1) :
    ∃ e : ℕ → (PadicAlgCl p)[X], (∀ N n, (e N).coeff n ∈ O) ∧ (∀ N, (e N).coeff 0 = t) ∧
      (∀ N, ∃ q : (PadicAlgCl p)[X], (∀ n, q.coeff n ∈ O) ∧
        MvPolynomial.aeval ![X, 0, e N] Φ - e N = X ^ N * q) ∧
      ∀ N, ∃ q : (PadicAlgCl p)[X], (∀ n, q.coeff n ∈ O) ∧ e (N + 1) - e N = X ^ N * q := by
  have hlift : Φ ∈ Set.range (MvPolynomial.map O.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_, hΦ m⟩, rfl⟩
  obtain ⟨P, rfl⟩ := hlift
  have h_deriv_hyp_28 : MvPolynomial.eval ![0, 0, (⟨t, ht⟩ : O)] P = ⟨t, ht⟩ :=
    Subtype.ext ((mvpoly_poly_eq_lem_2504 O P ⟨t, ht⟩).symm.trans h0)
  have hu' : (⟨w, hw⟩ : O) * (1 - MvPolynomial.eval ![0, 0, (⟨t, ht⟩ : O)]
      (MvPolynomial.pderiv 2 P)) = 1 := by
    rw [MvPolynomial.pderiv_map] at hu
    have h := mvpoly_poly_eq_lem_2504 O (MvPolynomial.pderiv 2 P) ⟨t, ht⟩
    apply Subtype.ext
    push_cast
    rw [h] at hu
    exact hu
  obtain ⟨E, hE⟩ := mvpoly_poly_coeff_dvd_lem_2 P h_deriv_hyp_28 hu'
  have hc : ∀ (f : O[X]) n, (f.map O.subtype).coeff n ∈ O := fun f n => by
    rw [coeff_map]
    exact SetLike.coe_mem _
  refine ⟨fun N => (E N).map O.subtype, fun N n => hc _ n, fun N => ?_, fun N => ?_,
    fun N => ?_⟩
  · rw [coeff_map, (hE N).1]
    rfl
  · obtain ⟨Q, hQ⟩ := (hE N).2.1
    refine ⟨(X * Q).map O.subtype, hc _, ?_⟩
    rw [mvpoly_poly_eq_lem_1664, ← Polynomial.map_sub, hQ, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_pow, map_X, pow_succ, mul_assoc]
  · obtain ⟨Q, hQ⟩ := (hE N).2.2
    refine ⟨(X * Q).map O.subtype, hc _, ?_⟩
    rw [← Polynomial.map_sub, hQ, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      map_X, pow_succ, mul_assoc]

theorem artin_galois_prop_of_mvpoly_poly_lem_116 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (O : Subring (PadicAlgCl p)) (hO : ∀ x ∈ O, ‖x‖ ≤ 1)
    (w : Valuation F Γ) (hw1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → w (algebraMap _ F t) ≤ 1)
    (core_arithmetic_exists_lem_718 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → w (algebraMap _ F t) < 1)
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hΦ : ∀ m, Φ.coeff m ∈ O)
    (matrix_linear_le_lem_796 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) {z η : F} (hz : w z < 1) (hη : w η < 1)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : η = MvPolynomial.aeval ![z, 0, η] Φ) (N : ℕ) (e q : (PadicAlgCl p)[X])
    (he : ∀ n, e.coeff n ∈ O) (he0 : ‖e.coeff 0‖ < 1) (hq : ∀ n, q.coeff n ∈ O)
    (hf : MvPolynomial.aeval ![X, 0, e] Φ - e = X ^ N * q) :
    ∃ Q : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, Q.coeff m ∈ O) ∧
      w (MvPolynomial.aeval ![z, 0, η] Q) < 1 ∧
      (1 - MvPolynomial.aeval ![z, 0, η] Q) * (η - aeval z e) = z ^ N * aeval z q ∧
      w (η - aeval z e) ≤ w z ^ N := by
  classical
  set K := PadicAlgCl p
  set S : MvPolynomial (Fin 3) K := Polynomial.aeval (MvPolynomial.X 0) e with h_step_hyp_43226
  set Q : MvPolynomial (Fin 3) K := ∑ m ∈ Φ.support, MvPolynomial.C (Φ.coeff m) *
    MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
    ∑ i ∈ Finset.range (m 2), MvPolynomial.X 2 ^ i * S ^ (m 2 - 1 - i) with h_step_hyp_55996
  set E : F := aeval z e with h_step_hyp_46612
  set T : Subring (MvPolynomial (Fin 3) K) := (MvPolynomial.map O.subtype).range
  have hX : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin 3) K) ∈ T :=
    fun i => ⟨MvPolynomial.X i, MvPolynomial.map_X _ _⟩
  have hC : ∀ c ∈ O, (MvPolynomial.C c : MvPolynomial (Fin 3) K) ∈ T :=
    fun c hc => ⟨MvPolynomial.C ⟨c, hc⟩, MvPolynomial.map_C _ _⟩
  have hS : S ∈ T := by
    rw [h_step_hyp_43226, aeval_eq_sum_range]
    refine T.sum_mem fun i _ => ?_
    rw [MvPolynomial.smul_eq_C_mul]
    exact T.mul_mem (hC _ (he i)) (T.pow_mem (hX 0) _)
  have h_step_hyp_55370 : Q ∈ T := by
    refine T.sum_mem fun m _ => ?_
    refine T.mul_mem (T.mul_mem (T.mul_mem (hC _ (hΦ m)) (T.pow_mem (hX 0) _))
      (T.pow_mem (hX 1) _)) (T.sum_mem fun i _ => ?_)
    exact T.mul_mem (T.pow_mem (hX 2) _) (T.pow_mem hS _)
  have h_sum_hyp_216 : MvPolynomial.aeval ![z, 0, η] S = E := by
    rw [h_step_hyp_43226, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    rfl
  have h_eq_hyp_7032 : MvPolynomial.aeval ![z, 0, η] Q = ∑ m ∈ Φ.support, algebraMap K F (Φ.coeff m) *
      z ^ m 0 * 0 ^ m 1 * ∑ i ∈ Finset.range (m 2), η ^ i * E ^ (m 2 - 1 - i) := by
    simp only [h_step_hyp_55996, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, h_sum_hyp_216]
    rfl
  have h_sum_hyp_40 : ∀ a : Fin 3 → F, MvPolynomial.aeval a Φ = ∑ m ∈ Φ.support,
      algebraMap K F (Φ.coeff m) * (a 0 ^ m 0 * a 1 ^ m 1 * a 2 ^ m 2) := by
    intro a
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
    simp [Fin.prod_univ_three]
    rfl
  have hdiff : MvPolynomial.aeval ![z, 0, η] Q * (η - E) =
      MvPolynomial.aeval ![z, 0, η] Φ - MvPolynomial.aeval ![z, 0, E] Φ := by
    rw [h_eq_hyp_7032, h_sum_hyp_40, h_sum_hyp_40, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc, geom_sum₂_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hfv : MvPolynomial.aeval ![z, 0, E] Φ - E = z ^ N * aeval z q := by
    have h := congrArg (Polynomial.aeval z) hf
    rw [map_sub, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, map_mul, map_pow, aeval_X] at h
    have h_eq_hyp_9734 : (fun i => (Polynomial.aeval z) (![X, 0, e] i)) = ![z, 0, E] := by
      funext i
      fin_cases i <;> simp [h_step_hyp_46612]
    rw [h_eq_hyp_9734] at h
    exact h
  have coreArithmeticDef_2274 : (1 - MvPolynomial.aeval ![z, 0, η] Q) * (η - E) = z ^ N * aeval z q := by
    linear_combination witt_subspace_prop_of_mvpoly_poly_lem_138 - hdiff + hfv
  have hlt : ∀ a b : Γ, a ≤ 1 → b < 1 → a * b < 1 :=
    fun a b ha hb => (mul_le_of_le_one_left' ha).trans_lt hb
  have hlt' : ∀ a b : Γ, a < 1 → b ≤ 1 → a * b < 1 :=
    fun a b ha hb => by rw [mul_comm]; exact hlt b a hb ha
  have hc : ∀ m, w (algebraMap K F (Φ.coeff m)) ≤ 1 := fun m => hw1 _ (hO _ (hΦ m))
  have hE : w E < 1 := by
    rw [h_step_hyp_46612, aeval_eq_sum_range]
    refine w.map_sum_lt one_ne_zero fun i _ => ?_
    rw [Algebra.smul_def, w.map_mul, w.map_pow]
    rcases i with _ | i
    · rw [pow_zero, mul_one]
      exact core_arithmetic_exists_lem_718 _ he0
    · exact hlt _ _ (hw1 _ (hO _ (he _))) (pow_lt_one' hz (Nat.succ_ne_zero _))
  have hqv : w (aeval z q) ≤ 1 := by
    rw [aeval_eq_sum_range]
    refine w.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, w.map_mul, w.map_pow]
    exact mul_le_one' (hw1 _ (hO _ (hq _))) (pow_le_one' hz.le _)
  have h_mem_hyp_2872 : w (MvPolynomial.aeval ![z, 0, η] Q) < 1 := by
    rw [h_eq_hyp_7032]
    refine w.map_sum_lt one_ne_zero fun m _ => ?_
    have hsum : w (∑ i ∈ Finset.range (m 2), η ^ i * E ^ (m 2 - 1 - i)) ≤ 1 := by
      refine w.map_sum_le fun i _ => ?_
      rw [w.map_mul, w.map_pow, w.map_pow]
      exact mul_le_one' (pow_le_one' hη.le _) (pow_le_one' hE.le _)
    by_cases h1 : m 1 = 0
    · by_cases h0 : m 0 = 0
      · rw [h0, h1]
        simp only [pow_zero, mul_one]
        by_cases h2 : m 2 = 1
        · have hm : m = Finsupp.single 2 1 := by
            ext i
            fin_cases i <;> simp [h0, h1, h2]
          rw [h2, hm]
          simpa using core_arithmetic_exists_lem_718 _ matrix_linear_le_lem_796
        · rw [w.map_mul]
          refine hlt _ _ (hc m) (w.map_sum_lt one_ne_zero fun i hi => ?_)
          rw [Finset.mem_range] at hi
          rw [w.map_mul, w.map_pow, w.map_pow]
          rcases i with _ | i
          · rw [pow_zero, one_mul]
            exact pow_lt_one' hE (by omega)
          · exact hlt' _ _ (pow_lt_one' hη (Nat.succ_ne_zero _)) (pow_le_one' hE.le _)
      · rw [h1, pow_zero, mul_one, w.map_mul, w.map_mul, w.map_pow]
        exact hlt' _ _ (hlt _ _ (hc m) (pow_lt_one' hz h0)) hsum
    · rw [zero_pow h1]
      simp
  have h_step_hyp_4758 : w (1 - MvPolynomial.aeval ![z, 0, η] Q) = 1 := w.map_one_sub_of_lt h_mem_hyp_2872
  refine ⟨Q, ?_, h_mem_hyp_2872, coreArithmeticDef_2274, ?_⟩
  · obtain ⟨Q', hQ'⟩ := h_step_hyp_55370
    intro m
    rw [← hQ', MvPolynomial.coeff_map]
    exact (Q'.coeff m).2
  · have h := congrArg w coreArithmeticDef_2274
    rw [w.map_mul, h_step_hyp_4758, one_mul, w.map_mul, w.map_pow] at h
    rw [h]
    exact mul_le_of_le_one_right' hqv

theorem artin_galois_dvd_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (e : ℕ → (PadicAlgCl p)[X])
    (hs : ∀ N, ∃ q : (PadicAlgCl p)[X], e (N + 1) - e N = X ^ N * q) (N M : ℕ) (hM : N ≤ M) :
    X ^ N ∣ e M - e N := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    obtain ⟨q, hq⟩ := hs M
    have h1 : X ^ N ∣ e (M + 1) - e M := by
      rw [hq]
      exact Dvd.dvd.mul_right (pow_dvd_pow X hNM) q
    have e2 : e (M + 1) - e N = (e (M + 1) - e M) + (e M - e N) := by ring
    rw [e2]
    exact dvd_add h1 ih

theorem mvpoly_poly_coeff_eq_lem_156 {p : ℕ} [Fact p.Prime]
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (a b : (PadicAlgCl p)[X]) (N : ℕ)
    (h : X ^ N ∣ a - b) (n : ℕ) (hn : n < N) :
    (MvPolynomial.aeval ![X, 0, a] A).coeff n = (MvPolynomial.aeval ![X, 0, b] A).coeff n := by
  have hab : Ideal.Quotient.mkₐ (PadicAlgCl p) (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) a =
      Ideal.Quotient.mkₐ (PadicAlgCl p) (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) b := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact h
  have h_eq_hyp_9734 : (fun i => Ideal.Quotient.mkₐ (PadicAlgCl p)
      (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) (![X, 0, a] i)) =
      fun i => Ideal.Quotient.mkₐ (PadicAlgCl p)
        (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) (![X, 0, b] i) := by
    funext i
    fin_cases i <;> simp [hab]
  have h2 := MvPolynomial.comp_aeval_apply ![X, 0, a]
    (Ideal.Quotient.mkₐ (PadicAlgCl p) (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N})) A
  rw [h_eq_hyp_9734, ← MvPolynomial.comp_aeval_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at h2
  have h3 := Polynomial.X_pow_dvd_iff.mp h2 n hn
  rw [Polynomial.coeff_sub, sub_eq_zero] at h3
  exact h3

theorem mvpoly_poly_le_lem_244 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, v (algebraMap (PadicAlgCl p) F (A.coeff m)) ≤ 1) (x y : Fin 3 → F) (c : Γ)
    (hx : ∀ i, v (x i) ≤ 1) (hy : ∀ i, v (y i) ≤ 1) (hxy : ∀ i, v (x i - y i) ≤ c) :
    v (MvPolynomial.aeval x A - MvPolynomial.aeval y A) ≤ c := by
  let S : Submonoid (F × F) :=
    { carrier := {q | v q.1 ≤ 1 ∧ v q.2 ≤ 1 ∧ v (q.1 - q.2) ≤ c}
      one_mem' := by simp
      mul_mem' := by
        rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨ha, ha', prop_fld_1970⟩ ⟨hb, hb', h_ne_zero_hyp_1932⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [Prod.fst_mul, map_mul]
          exact mul_le_one' ha hb
        · simp only [Prod.snd_mul, map_mul]
          exact mul_le_one' ha' hb'
        · simp only [Prod.fst_mul, Prod.snd_mul]
          have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
          rw [e]
          refine (v.map_add _ _).trans (max_le ?_ ?_)
          · rw [map_mul]
            calc v a * v (b - b') ≤ 1 * c := mul_le_mul' ha h_ne_zero_hyp_1932
              _ = c := one_mul c
          · rw [map_mul]
            calc v (a - a') * v b' ≤ c * 1 := mul_le_mul' prop_fld_1970 hb'
              _ = c := mul_one c }
  have hmono : ∀ d : Fin 3 →₀ ℕ, (∏ i, (x i, y i) ^ d i) ∈ S := fun d =>
    Submonoid.prod_mem S fun i _ => Submonoid.pow_mem S ⟨hx i, hy i, hxy i⟩ _
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  refine v.map_sum_le fun d _ => ?_
  have h3 := (hmono d).2.2
  have e1 : (∏ i, (x i, y i) ^ d i).1 = ∏ i, x i ^ d i := by simp [Prod.fst_prod]
  have e2 : (∏ i, (x i, y i) ^ d i).2 = ∏ i, y i ^ d i := by simp [Prod.snd_prod]
  rw [e1, e2] at h3
  rw [← mul_sub, map_mul]
  calc _ ≤ 1 * c := mul_le_mul' (hA d) h3
    _ = c := one_mul c

theorem norm_iff_of_log_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, IsPolynomialRingsIffPred48 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, matrixLinearDef_900 (v (algebraMap _ F t)) = Real.log ‖t‖)
    (s t : PadicAlgCl p) :
    v (algebraMap _ F s) ≤ v (algebraMap _ F t) ↔ ‖s‖ ≤ ‖t‖ := by
  by_cases hs : s = 0
  · simp [hs]
  by_cases ht : t = 0
  · simp [ht, hs]
  rw [nat_deg_val_le_lem_2 v hr hn hs, nat_deg_val_le_lem_2 v hr hn ht, artin_galois_iff_lem_486]
  have hs' := norm_pos_iff.mpr hs
  have ht' := norm_pos_iff.mpr ht
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact ((Real.log_lt_log_iff hs' ht').mp h).le
    · exact (Real.log_le_log_iff hs' ht').mp h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl (Real.log_lt_log hs' h)
    · exact Or.inr ⟨by rw [h], le_rfl⟩

theorem artin_galois_prop_of_mvpoly_poly_lem_360 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    (H : CoreArithmeticNs228 D z 0) (hF : H.MatrixLinearNs364 η) (e : ℕ → (PadicAlgCl p)[X])
    (he : ∀ N n, ‖(e N).coeff n‖ ≤ 1)
    (hs : ∀ N, ∃ q : (PadicAlgCl p)[X], (∀ n, ‖q.coeff n‖ ≤ 1) ∧ e (N + 1) - e N = X ^ N * q)
    (h_eq_hyp_3334 : ∀ N (ρ : PadicAlgCl p), ConvexMeasureNs1540 0 0 ρ →
      H.v 0 ρ (η - aeval z (e N)) ≤ H.v 0 ρ z ^ N)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) {C : PadicAlgCl p}
    (hC : C ≠ 0) (core_arithmetic_eq_lem_15176 : ∀ ρ : PadicAlgCl p, ConvexMeasureNs1540 0 0 ρ →
      H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] A) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F C))
    (N n : ℕ) (hn : n < N) :
    ‖(MvPolynomial.aeval ![X, 0, e N] A).coeff n‖ ≤ ‖C‖ := by
  have hs' : ∀ K, ∃ q : (PadicAlgCl p)[X], e (K + 1) - e K = X ^ K * q :=
    fun K => (hs K).imp fun q hq => hq.2
  set f : ℕ → (PadicAlgCl p)[X] := fun M => MvPolynomial.aeval ![X, 0, e M] A with h_step_hyp_24744
  show ‖(f N).coeff n‖ ≤ ‖C‖
  have h_lt_hyp_366 : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have key : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → ‖(f N).coeff n‖ * ‖ρ‖ ^ n ≤ ‖C‖ := by
    intro ρ h_lt_hyp_894 h_le_hyp_10326
    have h_ne_zero_hyp_1368 : ConvexMeasureNs1540 0 0 ρ := ⟨Or.inr rfl, h_lt_hyp_894, h_le_hyp_10326, by simpa using norm_pos_iff.mpr h_lt_hyp_894⟩
    obtain ⟨M0, prop_fld_1538⟩ := exists_pow_lt_of_lt_one h_lt_hyp_366 h_le_hyp_10326
    have h_ne_zero_hyp_1556 : ‖ρ‖ ^ (max N M0) ≤ ‖C‖ :=
      (pow_le_pow_of_le_one (norm_nonneg _) h_le_hyp_10326.le (le_max_right _ _)).trans prop_fld_1538.le
    have hr := H.real 0 ρ
    have hnm := H.norm 0 ρ
    have hcmp := norm_iff_of_log_prime_lem (H.v 0 ρ) hr hnm
    have matrix_linear_le_lem_796 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v 0 ρ (algebraMap _ F t) ≤ 1 := fun t ht => by
      have h1 := (hcmp t 1).mpr (by simpa using ht)
      simpa using h1
    have hz : H.v 0 ρ z = H.v 0 ρ (algebraMap _ F ρ) := by
      have h1 := mvpoly_poly_le_lem_140 H h_ne_zero_hyp_1368 X
      rw [aeval_X] at h1
      rw [h1, nat_deg_val_le_lem_2 (H.v 0 ρ) hr hnm h_lt_hyp_894]
      simp [matrixLinearDef_1624, ex]
    have matrix_linear_eq_lem_13028 : H.v 0 ρ z ≤ 1 := by
      rw [hz]
      exact matrix_linear_le_lem_796 ρ h_le_hyp_10326.le
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ P : (PadicAlgCl p)[X], (∀ k, ‖P.coeff k‖ ≤ 1) → H.v 0 ρ (aeval z P) ≤ 1 := by
      intro P hP
      rw [aeval_eq_sum_range]
      refine (H.v 0 ρ).map_sum_le fun k _ => ?_
      rw [Algebra.smul_def, map_mul, map_pow]
      exact mul_le_one' (matrix_linear_le_lem_796 _ (hP k)) (pow_le_one' matrix_linear_eq_lem_13028 _)
    have h_eq_hyp_9026 : (fun i => aeval z (![X, 0, e (max N M0)] i)) =
        ![z, 0, aeval z (e (max N M0))] := by
      funext i
      fin_cases i <;> simp
    have hfM : aeval z (f (max N M0)) = MvPolynomial.aeval ![z, 0, aeval z (e (max N M0))] A := by
      show aeval z (MvPolynomial.aeval ![X, 0, e (max N M0)] A) = _
      rw [MvPolynomial.comp_aeval_apply, h_eq_hyp_9026]
    have hdiff : H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] A - aeval z (f (max N M0))) ≤
        H.v 0 ρ (algebraMap _ F (ρ ^ (max N M0))) := by
      rw [hfM, map_pow, map_pow, ← hz]
      refine (mvpoly_poly_le_lem_244 (H.v 0 ρ) A (fun m => matrix_linear_le_lem_796 _ (hA m)) _ _ _ ?_ ?_ ?_).trans
        (h_eq_hyp_3334 (max N M0) ρ h_ne_zero_hyp_1368)
      · intro i
        fin_cases i
        · simpa using matrix_linear_eq_lem_13028
        · simp
        · simpa using (hF.small 0 ρ h_ne_zero_hyp_1368).le
      · intro i
        fin_cases i
        · simpa using matrix_linear_eq_lem_13028
        · simp
        · simpa using matrix_linear_eq_of_mvpoly_poly_lem_444 (e (max N M0)) (he (max N M0))
      · intro i
        fin_cases i <;> simp
    have h_step_hyp_1540 : H.v 0 ρ (aeval z (f (max N M0))) ≤
        max (H.v 0 ρ (algebraMap _ F C)) (H.v 0 ρ (algebraMap _ F (ρ ^ (max N M0)))) := by
      have e' : aeval z (f (max N M0)) = MvPolynomial.aeval ![z, 0, η] A -
          (MvPolynomial.aeval ![z, 0, η] A - aeval z (f (max N M0))) := by ring
      rw [e']
      exact ((H.v 0 ρ).map_sub _ _).trans (max_le_max (core_arithmetic_eq_lem_15176 ρ h_ne_zero_hyp_1368) hdiff)
    by_cases ha : (f N).coeff n = 0
    · rw [ha, norm_zero, zero_mul]
      exact h_lt_hyp_366.le
    have haM : (f (max N M0)).coeff n = (f N).coeff n :=
      mvpoly_poly_coeff_eq_lem_156 A (e (max N M0)) (e N) N
        (artin_galois_dvd_of_prime_lem_6 e hs' N (max N M0) (le_max_left _ _)) n hn
    have hex : ex 0 (f (max N M0)) = f (max N M0) := by simp [ex]
    have hle := log_coeff_le_of_prime_lem (0 : PadicAlgCl p) (Real.log ‖ρ‖) 0 (f (max N M0)) n
      (by rw [hex, haM]; exact ha)
    rw [hex, haM, ← mvpoly_poly_le_lem_140 H h_ne_zero_hyp_1368] at hle
    have zmodDef_48 : H.v 0 ρ (algebraMap _ F ((f N).coeff n * ρ ^ n)) =
        mk (Real.log ‖(f N).coeff n‖ + (n : ℝ) * Real.log ‖ρ‖) ((0 : ℤ) * (n : ℤ)) := by
      rw [nat_deg_val_le_lem_2 (H.v 0 ρ) hr hnm (mul_ne_zero ha (pow_ne_zero _ h_lt_hyp_894)), norm_mul, norm_pow,
        Real.log_mul (norm_ne_zero_iff.mpr ha) (pow_ne_zero _ (norm_ne_zero_iff.mpr h_lt_hyp_894)),
        Real.log_pow, zero_mul]
    rw [← zmodDef_48] at hle
    rcases le_max_iff.mp (hle.trans h_step_hyp_1540) with h | h
    · rw [← norm_pow, ← norm_mul]
      exact (hcmp _ _).mp h
    · rw [← norm_pow, ← norm_mul]
      exact ((hcmp _ _).mp h).trans (by rw [norm_pow]; exact h_ne_zero_hyp_1556)
  refine not_lt.mp fun hlt => ?_
  obtain ⟨q, polynomial_rings_eq_lem_1442, polynomial_rings_eq_lem_774⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hr1 : 1 < ‖(f N).coeff n‖ / ‖C‖ := (one_lt_div h_lt_hyp_366).mpr hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((‖q‖ ^ n)⁻¹) hr1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq q (Nat.succ_pos k)
  have h_norm_hyp_176 : ‖ρ‖ ^ (k + 1) = ‖q‖ := by rw [← norm_pow, hρ]
  have h_lt_hyp_894 : ρ ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (Nat.succ_ne_zero k)] at h_norm_hyp_176
    rw [← h_norm_hyp_176] at polynomial_rings_eq_lem_1442
    exact lt_irrefl _ polynomial_rings_eq_lem_1442
  have h_le_hyp_10326 : ‖ρ‖ < 1 := by
    refine not_le.mp fun h1 => ?_
    have := one_le_pow₀ (n := k + 1) h1
    rw [h_norm_hyp_176] at this
    exact absurd polynomial_rings_eq_lem_774 (not_lt.mpr this)
  have h_step_hyp_12932 : ‖(f N).coeff n‖ ^ (k + 1) * ‖q‖ ^ n ≤ ‖C‖ ^ (k + 1) := by
    calc ‖(f N).coeff n‖ ^ (k + 1) * ‖q‖ ^ n = (‖(f N).coeff n‖ * ‖ρ‖ ^ n) ^ (k + 1) := by
          rw [mul_pow, ← pow_mul, mul_comm n, pow_mul, h_norm_hyp_176]
      _ ≤ ‖C‖ ^ (k + 1) := pow_le_pow_left₀ (by positivity) (key ρ h_lt_hyp_894 h_le_hyp_10326) (k + 1)
  have matrix_linear_lt_lem_254 : 0 < ‖q‖ ^ n := pow_pos polynomial_rings_eq_lem_1442 n
  have h1 : (‖q‖ ^ n)⁻¹ < (‖(f N).coeff n‖ / ‖C‖) ^ (k + 1) :=
    hk.trans_le (pow_le_pow_right₀ hr1.le (Nat.le_succ k))
  have h2 : 1 < (‖(f N).coeff n‖ / ‖C‖) ^ (k + 1) * ‖q‖ ^ n := by
    calc (1 : ℝ) = (‖q‖ ^ n)⁻¹ * ‖q‖ ^ n := (inv_mul_cancel₀ matrix_linear_lt_lem_254.ne').symm
      _ < _ := mul_lt_mul_of_pos_right h1 matrix_linear_lt_lem_254
  have h3 : (‖(f N).coeff n‖ / ‖C‖) ^ (k + 1) * ‖q‖ ^ n ≤ 1 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_one (pow_pos h_lt_hyp_366 _)]
    exact h_step_hyp_12932
  exact absurd h2 (not_lt.mpr h3)

theorem mvpoly_poly_eq_lem_2632 {K : Type} [CommRing K] (O : Subring K)
    (A : MvPolynomial (Fin 3) K) (hA : ∀ m, A.coeff m ∈ O) :
    ∃ A' : MvPolynomial (Fin 3) O, MvPolynomial.map O.subtype A' = A := by
  refine ⟨∑ m ∈ A.support, MvPolynomial.monomial m ⟨A.coeff m, hA m⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.as_sum A]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial]
  rfl

theorem poly_eq_of_coeff_lem {K : Type} [CommRing K] (O : Subring K) (e : K[X])
    (he : ∀ n, e.coeff n ∈ O) : ∃ e' : O[X], Polynomial.map O.subtype e' = e :=
  (Polynomial.mem_lifts e).1 ((Polynomial.lifts_iff_coeff_lifts e).2 fun n => ⟨⟨_, he n⟩, rfl⟩)

theorem mvpoly_poly_eq_lem_174 {R : Type} [CommRing R] (A : MvPolynomial (Fin 3) R)
    (E : MvPolynomial (Fin 3) R) :
    ∃ G : MvPolynomial (Fin 3) R,
      MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 2] A -
        MvPolynomial.aeval ![MvPolynomial.X 0, 0, E] A = (MvPolynomial.X 2 - E) * G := by
  have h : ∀ v : Fin 3 → MvPolynomial (Fin 3) R,
      Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E}) (MvPolynomial.aeval v A) =
        MvPolynomial.aeval (fun i => Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E})
          (v i)) A := fun v => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have h2 : Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E}) (MvPolynomial.X 2) =
      Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E}) E := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
    exact Ideal.subset_span rfl
  have h3 : Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E})
        (MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 2] A) =
      Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E})
        (MvPolynomial.aeval ![MvPolynomial.X 0, 0, E] A) := by
    rw [h, h]
    refine congrArg (fun v => MvPolynomial.aeval v A) ?_
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact h2
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h3
  exact h3

theorem mvpoly_poly_eq_lem_1768 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (w : Fin 3 → S) (v : Fin 3 → MvPolynomial (Fin 3) R) (P : MvPolynomial (Fin 3) R) :
    MvPolynomial.eval₂Hom φ w (MvPolynomial.aeval v P) =
      MvPolynomial.eval₂ φ (fun i => MvPolynomial.eval₂Hom φ w (v i)) P := by
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.eval₂Hom_bind₁, MvPolynomial.coe_eval₂Hom]

theorem mvpoly_poly_coeff_mem_lem_52 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (O : Subring (PadicAlgCl p))
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, A.coeff m ∈ O)
    (e : (PadicAlgCl p)[X]) (he : ∀ n, e.coeff n ∈ O) (z η : F) :
    (∀ n, (MvPolynomial.aeval ![X, 0, e] A).coeff n ∈ O) ∧
      ∃ G : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, G.coeff m ∈ O) ∧
        MvPolynomial.aeval ![z, 0, η] A = aeval z (MvPolynomial.aeval ![X, 0, e] A) +
          (η - aeval z e) * MvPolynomial.aeval ![z, 0, η] G := by
  obtain ⟨A', rfl⟩ := mvpoly_poly_eq_lem_2632 O A hA
  obtain ⟨e', rfl⟩ := poly_eq_of_coeff_lem O e he
  have h1 : MvPolynomial.aeval ![X, 0, Polynomial.map O.subtype e'] (MvPolynomial.map O.subtype A')
      = Polynomial.map O.subtype (MvPolynomial.aeval ![X, 0, e'] A') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def,
      ← Polynomial.coe_mapRingHom, MvPolynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun x => by simp
    · funext i
      fin_cases i <;> simp
  refine ⟨fun n => ?_, ?_⟩
  · rw [h1, Polynomial.coeff_map]
    exact SetLike.coe_mem _
  set φ : O →+* F := (algebraMap (PadicAlgCl p) F).comp O.subtype with hφ
  obtain ⟨G', hG'⟩ := mvpoly_poly_eq_lem_174 A'
    (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) e')
  refine ⟨MvPolynomial.map O.subtype G', fun m => ?_, ?_⟩
  · rw [MvPolynomial.coeff_map]
    exact SetLike.coe_mem _
  have hC : (MvPolynomial.eval₂Hom φ ![z, 0, η]).comp MvPolynomial.C = φ :=
    RingHom.ext fun x => by simp
  have mvpoly_poly_coeff_eq_lem_106 : ∀ P : MvPolynomial (Fin 3) O, MvPolynomial.aeval ![z, 0, η]
      (MvPolynomial.map O.subtype P) = MvPolynomial.eval₂ φ ![z, 0, η] P := fun P => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  have matrix_linear_eq_zero_lem_1192 : aeval z (Polynomial.map O.subtype e') = Polynomial.eval₂ φ z e' := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hE : MvPolynomial.eval₂Hom φ ![z, 0, η]
      (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) e') = Polynomial.eval₂ φ z e' := by
    rw [Polynomial.hom_eval₂, hC]
    simp
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := congrArg (MvPolynomial.eval₂Hom φ ![z, 0, η]) hG'
  rw [map_sub, map_mul, map_sub, mvpoly_poly_eq_lem_1768, mvpoly_poly_eq_lem_1768, hE] at matrix_linear_eq_of_mvpoly_poly_lem_12
  have h_eq_hyp_6100 : aeval z (Polynomial.map O.subtype (MvPolynomial.aeval ![X, 0, e'] A')) =
      MvPolynomial.eval₂ φ ![z, 0, Polynomial.eval₂ φ z e'] A' := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← Polynomial.coe_eval₂RingHom,
      MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun x => by simp [hφ]
    · funext i
      fin_cases i <;> simp
  have h_mem_hyp_2252 : (fun i => MvPolynomial.eval₂Hom φ ![z, 0, η]
      (![MvPolynomial.X 0, 0, MvPolynomial.X 2] i)) = ![z, 0, η] := by
    funext i
    fin_cases i <;> simp
  have h_step_hyp_14954 : (fun i => MvPolynomial.eval₂Hom φ ![z, 0, η]
      (![MvPolynomial.X 0, 0, Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) e'] i)) =
      ![z, 0, Polynomial.eval₂ φ z e'] := by
    funext i
    fin_cases i
    · simp
    · simp
    · exact hE
  rw [h_mem_hyp_2252, h_step_hyp_14954, MvPolynomial.eval₂Hom_X', MvPolynomial.coe_eval₂Hom] at matrix_linear_eq_of_mvpoly_poly_lem_12
  rw [h1, mvpoly_poly_coeff_eq_lem_106, mvpoly_poly_coeff_eq_lem_106, h_eq_hyp_6100, matrix_linear_eq_zero_lem_1192]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at matrix_linear_eq_of_mvpoly_poly_lem_12
  linear_combination matrix_linear_eq_of_mvpoly_poly_lem_12

theorem poly_coeff_mem_of_prime_lem {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (log_height_le_lem_26 : ∀ x ∈ O, ∀ y ∈ O, y ≠ 0 → ‖x‖ ≤ ‖y‖ → ∃ w ∈ O, x = y * w)
    (f : (PadicAlgCl p)[X]) (hf : ∀ n, f.coeff n ∈ O) {C : PadicAlgCl p} (hC : C ∈ O)
    (val_fld_5594 : C ≠ 0) (N : ℕ) (hN : ∀ n < N, ‖f.coeff n‖ ≤ ‖C‖) :
    ∃ P R : (PadicAlgCl p)[X], (∀ n, P.coeff n ∈ O) ∧ (∀ n, R.coeff n ∈ O) ∧
      f = Polynomial.C C * P + X ^ N * R := by
  have key : ∀ n, ∃ w ∈ O, n < N → f.coeff n = C * w := by
    intro n
    by_cases h : n < N
    · obtain ⟨w, hw, e⟩ := log_height_le_lem_26 _ (hf n) C hC val_fld_5594 (hN n h)
      exact ⟨w, hw, fun _ => e⟩
    · exact ⟨0, O.zero_mem, fun h' => absurd h' h⟩
  choose w hw hwe using key
  have hc : ∀ (s : Finset ℕ) (a : ℕ → PadicAlgCl p) (n : ℕ),
      (∑ i ∈ s, Polynomial.C (a i) * X ^ i).coeff n = if n ∈ s then a n else 0 := by
    intro s a n
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  refine ⟨∑ n ∈ Finset.range N, Polynomial.C (w n) * X ^ n,
    ∑ n ∈ Finset.range (f.natDegree + 1), Polynomial.C (f.coeff (n + N)) * X ^ n,
    ?_, ?_, ?_⟩
  · intro n
    rw [hc]
    split_ifs
    · exact hw n
    · exact O.zero_mem
  · intro n
    rw [hc]
    split_ifs
    · exact hf _
    · exact O.zero_mem
  · ext n
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', hc, hc]
    by_cases hn : n < N
    · have h1 : ¬ N ≤ n := by omega
      rw [if_pos (Finset.mem_range.mpr hn), if_neg h1, add_zero]
      exact hwe n hn
    · have h1 : N ≤ n := by omega
      rw [if_neg (fun h => hn (Finset.mem_range.mp h)), mul_zero, zero_add, if_pos h1,
        Nat.sub_add_cancel h1]
      split_ifs with h2
      · rfl
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [Finset.mem_range] at h2
        omega

theorem artin_galois_exists_lem_458 {F : Type} [Field F] (T : Subring F) [IsNoetherianRing T]
    (w : Valuation F Γ) (hT : ∀ g ∈ T, w g ≤ 1) {a c y : F} (ha : a ∈ T) (hc : c ∈ T)
    (hy : y ∈ T) (hy1 : w y < 1)
    (h : ∀ N : ℕ, ∃ q ∈ T, w q < 1 ∧ ∃ P ∈ T, ∃ R ∈ T, (1 - q) * a = c * P + y ^ N * R) :
    ∃ s ∈ T, ∃ m ∈ T, w (s - 1) < 1 ∧ s * a = c * m := by
  let I : Ideal T :=
    { carrier := {g | w (g : F) < 1}
      add_mem' := fun {g g'} hg hg' => by
        show w ((g : F) + g') < 1
        exact lt_of_le_of_lt (w.map_add _ _) (max_lt hg hg')
      zero_mem' := by
        show w ((0 : T) : F) < 1
        simp
      smul_mem' := fun t g hg => by
        show w ((t : F) * g) < 1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hT t t.2)) hg }
  have key : ∀ N : ℕ, (⟨a, ha⟩ : T) ∈ Ideal.span {(⟨c, hc⟩ : T)} ⊔ I ^ N := by
    intro N
    obtain ⟨q, hq, polynomial_rings_eq_lem_774, P, hP, R, hR, hqa⟩ := h N
    have h_le_hyp_5110 : (⟨y, hy⟩ : T) ^ N ∈ I ^ N :=
      Ideal.pow_mem_pow (show (⟨y, hy⟩ : T) ∈ I from hy1) N
    have h1 : (1 - (⟨q, hq⟩ : T)) * ⟨a, ha⟩ ∈ Ideal.span {(⟨c, hc⟩ : T)} ⊔ I ^ N := by
      have e : (1 - (⟨q, hq⟩ : T)) * ⟨a, ha⟩ =
          (⟨c, hc⟩ : T) * ⟨P, hP⟩ + (⟨y, hy⟩ : T) ^ N * ⟨R, hR⟩ :=
        Subtype.ext (by push_cast; exact hqa)
      rw [e]
      exact Ideal.add_mem _
        (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ h_le_hyp_5110))
    have h_dvd_hyp_110 : (⟨q, hq⟩ : T) ^ N * ⟨a, ha⟩ ∈ Ideal.span {(⟨c, hc⟩ : T)} ⊔ I ^ N :=
      Ideal.mem_sup_right (Ideal.mul_mem_right _ _
        (Ideal.pow_mem_pow (show (⟨q, hq⟩ : T) ∈ I from polynomial_rings_eq_lem_774) N))
    have e2 : (⟨a, ha⟩ : T) = (∑ i ∈ Finset.range N, (⟨q, hq⟩ : T) ^ i) *
        ((1 - ⟨q, hq⟩) * ⟨a, ha⟩) + (⟨q, hq⟩ : T) ^ N * ⟨a, ha⟩ := by
      rw [← mul_assoc, geom_sum_mul_neg]; ring
    rw [e2]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) h_dvd_hyp_110
  obtain ⟨r, hr, hrx⟩ := ideal_exists_lem_16 I (⟨c, hc⟩ : T) ⟨a, ha⟩ key
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp hrx
  refine ⟨((1 - r : T) : F), (1 - r : T).2, (m : F), m.2, ?_, ?_⟩
  · have e : ((1 - r : T) : F) - 1 = -(r : F) := by push_cast; ring
    rw [e, Valuation.map_neg]
    exact hr
  · have e := congrArg (fun t : T => (t : F)) hm
    push_cast at e ⊢
    linear_combination -e

theorem mvpoly_poly_mem_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (O : Subring (PadicAlgCl p)) (z η : F) :
    (IsNoetherianRing O → IsNoetherianRing (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range) ∧
      (∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, P.coeff m ∈ O) →
        MvPolynomial.aeval ![z, 0, η] P ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range) ∧
      (∀ f : (PadicAlgCl p)[X], (∀ n, f.coeff n ∈ O) → aeval z f ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range) ∧
      ∀ g ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range, ∃ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, P.coeff m ∈ O) ∧
        g = MvPolynomial.aeval ![z, 0, η] P := by
  set ev := MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]
    with matrix_linear_eq_of_mvpoly_poly_lem_12
  have key : ∀ Q : MvPolynomial (Fin 3) O,
      ev Q = MvPolynomial.aeval ![z, 0, η] (MvPolynomial.map O.subtype Q) := by
    intro Q
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  refine ⟨fun _ => inferInstance, ?_, ?_, ?_⟩
  · intro P hP
    have hmem : P ∈ Set.range (MvPolynomial.map (σ := Fin 3) O.subtype) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro c hc
      obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
      exact ⟨⟨_, hP m⟩, rfl⟩
    obtain ⟨Q, rfl⟩ := hmem
    exact ⟨Q, key Q⟩
  · intro f hf
    rw [Polynomial.aeval_eq_sum_range]
    refine Subring.sum_mem _ fun n _ => ?_
    have hc : algebraMap (PadicAlgCl p) F (f.coeff n) ∈ ev.range :=
      ⟨MvPolynomial.C ⟨_, hf n⟩, by simp [matrix_linear_eq_of_mvpoly_poly_lem_12]⟩
    have hz : z ∈ ev.range := ⟨MvPolynomial.X 0, by simp [matrix_linear_eq_of_mvpoly_poly_lem_12]⟩
    rw [Algebra.smul_def]
    exact Subring.mul_mem _ hc (Subring.pow_mem _ hz n)
  · rintro g ⟨Q, rfl⟩
    refine ⟨MvPolynomial.map O.subtype Q, fun m => ?_, key Q⟩
    rw [MvPolynomial.coeff_map]
    exact (Q.coeff m).2

theorem mvpoly_poly_le_lem_200 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ)
    (hw1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → w (algebraMap _ F t) ≤ 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (x : Fin 3 → F)
    (hx : ∀ i, w (x i) ≤ 1) : w (MvPolynomial.aeval x P) ≤ 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le w (fun d _ => ?_)
  rw [w.map_mul, map_prod]
  refine mul_le_one' (hw1 _ (hP d)) (Finset.prod_le_one' (fun i _ => ?_))
  rw [map_pow]
  exact pow_le_one' (hx i) _

theorem norm_le_of_log_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, IsPolynomialRingsIffPred48 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, matrixLinearDef_900 (v (algebraMap _ F t)) = Real.log ‖t‖) (t : PadicAlgCl p) :
    (‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1) ∧ (‖t‖ < 1 → v (algebraMap _ F t) < 1) := by
  by_cases ht : t = 0
  · simp [ht]
  rw [nat_deg_val_le_lem_2 v hr hn ht]
  have one : (1 : Γ) = mk 0 0 := rfl
  have hpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [one, artin_galois_iff_lem_486]
    rcases (Real.log_nonpos hpos.le h).lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_rfl⟩
  · refine lt_of_not_ge fun h' => ?_
    rw [one, artin_galois_iff_lem_486] at h'
    have := Real.log_neg hpos h
    rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem artin_galois_lt_of_prime_lem_14 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : CoreArithmeticNs228 D z c) {ρ : PadicAlgCl p} (hρ : ConvexMeasureNs1540 c 0 ρ) : H.v 0 ρ z < 1 := by
  have h_lt_hyp_894 : ρ ≠ 0 := hρ.2.1
  have h_step_hyp_6338 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr h_lt_hyp_894
  have hg := H.matrix_linear_dvd_of_ideal_prime_lem 0 ρ hρ X
  simp only [aeval_X, map_zero, sub_zero, support_X, Finset.sup_singleton, coeff_X_one,
    map_one] at hg
  have hz : H.v 0 ρ z = H.v 0 ρ (z / algebraMap _ F ρ) * H.v 0 ρ (algebraMap _ F ρ) := by
    rw [← Valuation.map_mul, div_mul_cancel₀ _ h_step_hyp_6338]
  rw [hz, hg, one_mul]
  exact ((norm_le_of_log_prime_lem _ (H.real 0 ρ) (H.norm 0 ρ) ρ).2 hρ.2.2.1)

theorem mvpoly_poly_lt_lem_40 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ)
    (h1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1)
    (h2 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → v (algebraMap _ F t) < 1) (x : Fin 3 → F)
    (hx : ∀ i, v (x i) < 1) (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (h0 : ‖P.coeff 0‖ < 1) : v (MvPolynomial.aeval x P) < 1 := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine v.map_sum_lt one_ne_zero fun d _ => ?_
  by_cases core_arithmetic_exists_lem_828 : d = 0
  · subst core_arithmetic_exists_lem_828
    simp only [Finsupp.support_zero, Finset.prod_empty, mul_one]
    exact h2 _ h0
  obtain ⟨j, hj⟩ : ∃ j, j ∈ d.support := by
    by_contra hc
    push Not at hc
    apply core_arithmetic_exists_lem_828
    ext i
    simpa using hc i
  have hdj : d j ≠ 0 := Finsupp.mem_support_iff.mp hj
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdj
  have h_le_hyp_1098 : v (x j ^ d j) < 1 := by
    rw [v.map_pow, hk, pow_succ]
    calc v (x j) ^ k * v (x j) ≤ 1 * v (x j) := mul_le_mul' (pow_le_one' (hx j).le k) le_rfl
      _ < 1 := by rw [one_mul]; exact hx j
  have h_prod_mem_hyp_4 : v (∏ i ∈ d.support.erase j, x i ^ d i) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one fun i _ => by rw [v.map_pow]; exact pow_le_one' (hx i).le _
  rw [← Finset.mul_prod_erase _ _ hj, v.map_mul, v.map_mul]
  calc v (algebraMap _ F (P.coeff d)) * (v (x j ^ d j) * v (∏ i ∈ d.support.erase j, x i ^ d i))
      ≤ 1 * (v (x j ^ d j) * 1) := mul_le_mul' (h1 _ (hP d)) (mul_le_mul' le_rfl h_prod_mem_hyp_4)
    _ < 1 := by rw [one_mul, mul_one]; exact h_le_hyp_1098

theorem artin_galois_prop_of_mvpoly_poly_lem_238 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    (H : CoreArithmeticNs228 D z 0) (hF : H.MatrixLinearNs364 η) {ρ : PadicAlgCl p} (hρ : ConvexMeasureNs1540 0 0 ρ)
    (O : Subring (PadicAlgCl p)) (hO : ∀ x ∈ O, ‖x‖ ≤ 1)
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p)) (hB : ∀ m, ‖B.coeff m‖ ≤ 1)
    (hB0 : ‖B.coeff 0‖ = 1) {C : PadicAlgCl p} (hC : C ≠ 0) {s m : F}
    (hs : s ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range)
    (hm : m ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range)
    (hs1 : H.v 0 ρ (s - 1) < 1)
    (heq : s * MvPolynomial.aeval ![z, 0, η] A = algebraMap (PadicAlgCl p) F C * m) :
    MvPolynomial.aeval ![z, 0, η] A / MvPolynomial.aeval ![z, 0, η] B /
      algebraMap (PadicAlgCl p) F C ∈ core_arithmetic_eq_lem_236 z (0 : PadicAlgCl p) η := by
  classical
  set x : Fin 3 → F := ![z, 0, η] with hx
  have hcon := norm_le_of_log_prime_lem (H.v 0 ρ) (H.real 0 ρ) (H.norm 0 ρ)
  have hxi : ∀ i, H.v 0 ρ (x i) < 1 := by
    intro i
    fin_cases i
    · exact artin_galois_lt_of_prime_lem_14 H hρ
    · simp [hx]
    · exact hF.small 0 ρ hρ
  have hx0 : (![z, algebraMap (PadicAlgCl p) F 0 / z, η] : Fin 3 → F) = x := by simp [hx]
  obtain ⟨S, rfl⟩ := hs
  obtain ⟨M, rfl⟩ := hm
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P : MvPolynomial (Fin 3) O,
      MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) x P =
        MvPolynomial.aeval x (MvPolynomial.map O.subtype P) := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  have hcoeff : ∀ (P : MvPolynomial (Fin 3) O) m, ‖(MvPolynomial.map O.subtype P).coeff m‖ ≤ 1 :=
    fun P m => by rw [MvPolynomial.coeff_map]; exact hO _ (P.coeff m).2
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12 S] at hs1
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12 S, matrix_linear_eq_of_mvpoly_poly_lem_12 M] at heq
  have h_step_hyp_62268 : (0 : F) ∈ core_arithmetic_eq_lem_236 z (0 : PadicAlgCl p) η := by
    refine ⟨0, 1, by simp, fun m => ?_, by simp, by simp⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have hs0 : MvPolynomial.aeval x (MvPolynomial.map O.subtype S) ≠ 0 := by
    intro h
    rw [h, zero_sub, Valuation.map_neg, Valuation.map_one] at hs1
    exact lt_irrefl _ hs1
  have hS0 : ‖(MvPolynomial.map O.subtype S).coeff 0‖ = 1 := by
    refine le_antisymm (hcoeff S 0) (le_of_not_gt fun hlt => ?_)
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 := mvpoly_poly_lt_lem_40 (H.v 0 ρ) (fun t => (hcon t).1) (fun t => (hcon t).2)
      x hxi (MvPolynomial.map O.subtype S) (hcoeff S) hlt
    have he := Valuation.map_eq_of_sub_lt (H.v 0 ρ) (by rw [Valuation.map_one]; exact hs1)
    rw [he, Valuation.map_one] at polynomial_rings_eq_of_mvpoly_poly_lem_560
    exact lt_irrefl _ polynomial_rings_eq_of_mvpoly_poly_lem_560
  by_cases hb : MvPolynomial.aeval x B = 0
  · rw [hb, div_zero, zero_div]
    exact h_step_hyp_62268
  have h_step_hyp_38214 : algebraMap (PadicAlgCl p) F C ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hC
  refine ⟨MvPolynomial.map O.subtype M, MvPolynomial.map O.subtype S * B, hcoeff M,
    fun m => ?_, ?_, ?_⟩
  · rw [MvPolynomial.coeff_mul]
    refine norm_sum_le_of_prime_lem_12 _ _ 1 zero_le_one fun i _ => ?_
    rw [norm_mul]
    exact (mul_le_mul (hcoeff S _) (hB _) (norm_nonneg _) zero_le_one).trans (by norm_num)
  · rw [← MvPolynomial.constantCoeff_eq, map_mul, norm_mul, MvPolynomial.constantCoeff_eq,
      MvPolynomial.constantCoeff_eq, hS0, hB0, one_mul]
  · rw [hx0, map_mul]
    field_simp
    linear_combination heq

theorem norm_lt_of_prime_lem_2 {p : ℕ} [Fact p.Prime] :
    ‖((p : ℕ) : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem norm_le_of_log_prime_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, IsPolynomialRingsIffPred48 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, matrixLinearDef_900 (v (algebraMap _ F t)) = Real.log ‖t‖) :
    (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1) ∧
      (∀ t : PadicAlgCl p, ‖t‖ < 1 → v (algebraMap _ F t) < 1) := by
  have h1 : (1 : Γ) = mk 0 0 := rfl
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · by_cases h0 : t = 0
    · simp [h0]
    rw [nat_deg_val_le_lem_2 v hr hn h0, h1, artin_galois_iff_lem_486]
    rcases (Real.log_nonpos (norm_nonneg t) ht).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩
  · by_cases h0 : t = 0
    · simp [h0]
    rw [nat_deg_val_le_lem_2 v hr hn h0, h1, ← not_le, artin_galois_iff_lem_486]
    have : Real.log ‖t‖ < 0 := Real.log_neg (norm_pos_iff.mpr h0) ht
    rintro (h | ⟨h, -⟩) <;> linarith

theorem norm_le_of_prime_lem_90 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : CoreArithmeticNs228 D z 0) :
    (∃ ρ : PadicAlgCl p, ConvexMeasureNs1540 0 0 ρ) ∧ ∀ ρ : PadicAlgCl p, ConvexMeasureNs1540 0 0 ρ →
      (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v 0 ρ (algebraMap _ F t) ≤ 1) ∧
      (∀ t : PadicAlgCl p, ‖t‖ < 1 → H.v 0 ρ (algebraMap _ F t) < 1) ∧ H.v 0 ρ z < 1 := by
  have hp := norm_lt_of_prime_lem_2 (p := p)
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨⟨(p : PadicAlgCl p), Or.inr rfl, hp0, hp, ?_⟩, fun ρ hρ => ?_⟩
  · rw [norm_zero, max_eq_right (norm_nonneg _)]
    exact norm_pos_iff.mpr hp0
  obtain ⟨hle, hlt⟩ := norm_le_of_log_prime_lem_4 (H.v 0 ρ) (H.real 0 ρ) (H.norm 0 ρ)
  refine ⟨hle, hlt, ?_⟩
  have h_lt_hyp_894 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ.2.1
  have hg := H.matrix_linear_dvd_of_ideal_prime_lem 0 ρ hρ X
  simp only [aeval_X, map_zero, sub_zero, support_X, Finset.sup_singleton, coeff_X_one,
    map_one] at hg
  calc H.v 0 ρ z = H.v 0 ρ (z / algebraMap _ F ρ * algebraMap _ F ρ) := by
        rw [div_mul_cancel₀ z h_lt_hyp_894]
    _ = H.v 0 ρ (algebraMap _ F ρ) := by rw [map_mul, hg, one_mul]
    _ < 1 := hlt ρ hρ.2.2.1

end ArtinGaloisNs1936

theorem artin_galois_mem_of_mvpoly_poly_lem_116 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : ArtinGaloisNs90 z (0 : PadicAlgCl p) η Φ)
    (H : CoreArithmeticNs228 D z 0) (hF : H.MatrixLinearNs364 η) {n : F} (hn : n ∈ core_arithmetic_eq_lem_236 z (0 : PadicAlgCl p) η)
    {C : PadicAlgCl p} (hC : C ≠ 0)
    (core_arithmetic_eq_lem_15176 : ∀ a ρ, ConvexMeasureNs1540 0 a ρ → H.v a ρ (n / algebraMap (PadicAlgCl p) F C) ≤ 1) :
    n / algebraMap (PadicAlgCl p) F C ∈ core_arithmetic_eq_lem_236 z (0 : PadicAlgCl p) η := by
  classical
  simp only [core_arithmetic_eq_lem_236, Set.mem_ofPred_eq] at hn
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hn
  have hx : (![z, algebraMap (PadicAlgCl p) F 0 / z, η] : Fin 3 → F) = ![z, 0, η] := by
    simp
  rw [hx] at core_arithmetic_eq_lem_15176 ⊢
  obtain ⟨⟨ρ₀, h_le_hyp_2296⟩, h_step_hyp_30842⟩ := ArtinGaloisNs1936.norm_le_of_prime_lem_90 H
  by_cases h_ne_zero_hyp_872 : MvPolynomial.aeval ![z, 0, η] B = 0
  · rw [h_ne_zero_hyp_872, div_zero, zero_div]
    simp only [core_arithmetic_eq_lem_236, Set.mem_ofPred_eq]
    refine ⟨0, 1, fun m => by simp, fun m => ?_, by simp, by simp⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have h_ne_hyp_66 : algebraMap (PadicAlgCl p) F C ≠ 0 := by simpa using hC
  have h_det_lt_hyp_2 : ∀ ρ : PadicAlgCl p, ConvexMeasureNs1540 0 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] A) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F C) := by
    intro ρ hρ
    obtain ⟨h1, -, h3⟩ := h_step_hyp_30842 ρ hρ
    have hB1 : H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] B) ≤ 1 :=
      ArtinGaloisNs1936.mvpoly_poly_le_lem_200 (H.v 0 ρ) h1 B hB _ (fun i => by
        fin_cases i <;> simp [h3.le, (hF.small 0 ρ hρ).le])
    have e : MvPolynomial.aeval ![z, 0, η] A = (MvPolynomial.aeval ![z, 0, η] A /
        MvPolynomial.aeval ![z, 0, η] B / algebraMap (PadicAlgCl p) F C) *
        algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, 0, η] B := by
      field_simp
    rw [e, map_mul, map_mul]
    calc _ ≤ 1 * H.v 0 ρ (algebraMap (PadicAlgCl p) F C) * 1 :=
          mul_le_mul' (mul_le_mul' (core_arithmetic_eq_lem_15176 0 ρ hρ) le_rfl) hB1
      _ = _ := by rw [one_mul, mul_one]
  obtain ⟨t, ht, witt_subspace_prop_of_mvpoly_poly_lem_138, hunit⟩ := ArtinGaloisNs1936.mvpoly_poly_deriv_lt_lem_28 hE H hF
  have hκ : (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hunit
    exact zero_ne_one hunit
  obtain ⟨O, h_mem_hyp_1824, h_mem_hyp_3486, h_step_hyp_37896, log_height_le_lem_26⟩ := ArtinGaloisNs1936.norm_exists_of_prime_lem_6
    (Φ.coeffs ∪ A.coeffs ∪
      {t, (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ))⁻¹, C, C⁻¹})
  have h_eq_hyp_18 : ∀ m, Φ.coeff m ∈ O := by
    intro m
    by_cases h0 : Φ.coeff m = 0
    · rw [h0]; exact O.zero_mem
    · exact h_mem_hyp_3486 _ (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
        (MvPolynomial.coeff_mem_coeffs m h0))))) (hE.int m)
  have h_step_hyp_18290 : ∀ m, A.coeff m ∈ O := by
    intro m
    by_cases h0 : A.coeff m = 0
    · rw [h0]; exact O.zero_mem
    · exact h_mem_hyp_3486 _ (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
        (MvPolynomial.coeff_mem_coeffs m h0))))) (hA m)
  have h_mem_hyp_2992 : t ∈ O := h_mem_hyp_3486 t (by simp) ht.le
  have h_ideal_mem_hyp_32 : (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ))⁻¹ ∈ O :=
    h_mem_hyp_3486 _ (by simp) (by rw [norm_inv, hunit, inv_one])
  obtain ⟨e, h_mem_hyp_2528, he0, hfe, artin_galois_eq_lem_7136⟩ := ArtinGaloisNs1936.mvpoly_poly_coeff_exists_lem_30 O Φ h_eq_hyp_18 h_mem_hyp_2992 h_ideal_mem_hyp_32 witt_subspace_prop_of_mvpoly_poly_lem_138
    (inv_mul_cancel₀ hκ)
  have h_step_hyp_6770 : η = MvPolynomial.aeval ![z, 0, η] Φ := by
    have h := hE.root
    rwa [hx] at h
  have h_eq_hyp_3334 : ∀ N (ρ : PadicAlgCl p), ConvexMeasureNs1540 0 0 ρ →
      H.v 0 ρ (η - aeval z (e N)) ≤ H.v 0 ρ z ^ N := by
    intro N ρ hρ
    obtain ⟨h1, h2, h3⟩ := h_step_hyp_30842 ρ hρ
    obtain ⟨q, h_poly_hyp_98, hq⟩ := hfe N
    obtain ⟨Q, -, -, -, hb⟩ := ArtinGaloisNs1936.artin_galois_prop_of_mvpoly_poly_lem_116 O h_step_hyp_37896 (H.v 0 ρ) h1 h2 Φ h_eq_hyp_18
      hE.one h3 (hF.small 0 ρ hρ) h_step_hyp_6770 N (e N) q (h_mem_hyp_2528 N) (by rw [he0 N]; exact ht) h_poly_hyp_98 hq
    exact hb
  have h_step_hyp_40776 : ∀ N n, n < N → ‖(MvPolynomial.aeval ![X, 0, e N] A).coeff n‖ ≤ ‖C‖ :=
    fun N n hn => ArtinGaloisNs1936.artin_galois_prop_of_mvpoly_poly_lem_360 H hF e (fun N n => h_step_hyp_37896 _ (h_mem_hyp_2528 N n))
      (fun N => by
        obtain ⟨q, h_poly_hyp_98, hq⟩ := artin_galois_eq_lem_7136 N
        exact ⟨q, fun n => h_step_hyp_37896 _ (h_poly_hyp_98 n), hq⟩)
      h_eq_hyp_3334 A hA hC h_det_lt_hyp_2 N n hn
  obtain ⟨h_eq_hyp_5220, h_step_hyp_15638, h_supp_finite_hyp_2, h_step_hyp_8726⟩ := ArtinGaloisNs1936.mvpoly_poly_mem_of_prime_lem (F := F) O z η
  have := h_eq_hyp_5220 h_mem_hyp_1824
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := h_step_hyp_30842 ρ₀ h_le_hyp_2296
  have h_eq_hyp_5880 : ∀ g ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range, H.v 0 ρ₀ g ≤ 1 := by
    intro g hg
    obtain ⟨P, hP, rfl⟩ := h_step_hyp_8726 g hg
    exact ArtinGaloisNs1936.mvpoly_poly_le_lem_200 (H.v 0 ρ₀) g1 P (fun m => h_step_hyp_37896 _ (hP m)) _
      (fun i => by fin_cases i <;> simp [coreArithmeticDef_2204.le, (hF.small 0 ρ₀ h_le_hyp_2296).le])
  by_cases val_fld_5610 : ‖C‖ < 1
  · have val_fld_5022 : C ∈ O := h_mem_hyp_3486 C (by simp) val_fld_5610.le
    have h_card_hyp_30 : algebraMap (PadicAlgCl p) F C ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range := by
      simpa using h_step_hyp_15638 (MvPolynomial.C C) (fun m => by
        rw [MvPolynomial.coeff_C]
        split_ifs
        exacts [val_fld_5022, O.zero_mem])
    have h_eq_hyp_6356 : z ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range := by
      simpa using h_step_hyp_15638 (MvPolynomial.X 0) (fun m => by
        rw [MvPolynomial.coeff_X']
        split_ifs
        exacts [O.one_mem, O.zero_mem])
    obtain ⟨s, hs, m, hm, hs1, heq⟩ := ArtinGaloisNs1936.artin_galois_exists_lem_458 _ (H.v 0 ρ₀) h_eq_hyp_5880
      (h_step_hyp_15638 A h_step_hyp_18290) h_card_hyp_30 h_eq_hyp_6356 coreArithmeticDef_2204 (fun N => by
        obtain ⟨q, h_poly_hyp_98, hq⟩ := hfe N
        obtain ⟨Q, h_step_hyp_61046, h_step_hyp_9322, h_step_hyp_59266, -⟩ := ArtinGaloisNs1936.artin_galois_prop_of_mvpoly_poly_lem_116 O h_step_hyp_37896 (H.v 0 ρ₀)
          g1 g2 Φ h_eq_hyp_18 hE.one coreArithmeticDef_2204 (hF.small 0 ρ₀ h_le_hyp_2296) h_step_hyp_6770 N (e N) q (h_mem_hyp_2528 N)
          (by rw [he0 N]; exact ht) h_poly_hyp_98 hq
        obtain ⟨h_mem_hyp_1946, G, h_eq_hyp_7290, h_sum_mem_hyp_72⟩ :=
          ArtinGaloisNs1936.mvpoly_poly_coeff_mem_lem_52 O A h_step_hyp_18290 (e N) (h_mem_hyp_2528 N) z η
        obtain ⟨PolynomialRingsNs244, ArtinGaloisNs1956, hP1, hR1, hsplit⟩ :=
          ArtinGaloisNs1936.poly_coeff_mem_of_prime_lem O log_height_le_lem_26 _ h_mem_hyp_1946 val_fld_5022 hC N (h_step_hyp_40776 N)
        refine ⟨_, h_step_hyp_15638 Q h_step_hyp_61046, h_step_hyp_9322, _, mul_mem (sub_mem (one_mem _) (h_step_hyp_15638 Q h_step_hyp_61046)) (h_supp_finite_hyp_2 PolynomialRingsNs244 hP1), _,
          add_mem (mul_mem (sub_mem (one_mem _) (h_step_hyp_15638 Q h_step_hyp_61046)) (h_supp_finite_hyp_2 ArtinGaloisNs1956 hR1))
            (mul_mem (h_supp_finite_hyp_2 q h_poly_hyp_98) (h_step_hyp_15638 G h_eq_hyp_7290)), ?_⟩
        have hfz : aeval z (MvPolynomial.aeval ![X, 0, e N] A) =
            algebraMap (PadicAlgCl p) F C * aeval z PolynomialRingsNs244 + z ^ N * aeval z ArtinGaloisNs1956 := by
          rw [hsplit]
          simp
        linear_combination (1 - MvPolynomial.aeval ![z, 0, η] Q) * h_sum_mem_hyp_72 +
          (1 - MvPolynomial.aeval ![z, 0, η] Q) * hfz + MvPolynomial.aeval ![z, 0, η] G * h_step_hyp_59266)
    exact ArtinGaloisNs1936.artin_galois_prop_of_mvpoly_poly_lem_238 H hF h_le_hyp_2296 O h_step_hyp_37896 A B hB hB0 hC hs hm hs1 heq
  · have h_step_hyp_44032 : ‖C⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (not_lt.mp val_fld_5610)
    have h_mem_hyp_1112 : C⁻¹ ∈ O := h_mem_hyp_3486 _ (by simp) h_step_hyp_44032
    refine ArtinGaloisNs1936.artin_galois_prop_of_mvpoly_poly_lem_238 H hF h_le_hyp_2296 O h_step_hyp_37896 A B hB hB0 hC (one_mem _)
      (h_step_hyp_15638 (C⁻¹ • A) (fun m => by
        rw [MvPolynomial.coeff_smul, smul_eq_mul]
        exact mul_mem h_mem_hyp_1112 (h_step_hyp_18290 m))) (by simp) ?_
    rw [map_smul, one_mul, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hC, map_one,
      one_mul]

namespace ArtinGaloisNs972

def artin_galois_eq_lem_88 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (k : ℤ) : PadicAlgCl p :=
  ∑ m ∈ G.support.filter (fun m => (m 0 : ℤ) - m 1 = k), G.coeff m * c ^ min (m 0) (m 1)

def wt {p : ℕ} [Fact p.Prime] (c ρ : PadicAlgCl p) (k : ℤ) : ℝ :=
  if 0 ≤ k then ‖ρ‖ ^ k.toNat else (‖c‖ / ‖ρ‖) ^ (-k).toNat

theorem norm_le_of_prime_lem_112 {p : ℕ} [Fact p.Prime] {S : Set (PadicAlgCl p)} (hS : ∀ s ∈ S, ‖s‖ ≤ 1)
    {x : PadicAlgCl p} (hx : x ∈ Subring.closure S) : ‖x‖ ≤ 1 := by
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS x hx
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact (prime_norm_sum_le_lem_4 x y).trans (max_le hx hy)
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy => rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg y]

theorem coeff_mem_of_mvpoly_poly_lem_78 {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (S : Set (PadicAlgCl p))
    (h : ((P.support.image P.coeff : Finset (PadicAlgCl p)) : Set (PadicAlgCl p)) ⊆ S) (m : Fin 3 →₀ ℕ) :
    P.coeff m ∈ Subring.closure S := by
  by_cases hm : m ∈ P.support
  · exact Subring.subset_closure (h (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hm)))
  · rw [show P.coeff m = 0 from by simpa [MvPolynomial.mem_support_iff] using hm]
    exact zero_mem _

theorem coeff_mem_lem_92 {p : ℕ} [Fact p.Prime] (MatrixLinearNs1918 : Subring (PadicAlgCl p)) (P Q : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, P.coeff m ∈ MatrixLinearNs1918) (hQ : ∀ m, Q.coeff m ∈ MatrixLinearNs1918) (m : Fin 3 →₀ ℕ) :
    (P * Q).coeff m ∈ MatrixLinearNs1918 := by
  rw [MvPolynomial.coeff_mul]
  exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hP _) (hQ _)

theorem matrix_linear_eq_of_lin_indep_matrix_lem_8 {p : ℕ} [Fact p.Prime] (M : ℕ) (P Q : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m ∈ P.support, M ≤ m 0 + m 1) : ∀ m ∈ (P * Q).support, M ≤ m 0 + m 1 := by
  intro m hm
  obtain ⟨a, ha, b, -, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
  have := hP a ha
  simp only [Finsupp.add_apply]
  omega

theorem witt_subspace_le_lem_1044 {p : ℕ} [Fact p.Prime] (M : ℕ) (P Q : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m ∈ P.support, M ≤ m 0 + m 1) (hQ : ∀ m ∈ Q.support, M ≤ m 0 + m 1) :
    ∀ m ∈ (P + Q).support, M ≤ m 0 + m 1 := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h
  · exact hQ m h

theorem norm_eq_of_prime_lem_52 {p : ℕ} [Fact p.Prime] {x : PadicAlgCl p} (hx : ‖x‖ < 1) : ‖1 - x‖ = 1 := by
  apply le_antisymm
  · have := prime_norm_sum_le_lem_4 (p := p) 1 (-x)
    rw [← sub_eq_add_neg, norm_neg, norm_one] at this
    exact this.trans (max_le le_rfl hx.le)
  · have := prime_norm_sum_le_lem_4 (p := p) (1 - x) x
    rw [sub_add_cancel, norm_one] at this
    rcases le_max_iff.mp this with h | h
    · exact h
    · exact absurd h (not_le.mpr hx)

theorem artin_galois_prop_of_prime_norm_lem {p : ℕ} [Fact p.Prime] {c : PadicAlgCl p} (hc : c ≠ 0) (hc1 : ‖c‖ < 1) :
    ∃ ρ : PadicAlgCl p, ConvexMeasureNs1540 c 0 ρ := by
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have h_lt_hyp_894 : ρ ≠ 0 := by
    rintro rfl
    exact hc (by rw [← hρ]; simp)
  have hn : ‖ρ‖ ^ 2 = ‖c‖ := by rw [← norm_pow, hρ]
  have hpos : 0 < ‖ρ‖ := norm_pos_iff.mpr h_lt_hyp_894
  have h1 : ‖ρ‖ < 1 := by nlinarith
  refine ⟨ρ, Or.inr rfl, h_lt_hyp_894, h1, ?_⟩
  rw [norm_zero, max_eq_right hpos.le]
  nlinarith

theorem coeff_norm_le_of_mvpoly_poly_lem_10 {p : ℕ} [Fact p.Prime]
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) : ∀ m, ‖(A * B).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_mul]
  refine norm_sum_le_of_prime_lem_12 _ _ 1 zero_le_one fun x _ => ?_
  rw [norm_mul]
  simpa using mul_le_mul (hA x.1) (hB x.2) (norm_nonneg _) zero_le_one

theorem coeff_norm_le_of_mvpoly_poly_lem_24 {p : ℕ} [Fact p.Prime]
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) : ∀ m, ‖(A + B).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_add]
  exact (prime_norm_sum_le_lem_4 _ _).trans (max_le (hA m) (hB m))

theorem coeff_norm_eq_of_mvpoly_poly_lem_2 {p : ℕ} [Fact p.Prime]
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ‖A.coeff 0‖ = 1) (hB : ‖B.coeff 0‖ = 1) : ‖(A * B).coeff 0‖ = 1 := by
  rw [← MvPolynomial.constantCoeff_eq] at hA hB ⊢
  rw [map_mul, norm_mul, hA, hB, one_mul]

theorem artin_galois_mem_of_prime_lem_40 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} : (0 : F) ∈ core_arithmetic_eq_lem_236 z c η := by
  refine ⟨0, 1, fun m => by simp, fun m => ?_, by simp, by simp⟩
  rw [MvPolynomial.coeff_one]
  split_ifs <;> simp

theorem artin_galois_mem_of_prime_lem_38 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {x y : F} (hx : x ∈ core_arithmetic_eq_lem_236 z c η) (hy : y ∈ core_arithmetic_eq_lem_236 z c η) :
    x * y ∈ core_arithmetic_eq_lem_236 z c η ∧ x + y ∈ core_arithmetic_eq_lem_236 z c η := by
  obtain ⟨A1, WittSubspaceNs1172, hA1, hB1, hc1, rfl⟩ := hx
  obtain ⟨A2, SchemesCurvesNs650, hA2, val_fld_2436, norm_le_lem_26, rfl⟩ := hy
  by_cases h1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] WittSubspaceNs1172 = 0
  · rw [h1, div_zero, zero_mul, zero_add]
    exact ⟨artin_galois_mem_of_prime_lem_40, A2, SchemesCurvesNs650, hA2, val_fld_2436, norm_le_lem_26, rfl⟩
  by_cases h2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] SchemesCurvesNs650 = 0
  · rw [h2, div_zero, mul_zero, add_zero]
    exact ⟨artin_galois_mem_of_prime_lem_40, A1, WittSubspaceNs1172, hA1, hB1, hc1, rfl⟩
  refine ⟨⟨A1 * A2, WittSubspaceNs1172 * SchemesCurvesNs650, coeff_norm_le_of_mvpoly_poly_lem_10 _ _ hA1 hA2,
    coeff_norm_le_of_mvpoly_poly_lem_10 _ _ hB1 val_fld_2436, coeff_norm_eq_of_mvpoly_poly_lem_2 _ _ hc1 norm_le_lem_26, ?_⟩,
    ⟨A1 * SchemesCurvesNs650 + A2 * WittSubspaceNs1172, WittSubspaceNs1172 * SchemesCurvesNs650, coeff_norm_le_of_mvpoly_poly_lem_24 _ _
      (coeff_norm_le_of_mvpoly_poly_lem_10 _ _ hA1 val_fld_2436) (coeff_norm_le_of_mvpoly_poly_lem_10 _ _ hA2 hB1),
    coeff_norm_le_of_mvpoly_poly_lem_10 _ _ hB1 val_fld_2436, coeff_norm_eq_of_mvpoly_poly_lem_2 _ _ hc1 norm_le_lem_26, ?_⟩⟩
  · rw [map_mul, map_mul, div_mul_div_comm]
  · rw [div_add_div _ _ h1 h2]
    simp only [map_add, map_mul]
    ring

theorem artin_galois_le_of_prime_norm_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : CoreArithmeticNs228 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : ‖t‖ ≤ 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
  by_cases h0 : t = 0
  · simp [h0]
  rw [nat_deg_val_le_lem_2 (H.v a ρ) (H.real a ρ) (H.norm a ρ) h0, show (1 : Γ) = mk 0 0 from rfl, artin_galois_iff_lem_486]
  rcases (Real.log_nonpos (norm_nonneg t) ht).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem artin_galois_lt_of_prime_norm_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : CoreArithmeticNs228 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : ‖t‖ < 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) < 1 := by
  by_cases h0 : t = 0
  · simp [h0]
  rw [nat_deg_val_le_lem_2 (H.v a ρ) (H.real a ρ) (H.norm a ρ) h0, show (1 : Γ) = mk 0 0 from rfl,
    lt_iff_not_ge, artin_galois_iff_lem_486]
  have hl := Real.log_neg (norm_pos_iff.mpr h0) ht
  rintro (h | ⟨h, -⟩) <;> linarith

theorem artin_galois_eq_of_prime_norm_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : CoreArithmeticNs228 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : ‖t‖ = 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) = 1 := by
  have h0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  rw [nat_deg_val_le_lem_2 (H.v a ρ) (H.real a ρ) (H.norm a ρ) h0, ht, Real.log_one]
  rfl

theorem artin_galois_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : CoreArithmeticNs228 D z c) {ρ : PadicAlgCl p} (hρ : ConvexMeasureNs1540 c 0 ρ) :
    H.v 0 ρ (z / algebraMap (PadicAlgCl p) F ρ) = 1 := by
  have h := H.matrix_linear_dvd_of_ideal_prime_lem 0 ρ hρ X
  rw [aeval_X, map_zero, sub_zero, Polynomial.support_X, Finset.sup_singleton, coeff_X_one,
    map_one, map_one] at h
  exact h

theorem mvpoly_poly_le_lem_238 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x y e : F) (θ : Γ) (hx : v x ≤ θ)
    (hy : v y ≤ θ) (hc : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (hG : ∀ m, ‖G.coeff m‖ ≤ 1) (b : Γ)
    (hb : ∀ m ∈ G.support, θ ^ (m 0 + m 1) * v e ^ m 2 ≤ b) :
    v (MvPolynomial.aeval ![x, y, e] G) ≤ b := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine v.map_sum_le fun m hm => ?_
  rw [Fin.prod_univ_three, v.map_mul, v.map_mul, v.map_mul, v.map_pow, v.map_pow, v.map_pow]
  refine le_trans ?_ (hb m hm)
  rw [pow_add]
  calc v (algebraMap (PadicAlgCl p) F (G.coeff m)) *
        (v (![x, y, e] 0) ^ m 0 * v (![x, y, e] 1) ^ m 1 * v (![x, y, e] 2) ^ m 2)
      ≤ 1 * (θ ^ m 0 * θ ^ m 1 * v e ^ m 2) :=
        mul_le_mul' (hc _ (hG m))
          (mul_le_mul' (mul_le_mul' (pow_le_pow_left' hx _) (pow_le_pow_left' hy _)) le_rfl)
    _ = θ ^ m 0 * θ ^ m 1 * v e ^ m 2 := one_mul _

theorem mvpoly_poly_coeff_le_lem_10 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    (H : CoreArithmeticNs228 D z c) (hF : H.MatrixLinearNs364 η) {ρ : PadicAlgCl p} (hρ : ConvexMeasureNs1540 c 0 ρ)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ 1 ∧
      (‖A.coeff 0‖ = 1 → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) = 1) ∧
      ∀ N : ℕ, (∀ m ∈ A.support, N < m 0 + m 1) →
        H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ^ (N + 1) := by
  have hc1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => artin_galois_le_of_prime_norm_lem_6 H 0 ρ ht
  have h_lt_hyp_894 : ρ ≠ 0 := hρ.2.1
  have h_step_hyp_6338 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr h_lt_hyp_894
  have hq := artin_galois_eq_of_prime_lem_2 H hρ
  have h_step_hyp_30824 : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) :=
    calc H.v 0 ρ z
        = H.v 0 ρ (z / algebraMap (PadicAlgCl p) F ρ * algebraMap (PadicAlgCl p) F ρ) := by
          rw [div_mul_cancel₀ _ h_step_hyp_6338]
      _ = _ := by rw [map_mul, hq, one_mul]
  have h_lt_hyp_1282 : H.v 0 ρ z < 1 := h_step_hyp_30824 ▸ artin_galois_lt_of_prime_norm_lem_2 H 0 ρ hρ.2.2.1
  have h_norm_le_hyp_98 : ‖c / ρ‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr h_lt_hyp_894)]
    have := hρ.2.2.2
    rwa [norm_zero, max_eq_right (norm_nonneg _)] at this
  have hvc : H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z) < 1 := by
    have e : algebraMap (PadicAlgCl p) F c / z =
        algebraMap (PadicAlgCl p) F (c / ρ) / (z / algebraMap (PadicAlgCl p) F ρ) := by
      rw [map_div₀, div_div_div_cancel_right₀ h_step_hyp_6338]
    rw [e, map_div₀, hq, div_one]
    exact artin_galois_lt_of_prime_norm_lem_2 H 0 ρ h_norm_le_hyp_98
  have hη := hF.small 0 ρ hρ
  have h_le_hyp_10488 : max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ≤ 1 :=
    max_le h_lt_hyp_1282.le hvc.le
  have key := mvpoly_poly_le_lem_238 (H.v 0 ρ) z (algebraMap (PadicAlgCl p) F c / z) η
    (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)))
    (le_max_left _ _) (le_max_right _ _) hc1
  refine ⟨key A hA 1 fun m _ => mul_le_one' (pow_le_one' h_le_hyp_10488 _) (pow_le_one' hη.le _), ?_, ?_⟩
  · intro h1
    have hA' : ∀ m, ‖(A - MvPolynomial.C (A.coeff 0)).coeff m‖ ≤ 1 := by
      intro m
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
      split_ifs with h
      · subst h
        simp
      · rw [sub_zero]
        exact hA m
    have hsupp : ∀ m ∈ (A - MvPolynomial.C (A.coeff 0)).support, m ≠ 0 := by
      intro m hm h
      subst h
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_pos rfl,
        sub_self] at hm
      exact hm rfl
    have hμ : max (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z))) (H.v 0 ρ η) < 1 :=
      max_lt (max_lt h_lt_hyp_1282 hvc) hη
    have hlt : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (A - MvPolynomial.C (A.coeff 0))) < 1 := by
      refine lt_of_le_of_lt (key _ hA' _ fun m hm => ?_) hμ
      by_cases hs : m 0 + m 1 = 0
      · have matrix_linear_eq_zero_lem_508 : m 2 ≠ 0 := by
          intro h2
          apply hsupp m hm
          ext i
          fin_cases i <;> simp <;> omega
        rw [hs, pow_zero, one_mul]
        exact ((pow_le_pow_right_of_le_one' hη.le (Nat.one_le_iff_ne_zero.mpr matrix_linear_eq_zero_lem_508)).trans_eq
          (pow_one _)).trans (le_max_right _ _)
      · exact mul_le_one' (((pow_le_pow_right_of_le_one' h_le_hyp_10488
          (Nat.one_le_iff_ne_zero.mpr hs)).trans_eq (pow_one _)).trans (le_max_left _ _))
          (pow_le_one' hη.le _)
    have hsplit : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A =
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
          (A - MvPolynomial.C (A.coeff 0)) + algebraMap (PadicAlgCl p) F (A.coeff 0) := by
      rw [map_sub, MvPolynomial.aeval_C, sub_add_cancel]
    have h_eq_hyp_8490 := artin_galois_eq_of_prime_norm_lem_2 H 0 ρ h1
    rw [hsplit, (H.v 0 ρ).map_add_eq_of_lt_right (hlt.trans_eq h_eq_hyp_8490.symm), h_eq_hyp_8490]
  · intro N hN
    exact key A hA _ fun m hm =>
      mul_le_one' (pow_le_pow_right_of_le_one' h_le_hyp_10488 (hN m hm)) (pow_le_one' hη.le _)

theorem coeff_norm_le_of_prime_lem_14 {p : ℕ} [Fact p.Prime] (s : Multiset (PadicAlgCl p))
    (hs : ∀ r ∈ s, 1 ≤ ‖r‖) :
    ‖((s.map fun r => X - C r).prod).coeff 1‖ ≤ ‖((s.map fun r => X - C r).prod).coeff 0‖ := by
  induction s using Multiset.induction_on with
  | empty => simp [coeff_one]
  | cons a s ih =>
    have ha : 1 ≤ ‖a‖ := hs a (Multiset.mem_cons_self a s)
    have ih' := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    set P := (s.map fun r => X - C r).prod
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, mul_coeff_zero,
      show (1 : ℕ) = 0 + 1 from rfl, coeff_mul_X_sub_C]
    have h0 : ‖P.coeff 0 * (X - C a).coeff 0‖ = ‖P.coeff 0‖ * ‖a‖ := by
      simp [norm_mul, norm_neg]
    rw [h0, sub_eq_add_neg]
    refine (prime_norm_sum_le_lem_4 _ _).trans (max_le ?_ ?_)
    · nlinarith [norm_nonneg (P.coeff 0)]
    · rw [norm_neg, norm_mul]
      nlinarith [norm_nonneg a]

theorem norm_exists_of_prime_coeff_lem {p : ℕ} [Fact p.Prime] (f : (PadicAlgCl p)[X])
    (h1 : ‖f.coeff 1‖ = 1) (h0 : ‖f.coeff 0‖ < 1) : ∃ r ∈ f.roots, ‖r‖ < 1 := by
  by_contra! hno
  have hf := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := PadicAlgCl p) (p := f))
  have hP := coeff_norm_le_of_prime_lem_14 f.roots hno
  have e1 : f.coeff 1 = f.leadingCoeff * ((f.roots.map fun r => X - C r).prod).coeff 1 := by
    conv_lhs => rw [← hf]
    rw [coeff_C_mul]
  have e0 : f.coeff 0 = f.leadingCoeff * ((f.roots.map fun r => X - C r).prod).coeff 0 := by
    conv_lhs => rw [← hf]
    rw [coeff_C_mul]
  have : ‖f.coeff 1‖ ≤ ‖f.coeff 0‖ := by
    rw [e1, e0, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left hP (norm_nonneg _)
  linarith

def mvpolyPolyDef_896 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (PadicAlgCl p)[X] :=
  ∑ d ∈ Φ.support, C (Φ.coeff d * 0 ^ d 0 * 0 ^ d 1) * X ^ d 2

theorem mvpoly_poly_eq_lem_1824 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (t : PadicAlgCl p) : (mvpolyPolyDef_896 Φ).eval t = MvPolynomial.eval ![0, 0, t] Φ := by
  rw [MvPolynomial.eval_eq', mvpolyPolyDef_896, eval_finsetSum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Fin.prod_univ_three, mul_assoc]

theorem coeff_eq_of_mvpoly_poly_lem_46 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (k : ℕ) : (mvpolyPolyDef_896 Φ).coeff k = Φ.coeff (Finsupp.single 2 k) := by
  rw [mvpolyPolyDef_896, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (Finsupp.single 2 k)]
  · simp
  · intro d _ hd
    split_ifs with hk
    · by_cases h0 : d 0 = 0
      · by_cases h1 : d 1 = 0
        · exfalso
          apply hd
          ext i
          fin_cases i <;> simp [h0, h1, hk]
        · simp [zero_pow h1]
      · simp [zero_pow h0]
    · rfl
  · intro hk
    simp [MvPolynomial.notMem_support_iff.mp hk]

theorem mvpoly_poly_norm_lt_lem {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1)
    (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) :
    ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ MvPolynomial.eval ![0, 0, t] Φ = t := by
  obtain ⟨r, hr, hr1⟩ := norm_exists_of_prime_coeff_lem (X - mvpolyPolyDef_896 Φ) (by
      rw [coeff_sub, coeff_X_one, coeff_eq_of_mvpoly_poly_lem_46]
      exact norm_eq_of_prime_lem_52 h1) (by
      rw [coeff_sub, coeff_X_zero, coeff_eq_of_mvpoly_poly_lem_46, Finsupp.single_zero, zero_sub,
        norm_neg]
      exact h0)
  refine ⟨r, hr1, ?_⟩
  have := (mem_roots'.mp hr).2
  rw [IsRoot, eval_sub, eval_X, mvpoly_poly_eq_lem_1824, sub_eq_zero] at this
  exact this.symm

def mvpolyPolyPrimeDef_16 {p : ℕ} [Fact p.Prime] (MatrixLinearNs1918 : Subring (PadicAlgCl p)) :
    Subring (MvPolynomial (Fin 3) (PadicAlgCl p)) where
  carrier := {P | (∀ m, P.coeff m ∈ MatrixLinearNs1918) ∧ ∀ m ∈ P.support, m 2 = 0}
  mul_mem' {a b} ha hb := by
    refine ⟨coeff_mem_lem_92 MatrixLinearNs1918 a b ha.1 hb.1, fun m hm => ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b hm)
    simp [ha.2 x hx, hb.2 y hy]
  one_mem' := by
    refine ⟨fun m => ?_, fun m hm => ?_⟩
    · rw [MvPolynomial.coeff_one]
      split_ifs
      · exact MatrixLinearNs1918.one_mem
      · exact MatrixLinearNs1918.zero_mem
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
      split_ifs at hm with h
      · rw [← h]; rfl
      · exact absurd rfl hm
  add_mem' {a b} ha hb := by
    refine ⟨fun m => ?_, fun m hm => ?_⟩
    · rw [MvPolynomial.coeff_add]; exact MatrixLinearNs1918.add_mem (ha.1 m) (hb.1 m)
    · rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
      · exact ha.2 m h
      · exact hb.2 m h
  zero_mem' := ⟨fun m => by simp [MatrixLinearNs1918.zero_mem], fun m hm => by simp at hm⟩
  neg_mem' {a} ha := ⟨fun m => by rw [MvPolynomial.coeff_neg]; exact MatrixLinearNs1918.neg_mem (ha.1 m),
    fun m hm => ha.2 m (by simpa using hm)⟩

theorem supp_coeff_iff_of_mvpoly_poly_lem_2 {p : ℕ} [Fact p.Prime] (MatrixLinearNs1918 : Subring (PadicAlgCl p))
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    P ∈ mvpolyPolyPrimeDef_16 MatrixLinearNs1918 ↔ (∀ m, P.coeff m ∈ MatrixLinearNs1918) ∧ ∀ m ∈ P.support, m 2 = 0 :=
  Iff.rfl

theorem mvpoly_poly_mem_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (MatrixLinearNs1918 : Subring (PadicAlgCl p))
    {a : PadicAlgCl p} (ha : a ∈ MatrixLinearNs1918) : MvPolynomial.C a ∈ mvpolyPolyPrimeDef_16 MatrixLinearNs1918 := by
  refine (supp_coeff_iff_of_mvpoly_poly_lem_2 MatrixLinearNs1918 _).mpr ⟨fun m => ?_, fun m hm => ?_⟩
  · rw [MvPolynomial.coeff_C]
    split_ifs
    · exact ha
    · exact MatrixLinearNs1918.zero_mem
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    split_ifs at hm with h
    · rw [← h]; rfl
    · exact absurd rfl hm

theorem mvpoly_poly_mem_of_prime_lem_12 {p : ℕ} [Fact p.Prime] (MatrixLinearNs1918 : Subring (PadicAlgCl p))
    (i : Fin 3) (hi : i ≠ 2) : MvPolynomial.X i ∈ mvpolyPolyPrimeDef_16 MatrixLinearNs1918 := by
  refine (supp_coeff_iff_of_mvpoly_poly_lem_2 MatrixLinearNs1918 _).mpr ⟨fun m => ?_, fun m hm => ?_⟩
  · rw [MvPolynomial.coeff_X']
    split_ifs
    · exact MatrixLinearNs1918.one_mem
    · exact MatrixLinearNs1918.zero_mem
  · rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
    rw [hm, Finsupp.single_apply, if_neg hi]

theorem mvpoly_poly_mem_lem_50 {p : ℕ} [Fact p.Prime] (MatrixLinearNs1918 : Subring (PadicAlgCl p))
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hΦ : ∀ m, Φ.coeff m ∈ MatrixLinearNs1918)
    (e : MvPolynomial (Fin 3) (PadicAlgCl p)) (he : e ∈ mvpolyPolyPrimeDef_16 MatrixLinearNs1918) :
    MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)),
      MvPolynomial.X 1, e] Φ ∈ mvpolyPolyPrimeDef_16 MatrixLinearNs1918 := by
  rw [Φ.as_sum, map_sum]
  refine Subring.sum_mem _ fun m _ => ?_
  rw [MvPolynomial.bind₁_monomial]
  refine Subring.mul_mem _ (mvpoly_poly_mem_of_prime_lem_6 MatrixLinearNs1918 (hΦ m))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  fin_cases i
  · exact mvpoly_poly_mem_of_prime_lem_12 MatrixLinearNs1918 0 (by decide)
  · exact mvpoly_poly_mem_of_prime_lem_12 MatrixLinearNs1918 1 (by decide)
  · exact he

theorem supp_le_of_mvpoly_poly_lem_8 {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (P Q : MvPolynomial (Fin 3) (PadicAlgCl p)) (hP : ∀ m ∈ P.support, a ≤ m 0 + m 1)
    (hQ : ∀ m ∈ Q.support, b ≤ m 0 + m 1) : ∀ m ∈ (P * Q).support, a + b ≤ m 0 + m 1 := by
  intro m hm
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
  have := hP x hx
  have := hQ y hy
  simp only [Finsupp.add_apply]
  omega

def IsMvpolyPolyIdealIffPred6 (p : ℕ) [Fact p.Prime] : Ideal (MvPolynomial (Fin 3) (PadicAlgCl p)) :=
  Ideal.span (MvPolynomial.X '' ({0, 1} : Set (Fin 3)))

theorem supp_iff_of_mvpoly_poly_lem_10 {p : ℕ} [Fact p.Prime]
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    P ∈ IsMvpolyPolyIdealIffPred6 p ↔ ∀ m ∈ P.support, 1 ≤ m 0 + m 1 := by
  rw [IsMvpolyPolyIdealIffPred6, MvPolynomial.mem_ideal_span_X_image]
  refine forall₂_congr fun m _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨i, hi, hm⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl <;> omega
  · by_cases h0 : m 0 = 0
    · exact ⟨1, by simp, by omega⟩
    · exact ⟨0, by simp, h0⟩

def mvpolyPolyMvpolyDef_80 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    Polynomial (MvPolynomial (Fin 3) (PadicAlgCl p)) :=
  MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
    Polynomial.X] Φ

def polyMvpolyPolyDef_14 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    Polynomial (PadicAlgCl p) :=
  MvPolynomial.aeval ![0, 0, Polynomial.X] Φ

theorem mvpoly_poly_eq_lem_912 {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (e : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (mvpolyPolyMvpolyDef_80 Φ).eval e = MvPolynomial.bind₁
      ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e] Φ := by
  have h : (Polynomial.evalRingHom e).comp (MvPolynomial.aeval
      ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1), Polynomial.X] :
      MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p]
        Polynomial (MvPolynomial (Fin 3) (PadicAlgCl p))).toRingHom =
      (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)),
        MvPolynomial.X 1, e]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Polynomial.algebraMap_apply]
    · intro i
      fin_cases i <;> simp
  exact RingHom.congr_fun h Φ

theorem mvpoly_poly_eq_lem_58 {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (s : PadicAlgCl p) :
    (polyMvpolyPolyDef_14 Φ).eval s = MvPolynomial.eval ![0, 0, s] Φ := by
  have h : (Polynomial.evalRingHom s).comp (MvPolynomial.aeval ![0, 0, Polynomial.X] :
      MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p] Polynomial (PadicAlgCl p)).toRingHom =
      MvPolynomial.eval ![0, 0, s] := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      fin_cases i <;> simp
  exact RingHom.congr_fun h Φ

theorem mvpoly_poly_ideal_eq_lem_14 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (mvpolyPolyMvpolyDef_80 Φ).map (Ideal.Quotient.mk (IsMvpolyPolyIdealIffPred6 p)) =
      (polyMvpolyPolyDef_14 Φ).map
        ((Ideal.Quotient.mk (IsMvpolyPolyIdealIffPred6 p)).comp MvPolynomial.C) := by
  have h0 : Ideal.Quotient.mk (IsMvpolyPolyIdealIffPred6 p) (MvPolynomial.X 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, by simp, rfl⟩)
  have h1 : Ideal.Quotient.mk (IsMvpolyPolyIdealIffPred6 p) (MvPolynomial.X 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨1, by simp, rfl⟩)
  have h : (Polynomial.mapRingHom (Ideal.Quotient.mk (IsMvpolyPolyIdealIffPred6 p))).comp
      (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
        Polynomial.X] : MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p]
          Polynomial (MvPolynomial (Fin 3) (PadicAlgCl p))).toRingHom =
      (Polynomial.mapRingHom ((Ideal.Quotient.mk (IsMvpolyPolyIdealIffPred6 p)).comp
        MvPolynomial.C)).comp (MvPolynomial.aeval ![0, 0, Polynomial.X] :
          MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p]
            Polynomial (PadicAlgCl p)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Polynomial.algebraMap_apply]
    · intro i
      fin_cases i <;> simp [h0, h1]
  exact RingHom.congr_fun h Φ

theorem mvpoly_poly_mem_lem_296 {p : ℕ} [Fact p.Prime]
    (MatrixLinearNs2040 : Polynomial (MvPolynomial (Fin 3) (PadicAlgCl p))) (φ : Polynomial (PadicAlgCl p))
    (h : MatrixLinearNs2040.map (Ideal.Quotient.mk (IsMvpolyPolyIdealIffPred6 p)) =
      φ.map ((Ideal.Quotient.mk (IsMvpolyPolyIdealIffPred6 p)).comp MvPolynomial.C))
    (s : PadicAlgCl p) :
    MatrixLinearNs2040.eval (MvPolynomial.C s) - MvPolynomial.C (φ.eval s) ∈ IsMvpolyPolyIdealIffPred6 p := by
  rw [← Ideal.Quotient.eq]
  have h1 := Polynomial.eval₂_hom (p := MatrixLinearNs2040) (Ideal.Quotient.mk (IsMvpolyPolyIdealIffPred6 p))
    (MvPolynomial.C s)
  have h2 := Polynomial.eval₂_hom (p := φ)
    ((Ideal.Quotient.mk (IsMvpolyPolyIdealIffPred6 p)).comp MvPolynomial.C) s
  rw [← Polynomial.eval_map] at h1 h2
  rw [← h1, h]
  exact h2

theorem coeff_eq_of_mvpoly_poly_lem_192 {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (k : ℕ) :
    (polyMvpolyPolyDef_14 Φ).coeff k = Φ.coeff (Finsupp.single 2 k) := by
  have key : ∀ m : Fin 3 →₀ ℕ, (MvPolynomial.aeval ![0, 0, Polynomial.X]
      (MvPolynomial.monomial m (Φ.coeff m)) : Polynomial (PadicAlgCl p)).coeff k =
      if m = Finsupp.single 2 k then Φ.coeff m else 0 := by
    intro m
    have hiff : m = Finsupp.single 2 k ↔ m 0 = 0 ∧ m 1 = 0 ∧ m 2 = k := by
      constructor
      · rintro rfl
        simp [Finsupp.single_apply]
      · rintro ⟨a, b, c⟩
        ext i
        fin_cases i <;> simp [a, b, c, Finsupp.single_apply]
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Fin.prod_univ_three]
    simp only [hiff]
    by_cases h0 : m 0 = 0
    · by_cases h1 : m 1 = 0
      · simp [h0, h1, Polynomial.coeff_C_mul_X_pow, eq_comm]
      · simp [h1, zero_pow h1]
    · simp [h0, zero_pow h0]
  unfold polyMvpolyPolyDef_14
  conv_lhs => rw [Φ.as_sum]
  rw [map_sum, Polynomial.finset_sum_coeff, Finset.sum_congr rfl fun m _ => key m,
    Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp h).symm

theorem norm_sum_lt_of_prime_lem_6 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → PadicAlgCl p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (prime_norm_sum_le_lem_4 _ _).trans_lt (max_lt (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem deriv_norm_lt_of_mvpoly_poly_lem {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) (t : PadicAlgCl p)
    (ht : ‖t‖ < 1) : ‖(polyMvpolyPolyDef_14 Φ).derivative.eval t‖ < 1 := by
  rw [Polynomial.eval_eq_sum_range]
  apply norm_sum_lt_of_prime_lem_6
  intro i _
  rw [Polynomial.coeff_derivative, coeff_eq_of_mvpoly_poly_lem_192, norm_mul, norm_mul, norm_pow]
  have hn : ‖((i : PadicAlgCl p) + 1)‖ ≤ 1 :=
    norm_le_of_prime_lem_112 (S := ∅) (by simp)
      (Subring.add_mem _ (natCast_mem _ i) (Subring.one_mem _))
  rcases i with _ | i
  · simpa using h1
  · calc ‖Φ.coeff (Finsupp.single 2 (i + 1 + 1))‖ * ‖((((i + 1 : ℕ)) : PadicAlgCl p) + 1)‖ *
          ‖t‖ ^ (i + 1) ≤ 1 * 1 * ‖t‖ ^ (i + 1) := by
          gcongr
          exact hint _
      _ < 1 := by simpa using pow_lt_one₀ (norm_nonneg t) ht (Nat.succ_ne_zero i)

def IsMvpolyPolyPrimeMemPred {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (t v : PadicAlgCl p) : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p)
  | 0 => MvPolynomial.C t
  | N + 1 => IsMvpolyPolyPrimeMemPred Φ t v N + MvPolynomial.C v *
      ((mvpolyPolyMvpolyDef_80 Φ).eval (IsMvpolyPolyPrimeMemPred Φ t v N) -
        IsMvpolyPolyPrimeMemPred Φ t v N)

theorem mvpoly_poly_mem_lem_164 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (MatrixLinearNs1918 : Subring (PadicAlgCl p)) (hΦ : ∀ m, Φ.coeff m ∈ MatrixLinearNs1918) (t v : PadicAlgCl p)
    (ht : t ∈ MatrixLinearNs1918) (core_arithmetic_eq_lem_15176 : v ∈ MatrixLinearNs1918) (witt_subspace_prop_of_mvpoly_poly_lem_138 : MvPolynomial.eval ![0, 0, t] Φ = t)
    (huv : v * (1 - (polyMvpolyPolyDef_14 Φ).derivative.eval t) = 1) (N : ℕ) :
    IsMvpolyPolyPrimeMemPred Φ t v N ∈ mvpolyPolyPrimeDef_16 MatrixLinearNs1918 ∧
      IsMvpolyPolyPrimeMemPred Φ t v N - MvPolynomial.C t ∈ IsMvpolyPolyIdealIffPred6 p ∧
      ∀ m ∈ ((mvpolyPolyMvpolyDef_80 Φ).eval (IsMvpolyPolyPrimeMemPred Φ t v N) -
        IsMvpolyPolyPrimeMemPred Φ t v N).support, N + 1 ≤ m 0 + m 1 := by
  induction N with
  | zero =>
    refine ⟨mvpoly_poly_mem_of_prime_lem_6 MatrixLinearNs1918 ht, by simp [IsMvpolyPolyPrimeMemPred], ?_⟩
    rw [zero_add, ← supp_iff_of_mvpoly_poly_lem_10]
    have := mvpoly_poly_mem_lem_296 _ _ (mvpoly_poly_ideal_eq_lem_14 Φ) t
    rwa [mvpoly_poly_eq_lem_58, witt_subspace_prop_of_mvpoly_poly_lem_138] at this
  | succ N ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have val_fld_2826 : (mvpolyPolyMvpolyDef_80 Φ).eval (IsMvpolyPolyPrimeMemPred Φ t v N) -
        IsMvpolyPolyPrimeMemPred Φ t v N ∈ IsMvpolyPolyIdealIffPred6 p :=
      (supp_iff_of_mvpoly_poly_lem_10 _).mpr fun m hm => le_trans (by omega) (h3 m hm)
    have h_le_hyp_7238 : (mvpolyPolyMvpolyDef_80 Φ).eval (IsMvpolyPolyPrimeMemPred Φ t v N) -
        IsMvpolyPolyPrimeMemPred Φ t v N ∈ mvpolyPolyPrimeDef_16 MatrixLinearNs1918 := by
      refine Subring.sub_mem _ ?_ h1
      rw [mvpoly_poly_eq_lem_912]
      exact mvpoly_poly_mem_lem_50 MatrixLinearNs1918 Φ hΦ _ h1
    have core_arithmetic_exists_lem_630 : IsMvpolyPolyPrimeMemPred Φ t v (N + 1) = IsMvpolyPolyPrimeMemPred Φ t v N +
        MvPolynomial.C v * ((mvpolyPolyMvpolyDef_80 Φ).eval (IsMvpolyPolyPrimeMemPred Φ t v N) -
          IsMvpolyPolyPrimeMemPred Φ t v N) := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [core_arithmetic_exists_lem_630]
      exact Subring.add_mem _ h1 (Subring.mul_mem _ (mvpoly_poly_mem_of_prime_lem_6 MatrixLinearNs1918 core_arithmetic_eq_lem_15176) h_le_hyp_7238)
    · rw [core_arithmetic_exists_lem_630, add_sub_right_comm]
      exact Ideal.add_mem _ h2 (Ideal.mul_mem_left _ _ val_fld_2826)
    · obtain ⟨k, hk⟩ := Polynomial.binomExpansion (mvpolyPolyMvpolyDef_80 Φ)
        (IsMvpolyPolyPrimeMemPred Φ t v N) (MvPolynomial.C v *
          ((mvpolyPolyMvpolyDef_80 Φ).eval (IsMvpolyPolyPrimeMemPred Φ t v N) -
            IsMvpolyPolyPrimeMemPred Φ t v N))
      have hQ : (mvpolyPolyMvpolyDef_80 Φ).derivative.eval (IsMvpolyPolyPrimeMemPred Φ t v N) -
          MvPolynomial.C ((polyMvpolyPolyDef_14 Φ).derivative.eval t) ∈
            IsMvpolyPolyIdealIffPred6 p := by
        have hsplit := Ideal.add_mem _ (show (mvpolyPolyMvpolyDef_80 Φ).derivative.eval
            (IsMvpolyPolyPrimeMemPred Φ t v N) - (mvpolyPolyMvpolyDef_80 Φ).derivative.eval
              (MvPolynomial.C t) ∈ IsMvpolyPolyIdealIffPred6 p from by
            obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub (IsMvpolyPolyPrimeMemPred Φ t v N)
              (MvPolynomial.C t) (mvpolyPolyMvpolyDef_80 Φ).derivative
            rw [hc]
            exact Ideal.mul_mem_right _ _ h2)
          (mvpoly_poly_mem_lem_296 (mvpolyPolyMvpolyDef_80 Φ).derivative
            (polyMvpolyPolyDef_14 Φ).derivative (by
            rw [← Polynomial.derivative_map, mvpoly_poly_ideal_eq_lem_14,
              Polynomial.derivative_map]) t)
        rwa [sub_add_sub_cancel] at hsplit
      have huv' : MvPolynomial.C v *
          (1 - MvPolynomial.C ((polyMvpolyPolyDef_14 Φ).derivative.eval t)) =
            (1 : MvPolynomial (Fin 3) (PadicAlgCl p)) := by
        have := congrArg (MvPolynomial.C (σ := Fin 3)) huv
        simpa [map_mul, map_sub] using this
      rw [core_arithmetic_exists_lem_630]
      have coreArithmeticDef_2274 : (mvpolyPolyMvpolyDef_80 Φ).eval (IsMvpolyPolyPrimeMemPred Φ t v N +
          MvPolynomial.C v * ((mvpolyPolyMvpolyDef_80 Φ).eval (IsMvpolyPolyPrimeMemPred Φ t v N) -
            IsMvpolyPolyPrimeMemPred Φ t v N)) - (IsMvpolyPolyPrimeMemPred Φ t v N +
          MvPolynomial.C v * ((mvpolyPolyMvpolyDef_80 Φ).eval (IsMvpolyPolyPrimeMemPred Φ t v N) -
            IsMvpolyPolyPrimeMemPred Φ t v N)) =
          ((mvpolyPolyMvpolyDef_80 Φ).eval (IsMvpolyPolyPrimeMemPred Φ t v N) -
            IsMvpolyPolyPrimeMemPred Φ t v N) *
            (((mvpolyPolyMvpolyDef_80 Φ).derivative.eval (IsMvpolyPolyPrimeMemPred Φ t v N) -
              MvPolynomial.C ((polyMvpolyPolyDef_14 Φ).derivative.eval t)) *
                MvPolynomial.C v) +
          ((mvpolyPolyMvpolyDef_80 Φ).eval (IsMvpolyPolyPrimeMemPred Φ t v N) -
            IsMvpolyPolyPrimeMemPred Φ t v N) *
            (((mvpolyPolyMvpolyDef_80 Φ).eval (IsMvpolyPolyPrimeMemPred Φ t v N) -
              IsMvpolyPolyPrimeMemPred Φ t v N) * (k * MvPolynomial.C v ^ 2)) := by
        linear_combination hk - ((mvpolyPolyMvpolyDef_80 Φ).eval (IsMvpolyPolyPrimeMemPred Φ t v N) -
          IsMvpolyPolyPrimeMemPred Φ t v N) * huv'
      rw [coreArithmeticDef_2274]
      apply witt_subspace_le_lem_1044
      · have := supp_le_of_mvpoly_poly_lem_8 _ _ h3
          (matrix_linear_eq_of_lin_indep_matrix_lem_8 1 _ (MvPolynomial.C v) ((supp_iff_of_mvpoly_poly_lem_10 _).mp hQ))
        intro m hm
        have := this m hm
        omega
      · have := supp_le_of_mvpoly_poly_lem_8 _ _ h3 (matrix_linear_eq_of_lin_indep_matrix_lem_8 (N + 1) _ (k * MvPolynomial.C v ^ 2) h3)
        intro m hm
        have := this m hm
        omega

theorem mvpoly_poly_supp_eq_zero_lem_26 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) (t : PadicAlgCl p)
    (ht : ‖t‖ < 1) (witt_subspace_prop_of_mvpoly_poly_lem_138 : MvPolynomial.eval ![0, 0, t] Φ = t) :
    ∃ S : Set (PadicAlgCl p), S.Finite ∧ (∀ s ∈ S, ‖s‖ ≤ 1) ∧
      ∃ e : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p),
        (∀ N m, (e N).coeff m ∈ Subring.closure S) ∧ (∀ N m, ‖(e N).coeff m‖ ≤ 1) ∧
        (∀ N, ∀ m ∈ (e N).support, m 2 = 0) ∧ (∀ N, ‖(e N).coeff 0‖ < 1) ∧
        (∀ N m, m 0 + m 1 ≤ N → (e (N + 1)).coeff m = (e N).coeff m) ∧
        ∀ N m, m 0 + m 1 ≤ N → (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N).coeff m = 0 := by
  have hd := deriv_norm_lt_of_mvpoly_poly_lem Φ hint h1 t ht
  have hu : ‖1 - (polyMvpolyPolyDef_14 Φ).derivative.eval t‖ = 1 := norm_eq_of_prime_lem_52 hd
  have hu0 : 1 - (polyMvpolyPolyDef_14 Φ).derivative.eval t ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  have huv : (1 - (polyMvpolyPolyDef_14 Φ).derivative.eval t)⁻¹ *
      (1 - (polyMvpolyPolyDef_14 Φ).derivative.eval t) = 1 := inv_mul_cancel₀ hu0
  have h_eq_hyp_8526 : ‖(1 - (polyMvpolyPolyDef_14 Φ).derivative.eval t)⁻¹‖ ≤ 1 := by
    rw [norm_inv, hu, inv_one]
  set v := (1 - (polyMvpolyPolyDef_14 Φ).derivative.eval t)⁻¹ with h_step_hyp_52626
  set S : Set (PadicAlgCl p) :=
    ((Φ.support.image Φ.coeff : Finset (PadicAlgCl p)) : Set (PadicAlgCl p)) ∪ {t, v} with hS
  have hSn : ∀ s ∈ S, ‖s‖ ≤ 1 := by
    intro s hs
    simp only [hS, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_image,
      Set.mem_image, Finset.mem_coe] at hs
    rcases hs with ⟨m, -, rfl⟩ | rfl | rfl
    · exact hint m
    · exact ht.le
    · exact h_eq_hyp_8526
  have h_coeff_mem_hyp_10 : ∀ m, Φ.coeff m ∈ Subring.closure S :=
    coeff_mem_of_mvpoly_poly_lem_78 Φ S Set.subset_union_left
  have hinv := fun N => mvpoly_poly_mem_lem_164 Φ (Subring.closure S) h_coeff_mem_hyp_10 t v
    (Subring.subset_closure (by simp [hS])) (Subring.subset_closure (by simp [hS])) witt_subspace_prop_of_mvpoly_poly_lem_138 huv N
  refine ⟨S, (Finset.finite_toSet _).union (Set.toFinite _), hSn,
    IsMvpolyPolyPrimeMemPred Φ t v, fun N m => ((hinv N).1.1 m),
    fun N m => norm_le_of_prime_lem_112 hSn ((hinv N).1.1 m), fun N => (hinv N).1.2, ?_, ?_, ?_⟩
  · intro N
    have h := (supp_iff_of_mvpoly_poly_lem_10 _).mp (hinv N).2.1
    have h0 : (IsMvpolyPolyPrimeMemPred Φ t v N - MvPolynomial.C t).coeff 0 = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      have := h 0 (MvPolynomial.mem_support_iff.mpr coeff_ne_zero_of_val_lem)
      simp at this
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_pos rfl, sub_eq_zero] at h0
    rw [h0]
    exact ht
  · intro N m hm
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := matrix_linear_eq_of_lin_indep_matrix_lem_8 (N + 1) _ (MvPolynomial.C v) (hinv N).2.2
    have hz : (((mvpolyPolyMvpolyDef_80 Φ).eval (IsMvpolyPolyPrimeMemPred Φ t v N) -
        IsMvpolyPolyPrimeMemPred Φ t v N) * MvPolynomial.C v).coeff m = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      have := polynomial_rings_le_of_mvpoly_poly_lem_152 m (MvPolynomial.mem_support_iff.mpr coeff_ne_zero_of_val_lem)
      omega
    show (IsMvpolyPolyPrimeMemPred Φ t v N + MvPolynomial.C v *
      ((mvpolyPolyMvpolyDef_80 Φ).eval (IsMvpolyPolyPrimeMemPred Φ t v N) -
        IsMvpolyPolyPrimeMemPred Φ t v N)).coeff m = _
    rw [MvPolynomial.coeff_add, mul_comm, hz, add_zero]
  · intro N m hm
    rw [← mvpoly_poly_eq_lem_912]
    by_contra coeff_ne_zero_of_val_lem
    have := (hinv N).2.2 m (MvPolynomial.mem_support_iff.mpr coeff_ne_zero_of_val_lem)
    omega

theorem mvpoly_poly_coeff_iff_lem_4 {p : ℕ} [Fact p.Prime] (MatrixLinearNs1918 : Subring (MatrixLinearNs770 p))
    (P : MvPolynomial (Fin 3) (MatrixLinearNs770 p)) :
    P ∈ (MvPolynomial.map MatrixLinearNs1918.subtype).range ↔ ∀ m, P.coeff m ∈ MatrixLinearNs1918 := by
  rw [RingHom.mem_range, ← Set.mem_range, MvPolynomial.mem_range_map_iff_coeffs_subset]
  constructor
  · intro h m
    by_cases hm : P.coeff m = 0
    · rw [hm]
      exact MatrixLinearNs1918.zero_mem
    · obtain ⟨y, hy⟩ := h (MvPolynomial.coeff_mem_coeffs m hm)
      rw [← hy]
      exact y.2
  · intro h c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_, h n⟩, rfl⟩

theorem mvpoly_poly_supp_iff_lem {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (MatrixLinearNs770 p)) :
    P ∈ MvPolynomial.supported (MatrixLinearNs770 p) {i : Fin 3 | i ≠ 2} ↔ ∀ m ∈ P.support, m 2 = 0 := by
  rw [MvPolynomial.mem_supported]
  constructor
  · intro h m hm
    by_contra h2
    have h2' : (2 : Fin 3) ∈ P.vars :=
      (MvPolynomial.mem_vars_iff_mem_support 2).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h2⟩
    exact (h h2') rfl
  · intro h i hi
    obtain ⟨m, hm, hi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
    rintro rfl
    exact Finsupp.mem_support_iff.mp hi (h m hm)

theorem mvpoly_poly_supp_mem_lem_74 {p : ℕ} [Fact p.Prime] (e A : MvPolynomial (Fin 3) (MatrixLinearNs770 p)) :
    MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (MatrixLinearNs770 p)), MvPolynomial.X 1, e] A =
      ∑ m ∈ A.support, MvPolynomial.C (A.coeff m) *
        (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * e ^ m 2) := by
  rw [MvPolynomial.bind₁, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_three, MvPolynomial.algebraMap_eq, mul_assoc]

theorem mvpoly_poly_supp_mem_lem_38 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (MatrixLinearNs770 p)) :
    A = ∑ m ∈ A.support, MvPolynomial.C (A.coeff m) *
      (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2) := by
  rw [← mvpoly_poly_supp_mem_lem_74]
  have hX : (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] :
      Fin 3 → MvPolynomial (Fin 3) (MatrixLinearNs770 p)) = MvPolynomial.X := by
    funext i
    fin_cases i <;> rfl
  rw [hX, MvPolynomial.bind₁_X_left, AlgHom.id_apply]

theorem norm_sum_lt_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → MatrixLinearNs770 p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (prime_norm_sum_le_lem_4 _ _).trans_lt
      (max_lt (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem supp_coeff_mem_of_mvpoly_poly_lem_86 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (MatrixLinearNs770 p)) :
    A.coeff (Finsupp.single 2 1) =
      ∑ m ∈ A.support, A.coeff m * if m = Finsupp.single 2 1 then 1 else 0 := by
  classical
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact MvPolynomial.notMem_support_iff.mp h

theorem mvpoly_poly_coeff_mem_lem_24 {p : ℕ} [Fact p.Prime] (MatrixLinearNs1918 : Subring (PadicAlgCl p)) (A e : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, A.coeff m ∈ MatrixLinearNs1918) (he : ∀ m, e.coeff m ∈ MatrixLinearNs1918) :
    ∃ S : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, S.coeff m ∈ MatrixLinearNs1918) ∧ (∀ m, (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e] A).coeff m ∈ MatrixLinearNs1918) ∧
      A = MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e] A + (MvPolynomial.X 2 - e) * S ∧
      ((∀ m ∈ e.support, m 2 = 0) → ∀ m ∈ (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e] A).support, m 2 = 0) ∧
      ((∀ m, ‖A.coeff m‖ ≤ 1) → (∀ m, ‖e.coeff m‖ ≤ 1) → ‖e.coeff 0‖ < 1 →
        ‖S.coeff 0 - A.coeff (Finsupp.single 2 1)‖ < 1) := by
  classical
  have hT : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, P.coeff m ∈ MatrixLinearNs1918) →
      P ∈ (MvPolynomial.map MatrixLinearNs1918.subtype).range := fun P h => (mvpoly_poly_coeff_iff_lem_4 MatrixLinearNs1918 P).mpr h
  have hC : ∀ m, (MvPolynomial.C (A.coeff m) : MvPolynomial (Fin 3) (PadicAlgCl p)) ∈
      (MvPolynomial.map MatrixLinearNs1918.subtype).range := by
    intro m
    refine hT _ fun n => ?_
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact hA m
    · exact MatrixLinearNs1918.zero_mem
  have hX : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ∈
      (MvPolynomial.map MatrixLinearNs1918.subtype).range := fun i => ⟨MvPolynomial.X i, MvPolynomial.map_X _ _⟩
  have hE : e ∈ (MvPolynomial.map MatrixLinearNs1918.subtype).range := hT e he
  refine ⟨∑ m ∈ A.support, MvPolynomial.C (A.coeff m) * (MvPolynomial.X 0 ^ m 0 *
      MvPolynomial.X 1 ^ m 1 * ∑ i ∈ Finset.range (m 2), MvPolynomial.X 2 ^ i * e ^ (m 2 - 1 - i)),
    ?_, ?_, ?_, ?_, ?_⟩
  · refine (mvpoly_poly_coeff_iff_lem_4 MatrixLinearNs1918 _).mp ?_
    refine Subring.sum_mem _ fun m _ => mul_mem (hC m) (mul_mem (mul_mem (pow_mem (hX 0) _)
      (pow_mem (hX 1) _)) (Subring.sum_mem _ fun i _ => mul_mem (pow_mem (hX 2) _)
      (pow_mem hE _)))
  · refine (mvpoly_poly_coeff_iff_lem_4 MatrixLinearNs1918 _).mp ?_
    rw [mvpoly_poly_supp_mem_lem_74]
    exact Subring.sum_mem _ fun m _ => mul_mem (hC m) (mul_mem (mul_mem (pow_mem (hX 0) _)
      (pow_mem (hX 1) _)) (pow_mem hE _))
  · conv_lhs => rw [mvpoly_poly_supp_mem_lem_38 A]
    rw [mvpoly_poly_supp_mem_lem_74, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    linear_combination (-(MvPolynomial.C (A.coeff m) * MvPolynomial.X 0 ^ m 0 *
      MvPolynomial.X 1 ^ m 1)) * geom_sum₂_mul (MvPolynomial.X 2) e (m 2)
  · intro matrix_linear_eq_lem_6442
    refine (mvpoly_poly_supp_iff_lem _).mp ?_
    have h_exp_le_hyp_114 := (mvpoly_poly_supp_iff_lem e).mpr matrix_linear_eq_lem_6442
    have hX' : ∀ i : Fin 3, i ≠ 2 → (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ∈
        MvPolynomial.supported (PadicAlgCl p) {i : Fin 3 | i ≠ 2} :=
      fun i hi => MvPolynomial.X_mem_supported.mpr hi
    rw [mvpoly_poly_supp_mem_lem_74]
    refine Subalgebra.sum_mem _ fun m _ => mul_mem ?_ (mul_mem (mul_mem
      (pow_mem (hX' 0 (by decide)) _) (pow_mem (hX' 1 (by decide)) _)) (pow_mem h_exp_le_hyp_114 _))
    rw [← MvPolynomial.algebraMap_eq]
    exact Subalgebra.algebraMap_mem _ _
  · intro hA1 _ he0
    rw [← MvPolynomial.constantCoeff_eq] at he0 ⊢
    simp only [map_sum, map_mul, map_pow, MvPolynomial.constantCoeff_C,
      MvPolynomial.constantCoeff_X]
    rw [supp_coeff_mem_of_mvpoly_poly_lem_86 A, ← Finset.sum_sub_distrib]
    refine norm_sum_lt_of_prime_lem_4 _ _ fun m _ => ?_
    rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hA1 m)).trans_lt ?_
    by_cases hm : m = Finsupp.single 2 1
    · subst hm
      simp
    simp only [hm, ↓reduceIte, sub_zero]
    by_cases h0 : m 0 = 0
    swap
    · simp [zero_pow h0]
    by_cases h1 : m 1 = 0
    swap
    · simp [zero_pow h1]
    have h2 : m 2 ≠ 1 := fun h2 => hm (by
      ext i
      fin_cases i <;> simp [h0, h1, h2])
    rw [h0, h1, pow_zero, one_mul, one_mul]
    refine norm_sum_lt_of_prime_lem_4 _ _ fun i hi => ?_
    rcases i with _ | i
    · rw [Finset.mem_range] at hi
      rw [pow_zero, one_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) he0 (by omega)
    · simp

def mvpolyPolyIdealDef_62 {p : ℕ} [Fact p.Prime] (N : ℕ) :
    Ideal (MvPolynomial (Fin 3) (PadicAlgCl p)) where
  carrier := {P | ∀ m ∈ P.support, N < m 0 + m 1}
  zero_mem' := by simp
  add_mem' := by
    intro P Q hP hQ m hm
    rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
    exacts [hP m h, hQ m h]
  smul_mem' := by
    intro c P hP m hm
    rw [smul_eq_mul] at hm
    obtain ⟨a, -, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul c P hm)
    have := hP b hb
    simp only [Finsupp.add_apply]
    omega

theorem supp_iff_of_mvpoly_poly_lem_6 {p : ℕ} [Fact p.Prime] (N : ℕ)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    P ∈ mvpolyPolyIdealDef_62 N ↔ ∀ m ∈ P.support, N < m 0 + m 1 :=
  Iff.rfl

theorem artin_galois_le_of_mvpoly_poly_lem_66 {p : ℕ} [Fact p.Prime]
    (e : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p))
    (he : ∀ N m, m 0 + m 1 ≤ N → (e (N + 1)).coeff m = (e N).coeff m) (N : ℕ) :
    ∀ N', N ≤ N' → e N' - e N ∈ mvpolyPolyIdealDef_62 N := by
  intro N' hN
  induction N', hN using Nat.le_induction with
  | base => rw [sub_self]; exact Ideal.zero_mem _
  | succ k hk ih =>
    have core_arithmetic_exists_lem_630 : e (k + 1) - e k ∈ mvpolyPolyIdealDef_62 (p := p) N := by
      rw [supp_iff_of_mvpoly_poly_lem_6]
      intro m hm
      by_contra h
      rw [not_lt] at h
      apply MvPolynomial.mem_support_iff.1 hm
      rw [MvPolynomial.coeff_sub, he k m (by omega), sub_self]
    have := Ideal.add_mem _ core_arithmetic_exists_lem_630 ih
    rwa [sub_add_sub_cancel] at this

theorem mvpoly_poly_coeff_le_lem_26 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (e : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p))
    (he : ∀ N m, m 0 + m 1 ≤ N → (e (N + 1)).coeff m = (e N).coeff m) :
    ∀ N N' m, N ≤ N' → m 0 + m 1 ≤ N →
      (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N'] A).coeff m = (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A).coeff m := by
  intro N N' m hN hm
  set J := mvpolyPolyIdealDef_62 (p := p) N
  have key : (Ideal.Quotient.mkₐ (PadicAlgCl p) J).comp
      (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)),
        MvPolynomial.X 1, e N']) =
      (Ideal.Quotient.mkₐ (PadicAlgCl p) J).comp
      (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)),
        MvPolynomial.X 1, e N]) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.bind₁_X_right, Ideal.Quotient.mkₐ_eq_mk]
    apply Ideal.Quotient.eq.2
    fin_cases i
    · simp
    · simp
    · simpa using artin_galois_le_of_mvpoly_poly_lem_66 e he N N' hN
  have h2 := congrArg (fun φ => φ A) key
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h2
  have hmem := Ideal.Quotient.eq.1 h2
  rw [← sub_eq_zero, ← MvPolynomial.coeff_sub]
  by_contra h
  have := (supp_iff_of_mvpoly_poly_lem_6 N _).1 hmem m (MvPolynomial.mem_support_iff.2 h)
  omega

def expDef_42 (γ : Γ) : ℝ := if γ = 0 then 0 else Real.exp (matrixLinearDef_900 γ)

theorem exp_eq_lem_74 (x : ℝ) (k : ℤ) : matrixLinearDef_900 (mk x k) = x := by
  simp [matrixLinearDef_900, mk]

theorem exp_eq_lem_28 (x : ℝ) (k : ℤ) :
    expDef_42 (mk x k) = Real.exp x := by
  rw [expDef_42, if_neg (polynomial_rings_ne_zero_lem_152 x k), exp_eq_lem_74]

theorem exp_mono_ne_zero_lem : Monotone expDef_42 := by
  intro a b h
  by_cases ha : a = 0
  · rw [expDef_42, if_pos ha]
    unfold expDef_42
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm h zero_le')
  have h' : mk (matrixLinearDef_900 a) (-IsPolynomialRingsIffPred48 a) ≤ mk (matrixLinearDef_900 b) (-IsPolynomialRingsIffPred48 b) := by rwa [← artin_galois_eq_lem_10274 ha, ← artin_galois_eq_lem_10274 hb]
  rw [artin_galois_eq_lem_10274 ha, artin_galois_eq_lem_10274 hb, exp_eq_lem_28, exp_eq_lem_28]
  rw [artin_galois_iff_lem_486] at h'
  rcases h' with h' | ⟨h', -⟩
  · exact Real.exp_le_exp.mpr h'.le
  · exact Real.exp_le_exp.mpr h'.le

theorem artin_galois_eq_lem_5502 (a b : Γ) :
    expDef_42 (a * b) = expDef_42 a * expDef_42 b := by
  by_cases ha : a = 0
  · simp [expDef_42, ha]
  by_cases hb : b = 0
  · simp [expDef_42, hb]
  rw [artin_galois_eq_lem_10274 ha, artin_galois_eq_lem_10274 hb, artin_galois_eq_lem_122, exp_eq_lem_28, exp_eq_lem_28,
    exp_eq_lem_28, Real.exp_add]

theorem artin_galois_eq_lem_9692 (a : Γ) (n : ℕ) :
    expDef_42 (a ^ n) = expDef_42 a ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, show (1 : Γ) = mk 0 0 from rfl, exp_eq_lem_28,
      Real.exp_zero]
  | succ n ih => rw [pow_succ, pow_succ, artin_galois_eq_lem_5502, ih]

theorem artin_galois_eq_lem_2692 (a b : Γ) (hb : b ≠ 0) :
    expDef_42 (a / b) = expDef_42 a / expDef_42 b := by
  have hpos : 0 < expDef_42 b := by
    rw [expDef_42, if_neg hb]; exact Real.exp_pos _
  rw [eq_div_iff hpos.ne', ← artin_galois_eq_lem_5502, div_mul_cancel₀ a hb]

theorem norm_eq_of_log_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ)
    (hn : ∀ t : PadicAlgCl p, matrixLinearDef_900 (v (algebraMap _ F t)) = Real.log ‖t‖) (t : PadicAlgCl p) :
    expDef_42 (v (algebraMap (PadicAlgCl p) F t)) = ‖t‖ := by
  by_cases ht : t = 0
  · simp [ht, expDef_42]
  have h0 : v (algebraMap (PadicAlgCl p) F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr ht
  rw [expDef_42, if_neg h0, hn, Real.exp_log (norm_pos_iff.mpr ht)]

theorem artin_galois_prop_of_mvpoly_poly_lem_80 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : CoreArithmeticNs228 D z c) {ρ : PadicAlgCl p}
    (hρ : ConvexMeasureNs1540 c 0 ρ) (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (hG : ∀ m ∈ G.support, m 2 = 0) (η : F) (C : PadicAlgCl p) (N : ℕ)
    (h : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] G) ≤
      max (H.v 0 ρ (algebraMap (PadicAlgCl p) F C)) (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ^ (N + 1))) :
    ∀ k : ℤ, ‖artin_galois_eq_lem_88 c G k‖ * wt c ρ k ≤ max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := by
  intro k
  have h_lt_hyp_894 : ρ ≠ 0 := hρ.2.1
  have h_norm_le_hyp_98 : ‖c‖ < ‖ρ‖ := by
    have := hρ.2.2.2
    rwa [norm_zero, max_eq_right (norm_nonneg _)] at this
  have h_lt_hyp_184 : 0 < ‖ρ‖ := norm_pos_iff.mpr h_lt_hyp_894
  have h_step_hyp_6338 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr h_lt_hyp_894
  have h_val_lt_hyp_10 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_hyp_6338
  have h_step_hyp_30824 : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    have h1 := H.matrix_linear_dvd_of_ideal_prime_lem 0 ρ hρ X
    simp only [Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one, map_one,
      aeval_X, map_zero, sub_zero, map_div₀] at h1
    exact (div_eq_one_iff_eq h_val_lt_hyp_10).mp h1
  have h_step_hyp_21172 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at h_step_hyp_30824
    exact h_val_lt_hyp_10 h_step_hyp_30824.symm
  have h_lt_hyp_380 : H.v 0 ρ z ≠ 0 := by rw [h_step_hyp_30824]; exact h_val_lt_hyp_10
  have h_step_hyp_29704 : expDef_42 (H.v 0 ρ z) = ‖ρ‖ := by
    rw [h_step_hyp_30824, norm_eq_of_log_prime_lem _ (H.norm 0 ρ)]
  have h_step_hyp_27820 : expDef_42 (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) =
      ‖c‖ / ‖ρ‖ := by
    rw [map_div₀, artin_galois_eq_lem_2692 _ _ h_lt_hyp_380, norm_eq_of_log_prime_lem _ (H.norm 0 ρ), h_step_hyp_29704]
  have supp_coeff_le_of_mvpoly_poly_lem_80 := exp_mono_ne_zero_lem h
  rw [exp_mono_ne_zero_lem.map_max, artin_galois_eq_lem_9692, exp_mono_ne_zero_lem.map_max,
    norm_eq_of_log_prime_lem _ (H.norm 0 ρ), h_step_hyp_29704, h_step_hyp_27820] at supp_coeff_le_of_mvpoly_poly_lem_80
  obtain ⟨M, hM1, hMk⟩ : ∃ M : ℕ, (∀ m ∈ G.support, m 1 ≤ M) ∧ k.natAbs ≤ M :=
    ⟨G.support.sup (fun m => m 1) + k.natAbs,
      fun m hm => le_add_right (Finset.le_sup (f := fun m => m 1) hm), le_add_left le_rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = M + k := ⟨(M + k).toNat, Int.toNat_of_nonneg (by omega)⟩
  let P : (PadicAlgCl p)[X] :=
    ∑ m ∈ G.support, Polynomial.C (G.coeff m * c ^ m 1) * X ^ (M + m 0 - m 1)
  have h_mem_hyp_3346 : P.coeff n = artin_galois_eq_lem_88 c G k * c ^ (-k).toNat := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [artin_galois_eq_lem_88, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ ?_
    · ext m
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hm, h'⟩
        have := hM1 m hm
        exact ⟨hm, by omega⟩
      · rintro ⟨hm, h'⟩
        have := hM1 m hm
        exact ⟨hm, by omega⟩
    · intro m hm
      rw [Finset.mem_filter] at hm
      rw [mul_assoc, ← pow_add]
      congr 2
      have := hM1 m hm.1
      have := hm.2
      omega
  have hP : aeval z P =
      z ^ M * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] G := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun m hm => ?_
    have h2 := hG m hm
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (hM1 m hm)
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, h2, pow_zero, mul_one]
    rw [hr, show m 1 + r + m 0 - m 1 = r + m 0 by omega]
    have h_norm_sum_le_hyp_2 : z ^ m 1 ≠ 0 := pow_ne_zero _ h_step_hyp_21172
    rw [div_pow, pow_add]
    field_simp
    ring
  have hex : ex 0 P = P := by simp [ex]
  have key : ‖P.coeff n‖ * ‖ρ‖ ^ n ≤
      ‖ρ‖ ^ M * max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := by
    by_cases h0 : P.coeff n = 0
    · rw [h0, norm_zero, zero_mul]
      exact mul_nonneg (pow_nonneg h_lt_hyp_184.le _) ((norm_nonneg _).trans (le_max_left _ _))
    have hle := log_coeff_le_of_prime_lem 0 (Real.log ‖ρ‖) 0 P n (by rwa [hex])
    rw [← mvpoly_poly_le_lem_140 H hρ P, hP, map_mul, map_pow, hex] at hle
    have h3 := exp_mono_ne_zero_lem hle
    rw [exp_eq_lem_28, artin_galois_eq_lem_5502, artin_galois_eq_lem_9692, h_step_hyp_29704,
      Real.exp_add, Real.exp_log (norm_pos_iff.mpr h0), ← Real.log_pow,
      Real.exp_log (pow_pos h_lt_hyp_184 n)] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left supp_coeff_le_of_mvpoly_poly_lem_80 (pow_nonneg h_lt_hyp_184.le _))
  have hM : ‖artin_galois_eq_lem_88 c G k‖ * wt c ρ k * ‖ρ‖ ^ M = ‖P.coeff n‖ * ‖ρ‖ ^ n := by
    rw [h_mem_hyp_3346, norm_mul, norm_pow, wt]
    split_ifs with hk
    · have ht : (-k).toNat = 0 := by omega
      have hn' : n = M + k.toNat := by omega
      rw [ht, hn', pow_zero, mul_one, pow_add]
      ring
    · have hn' : M = n + (-k).toNat := by omega
      rw [hn', pow_add, div_pow]
      field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos h_lt_hyp_184 M)
  calc ‖artin_galois_eq_lem_88 c G k‖ * wt c ρ k * ‖ρ‖ ^ M = ‖P.coeff n‖ * ‖ρ‖ ^ n := hM
    _ ≤ ‖ρ‖ ^ M * max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := key
    _ = _ := mul_comm _ _

theorem coeff_sum_mem_of_mvpoly_poly_lem_26 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p)
    (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (k : ℤ) (S : Finset (Fin 3 →₀ ℕ))
    (hS : G.support ⊆ S) :
    artin_galois_eq_lem_88 c G k = ∑ m ∈ S.filter (fun m => (m 0 : ℤ) - m 1 = k),
      G.coeff m * c ^ min (m 0) (m 1) := by
  unfold artin_galois_eq_lem_88
  apply Finset.sum_subset (Finset.filter_subset_filter _ hS)
  intro m h_le_hyp_5492 hm
  have hk := (Finset.mem_filter.mp h_le_hyp_5492).2
  have hG : m ∉ G.support := fun h => hm (Finset.mem_filter.mpr ⟨h, hk⟩)
  rw [show G.coeff m = 0 from by simpa [MvPolynomial.mem_support_iff] using hG, zero_mul]

theorem norm_le_of_mvpoly_poly_lem_16 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (hc1 : ‖c‖ < 1)
    (G : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p)) (hint : ∀ N m, ‖(G N).coeff m‖ ≤ 1)
    (hstab : ∀ N N' m, N ≤ N' → m 0 + m 1 ≤ N → (G N').coeff m = (G N).coeff m)
    (N N' t : ℕ) (k : ℤ) (hN : N ≤ N') (hk : (k.natAbs : ℤ) + 2 * t ≤ N) :
    ‖artin_galois_eq_lem_88 c (G N') k - artin_galois_eq_lem_88 c (G N) k‖ ≤ ‖c‖ ^ t := by
  rw [coeff_sum_mem_of_mvpoly_poly_lem_26 c (G N') k ((G N).support ∪ (G N').support)
      Finset.subset_union_right,
    coeff_sum_mem_of_mvpoly_poly_lem_26 c (G N) k ((G N).support ∪ (G N').support)
      Finset.subset_union_left, ← Finset.sum_sub_distrib]
  apply norm_sum_le_of_prime_lem_12 _ _ _ (pow_nonneg (norm_nonneg _) _)
  intro m hm
  have artin_galois_eq_lem_782 := (Finset.mem_filter.mp hm).2
  rw [← sub_mul]
  by_cases polynomial_rings_le_of_mvpoly_poly_lem_152 : m 0 + m 1 ≤ N
  · rw [hstab N N' m hN polynomial_rings_le_of_mvpoly_poly_lem_152, sub_self, zero_mul, norm_zero]
    exact pow_nonneg (norm_nonneg _) _
  · rw [norm_mul, norm_pow]
    have h1 : ‖(G N').coeff m - (G N).coeff m‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (prime_norm_sum_le_lem_4 _ _).trans (max_le (hint _ _) (by rw [norm_neg]; exact hint _ _))
    have h2 : t ≤ min (m 0) (m 1) := by omega
    have h3 : ‖c‖ ^ min (m 0) (m 1) ≤ ‖c‖ ^ t :=
      pow_le_pow_of_le_one (norm_nonneg _) hc1.le h2
    calc ‖(G N').coeff m - (G N).coeff m‖ * ‖c‖ ^ min (m 0) (m 1) ≤ 1 * ‖c‖ ^ t :=
          mul_le_mul h1 h3 (pow_nonneg (norm_nonneg _) _) zero_le_one
      _ = ‖c‖ ^ t := one_mul _

theorem norm_lt_of_prime_lem_24 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (hc : c ≠ 0)
    (hc1 : ‖c‖ < 1) (k : ℤ) {q : ℝ} (hq : q < 1) :
    ∃ ρ : PadicAlgCl p, ‖c‖ < ‖ρ‖ ∧ ‖ρ‖ < 1 ∧ q < wt c ρ k := by
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h_eq_hyp_9468 : 0 < ‖c‖ ^ k.natAbs := pow_pos hc0 _
  have hq' : max q 0 < 1 := max_lt hq one_pos
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := exists_pow_lt_of_lt_one h_eq_hyp_9468 hq'
  have hj : max q 0 ^ (ideal_zmod_eventually_lem + 2) < ‖c‖ ^ k.natAbs :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (le_max_right _ _) hq'.le (by omega)) hj0
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < ideal_zmod_eventually_lem + 2 by omega)
  have hxn : ‖x‖ ^ (ideal_zmod_eventually_lem + 2) = ‖c‖ := by rw [← norm_pow, hx]
  have hx0 : 0 < ‖x‖ := by
    refine norm_pos_iff.mpr ?_
    rintro rfl
    exact hc (by rw [← hx]; simp)
  have hx1 : ‖x‖ < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow₀ h (n := ideal_zmod_eventually_lem + 2)
    linarith
  have hcx : ‖c‖ < ‖x‖ := by
    rw [← hxn, pow_succ]
    have := pow_lt_one₀ hx0.le hx1 (show ideal_zmod_eventually_lem + 1 ≠ 0 by omega)
    nlinarith
  have hw : q < ‖x‖ ^ k.natAbs := by
    by_contra h
    push Not at h
    have h' := pow_le_pow_left₀ (pow_nonneg hx0.le _) (h.trans (le_max_left q 0)) (ideal_zmod_eventually_lem + 2)
    rw [← pow_mul, mul_comm, pow_mul, hxn] at h'
    linarith
  rcases le_or_gt 0 k with hk | hk
  · refine ⟨x, hcx, hx1, ?_⟩
    unfold wt
    rw [if_pos hk, show k.toNat = k.natAbs by omega]
    exact hw
  · refine ⟨c / x, ?_, ?_, ?_⟩
    · rw [norm_div, lt_div_iff₀ hx0]
      nlinarith
    · rw [norm_div, div_lt_one hx0]
      exact hcx
    · unfold wt
      rw [if_neg (not_le.mpr hk), norm_div, div_div_cancel₀ hc0.ne',
        show (-k).toNat = k.natAbs by omega]
      exact hw

theorem norm_abs_le_of_mvpoly_poly_lem {p : ℕ} [Fact p.Prime] (c C : PadicAlgCl p) (hc : c ≠ 0) (hc1 : ‖c‖ < 1)
    (hC : C ≠ 0) (G : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p)) (hint : ∀ N m, ‖(G N).coeff m‖ ≤ 1)
    (hstab : ∀ N N' m, N ≤ N' → m 0 + m 1 ≤ N → (G N').coeff m = (G N).coeff m)
    (hb : ∀ N (ρ : PadicAlgCl p), ‖c‖ < ‖ρ‖ → ‖ρ‖ < 1 →
      ∀ k : ℤ, ‖artin_galois_eq_lem_88 c (G N) k‖ * wt c ρ k ≤ max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1))) :
    ∀ M : ℕ, ∃ N, M ≤ N ∧ ∀ k : ℤ, |k| ≤ M → ‖artin_galois_eq_lem_88 c (G N) k‖ ≤ ‖C‖ := by
  intro M
  have val_fld_5594 : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one val_fld_5594 hc1
  refine ⟨M + 2 * t, by omega, fun k hk => ?_⟩
  have hk' : (k.natAbs : ℤ) ≤ M := by rw [Int.natCast_natAbs]; exact hk
  by_contra hcon
  push Not at hcon
  have h_le_hyp_4022 : 0 < ‖artin_galois_eq_lem_88 c (G (M + 2 * t)) k‖ := val_fld_5594.trans hcon
  obtain ⟨ρ, h_le_hyp_10326, h_le_hyp_5268, hw⟩ :=
    norm_lt_of_prime_lem_24 c hc hc1 k (q := ‖C‖ / ‖artin_galois_eq_lem_88 c (G (M + 2 * t)) k‖)
      ((div_lt_one h_le_hyp_4022).mpr hcon)
  have h_lt_hyp_894 : 0 < ‖ρ‖ := hc0.trans h_le_hyp_10326
  have hr1 : max ‖ρ‖ (‖c‖ / ‖ρ‖) < 1 := max_lt h_le_hyp_5268 ((div_lt_one h_lt_hyp_894).mpr h_le_hyp_10326)
  have hr0 : 0 ≤ max ‖ρ‖ (‖c‖ / ‖ρ‖) := (norm_nonneg _).trans (le_max_left _ _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one val_fld_5594 hr1
  have hrN : max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (M + 2 * t + n + 1) ≤ ‖C‖ :=
    (pow_le_pow_of_le_one hr0 hr1.le (by omega)).trans hn.le
  have hb' : ‖artin_galois_eq_lem_88 c (G (M + 2 * t + n)) k‖ * wt c ρ k ≤ ‖C‖ :=
    (hb (M + 2 * t + n) ρ h_le_hyp_10326 h_le_hyp_5268 k).trans (max_le le_rfl hrN)
  have hd := norm_le_of_mvpoly_poly_lem_16 c hc1 G hint hstab (M + 2 * t) (M + 2 * t + n) t k
    (by omega) (by push_cast; omega)
  have hle : ‖artin_galois_eq_lem_88 c (G (M + 2 * t)) k‖ ≤ ‖artin_galois_eq_lem_88 c (G (M + 2 * t + n)) k‖ := by
    have e : artin_galois_eq_lem_88 c (G (M + 2 * t)) k = artin_galois_eq_lem_88 c (G (M + 2 * t + n)) k +
        -(artin_galois_eq_lem_88 c (G (M + 2 * t + n)) k - artin_galois_eq_lem_88 c (G (M + 2 * t)) k) := by ring
    have h := prime_norm_sum_le_lem_4 (artin_galois_eq_lem_88 c (G (M + 2 * t + n)) k)
      (-(artin_galois_eq_lem_88 c (G (M + 2 * t + n)) k - artin_galois_eq_lem_88 c (G (M + 2 * t)) k))
    rw [← e, norm_neg] at h
    rcases le_max_iff.mp h with h | h
    · exact h
    · exact absurd (h.trans (hd.trans ht.le)) (not_le.mpr hcon)
  have hw0 : 0 ≤ wt c ρ k := by
    unfold wt
    split_ifs <;> positivity
  have h2 := (div_lt_iff₀ h_le_hyp_4022).mp hw
  nlinarith [mul_le_mul_of_nonneg_right hle hw0]

theorem artin_galois_le_lem_2556 {F : Type} [Field F] (z c : F) (hz : z ≠ 0) (a b : ℕ) :
    z ^ a * (c / z) ^ b = c ^ min a b *
      (if 0 ≤ (a : ℤ) - b then z ^ ((a : ℤ) - b).toNat else (c / z) ^ (-((a : ℤ) - b)).toNat) := by
  have e : z * (c / z) = c := by field_simp
  rcases le_or_gt b a with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : (0 : ℤ) ≤ ((b + d : ℕ) : ℤ) - b := by push_cast; omega
    have h2 : (((b + d : ℕ) : ℤ) - b).toNat = d := by push_cast; omega
    simp only [h1, ↓reduceIte]
    rw [h2, min_eq_right (by omega), pow_add, mul_comm (z ^ b) (z ^ d), mul_assoc,
      ← mul_pow, e, mul_comm]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h1 : ¬ (0 : ℤ) ≤ (a : ℤ) - ((a + d + 1 : ℕ) : ℤ) := by push_cast; omega
    have h2 : (-((a : ℤ) - ((a + d + 1 : ℕ) : ℤ))).toNat = d + 1 := by push_cast; omega
    simp only [h1, ↓reduceIte]
    rw [h2, min_eq_left (by omega), add_assoc, pow_add, ← mul_assoc, ← mul_pow, e]

theorem mvpoly_poly_coeff_mem_lem_30 {p : ℕ} [Fact p.Prime] (G : MvPolynomial (Fin 3) (PadicAlgCl p))
    (s : Finset (Fin 3 →₀ ℕ)) (m : Fin 3 →₀ ℕ) :
    (∑ n ∈ s, MvPolynomial.monomial n (G.coeff n)).coeff m = if m ∈ s then G.coeff m else 0 := by
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

theorem mvpoly_poly_supp_le_lem_112 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z η : F) (hz : z ≠ 0) (c : PadicAlgCl p)
    (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (hG : ∀ m ∈ G.support, m 2 = 0) (M : ℕ) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
      (∑ n ∈ G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M),
        MvPolynomial.monomial n (G.coeff n)) =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M, algebraMap (PadicAlgCl p) F (artin_galois_eq_lem_88 c G k) *
        (if 0 ≤ k then z ^ k.toNat else (algebraMap (PadicAlgCl p) F c / z) ^ (-k).toNat) := by
  rw [map_sum]
  have h_abs_hyp_36 : ∀ m ∈ G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M),
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (MvPolynomial.monomial m (G.coeff m)) =
      algebraMap (PadicAlgCl p) F (G.coeff m * c ^ min (m 0) (m 1)) *
        (if 0 ≤ (m 0 : ℤ) - m 1 then z ^ ((m 0 : ℤ) - m 1).toNat
          else (algebraMap (PadicAlgCl p) F c / z) ^ (-((m 0 : ℤ) - m 1)).toNat) := by
    intro m hm
    have h2 : m 2 = 0 := hG m (Finset.mem_filter.mp hm).1
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, h2, pow_zero, mul_one]
    rw [artin_galois_le_lem_2556 _ _ hz, map_mul, map_pow]
    ring
  rw [Finset.sum_congr rfl h_abs_hyp_36]
  rw [← Finset.sum_fiberwise_of_maps_to (s := G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M))
    (t := Finset.Icc (-(M : ℤ)) M) (g := fun m => (m 0 : ℤ) - m 1)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : |k| ≤ M := abs_le.mpr (Finset.mem_Icc.mp hk)
    rw [Finset.filter_filter]
    have hs : G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M ∧ (m 0 : ℤ) - m 1 = k) =
        G.support.filter (fun m => (m 0 : ℤ) - m 1 = k) := by
      refine Finset.filter_congr fun m _ => ?_
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h ▸ hk', h⟩
    rw [hs, artin_galois_eq_lem_88, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
  · intro m hm
    exact Finset.mem_Icc.mpr (abs_le.mp (Finset.mem_filter.mp hm).2)

theorem mvpoly_poly_supp_eq_zero_lem_30 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (hz : z ≠ 0) (c C : PadicAlgCl p) (hC : C ≠ 0) (G : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hG : ∀ m ∈ G.support, m 2 = 0) (M : ℕ) (hb : ∀ k : ℤ, |k| ≤ M → ‖artin_galois_eq_lem_88 c G k‖ ≤ ‖C‖) :
    ∃ AbsStruct68 : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, AbsStruct68.coeff m = 0 ∨ AbsStruct68.coeff m = G.coeff m) ∧
      (∀ m ∈ AbsStruct68.support, M < m 0 + m 1) ∧
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (G - AbsStruct68) / algebraMap (PadicAlgCl p) F C ∈ core_arithmetic_eq_lem_236 z c η := by
  classical
  set s := G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M) with hs
  set t := G.support.filter (fun m => ¬ |(m 0 : ℤ) - m 1| ≤ M) with ht
  refine ⟨∑ n ∈ t, MvPolynomial.monomial n (G.coeff n), ?_, ?_, ?_⟩
  · intro m
    rw [mvpoly_poly_coeff_mem_lem_30]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro m hm
    rw [MvPolynomial.mem_support_iff, mvpoly_poly_coeff_mem_lem_30] at hm
    split_ifs at hm with h
    · have h' := (Finset.mem_filter.mp h).2
      rw [abs_le] at h'
      omega
    · exact absurd rfl hm
  · have hsplit : G - ∑ n ∈ t, MvPolynomial.monomial n (G.coeff n) =
        ∑ n ∈ s, MvPolynomial.monomial n (G.coeff n) := by
      rw [sub_eq_iff_eq_add]
      conv_lhs => rw [G.as_sum]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit, mvpoly_poly_supp_le_lem_112 z η hz c G hG M]
    set L : MvPolynomial (Fin 3) (PadicAlgCl p) := ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      MvPolynomial.monomial
        (if 0 ≤ k then Finsupp.single 0 k.toNat else Finsupp.single 1 (-k).toNat)
        (artin_galois_eq_lem_88 c G k / C) with hL
    refine ⟨L, 1, ?_, ?_, ?_, ?_⟩
    · intro m
      rw [hL, MvPolynomial.coeff_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k hk => ?_
      rw [MvPolynomial.coeff_monomial]
      have hk' := hb k (abs_le.mpr (Finset.mem_Icc.mp hk))
      split_ifs <;> first
        | (rw [norm_div, div_le_one (norm_pos_iff.mpr hC)]; exact hk')
        | simp
    · intro m
      rw [MvPolynomial.coeff_one]
      split_ifs <;> simp
    · simp
    · rw [map_one, div_one, hL, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with h0
      · rw [MvPolynomial.aeval_monomial, map_div₀]
        simp only [Finsupp.prod_single_index, pow_zero, Matrix.cons_val_zero]
        ring
      · rw [MvPolynomial.aeval_monomial, map_div₀]
        simp only [Finsupp.prod_single_index, pow_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring

theorem norm_le_of_prime_lem_42 {p : ℕ} [Fact p.Prime] {S : Set (PadicAlgCl p)}
    (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1) : ∀ x ∈ Subring.closure S, ‖x‖ ≤ 1 := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS1 x hx
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact (prime_norm_sum_le_lem_4 x y).trans (max_le hx hy)
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy => rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

def mvpolyPolyIdealDef_70 {p : ℕ} [Fact p.Prime] (MatrixLinearNs1918 : Subalgebra ℤ (PadicAlgCl p))
    (h : ∀ x ∈ MatrixLinearNs1918, ‖x‖ ≤ 1) : Ideal (MvPolynomial (Fin 3) MatrixLinearNs1918) where
  carrier := {Q | ‖((MvPolynomial.constantCoeff Q : MatrixLinearNs1918) : PadicAlgCl p)‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add, Subalgebra.coe_add] at *
    exact (prime_norm_sum_le_lem_4 _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' a b hb := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, Subalgebra.coe_mul, norm_mul] at *
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (h _ (MvPolynomial.constantCoeff a).2)).trans_lt hb

theorem mvpoly_poly_norm_iff_lem_2 {p : ℕ} [Fact p.Prime] {MatrixLinearNs1918 : Subalgebra ℤ (PadicAlgCl p)}
    {h : ∀ x ∈ MatrixLinearNs1918, ‖x‖ ≤ 1} {Q : MvPolynomial (Fin 3) MatrixLinearNs1918} :
    Q ∈ mvpolyPolyIdealDef_70 MatrixLinearNs1918 h ↔
      ‖((MvPolynomial.constantCoeff Q : MatrixLinearNs1918) : PadicAlgCl p)‖ < 1 :=
  Iff.rfl

theorem prime_prop_of_norm_lem {p : ℕ} [Fact p.Prime] (MatrixLinearNs1918 : Subalgebra ℤ (PadicAlgCl p))
    (h : ∀ x ∈ MatrixLinearNs1918, ‖x‖ ≤ 1) : (mvpolyPolyIdealDef_70 MatrixLinearNs1918 h).IsPrime := by
  refine ⟨?_, fun {a b} hab => ?_⟩
  · rw [Ideal.ne_top_iff_one, mvpoly_poly_norm_iff_lem_2]
    simp
  · rw [mvpoly_poly_norm_iff_lem_2, mvpoly_poly_norm_iff_lem_2]
    rw [mvpoly_poly_norm_iff_lem_2, map_mul, Subalgebra.coe_mul, norm_mul] at hab
    by_contra hc
    push_neg at hc
    exact absurd hab (not_lt.mpr (one_le_mul_of_one_le_of_one_le hc.1 hc.2))

def idealDef_146 {L F : Type} [CommRing L] [Field F] (f : L →+* F) (T : Set F)
    (h0 : (0 : F) ∈ T) (h_eq_hyp_6194 : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T ∧ x + y ∈ T)
    (hf : ∀ y, f y ∈ T) (C : F) : Ideal L where
  carrier := {x | f x / C ∈ T}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add, add_div] at *
    exact (h_eq_hyp_6194 _ ha _ hb).2
  zero_mem' := by simp [h0]
  smul_mem' a b hb := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, mul_div_assoc] at *
    exact (h_eq_hyp_6194 _ (hf a) _ hb).1

theorem artin_galois_iff_lem_742 {L F : Type} [CommRing L] [Field F] {f : L →+* F} {T : Set F}
    {h0 : (0 : F) ∈ T} {h_eq_hyp_6194 : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T ∧ x + y ∈ T}
    {hf : ∀ y, f y ∈ T} {C : F} {x : L} :
    x ∈ idealDef_146 f T h0 h_eq_hyp_6194 hf C ↔ f x / C ∈ T :=
  Iff.rfl

theorem prime_mem_of_ideal_lem {R : Type} [CommRing R] [IsNoetherianRing R] (P : Ideal R)
    [P.IsPrime] (I : Ideal R) (hI : I ≤ P) (J : Ideal (Localization.AtPrime P)) (a : R)
    (h : ∀ M : ℕ, ∃ b t : R, b ∉ P ∧ t ∈ I ^ M ∧
      algebraMap R (Localization.AtPrime P) (a * b - t) ∈ J) :
    algebraMap R (Localization.AtPrime P) a ∈ J := by
  have : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have : Module.Finite (Localization.AtPrime P) (Localization.AtPrime P ⧸ J) :=
    Module.Finite.quotient _ J
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing
    (M := Localization.AtPrime P ⧸ J) (IsLocalRing.maximalIdeal (Localization.AtPrime P))
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have hmem : (Submodule.Quotient.mk (algebraMap R (Localization.AtPrime P) a) :
      Localization.AtPrime P ⧸ J) ∈
        ⨅ i, (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ i •
          (⊤ : Submodule (Localization.AtPrime P) (Localization.AtPrime P ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro M
    obtain ⟨b, t, hb, ht, matrix_eq_zero_lem_168⟩ := h M
    rw [map_sub, map_mul] at matrix_eq_zero_lem_168
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime P)
      (⟨b, hb⟩ : P.primeCompl)
    have e : algebraMap R (Localization.AtPrime P) a =
        (algebraMap R (Localization.AtPrime P) a * algebraMap R (Localization.AtPrime P) b -
          algebraMap R (Localization.AtPrime P) t) * ((u⁻¹ : (Localization.AtPrime P)ˣ) :
            Localization.AtPrime P) + algebraMap R (Localization.AtPrime P) t *
              ((u⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P) := by
      rw [sub_mul, sub_add_cancel, ← hu, mul_assoc, Units.mul_inv, mul_one]
    have ht' : algebraMap R (Localization.AtPrime P) t ∈
        (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ M := by
      have hle : Ideal.map (algebraMap R (Localization.AtPrime P)) (I ^ M) ≤
          (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ M := by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun x hx =>
          (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P x).mpr (hI hx)) M
      exact hle (Ideal.mem_map_of_mem _ ht)
    rw [e, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero J).mpr
      (J.mul_mem_right _ matrix_eq_zero_lem_168), zero_add]
    have e2 : (Submodule.Quotient.mk (algebraMap R (Localization.AtPrime P) t *
        ((u⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P)) :
          Localization.AtPrime P ⧸ J) = (algebraMap R (Localization.AtPrime P) t *
            ((u⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P)) •
              Submodule.Quotient.mk 1 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [e2]
    exact Submodule.smul_mem_smul (Ideal.mul_mem_right _ _ ht') Submodule.mem_top
  rw [hbot, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmem
  exact hmem

theorem mvpoly_poly_ideal_mem_lem {R : Type} [CommRing R] (M : ℕ) (t : MvPolynomial (Fin 3) R)
    (ht : ∀ m ∈ t.support, M ≤ m 0 + m 1) :
    t ∈ (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
      Ideal (MvPolynomial (Fin 3) R)) ^ M := by
  rw [t.as_sum]
  refine Ideal.sum_mem _ fun m hm => ?_
  have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) R) ∈
      (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 3) R)) :=
    Ideal.subset_span (by simp)
  have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) ∈
      (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 3) R)) :=
    Ideal.subset_span (by simp)
  have matrix_linear_le_lem_662 := Ideal.mul_mem_mul (Ideal.pow_mem_pow hx0 (m 0)) (Ideal.pow_mem_pow hx1 (m 1))
  rw [← pow_add] at matrix_linear_le_lem_662
  have hle : Finsupp.single (0 : Fin 3) (m 0) + Finsupp.single 1 (m 1) ≤ m := by
    rw [Finsupp.le_def]
    intro i
    fin_cases i <;> simp
  have e : MvPolynomial.monomial m (t.coeff m) =
      MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
        MvPolynomial.monomial (m - (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)))
          (t.coeff m) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
      add_tsub_cancel_of_le hle]
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (ht m hm) matrix_linear_le_lem_662)


theorem artin_galois_prop_of_mvpoly_poly_lem_280 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) (S : Set (PadicAlgCl p)) (hS : S.Finite) (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1)
    (h_eq_hyp_6194 : ∀ x ∈ core_arithmetic_eq_lem_236 z c η, ∀ y ∈ core_arithmetic_eq_lem_236 z c η, x * y ∈ core_arithmetic_eq_lem_236 z c η ∧ x + y ∈ core_arithmetic_eq_lem_236 z c η)
    (hB : ∀ B : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, B.coeff m ∈ Subring.closure S) → ‖B.coeff 0‖ = 1 →
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ≠ 0)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, A.coeff m ∈ Subring.closure S) (C : PadicAlgCl p)
    (h : ∀ M : ℕ, ∃ B t : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ q ∈ core_arithmetic_eq_lem_236 z c η,
      (∀ m, B.coeff m ∈ Subring.closure S) ∧ (∀ m, t.coeff m ∈ Subring.closure S) ∧
      ‖B.coeff 0‖ = 1 ∧ (∀ m ∈ t.support, M ≤ m 0 + m 1) ∧
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B = algebraMap (PadicAlgCl p) F C * q + MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] t) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C ∈ core_arithmetic_eq_lem_236 z c η := by
  classical
  have h_mem_hyp_652 : (0 : F) ∈ core_arithmetic_eq_lem_236 z c η := by
    refine ⟨0, 1, fun m => by simp, fun m => ?_, by simp, by simp⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  by_cases hC : C = 0
  · subst hC
    rw [map_zero, div_zero]
    exact h_mem_hyp_652
  have hC' : algebraMap (PadicAlgCl p) F C ≠ 0 := (_root_.map_ne_zero _).mpr hC
  obtain ⟨MatrixLinearNs1918, h_step_hyp_14068, hft⟩ : ∃ MatrixLinearNs1918 : Subalgebra ℤ (PadicAlgCl p),
      (∀ x, x ∈ Subring.closure S ↔ x ∈ MatrixLinearNs1918) ∧ Algebra.FiniteType ℤ MatrixLinearNs1918 := by
    refine ⟨Algebra.adjoin ℤ S, fun x => ?_, (Subalgebra.fg_iff_finiteType _).mp ?_⟩
    · constructor
      · intro hx
        exact (Subring.closure_le (t := (Algebra.adjoin ℤ S).toSubring)).mpr
          Algebra.subset_adjoin hx
      · intro hx
        exact (Algebra.adjoin_le (S := subalgebraOfSubring (Subring.closure S))
          Subring.subset_closure) hx
    · rw [← hS.coe_toFinset]
      exact Subalgebra.fg_adjoin_finset _
  haveI : IsNoetherianRing MatrixLinearNs1918 := Algebra.FiniteType.isNoetherianRing ℤ MatrixLinearNs1918
  have hint : ∀ x ∈ MatrixLinearNs1918, ‖x‖ ≤ 1 := fun x hx =>
    norm_le_of_prime_lem_42 hS1 x ((h_step_hyp_14068 x).mpr hx)
  haveI hP := prime_prop_of_norm_lem MatrixLinearNs1918 hint
  have hlift : ∀ Q : MvPolynomial (Fin 3) (PadicAlgCl p),
      (∀ m, Q.coeff m ∈ Subring.closure S) →
        ∃ Q' : MvPolynomial (Fin 3) MatrixLinearNs1918, MvPolynomial.map MatrixLinearNs1918.val.toRingHom Q' = Q := by
    intro Q hQ
    refine (MvPolynomial.mem_range_map_iff_coeffs_subset (f := MatrixLinearNs1918.val.toRingHom)).mpr ?_
    intro x hx
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hx
    exact ⟨⟨_, (h_step_hyp_14068 _).mp (hQ m)⟩, rfl⟩
  obtain ⟨e0, he0⟩ : ∃ e0 : MvPolynomial (Fin 3) MatrixLinearNs1918 →+* F, ∀ Q, e0 Q =
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (MvPolynomial.map MatrixLinearNs1918.val.toRingHom Q) :=
    ⟨(MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]).toRingHom.comp
      (MvPolynomial.map MatrixLinearNs1918.val.toRingHom), fun Q => rfl⟩
  have h_step_hyp_40776 : ∀ (Q : MvPolynomial (Fin 3) MatrixLinearNs1918) m,
      (MvPolynomial.map MatrixLinearNs1918.val.toRingHom Q).coeff m = (Q.coeff m : PadicAlgCl p) :=
    fun Q m => MvPolynomial.coeff_map _ _ _
  have h_step_hyp_25786 : ∀ (Q : MvPolynomial (Fin 3) MatrixLinearNs1918) m,
      (MvPolynomial.map MatrixLinearNs1918.val.toRingHom Q).coeff m ∈ Subring.closure S := fun Q m => by
    rw [h_step_hyp_40776]
    exact (h_step_hyp_14068 _).mpr (Q.coeff m).2
  have h_coeff_abs_le_hyp : ∀ (Q : MvPolynomial (Fin 3) MatrixLinearNs1918) m,
      ‖(MvPolynomial.map MatrixLinearNs1918.val.toRingHom Q).coeff m‖ ≤ 1 := fun Q m => by
    rw [h_step_hyp_40776]
    exact hint _ (Q.coeff m).2
  have coeff_ne_zero_of_val_lem : ∀ Q ∉ mvpolyPolyIdealDef_70 MatrixLinearNs1918 hint,
      ‖(MvPolynomial.map MatrixLinearNs1918.val.toRingHom Q).coeff 0‖ = 1 := by
    intro Q hQ
    rw [mvpoly_poly_norm_iff_lem_2, not_lt] at hQ
    rw [h_step_hyp_40776]
    exact le_antisymm (hint _ (Q.coeff 0).2) hQ
  have hunit : ∀ y : (mvpolyPolyIdealDef_70 MatrixLinearNs1918 hint).primeCompl, IsUnit (e0 y) := fun y => by
    rw [isUnit_iff_ne_zero, he0]
    exact hB _ (h_step_hyp_25786 _) (coeff_ne_zero_of_val_lem _ y.2)
  obtain ⟨f, hf, h_step_hyp_57182⟩ : ∃ f : Localization.AtPrime (mvpolyPolyIdealDef_70 MatrixLinearNs1918 hint) →+* F,
      (∀ r, f (algebraMap _ _ r) = e0 r) ∧ ∀ y, f y ∈ core_arithmetic_eq_lem_236 z c η := by
    refine ⟨IsLocalization.lift hunit, fun r => IsLocalization.lift_eq hunit r, fun y => ?_⟩
    obtain ⟨⟨a, s⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (mvpolyPolyIdealDef_70 MatrixLinearNs1918 hint).primeCompl y
    have hs : e0 s ≠ 0 := (hunit s).ne_zero
    have e : IsLocalization.lift hunit
        (IsLocalization.mk' (Localization.AtPrime (mvpolyPolyIdealDef_70 MatrixLinearNs1918 hint)) a s) =
          e0 a / e0 s :=
      (IsLocalization.lift_mk'_spec hunit a _ s).mpr (mul_div_cancel₀ _ hs).symm
    rw [e, he0, he0]
    exact ⟨_, _, h_coeff_abs_le_hyp a, h_coeff_abs_le_hyp s, coeff_ne_zero_of_val_lem _ s.2, rfl⟩
  obtain ⟨A', rfl⟩ := hlift A hA
  have hI : (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
      Ideal (MvPolynomial (Fin 3) MatrixLinearNs1918)) ≤ mvpolyPolyIdealDef_70 MatrixLinearNs1918 hint := by
    rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | rfl <;> simp [mvpoly_poly_norm_iff_lem_2]
  have key := prime_mem_of_ideal_lem (mvpolyPolyIdealDef_70 MatrixLinearNs1918 hint) _ hI
    (idealDef_146 f (core_arithmetic_eq_lem_236 z c η) h_mem_hyp_652 h_eq_hyp_6194 h_step_hyp_57182 (algebraMap (PadicAlgCl p) F C))
    A' ?_
  · rwa [artin_galois_iff_lem_742, hf, he0] at key
  · intro M
    obtain ⟨B, t, q, hq, hBS, htS, hB1, h_le_hyp_4090, heq⟩ := h M
    obtain ⟨B', rfl⟩ := hlift B hBS
    obtain ⟨t', rfl⟩ := hlift t htS
    have h_mem_hyp_1378 : t' ∈ (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
        Ideal (MvPolynomial (Fin 3) MatrixLinearNs1918)) ^ M := by
      apply mvpoly_poly_ideal_mem_lem
      intro m hm
      apply h_le_hyp_4090
      rw [MvPolynomial.mem_support_iff, h_step_hyp_40776]
      intro h0
      exact (MvPolynomial.mem_support_iff.mp hm) (ZeroMemClass.coe_eq_zero.mp h0)
    refine ⟨B', t', ?_, h_mem_hyp_1378, ?_⟩
    · rw [mvpoly_poly_norm_iff_lem_2, not_lt]
      rw [h_step_hyp_40776] at hB1
      exact hB1.ge
    · have e : ∀ x, f x = algebraMap (PadicAlgCl p) F C * q → x ∈
          idealDef_146 f (core_arithmetic_eq_lem_236 z c η) h_mem_hyp_652 h_eq_hyp_6194 h_step_hyp_57182 (algebraMap (PadicAlgCl p) F C) :=
        fun x hx => by
          rw [artin_galois_iff_lem_742, hx, mul_div_cancel_left₀ _ hC']
          exact hq
      apply e
      rw [hf, he0, map_sub, map_mul, map_sub, map_mul, heq, add_sub_cancel_right]

end ArtinGaloisNs972

theorem ArtinGaloisNs972 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hc : c ≠ 0) (hE : ArtinGaloisNs90 z c η Φ)
    (H : CoreArithmeticNs228 D z c) (hF : H.MatrixLinearNs364 η) {n : F} (hn : n ∈ core_arithmetic_eq_lem_236 z c η) {C : PadicAlgCl p}
    (hC : C ≠ 0) (core_arithmetic_eq_lem_15176 : ∀ a ρ, ConvexMeasureNs1540 c a ρ → H.v a ρ (n / algebraMap (PadicAlgCl p) F C) ≤ 1) :
    n / algebraMap (PadicAlgCl p) F C ∈ core_arithmetic_eq_lem_236 z c η := by
  obtain ⟨A, B, h_submodule_hyp_62, hBi, hB0, rfl⟩ := hn
  obtain ⟨IsCoreArithmeticExistsPred468, h_lt_hyp_894⟩ := ArtinGaloisNs972.artin_galois_prop_of_prime_norm_lem hc hE.thin
  have hz : z ≠ 0 := by
    intro h; apply hE.free; rw [h]; exact isAlgebraic_zero
  have core_arithmetic_le_lem_4344 : ∀ ρ, ConvexMeasureNs1540 c 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B) = 1 := fun ρ hρ =>
    (ArtinGaloisNs972.mvpoly_poly_coeff_le_lem_10 H hF hρ B hBi).2.1 hB0
  have h_exists_hyp_30 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ≠ 0 := by
    intro h
    have := core_arithmetic_le_lem_4344 IsCoreArithmeticExistsPred468 h_lt_hyp_894
    rw [h, map_zero] at this
    exact zero_ne_one this
  have h_ne_hyp_66 : algebraMap (PadicAlgCl p) F C ≠ 0 := (_root_.map_ne_zero _).mpr hC
  have h_det_lt_hyp_2 : ∀ ρ, ConvexMeasureNs1540 c 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C) ≤ 1 := by
    intro ρ hρ
    have e1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B / algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B := by
      field_simp
    rw [e1, map_mul, core_arithmetic_le_lem_4344 ρ hρ, mul_one]
    exact core_arithmetic_eq_lem_15176 0 ρ hρ
  have h_eq_hyp_6194 : ∀ x ∈ core_arithmetic_eq_lem_236 z c η, ∀ y ∈ core_arithmetic_eq_lem_236 z c η, x * y ∈ core_arithmetic_eq_lem_236 z c η ∧ x + y ∈ core_arithmetic_eq_lem_236 z c η :=
    fun x hx y hy => ArtinGaloisNs972.artin_galois_mem_of_prime_lem_38 hx hy
  have one_le : ∀ m, ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
    intro m
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have inf_place_exists_lem : ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff 0‖ = 1 := by simp
  suffices h_eq_hyp_1326 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C ∈ core_arithmetic_eq_lem_236 z c η by
    have h1B : 1 / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ∈ core_arithmetic_eq_lem_236 z c η := ⟨1, B, one_le, hBi, hB0, by rw [map_one]⟩
    have hm := (h_eq_hyp_6194 _ h_eq_hyp_1326 _ h1B).1
    have e1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B / algebraMap (PadicAlgCl p) F C = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C * (1 / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B) := by ring
    rw [e1]
    exact hm
  obtain ⟨t0, matrix_linear_exists_lem_1318, h_step_hyp_61292⟩ := ArtinGaloisNs972.mvpoly_poly_norm_lt_lem Φ hE.int hE.zero hE.one
  obtain ⟨S0, h_step_hyp_10204, h_le_hyp_5308, e, artin_galois_eq_lem_10008, heI, heX, he0, h_step_hyp_31416, h_step_hyp_37984⟩ :=
    ArtinGaloisNs972.mvpoly_poly_supp_eq_zero_lem_26 Φ hE.int hE.one t0 matrix_linear_exists_lem_1318 h_step_hyp_61292
  obtain ⟨S, h_step_hyp_43226⟩ : ∃ S : Set (PadicAlgCl p),
      S = S0 ∪ ↑(A.support.image A.coeff) ∪ ↑(Φ.support.image Φ.coeff) := ⟨_, rfl⟩
  have h_finite_hyp_88 : S.Finite := by
    rw [h_step_hyp_43226]
    exact (h_step_hyp_10204.union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
  have hS1 : ∀ s ∈ S, ‖s‖ ≤ 1 := by
    intro s hs
    rw [h_step_hyp_43226] at hs
    rcases hs with (hs | hs) | hs
    · exact h_le_hyp_5308 s hs
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      exact h_submodule_hyp_62 m
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      exact hE.int m
  have h_step_hyp_146 : ∀ m, A.coeff m ∈ Subring.closure S :=
    ArtinGaloisNs972.coeff_mem_of_mvpoly_poly_lem_78 A S (fun x hx => by rw [h_step_hyp_43226]; exact Or.inl (Or.inr hx))
  have h_coeff_mem_hyp_10 : ∀ m, Φ.coeff m ∈ Subring.closure S :=
    ArtinGaloisNs972.coeff_mem_of_mvpoly_poly_lem_78 Φ S (fun x hx => by rw [h_step_hyp_43226]; exact Or.inr hx)
  have h_step_hyp_35782 : ∀ N m, (e N).coeff m ∈ Subring.closure S := fun N m =>
    Subring.closure_mono (fun x hx => by rw [h_step_hyp_43226]; exact Or.inl (Or.inl hx)) (artin_galois_eq_lem_10008 N m)
  have ub : ∀ x ∈ Subring.closure S, ‖x‖ ≤ 1 := fun x hx => ArtinGaloisNs972.norm_le_of_prime_lem_112 hS1 hx
  choose h_step_hyp_55280 h_step_hyp_16216 h_step_hyp_16412 h_step_hyp_11618 h_step_hyp_59284 h_step_hyp_37940 using fun N =>
    ArtinGaloisNs972.mvpoly_poly_coeff_mem_lem_24 (Subring.closure S) Φ (e N) h_coeff_mem_hyp_10 (h_step_hyp_35782 N)
  choose matrix_linear_exists_lem_1118 h_step_hyp_38398 h_step_hyp_45194 h_step_hyp_9204 h_step_hyp_34568 h_step_hyp_61688 using fun N =>
    ArtinGaloisNs972.mvpoly_poly_coeff_mem_lem_24 (Subring.closure S) A (e N) h_step_hyp_146 (h_step_hyp_35782 N)
  have hX2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.X 2 : MvPolynomial (Fin 3) (PadicAlgCl p)) = η := by simp
  have h_norm_hyp_118 : ∀ N, ‖(1 - h_step_hyp_55280 N).coeff 0‖ = 1 := by
    intro N
    have h := h_step_hyp_37940 N hE.int (heI N) (he0 N)
    have hs : ‖(h_step_hyp_55280 N).coeff 0‖ < 1 := by
      have := prime_norm_sum_le_lem_4 (p := p) ((h_step_hyp_55280 N).coeff 0 - Φ.coeff (Finsupp.single 2 1))
        (Φ.coeff (Finsupp.single 2 1))
      rw [sub_add_cancel] at this
      exact this.trans_lt (max_lt h hE.one)
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_zero_one]
    exact ArtinGaloisNs972.norm_eq_of_prime_lem_52 hs
  have h_step_hyp_31580 : ∀ N m, (1 - h_step_hyp_55280 N).coeff m ∈ Subring.closure S := by
    intro N m
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one]
    refine sub_mem ?_ (h_step_hyp_16216 N m)
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  have h_step_hyp_658 : ∀ N, (η - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (e N)) * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_step_hyp_55280 N) = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N) := by
    intro N
    have h := congrArg (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]) (h_step_hyp_11618 N)
    simp only [map_add, map_mul, map_sub, hX2] at h
    rw [map_sub, map_sub, map_one]
    have hr : η = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] Φ := hE.root
    linear_combination hr + h
  have h_mem_hyp_2750 : ∀ N, ∀ m ∈ (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N).support, N < m 0 + m 1 := by
    intro N m hm
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hm) (h_step_hyp_37984 N m (by omega))
  have h_step_hyp_37280 : ∀ N m, (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N).coeff m ∈ Subring.closure S := by
    intro N m
    rw [MvPolynomial.coeff_sub]
    exact sub_mem (h_step_hyp_16412 N m) (h_step_hyp_35782 N m)
  have h_step_hyp_33472 : ∀ N ρ, ConvexMeasureNs1540 c 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A)) ≤
      max (H.v 0 ρ (algebraMap (PadicAlgCl p) F C)) (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ^ (N + 1)) := by
    intro N ρ hρ
    have hB := ArtinGaloisNs972.mvpoly_poly_coeff_le_lem_10 H hF hρ
    have v1 : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_step_hyp_55280 N)) = 1 := (hB _ (fun m => ub _ (h_step_hyp_31580 N m))).2.1 (h_norm_hyp_118 N)
    have coreArithmeticDef_2690 := (hB _ (fun m => ub _ (h_step_hyp_37280 N m))).2.2 N (h_mem_hyp_2750 N)
    have vS := (hB _ (fun m => ub _ (h_step_hyp_38398 N m))).1
    have matrix_det_le_of_prod_lem_2 : H.v 0 ρ (η - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (e N)) = H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N)) := by
      rw [← h_step_hyp_658 N, map_mul, v1, mul_one]
    have vA : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F C) := by
      have e1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C * algebraMap (PadicAlgCl p) F C := by field_simp
      rw [e1, map_mul]
      exact mul_le_of_le_one_left' (h_det_lt_hyp_2 ρ hρ)
    have hA' := congrArg (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]) (h_step_hyp_9204 N)
    simp only [map_add, map_mul, map_sub, hX2] at hA'
    have h_le_hyp_10430 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A - (η - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (e N)) * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (matrix_linear_exists_lem_1118 N) := by
      linear_combination -hA'
    rw [h_le_hyp_10430]
    refine (Valuation.map_sub _ _ _).trans (max_le_max vA ?_)
    rw [map_mul, matrix_det_le_of_prod_lem_2]
    exact (mul_le_of_le_one_right' vS).trans coreArithmeticDef_2690
  have hb : ∀ N (ρ : PadicAlgCl p), ‖c‖ < ‖ρ‖ → ‖ρ‖ < 1 → ∀ k : ℤ,
      ‖ArtinGaloisNs972.artin_galois_eq_lem_88 c (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) k‖ * ArtinGaloisNs972.wt c ρ k ≤
        max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := by
    intro N ρ h1 h2
    have hρ : ConvexMeasureNs1540 c 0 ρ := by
      refine ⟨Or.inr rfl, ?_, h2, ?_⟩
      · rintro rfl
        rw [norm_zero] at h1
        exact absurd h1 (not_lt.mpr (norm_nonneg _))
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact h1
    exact ArtinGaloisNs972.artin_galois_prop_of_mvpoly_poly_lem_80 H hρ _ (h_step_hyp_34568 N (heX N)) η C N (h_step_hyp_33472 N ρ hρ)
  have h_step_hyp_40776 := ArtinGaloisNs972.norm_abs_le_of_mvpoly_poly_lem c C hc hE.thin hC (fun N => MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A)
    (fun N m => ub _ (h_step_hyp_45194 N m)) (ArtinGaloisNs972.mvpoly_poly_coeff_le_lem_26 A e h_step_hyp_31416) hb
  refine ArtinGaloisNs972.artin_galois_prop_of_mvpoly_poly_lem_280 z η c S h_finite_hyp_88 hS1 h_eq_hyp_6194 ?_ A h_step_hyp_146 C ?_
  · intro B' hB' h_le_hyp_490 h0
    have := (ArtinGaloisNs972.mvpoly_poly_coeff_le_lem_10 H hF h_lt_hyp_894 B' (fun m => ub _ (hB' m))).2.1 h_le_hyp_490
    rw [h0, map_zero] at this
    exact zero_ne_one this
  · intro M
    obtain ⟨N, hMN, hk⟩ := h_step_hyp_40776 M
    obtain ⟨AbsStruct68, h_step_hyp_58324, h_eq_hyp_9546, hlo⟩ :=
      ArtinGaloisNs972.mvpoly_poly_supp_eq_zero_lem_30 z η hz c C hC (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) (h_step_hyp_34568 N (heX N)) M hk
    have h_mvpoly_poly_hyp_46 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_step_hyp_55280 N) ∈ core_arithmetic_eq_lem_236 z c η :=
      ⟨1 - h_step_hyp_55280 N, 1, fun m => ub _ (h_step_hyp_31580 N m), one_le, inf_place_exists_lem, by rw [map_one, div_one]⟩
    refine ⟨1 - h_step_hyp_55280 N, AbsStruct68 * (1 - h_step_hyp_55280 N) + (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N) * matrix_linear_exists_lem_1118 N,
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A - AbsStruct68) / algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_step_hyp_55280 N),
      (h_eq_hyp_6194 _ hlo _ h_mvpoly_poly_hyp_46).1, h_step_hyp_31580 N, ?_, h_norm_hyp_118 N, ?_, ?_⟩
    · intro m
      rw [MvPolynomial.coeff_add]
      refine add_mem (ArtinGaloisNs972.coeff_mem_lem_92 _ _ _ ?_ (h_step_hyp_31580 N) m)
        (ArtinGaloisNs972.coeff_mem_lem_92 _ _ _ (h_step_hyp_37280 N) (h_step_hyp_38398 N) m)
      intro m'
      rcases h_step_hyp_58324 m' with h | h <;> rw [h]
      · exact zero_mem _
      · exact h_step_hyp_45194 N m'
    · refine ArtinGaloisNs972.witt_subspace_le_lem_1044 M _ _ (ArtinGaloisNs972.matrix_linear_eq_of_lin_indep_matrix_lem_8 M _ _ fun m hm => (h_eq_hyp_9546 m hm).le)
        (ArtinGaloisNs972.matrix_linear_eq_of_lin_indep_matrix_lem_8 M _ _ fun m hm => ?_)
      exact hMN.trans (h_mem_hyp_2750 N m hm).le
    · have hA' := congrArg (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]) (h_step_hyp_9204 N)
      simp only [map_add, map_mul, map_sub, hX2] at hA'
      have hq : algebraMap (PadicAlgCl p) F C * (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A - AbsStruct68) / algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_step_hyp_55280 N)) =
          (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] AbsStruct68) * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_step_hyp_55280 N) := by
        rw [map_sub]
        field_simp
      rw [map_add, map_mul, map_mul, hq]
      linear_combination (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_step_hyp_55280 N)) * hA' + (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (matrix_linear_exists_lem_1118 N)) * h_step_hyp_658 N

theorem matrix_linear_prop_of_matrix_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : ArtinGaloisNs90 z c η Φ) (H : CoreArithmeticNs228 D z c)
    (hF : H.MatrixLinearNs364 η) (x : F) (core_arithmetic_eq_lem_15176 : ∀ a ρ, ConvexMeasureNs1540 c a ρ → H.v a ρ x ≤ 1)
    (hu : ∀ a, ArtinGaloisNs846 c a → H.u a x ≤ 1) : x ∈ core_arithmetic_eq_lem_236 z c η := by
  have hz : ∀ β : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F β ≠ 0 := fun β h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap β)
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ l : List (PadicAlgCl p),
      (l.map fun β => z - algebraMap (PadicAlgCl p) F β).prod ≠ 0 := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih => simp only [List.map_cons, List.prod_cons]; exact mul_ne_zero (hz b) ih
  obtain ⟨n, C, s, hn, hC, hs, rfl⟩ := artin_galois_exists_of_mvpoly_poly_lem_4 hE x
  induction s generalizing n C with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one] at core_arithmetic_eq_lem_15176 hu ⊢
    by_cases hc : c = 0
    · subst hc
      exact artin_galois_mem_of_mvpoly_poly_lem_116 hE H hF hn hC core_arithmetic_eq_lem_15176
    · exact ArtinGaloisNs972 hc hE H hF hn hC core_arithmetic_eq_lem_15176
  | cons α s ih =>
    have hα : ArtinGaloisNs846 c α := hs α List.mem_cons_self
    have hs' : ∀ β ∈ s, ArtinGaloisNs846 c β := fun β hβ => hs β (List.mem_cons_of_mem _ hβ)
    obtain ⟨h1, h2⟩ := artin_galois_ne_zero_of_prime_lem H hα
    have hle : ∀ t : PadicAlgCl p, H.u α (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
      intro t
      by_cases ht : t = 0
      · simp [ht]
      · exact (h1 t ht).le
    have hzb : ∀ β : PadicAlgCl p, H.u α (z - algebraMap (PadicAlgCl p) F β) ≤ 1 := by
      intro β
      have e : z - algebraMap (PadicAlgCl p) F β =
          (z - algebraMap (PadicAlgCl p) F α) + algebraMap (PadicAlgCl p) F (α - β) := by
        rw [map_sub]; ring
      rw [e]
      exact (Valuation.map_add _ _ _).trans (max_le h2.le (hle _))
    have h_abs_le_hyp_186 : ∀ l : List (PadicAlgCl p),
        H.u α ((l.map fun β => z - algebraMap (PadicAlgCl p) F β).prod) ≤ 1 := by
      intro l
      induction l with
      | nil => simp
      | cons b l ihl =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        exact mul_le_one' (hzb b) ihl
    set CoreArithmeticInjNs2 := (s.map fun β => z - algebraMap (PadicAlgCl p) F β).prod with h_prod_le_hyp_18
    have h_ne_hyp_66 : algebraMap (PadicAlgCl p) F C ≠ 0 := by simpa using hC
    have hnlt : H.u α n < 1 := by
      have hx := hu α hα
      simp only [List.map_cons, List.prod_cons] at hx
      rw [← h_prod_le_hyp_18] at hx
      have e : n = n / (algebraMap (PadicAlgCl p) F C * ((z - algebraMap (PadicAlgCl p) F α) * CoreArithmeticInjNs2)) *
          (algebraMap (PadicAlgCl p) F C * ((z - algebraMap (PadicAlgCl p) F α) * CoreArithmeticInjNs2)) := by
        rw [div_mul_cancel₀]
        exact mul_ne_zero h_ne_hyp_66 (mul_ne_zero (hz α) (mvpoly_poly_tot_deg_le_lem_206 s))
      rw [e, map_mul, map_mul, map_mul, h1 C hC, one_mul]
      calc _ ≤ 1 * (H.u α (z - algebraMap (PadicAlgCl p) F α) * H.u α CoreArithmeticInjNs2) :=
            by gcongr
        _ ≤ 1 * (H.u α (z - algebraMap (PadicAlgCl p) F α) * 1) :=
            by gcongr; exact h_abs_le_hyp_186 s
        _ < 1 := by rw [one_mul, mul_one]; exact h2
    obtain ⟨e, he, hmem⟩ := artin_galois_ne_zero_of_mvpoly_poly_lem_38 hE H hF hn hα hnlt
    have heq : n / (algebraMap (PadicAlgCl p) F C *
        ((α :: s).map fun β => z - algebraMap (PadicAlgCl p) F β).prod) =
        algebraMap (PadicAlgCl p) F e * n / (z - algebraMap (PadicAlgCl p) F α) /
          (algebraMap (PadicAlgCl p) F (e * C) * CoreArithmeticInjNs2) := by
      have h_eq_hyp_9148 : algebraMap (PadicAlgCl p) F e ≠ 0 := by simpa using he
      simp only [List.map_cons, List.prod_cons]
      rw [← h_prod_le_hyp_18, map_mul]
      field_simp [hz α, mvpoly_poly_tot_deg_le_lem_206 s, h_ne_hyp_66, h_eq_hyp_9148]
    rw [heq] at core_arithmetic_eq_lem_15176 hu ⊢
    exact ih _ _ hmem (mul_ne_zero he hC) hs' core_arithmetic_eq_lem_15176 hu

end ArtinGaloisNs1878

theorem ArtinGaloisNs1878 : IsArtinGaloisEqPred1852 := by
  intro p _ F _ _ D z c η Φ hE H hF g hg
  obtain ⟨P, Q, hcop, hP, hQ, core_arithmetic_eq_lem_15176, hu⟩ := ArtinGaloisNs1878.coprime_ne_zero_of_prime_lem hE.free H g hg
  refine ⟨P, Q, hcop, hP, hQ, ArtinGaloisNs1878.matrix_linear_prop_of_matrix_lem hE H hF _ (fun a ρ h => (core_arithmetic_eq_lem_15176 a ρ h).le)
    (fun a h => (hu a h).le), ?_⟩
  rw [← inv_div]
  exact ArtinGaloisNs1878.matrix_linear_prop_of_matrix_lem hE H hF _ (fun a ρ h => by rw [map_inv₀, core_arithmetic_eq_lem_15176 a ρ h, inv_one])
    (fun a h => by rw [map_inv₀, hu a h, inv_one])

theorem artin_galois_eq_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (φ : Valuation (coreArithmeticDef_2528 p) Γ) (δ0 : coreArithmeticDef_2528 p → coreArithmeticDef_2528 p)
    (hδ : ConvexMeasureNs14 p φ δ0) : δ0 0 = 0 := by
  have h := hδ.add 0 0
  rw [φ.map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff, add_zero, sub_self,
    zero_sub, neg_eq_zero] at h
  exact h

theorem coeff_le_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : coreArithmeticDef_2528 p →+* F) (E : (coreArithmeticDef_2528 p)[X]) (n : ℕ) :
    w (j (E.coeff n)) ≤ artinGaloisDef_802 (w.comap j) 1 E := by
  have h := coeff_le_lem_26 (w.comap j) 1 E n
  rwa [one_pow, mul_one, Valuation.comap_apply] at h

theorem artin_galois_le_of_prime_lem_50 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : coreArithmeticDef_2528 p →+* F) (δ0 : coreArithmeticDef_2528 p → coreArithmeticDef_2528 p) (hδ : ConvexMeasureNs14 p (w.comap j) δ0) (η s : F)
    (hη : w η ≤ 1) :
    (∀ E : (coreArithmeticDef_2528 p)[X], w (E.eval₂ j η) ≤ artinGaloisDef_802 (w.comap j) 1 E) ∧
    (∀ E G : (coreArithmeticDef_2528 p)[X], artinGaloisDef_802 (w.comap j) 1 (E - G) ≤
      max (artinGaloisDef_802 (w.comap j) 1 E) (artinGaloisDef_802 (w.comap j) 1 G)) ∧
    ∀ E G : (coreArithmeticDef_2528 p)[X], w (mvpoly_poly_tot_deg_le_lem j δ0 η s (E + G) - mvpoly_poly_tot_deg_le_lem j δ0 η s E - mvpoly_poly_tot_deg_le_lem j δ0 η s G) ≤
      w (p : F) * max (artinGaloisDef_802 (w.comap j) 1 E) (artinGaloisDef_802 (w.comap j) 1 G) := by
  have h0 : δ0 0 = 0 := artin_galois_eq_zero_of_prime_lem_2 _ δ0 hδ
  refine ⟨fun E => ?_, fun E G => ?_, fun E G => ?_⟩
  · rw [eval₂_eq_sum, Polynomial.sum_def]
    refine Valuation.map_sum_le _ fun n _ => ?_
    rw [map_mul, map_pow]
    calc w (j (E.coeff n)) * w η ^ n ≤ w (j (E.coeff n)) * 1 :=
          mul_le_mul' le_rfl (pow_le_one' hη n)
      _ = w (j (E.coeff n)) := mul_one _
      _ ≤ _ := coeff_le_of_prime_lem w j E n
  · refine Finset.sup_le fun n _ => ?_
    rw [coeff_sub]
    refine (mul_le_mul' (Valuation.map_sub _ _ _) le_rfl).trans ?_
    rcases le_total ((w.comap j) (E.coeff n)) ((w.comap j) (G.coeff n)) with h | h
    · rw [max_eq_right h]
      exact (coeff_le_lem_26 _ 1 G n).trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact (coeff_le_lem_26 _ 1 E n).trans (le_max_left _ _)
  · unfold mvpoly_poly_tot_deg_le_lem
    rw [derivative_add, eval₂_add]
    have hs : ∀ P : (coreArithmeticDef_2528 p)[X], P.support ⊆ E.support ∪ G.support →
        P.sum (fun n e => j (δ0 e) * η ^ n) =
          ∑ n ∈ E.support ∪ G.support, j (δ0 (P.coeff n)) * η ^ n := fun P hP =>
      sum_eq_of_subset _ (fun n => by rw [h0, map_zero, zero_mul]) hP
    rw [hs _ support_add, hs E Finset.subset_union_left, hs G Finset.subset_union_right]
    have e : (∑ n ∈ E.support ∪ G.support, j (δ0 ((E + G).coeff n)) * η ^ n) +
          ((derivative E).eval₂ j η + (derivative G).eval₂ j η) * s -
        ((∑ n ∈ E.support ∪ G.support, j (δ0 (E.coeff n)) * η ^ n) +
          (derivative E).eval₂ j η * s) -
        ((∑ n ∈ E.support ∪ G.support, j (δ0 (G.coeff n)) * η ^ n) +
          (derivative G).eval₂ j η * s) =
        ∑ n ∈ E.support ∪ G.support,
          j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n)) * η ^ n := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine Valuation.map_sum_le _ fun n _ => ?_
    rw [map_mul, map_pow]
    have hA := hδ.add (E.coeff n) (G.coeff n)
    simp only [Valuation.comap_apply, map_natCast, ← coeff_add] at hA
    calc w (j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n))) * w η ^ n
        ≤ w (j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n))) * 1 :=
          mul_le_mul' le_rfl (pow_le_one' hη n)
      _ = w (j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n))) := mul_one _
      _ ≤ w (p : F) * max (w (j (E.coeff n))) (w (j (G.coeff n))) := hA
      _ ≤ _ := mul_le_mul' le_rfl
          (max_le_max (coeff_le_of_prime_lem w j E n) (coeff_le_of_prime_lem w j G n))

theorem artin_galois_eq_zero_lem_82 {p : ℕ} {K : Type} [Field K] {φ : Valuation K Γ} {δ : K → K}
    (hδ : ConvexMeasureNs14 p φ δ) : δ 0 = 0 := by
  have h := hδ.add 0 0
  rw [add_zero, φ.map_zero, max_self, mul_zero, le_zero_iff, sub_self, zero_sub,
    Valuation.map_neg, Valuation.zero_iff] at h
  exact h

theorem sum_le_lem_152 {p : ℕ} {K : Type} [Field K] {φ : Valuation K Γ} {δ : K → K}
    (hδ : ConvexMeasureNs14 p φ δ) {ι : Type} (s : Finset ι) (f : ι → K) (M : Γ)
    (hf : ∀ x ∈ s, φ (f x) ≤ M) : φ (δ (∑ x ∈ s, f x) - ∑ x ∈ s, δ (f x)) ≤ φ p * M := by
  induction s using Finset.induction_on with
  | empty => simp [artin_galois_eq_zero_lem_82 hδ]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hS : φ (∑ x ∈ t, f x) ≤ M :=
      φ.map_sum_le fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have e : δ (f a + ∑ x ∈ t, f x) - (δ (f a) + ∑ x ∈ t, δ (f x)) =
        (δ (f a + ∑ x ∈ t, f x) - δ (f a) - δ (∑ x ∈ t, f x)) +
        (δ (∑ x ∈ t, f x) - ∑ x ∈ t, δ (f x)) := by ring
    rw [e]
    refine (φ.map_add _ _).trans (max_le ((hδ.add _ _).trans ?_)
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))
    exact mul_le_mul_right (max_le (hf a (Finset.mem_insert_self a t)) hS) _

theorem coeff_eq_lem_572 {K : Type} [Field K] (δ : K → K) (h0 : δ 0 = 0) (E : K[X])
    (m : ℕ) : (E.sum fun n e => monomial n (δ e)).coeff m = δ (E.coeff m) := by
  rw [Polynomial.sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, h0]

theorem artin_galois_eq_lem_5982 {K F : Type} [Field K] [Field F] (j : K →+* F) (δ : K → K) (η : F)
    (E : K[X]) :
    (E.sum fun n e => monomial n (δ e)).eval₂ j η = E.sum fun n e => j (δ e) * η ^ n := by
  simp only [Polynomial.sum, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]

theorem artin_galois_le_of_coeff_lem_22 {K F : Type} [Field K] [Field F] (w : Valuation F Γ) (j : K →+* F)
    (η : F) (hη : w η ≤ 1) (P : K[X]) (C : Γ) (h : ∀ n, w (j (P.coeff n)) ≤ C) :
    w (P.eval₂ j η) ≤ C := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
  refine w.map_sum_le fun n _ => ?_
  rw [w.map_mul, w.map_pow]
  exact mul_le_of_le_of_le_one (h n) (pow_le_one' hη n)

theorem artin_galois_le_of_prime_lem_48 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : coreArithmeticDef_2528 p →+* F) (δ0 : coreArithmeticDef_2528 p → coreArithmeticDef_2528 p) (hδ : ConvexMeasureNs14 p (w.comap j) δ0) (η s : F)
    (hη : w η ≤ 1) (E G : (coreArithmeticDef_2528 p)[X]) :
    w (mvpoly_poly_tot_deg_le_lem j δ0 η s (E * G) - E.eval₂ j η * mvpoly_poly_tot_deg_le_lem j δ0 η s G - G.eval₂ j η * mvpoly_poly_tot_deg_le_lem j δ0 η s E) ≤
      w (p : F) * (artinGaloisDef_802 (w.comap j) 1 E * artinGaloisDef_802 (w.comap j) 1 G) := by
  have h0 := artin_galois_eq_zero_lem_82 hδ
  have hp : (w.comap j) (p : coreArithmeticDef_2528 p) = w (p : F) := by
    rw [Valuation.comap_apply, map_natCast]
  have hE : ∀ i, (w.comap j) (E.coeff i) ≤ artinGaloisDef_802 (w.comap j) 1 E := fun i => by
    simpa using coeff_le_lem_26 (w.comap j) 1 E i
  have hG : ∀ i, (w.comap j) (G.coeff i) ≤ artinGaloisDef_802 (w.comap j) 1 G := fun i => by
    simpa using coeff_le_lem_26 (w.comap j) 1 G i
  have hb : ∀ x : ℕ × ℕ, (w.comap j) (E.coeff x.1 * G.coeff x.2) ≤
      artinGaloisDef_802 (w.comap j) 1 E * artinGaloisDef_802 (w.comap j) 1 G := fun x => by
    rw [Valuation.map_mul]
    exact mul_le_mul' (hE x.1) (hG x.2)
  have key : mvpoly_poly_tot_deg_le_lem j δ0 η s (E * G) - E.eval₂ j η * mvpoly_poly_tot_deg_le_lem j δ0 η s G -
      G.eval₂ j η * mvpoly_poly_tot_deg_le_lem j δ0 η s E =
      ((E * G).sum (fun n e => monomial n (δ0 e)) - E * G.sum (fun n e => monomial n (δ0 e))
        - E.sum (fun n e => monomial n (δ0 e)) * G).eval₂ j η := by
    unfold mvpoly_poly_tot_deg_le_lem
    rw [← artin_galois_eq_lem_5982 j δ0 η (E * G), ← artin_galois_eq_lem_5982 j δ0 η E,
      ← artin_galois_eq_lem_5982 j δ0 η G]
    simp only [Polynomial.derivative_mul, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul]
    ring
  rw [key]
  refine artin_galois_le_of_coeff_lem_22 w j η hη _ _ fun n => ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul,
    coeff_eq_lem_572 δ0 h0, ← hp]
  simp only [coeff_eq_lem_572 δ0 h0]
  rw [Polynomial.coeff_mul]
  show (w.comap j) _ ≤ _
  have e : δ0 (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, E.coeff x.1 * G.coeff x.2) -
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, E.coeff x.1 * δ0 (G.coeff x.2) -
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, δ0 (E.coeff x.1) * G.coeff x.2 =
      (δ0 (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, E.coeff x.1 * G.coeff x.2) -
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, δ0 (E.coeff x.1 * G.coeff x.2)) +
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (δ0 (E.coeff x.1 * G.coeff x.2) -
        E.coeff x.1 * δ0 (G.coeff x.2) - δ0 (E.coeff x.1) * G.coeff x.2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine ((w.comap j).map_add _ _).trans (max_le ?_ ?_)
  · exact sum_le_lem_152 hδ _ _ _ fun x _ => hb x
  · refine (w.comap j).map_sum_le fun x _ => ?_
    have hm := hδ.mul (E.coeff x.1) (G.coeff x.2)
    rw [mul_comm (G.coeff x.2)] at hm
    exact hm.trans (mul_le_mul_right (by rw [← Valuation.map_mul]; exact hb x) _)

theorem norm_sum_lt_of_prime_lem_12 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → PadicAlgCl p) {r : ℝ}
    (hr : 0 < r) (hf : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt (prime_norm_sum_le_lem_4 _ _) (max_lt (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem supp_coeff_mem_of_mvpoly_poly_lem_62 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (N : ℕ) (hN : ∀ m ∈ A.support, m 1 ≤ N) :
    (∑ m ∈ A.support, C (C (A.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1))) * X ^ m 2 :
        (PadicAlgCl p)[X][X]).map (algebraMap (PadicAlgCl p)[X] (coreArithmeticDef_2528 p)) =
      C (RatFunc.X ^ N) * IsMatrixLinearExistsPred212 c A := by
  conv_rhs => rw [IsMatrixLinearExistsPred212, A.as_sum, map_sum, Finset.mul_sum]
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hN m hm)
  have hX : (RatFunc.X : coreArithmeticDef_2528 p) ≠ 0 := RatFunc.X_ne_zero
  have key : algebraMap (PadicAlgCl p)[X] (coreArithmeticDef_2528 p) (C (A.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1)))
      = RatFunc.X ^ N * (algebraMap (PadicAlgCl p) (coreArithmeticDef_2528 p) (A.coeff m) * (RatFunc.X ^ m 0 *
        (algebraMap (PadicAlgCl p) (coreArithmeticDef_2528 p) c / RatFunc.X) ^ m 1)) := by
    rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C,
      hd, Nat.add_sub_cancel_left, map_mul, map_pow, div_pow]
    field_simp
    ring
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, key,
    Polynomial.algebraMap_apply]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_mul, map_pow]
  ring

theorem artin_galois_ne_zero_of_mvpoly_poly_lem_40 {p : ℕ} [Fact p.Prime] {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (thin : ‖c‖ < 1) (int : ∀ m, ‖Φ.coeff m‖ ≤ 1)
    (one : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) : (X - IsMatrixLinearExistsPred212 c Φ : (coreArithmeticDef_2528 p)[X]) ≠ 0 := by
  intro h0
  obtain ⟨t, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284, htc⟩ : ∃ t : PadicAlgCl p, 0 < ‖t‖ ∧ ‖t‖ < 1 ∧ ‖c‖ ≤ ‖t‖ ^ 2 := by
    by_cases hc : c = 0
    · obtain ⟨t, h1, h2⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
      exact ⟨t, h1, h2, by rw [hc, norm_zero]; positivity⟩
    · obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
      have h2 : ‖t‖ ^ 2 = ‖c‖ := by rw [← norm_pow, ht]
      refine ⟨t, ?_, ?_, h2.ge⟩
      · rw [norm_pos_iff]
        rintro rfl
        exact hc (by rw [← ht]; ring)
      · by_contra hh
        push Not at hh
        nlinarith [norm_nonneg t]
  set N := Φ.support.sup (fun m => m 1) with h_step_hyp_57466
  have core_arithmetic_prop_lem_1342 : IsMatrixLinearExistsPred212 c Φ = X := (sub_eq_zero.mp h0).symm
  have hP := supp_coeff_mem_of_mvpoly_poly_lem_62 c Φ N (fun m hm => Finset.le_sup (f := fun m => m 1) hm)
  rw [core_arithmetic_prop_lem_1342] at hP
  have hP2 : (∑ m ∈ Φ.support, C (C (Φ.coeff m * c ^ m 1) *
      X ^ (m 0 + (N - m 1))) * X ^ m 2 : (PadicAlgCl p)[X][X]) = C (X ^ N) * X := by
    apply Polynomial.map_injective _ (IsFractionRing.injective (PadicAlgCl p)[X] (coreArithmeticDef_2528 p))
    rw [hP, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    congr 2
    rw [map_pow, RatFunc.algebraMap_X]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := congrArg (fun Q : (PadicAlgCl p)[X][X] => (Q.coeff 1).eval t) hP2
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.eval_finsetSum, apply_ite (Polynomial.eval t),
    Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, ite_true] at matrix_linear_eq_of_mvpoly_poly_lem_12
  have hlt : ‖t ^ N‖ < ‖t‖ ^ N := by
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_12]
    refine norm_sum_lt_of_prime_lem_12 _ _ (pow_pos matrix_linear_exists_lem_1318 N) (fun m hm => ?_)
    split_ifs with h1
    · have hN : m 1 ≤ N := Finset.le_sup (f := fun m => m 1) hm
      have hb : ‖Φ.coeff m * c ^ m 1 * t ^ (m 0 + (N - m 1))‖ ≤
          ‖Φ.coeff m‖ * ‖t‖ ^ (N + (m 0 + m 1)) := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖c‖ ^ m 1 * ‖t‖ ^ (m 0 + (N - m 1))
            ≤ (‖t‖ ^ 2) ^ m 1 * ‖t‖ ^ (m 0 + (N - m 1)) := by gcongr
          _ = ‖t‖ ^ (N + (m 0 + m 1)) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
      refine lt_of_le_of_lt hb ?_
      by_cases matrix_linear_le_lem_662 : m 0 + m 1 = 0
      · have hm1 : m = Finsupp.single 2 1 := by
          ext i
          fin_cases i <;> simp <;> omega
        rw [matrix_linear_le_lem_662, add_zero, hm1]
        exact mul_lt_of_lt_one_left (pow_pos matrix_linear_exists_lem_1318 N) one
      · calc ‖Φ.coeff m‖ * ‖t‖ ^ (N + (m 0 + m 1)) ≤ 1 * ‖t‖ ^ (N + 1) :=
              mul_le_mul (int m) (pow_le_pow_of_le_one (norm_nonneg t) core_arithmetic_eq_lem_1284.le (by omega))
                (by positivity) zero_le_one
          _ < ‖t‖ ^ N := by
              rw [one_mul, pow_succ]
              exact mul_lt_of_lt_one_right (pow_pos matrix_linear_exists_lem_1318 N) core_arithmetic_eq_lem_1284
    · simpa using pow_pos matrix_linear_exists_lem_1318 N
  rw [norm_pow] at hlt
  exact lt_irrefl _ hlt

theorem mvpoly_poly_eq_lem_2020 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} (hz : Transcendental (PadicAlgCl p) z) (c : PadicAlgCl p)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (IsMatrixLinearExistsPred212 c A).map (matrixDetDef_42 hz).toRingHom = MvPolynomial.aeval
      ![C z, C (algebraMap (PadicAlgCl p) F c / z), X] A := by
  have hX : matrixDetDef_42 hz (RatFunc.X : coreArithmeticDef_2528 p) = z := by
    rw [← RatFunc.algebraMap_X, artin_galois_eq_lem_6572]
    simp
  have h1 : (IsMatrixLinearExistsPred212 c A).map (matrixDetDef_42 hz).toRingHom = Polynomial.mapAlgHom (matrixDetDef_42 hz) (IsMatrixLinearExistsPred212 c A) := rfl
  rw [h1, IsMatrixLinearExistsPred212, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (fun f => MvPolynomial.aeval f A) ?_
  funext i
  have hc : matrixDetDef_42 hz (RatFunc.C c) = algebraMap (PadicAlgCl p) F c := by
    rw [← RatFunc.algebraMap_eq_C]
    exact (matrixDetDef_42 hz).commutes c
  fin_cases i <;> simp [hX, hc, map_div₀]

theorem mvpoly_poly_eq_lem_162 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z w η : F) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (MvPolynomial.aeval ![C z, C w, X] A).eval η = MvPolynomial.aeval ![z, w, η] A := by
  have h1 : (MvPolynomial.aeval ![C z, C w, X] A).eval η =
      ((Polynomial.aeval η).restrictScalars (PadicAlgCl p))
        (MvPolynomial.aeval ![C z, C w, X] A) := by
    simp [Polynomial.coe_aeval_eq_eval]
  rw [h1, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (fun f => MvPolynomial.aeval f A) ?_
  funext i
  fin_cases i <;> simp

theorem artin_galois_mem_of_prime_lem_66 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} (hz : Transcendental (PadicAlgCl p) z) (r : coreArithmeticDef_2528 p) :
    matrixDetDef_42 hz r ∈ (PadicAlgCl p)⟮z⟯ := by
  have h : ∀ P : (PadicAlgCl p)[X], aeval z P ∈ (PadicAlgCl p)⟮z⟯ := fun P => by
    rw [Polynomial.aeval_eq_sum_range]
    exact sum_mem (fun i _ => IntermediateField.smul_mem _
      (pow_mem (IntermediateField.mem_adjoin_simple_self _ z) _))
  rw [matrixDetDef_42, RatFunc.liftAlgHom_apply]
  exact div_mem (h _) (h _)


theorem artin_galois_eq_zero_of_mvpoly_poly_lem_56 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : ArtinGaloisNs90 z c η Φ) :
    0 < (X - IsMatrixLinearExistsPred212 c Φ).natDegree ∧ ∀ E : (coreArithmeticDef_2528 p)[X],
      E.eval₂ (matrixDetDef_42 hE.free).toRingHom η = 0 → (X - IsMatrixLinearExistsPred212 c Φ) ∣ E := by
  have hm0 : (X - IsMatrixLinearExistsPred212 c Φ : (coreArithmeticDef_2528 p)[X]) ≠ 0 := artin_galois_ne_zero_of_mvpoly_poly_lem_40 hE.thin hE.int hE.one
  have mvpoly_poly_coeff_eq_lem_106 : (X - IsMatrixLinearExistsPred212 c Φ).map (matrixDetDef_42 hE.free).toRingHom =
      (X - MvPolynomial.aeval ![C z, C (algebraMap (PadicAlgCl p) F c / z), X] Φ : F[X]) := by
    rw [Polynomial.map_sub, Polynomial.map_X, mvpoly_poly_eq_lem_2020]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (X - IsMatrixLinearExistsPred212 c Φ).eval₂ (matrixDetDef_42 hE.free).toRingHom η = 0 := by
    rw [← Polynomial.eval_map, mvpoly_poly_coeff_eq_lem_106, eval_sub, eval_X, mvpoly_poly_eq_lem_162]
    exact sub_eq_zero.mpr hE.root
  refine ⟨Polynomial.natDegree_pos_of_eval₂_root hm0 _ witt_subspace_prop_of_mvpoly_poly_lem_138
    (fun x hx => (map_eq_zero _).mp hx), fun E h_step_hyp_4904 => ?_⟩
  let L := (PadicAlgCl p)⟮z⟯
  let combinatoricsGraphDef_230 : coreArithmeticDef_2528 p →+* L := (matrixDetDef_42 hE.free).toRingHom.codRestrict L (artin_galois_mem_of_prime_lem_66 hE.free)
  have hcomp : (algebraMap L F).comp combinatoricsGraphDef_230 = (matrixDetDef_42 hE.free).toRingHom := by
    ext r
    rfl
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ Q : (coreArithmeticDef_2528 p)[X], aeval η (Q.map combinatoricsGraphDef_230) = Q.eval₂ (matrixDetDef_42 hE.free).toRingHom η := by
    intro Q
    rw [aeval_def, eval₂_map, hcomp]
  have h_ne_zero_hyp_2054 : (X - IsMatrixLinearExistsPred212 c Φ).map combinatoricsGraphDef_230 ≠ 0 := Polynomial.map_ne_zero hm0
  have IsPolyCoeffNatDegLePred6 : ((X - IsMatrixLinearExistsPred212 c Φ).map combinatoricsGraphDef_230).natDegree = Module.finrank L F := by
    rw [natDegree_map, ← natDegree_map (f := (matrixDetDef_42 hE.free).toRingHom), mvpoly_poly_coeff_eq_lem_106]
    exact hE.least
  have hu : ((X - IsMatrixLinearExistsPred212 c Φ).map combinatoricsGraphDef_230).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (leadingCoeff_ne_zero.mpr h_ne_zero_hyp_2054)
  have h_step_hyp_18768 : ((X - IsMatrixLinearExistsPred212 c Φ).map combinatoricsGraphDef_230 * C ((X - IsMatrixLinearExistsPred212 c Φ).map combinatoricsGraphDef_230).leadingCoeff⁻¹).Monic :=
    Polynomial.monic_mul_leadingCoeff_inv h_ne_zero_hyp_2054
  have h_poly_hyp_10 : aeval η ((X - IsMatrixLinearExistsPred212 c Φ).map combinatoricsGraphDef_230 * C ((X - IsMatrixLinearExistsPred212 c Φ).map combinatoricsGraphDef_230).leadingCoeff⁻¹) = 0 := by
    rw [map_mul, matrix_linear_eq_of_mvpoly_poly_lem_12, witt_subspace_prop_of_mvpoly_poly_lem_138, zero_mul]
  have hint : IsIntegral L η := ⟨_, h_step_hyp_18768, by rwa [← aeval_def]⟩
  have htop : L⟮η⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective (PadicAlgCl p)
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
    exact hE.gen
  have hfr : (minpoly L η).natDegree = Module.finrank L F := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have heq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) h_step_hyp_18768
    (minpoly.dvd L η h_poly_hyp_10) (by rw [natDegree_mul_C hu, IsPolyCoeffNatDegLePred6, hfr])
  have hdvd : (X - IsMatrixLinearExistsPred212 c Φ).map combinatoricsGraphDef_230 ∣ E.map combinatoricsGraphDef_230 := by
    have h2 : minpoly L η ∣ E.map combinatoricsGraphDef_230 := minpoly.dvd L η (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact h_step_hyp_4904)
    rw [← heq] at h2
    exact (dvd_mul_right _ _).trans h2
  exact (Polynomial.map_dvd_map' combinatoricsGraphDef_230).mp hdvd

theorem log_prime_norm_eq_zero_lem : mk 0 0 = 1 := rfl

theorem norm_le_of_log_prime_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, IsPolynomialRingsIffPred48 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, matrixLinearDef_900 (v (algebraMap _ F t)) = Real.log ‖t‖) (t : PadicAlgCl p) :
    (‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1) ∧ (‖t‖ < 1 → v (algebraMap _ F t) < 1) ∧
      (‖t‖ = 1 → v (algebraMap _ F t) = 1) := by
  by_cases ht : t = 0
  · subst ht
    simp
  have hpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  rw [nat_deg_val_le_lem_2 v hr hn ht, ← log_prime_norm_eq_zero_lem]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [artin_galois_iff_lem_486]
    rcases (Real.log_nonpos hpos.le h).lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_rfl⟩
  · refine lt_of_not_ge fun h' => ?_
    rw [artin_galois_iff_lem_486] at h'
    have := Real.log_neg hpos h
    rcases h' with h' | ⟨h', -⟩ <;> linarith
  · rw [h, Real.log_one]

theorem artin_galois_lt_of_log_prime_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, IsPolynomialRingsIffPred48 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, matrixLinearDef_900 (v (algebraMap _ F t)) = Real.log ‖t‖) {s t : PadicAlgCl p}
    (primeSpectrumIdealPrimeDef : ‖t‖ < ‖s‖) : v (algebraMap _ F t) < v (algebraMap _ F s) := by
  have hs : s ≠ 0 := by
    rintro rfl
    rw [norm_zero] at primeSpectrumIdealPrimeDef
    exact absurd primeSpectrumIdealPrimeDef (not_lt.mpr (norm_nonneg t))
  by_cases ht : t = 0
  · subst ht
    rw [map_zero, v.map_zero]
    exact zero_lt_iff.mpr (nat_deg_val_le_lem_2 v hr hn hs ▸ polynomial_rings_ne_zero_lem_152 _ _)
  rw [nat_deg_val_le_lem_2 v hr hn ht, nat_deg_val_le_lem_2 v hr hn hs]
  refine lt_of_not_ge fun h' => ?_
  rw [artin_galois_iff_lem_486] at h'
  have := Real.log_lt_log (norm_pos_iff.mpr ht) primeSpectrumIdealPrimeDef
  rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem mvpoly_poly_le_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) ≤ 1)
    (m : Fin 3 →₀ ℕ) (k : PadicAlgCl p) (hk : ψ (algebraMap _ R k) ≤ 1) :
    ψ (MvPolynomial.aeval f (MvPolynomial.monomial m k)) ≤ 1 := by
  rw [MvPolynomial.aeval_monomial, ψ.map_mul, Finsupp.prod, map_prod]
  refine mul_le_one' hk (Finset.prod_le_one' fun i _ => ?_)
  rw [ψ.map_pow]
  exact pow_le_one' (hf i) _

theorem mvpoly_poly_lt_of_prime_lem {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) < 1)
    (m : Fin 3 →₀ ℕ) (hm : m ≠ 0) (k : PadicAlgCl p) (hk : ψ (algebraMap _ R k) ≤ 1) :
    ψ (MvPolynomial.aeval f (MvPolynomial.monomial m k)) < 1 := by
  rw [MvPolynomial.aeval_monomial, ψ.map_mul, Finsupp.prod, map_prod]
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm
  rw [← Finset.mul_prod_erase _ _ hi]
  have h1 : ψ (f i ^ m i) < 1 := by
    rw [ψ.map_pow]
    exact pow_lt_one' (hf i) (Finsupp.mem_support_iff.mp hi)
  have h2 : ∏ j ∈ m.support.erase i, ψ (f j ^ m j) ≤ 1 := Finset.prod_le_one' fun j _ => by
    rw [ψ.map_pow]
    exact pow_le_one' (hf j).le _
  calc ψ (algebraMap _ R k) * (ψ (f i ^ m i) * ∏ j ∈ m.support.erase i, ψ (f j ^ m j))
      ≤ 1 * (ψ (f i ^ m i) * 1) := mul_le_mul' hk (mul_le_mul' le_rfl h2)
    _ < 1 := by rwa [one_mul, mul_one]

theorem mvpoly_poly_le_lem_226 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) ≤ 1)
    (hc : ∀ k : PadicAlgCl p, ‖k‖ ≤ 1 → ψ (algebraMap _ R k) ≤ 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    ψ (MvPolynomial.aeval f A) ≤ 1 := by
  conv_lhs => rw [MvPolynomial.as_sum A]
  rw [map_sum]
  exact ψ.map_sum_le fun m _ => mvpoly_poly_le_of_prime_lem_2 ψ f hf m _ (hc _ (hA m))

theorem mvpoly_poly_eq_lem_1650 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) < 1)
    (hc : ∀ k : PadicAlgCl p, ‖k‖ ≤ 1 → ψ (algebraMap _ R k) ≤ 1)
    (hc1 : ∀ k : PadicAlgCl p, ‖k‖ = 1 → ψ (algebraMap _ R k) = 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (h0 : ‖A.coeff 0‖ = 1) : ψ (MvPolynomial.aeval f A) = 1 := by
  classical
  have hmem : (0 : Fin 3 →₀ ℕ) ∈ A.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h
    rw [h, norm_zero] at h0
    exact zero_ne_one h0
  have h_prod_mem_hyp_4 : ψ (MvPolynomial.aeval f (∑ m ∈ A.support.erase 0,
      MvPolynomial.monomial m (A.coeff m))) < 1 := by
    rw [map_sum]
    exact ψ.map_sum_lt one_ne_zero fun m hm =>
      mvpoly_poly_lt_of_prime_lem ψ f hf m (Finset.ne_of_mem_erase hm) _ (hc _ (hA m))
  have e0 : MvPolynomial.aeval f (MvPolynomial.monomial 0 (A.coeff 0)) =
      algebraMap _ R (A.coeff 0) := by
    simp [MvPolynomial.aeval_monomial]
  have h1 := hc1 _ h0
  conv_lhs => rw [MvPolynomial.as_sum A, ← Finset.add_sum_erase _ _ hmem]
  rw [map_add, e0, ψ.map_add_eq_of_lt_left (h1.symm ▸ h_prod_mem_hyp_4), h1]

theorem artin_galois_eq_of_prime_lem_30 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} (hz : Transcendental (PadicAlgCl p) z) : matrixDetDef_42 hz RatFunc.X = z := by
  rw [← RatFunc.algebraMap_X, artin_galois_eq_lem_6572, aeval_X]

theorem artin_galois_lt_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : CoreArithmeticNs228 D z c)
    {a ρ : PadicAlgCl p} (hA : ConvexMeasureNs1540 c a ρ) :
    H.v a ρ z < 1 ∧ H.v a ρ (algebraMap _ F c / z) < 1 := by
  have hρ : ρ ≠ 0 := hA.2.1
  have h_step_hyp_6338 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ
  have hcst := norm_le_of_log_prime_lem_6 (H.v a ρ) (H.real a ρ) (H.norm a ρ)
  set P : (PadicAlgCl p)[X] := C a + C ρ * X with hP
  have hx : aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) P = z := by
    rw [hP]
    simp only [map_add, map_mul, aeval_C, aeval_X]
    rw [mul_div_cancel₀ _ h_step_hyp_6338]
    ring
  have hg := H.matrix_linear_dvd_of_ideal_prime_lem a ρ hA P
  rw [hx] at hg
  have polynomial_rings_lt_lem_106 : ‖a‖ < 1 := hA.1.elim (fun h => h.1) (fun h => by simp [h])
  have h_step_hyp_40776 : ∀ n, ‖P.coeff n‖ < 1 := by
    intro n
    rcases n with _ | _ | n
    · simpa [hP] using polynomial_rings_lt_lem_106
    · simpa [hP] using hA.2.2.1
    · simp [hP]
  have hle : ∀ n, P.coeff n ≠ 0 → H.v a ρ (algebraMap _ F (P.coeff n)) ≤ H.v a ρ z := by
    intro n hn
    rw [hg]
    exact Finset.le_sup (f := fun n => H.v a ρ (algebraMap _ F (P.coeff n)))
      (Polynomial.mem_support_iff.mpr hn)
  have matrix_linear_eq_lem_13028 : H.v a ρ z < 1 := by
    rw [hg, Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (by simp))]
    exact fun n _ => (hcst _).2.1 (h_step_hyp_40776 n)
  refine ⟨matrix_linear_eq_lem_13028, ?_⟩
  by_cases hc : c = 0
  · simp [hc]
  have hlt : H.v a ρ (algebraMap _ F c) < H.v a ρ z := by
    rcases lt_max_iff.mp hA.2.2.2 with h | h
    · have ha : a ≠ 0 := by
        rintro rfl
        rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
      have e : P.coeff 0 = a := by simp [hP]
      refine lt_of_lt_of_le (artin_galois_lt_of_log_prime_lem_6 _ (H.real a ρ) (H.norm a ρ) h) ?_
      have h' := hle 0 (by rw [e]; exact ha)
      rwa [e] at h'
    · have e : P.coeff 1 = ρ := by simp [hP]
      refine lt_of_lt_of_le (artin_galois_lt_of_log_prime_lem_6 _ (H.real a ρ) (H.norm a ρ) h) ?_
      have h' := hle 1 (by rw [e]; exact hρ)
      rwa [e] at h'
  rw [Valuation.map_div, div_lt_one₀ (lt_of_le_of_lt zero_le hlt)]
  exact hlt

theorem mvpoly_poly_norm_eq_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : ArtinGaloisNs90 z c η Φ) (H : CoreArithmeticNs228 D z c)
    (hF : H.MatrixLinearNs364 η) {a ρ : PadicAlgCl p} (hA : ConvexMeasureNs1540 c a ρ) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (IsMatrixLinearExistsPred212 c A).eval₂ (matrixDetDef_42 hE.free).toRingHom η =
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A ∧
    ((∀ m, ‖A.coeff m‖ ≤ 1) →
      artinGaloisDef_802 ((H.v a ρ).comap (matrixDetDef_42 hE.free).toRingHom) 1 (IsMatrixLinearExistsPred212 c A) ≤ 1) ∧
    ((∀ m, ‖A.coeff m‖ ≤ 1) → ‖A.coeff 0‖ = 1 →
      H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) = 1) := by
  set j := (matrixDetDef_42 hE.free).toRingHom with hj
  have h_step_hyp_38690 : j RatFunc.X = z := artin_galois_eq_of_prime_lem_30 hE.free
  have hjc : ∀ k : PadicAlgCl p, j (algebraMap _ (coreArithmeticDef_2528 p) k) = algebraMap _ F k :=
    fun k => (matrixDetDef_42 hE.free).commutes k
  have h_step_hyp_40854 : j (algebraMap _ (coreArithmeticDef_2528 p) c / RatFunc.X) = algebraMap _ F c / z := by
    rw [map_div₀, h_step_hyp_38690, hjc]
  have hcst := norm_le_of_log_prime_lem_6 (H.v a ρ) (H.real a ρ) (H.norm a ρ)
  obtain ⟨matrix_linear_eq_lem_13028, h_step_hyp_48008⟩ := artin_galois_lt_of_prime_lem_4 H hA
  have h_le_hyp_6070 : H.v a ρ η < 1 := hF.small a ρ hA
  refine ⟨?_, fun hA1 => ?_, fun hA1 h0 => ?_⟩
  · unfold IsMatrixLinearExistsPred212
    induction A using MvPolynomial.induction_on with
    | C k =>
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, eval₂_C]
      exact hjc k
    | add A B hA' hB' => rw [map_add, eval₂_add, hA', hB', map_add]
    | mul_X A i hA' =>
      rw [map_mul, eval₂_mul, hA', map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      congr 1
      fin_cases i
      · exact (eval₂_C j η).trans h_step_hyp_38690
      · exact (eval₂_C j η).trans h_step_hyp_40854
      · exact eval₂_X j η
  · let φ := (H.v a ρ).comap j
    show artinGaloisDef_866 φ one_ne_zero (IsMatrixLinearExistsPred212 c A) ≤ 1
    have hφ : ∀ e : coreArithmeticDef_2528 p, artinGaloisDef_866 φ one_ne_zero (Polynomial.C e) = H.v a ρ (j e) := fun e =>
      (poly_eq_lem_50 φ e).trans (Valuation.comap_apply _ _ _)
    refine mvpoly_poly_le_lem_226 _ _ (fun i => ?_) (fun k hk => ?_) A hA1
    · fin_cases i
      · exact (hφ RatFunc.X).trans_le (by rw [h_step_hyp_38690]; exact matrix_linear_eq_lem_13028.le)
      · exact (hφ (algebraMap (PadicAlgCl p) (coreArithmeticDef_2528 p) c / RatFunc.X)).trans_le
          (by rw [h_step_hyp_40854]; exact h_step_hyp_48008.le)
      · show artinGaloisDef_802 φ 1 X ≤ 1
        rw [artinGaloisDef_802, Polynomial.support_X]
        simp
    · rw [Polynomial.algebraMap_apply, hφ, hjc]
      exact (hcst k).1 hk
  · refine mvpoly_poly_eq_lem_1650 _ _ (fun i => ?_) (fun k hk => (hcst k).1 hk)
      (fun k hk => (hcst k).2.2 hk) A hA1 h0
    fin_cases i
    · exact matrix_linear_eq_lem_13028
    · exact h_step_hyp_48008
    · exact h_le_hyp_6070

theorem artin_galois_le_of_prime_lem_72 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : coreArithmeticDef_2528 p →+* F) (η : F) (hη : w η ≤ 1) (E : (coreArithmeticDef_2528 p)[X]) :
    w (E.eval₂ j η) ≤ artinGaloisDef_802 (w.comap j) 1 E := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine w.map_sum_le fun n _ => ?_
  rw [w.map_mul, w.map_pow]
  calc w (j (E.coeff n)) * w η ^ n ≤ w (j (E.coeff n)) :=
        mul_le_of_le_one_right' (pow_le_one' hη n)
    _ = (w.comap j) (E.coeff n) * 1 ^ n := by rw [Valuation.comap_apply, one_pow, mul_one]
    _ ≤ artinGaloisDef_802 (w.comap j) 1 E := coeff_le_lem_26 _ _ _ n

theorem artin_galois_ne_zero_of_mvpoly_poly_lem_14 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : ArtinGaloisNs90 z c η Φ) (H : CoreArithmeticNs228 D z c)
    (hF : H.MatrixLinearNs364 η) {a ρ : PadicAlgCl p} (hA : ConvexMeasureNs1540 c a ρ) (hP : MatrixLinearNs1334 z c η) (g : F) :
    ∃ E E' : (coreArithmeticDef_2528 p)[X], E'.eval₂ (matrixDetDef_42 hE.free).toRingHom η ≠ 0 ∧
      g = E.eval₂ (matrixDetDef_42 hE.free).toRingHom η / E'.eval₂ (matrixDetDef_42 hE.free).toRingHom η ∧
      artinGaloisDef_802 ((H.v a ρ).comap (matrixDetDef_42 hE.free).toRingHom) 1 E ≤
        H.v a ρ (E.eval₂ (matrixDetDef_42 hE.free).toRingHom η) ∧
      artinGaloisDef_802 ((H.v a ρ).comap (matrixDetDef_42 hE.free).toRingHom) 1 E' ≤
        H.v a ρ (E'.eval₂ (matrixDetDef_42 hE.free).toRingHom η) := by
  by_cases hg : g = 0
  · refine ⟨0, 1, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [hg]
    · rw [artin_galois_eq_zero_lem_424]
      exact zero_le
    · rw [Polynomial.eval₂_one, Valuation.map_one, ← Polynomial.C_1, poly_eq_lem_50, Valuation.map_one]
  have hη : H.v a ρ η ≤ 1 := le_of_lt (hF.small a ρ hA)
  obtain ⟨P0, CoreArithmeticNs3418, -, hP0, h_ne_zero_hyp_604, hu, hu'⟩ := hP g hg
  obtain ⟨A, B, h_submodule_hyp_62, hBi, hB0, hAB⟩ := hu
  obtain ⟨A', B', h_step_hyp_17204, h_step_hyp_19626, h_deg_ne_hyp, hAB'⟩ := hu'
  have h_step_hyp_13546 : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ 1 := by
    intro A hA'
    rw [← (mvpoly_poly_norm_eq_lem_4 hE H hF hA A).1]
    exact (artin_galois_le_of_prime_lem_72 _ _ η hη _).trans ((mvpoly_poly_norm_eq_lem_4 hE H hF hA A).2.1 hA')
  have core_arithmetic_le_lem_4344 := (mvpoly_poly_norm_eq_lem_4 hE H hF hA B).2.2 hBi hB0
  have h_eq_hyp_3180 := (mvpoly_poly_norm_eq_lem_4 hE H hF hA B').2.2 h_step_hyp_19626 h_deg_ne_hyp
  have h_exists_hyp_30 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at core_arithmetic_le_lem_4344
    exact zero_ne_one core_arithmetic_le_lem_4344
  have hPz : aeval z P0 ≠ 0 := fun h => hP0 (transcendental_iff.mp hE.free P0 h)
  have hQz : aeval z CoreArithmeticNs3418 ≠ 0 := fun h => h_ne_zero_hyp_604 (transcendental_iff.mp hE.free CoreArithmeticNs3418 h)
  have hu0 : g * aeval z CoreArithmeticNs3418 / aeval z P0 ≠ 0 := div_ne_zero (mul_ne_zero hg hQz) hPz
  have h1 : H.v a ρ (g * aeval z CoreArithmeticNs3418 / aeval z P0) ≤ 1 := by
    rw [hAB, map_div₀, core_arithmetic_le_lem_4344, div_one]
    exact h_step_hyp_13546 A h_submodule_hyp_62
  have h2 : H.v a ρ (g * aeval z CoreArithmeticNs3418 / aeval z P0)⁻¹ ≤ 1 := by
    rw [inv_div, hAB', map_div₀, h_eq_hyp_3180, div_one]
    exact h_step_hyp_13546 A' h_step_hyp_17204
  have val_iff_lem_340 : H.v a ρ (g * aeval z CoreArithmeticNs3418 / aeval z P0) = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : Γ)
        = H.v a ρ ((g * aeval z CoreArithmeticNs3418 / aeval z P0) * (g * aeval z CoreArithmeticNs3418 / aeval z P0)⁻¹) := by
          rw [mul_inv_cancel₀ hu0, Valuation.map_one]
      _ = H.v a ρ (g * aeval z CoreArithmeticNs3418 / aeval z P0) * H.v a ρ (g * aeval z CoreArithmeticNs3418 / aeval z P0)⁻¹ :=
          Valuation.map_mul _ _ _
      _ ≤ H.v a ρ (g * aeval z CoreArithmeticNs3418 / aeval z P0) * 1 := mul_le_mul' le_rfl h2
      _ = H.v a ρ (g * aeval z CoreArithmeticNs3418 / aeval z P0) := mul_one _
  have h_sum_mem_hyp_72 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A =
      (g * aeval z CoreArithmeticNs3418 / aeval z P0) *
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B := by
    rw [hAB, div_mul_cancel₀ _ h_exists_hyp_30]
  have vA : H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) = 1 := by
    rw [h_sum_mem_hyp_72, Valuation.map_mul, val_iff_lem_340, core_arithmetic_le_lem_4344, mul_one]
  set r : coreArithmeticDef_2528 p := algebraMap (PadicAlgCl p)[X] (coreArithmeticDef_2528 p) P0 / algebraMap (PadicAlgCl p)[X] (coreArithmeticDef_2528 p) CoreArithmeticNs3418
    with hr
  have h_le_hyp_10940 : (matrixDetDef_42 hE.free).toRingHom r = aeval z P0 / aeval z CoreArithmeticNs3418 := by
    rw [hr, map_div₀]
    exact congrArg₂ (· / ·) (artin_galois_eq_lem_6572 hE.free P0) (artin_galois_eq_lem_6572 hE.free CoreArithmeticNs3418)
  refine ⟨Polynomial.C r * IsMatrixLinearExistsPred212 c A, IsMatrixLinearExistsPred212 c B, ?_, ?_, ?_, ?_⟩
  · rw [(mvpoly_poly_norm_eq_lem_4 hE H hF hA B).1]
    exact h_exists_hyp_30
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, (mvpoly_poly_norm_eq_lem_4 hE H hF hA A).1,
      (mvpoly_poly_norm_eq_lem_4 hE H hF hA B).1, h_le_hyp_10940, h_sum_mem_hyp_72]
    field_simp
  · rw [artin_galois_eq_lem_5540 _ one_ne_zero, poly_eq_lem_50, Valuation.comap_apply, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, (mvpoly_poly_norm_eq_lem_4 hE H hF hA A).1, Valuation.map_mul, vA, mul_one]
    exact mul_le_of_le_one_right' ((mvpoly_poly_norm_eq_lem_4 hE H hF hA A).2.1 h_submodule_hyp_62)
  · rw [(mvpoly_poly_norm_eq_lem_4 hE H hF hA B).1, core_arithmetic_le_lem_4344]
    exact (mvpoly_poly_norm_eq_lem_4 hE H hF hA B).2.1 hBi

theorem artin_galois_le_lem_3386 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ArtinGaloisStruct276 p w ev N Δ) (E E' H : S) (γ : Γ)
    (h_exp_le_hyp_114 : ev E' ≠ 0) (hH : ev H ≠ 0) (h_step_hyp_62672 : N E ≤ γ * w (ev E'))
    (h_le_hyp_12782 : N E' ≤ w (ev E')) (h_abs_hyp_8 : N H ≤ w (ev H)) :
    w (submoduleMatrixMatrixDef_2 ev Δ (E * H) (E' * H) - submoduleMatrixMatrixDef_2 ev Δ E E') ≤ w (p : F) * γ := by
  have he : w (ev E) ≤ γ * w (ev E') := (hQ.card_norm_le_of_coeff_lem E).trans h_step_hyp_62672
  have hm1 := hQ.mul E H
  have matrix_linear_eq_zero_lem_508 := hQ.mul E' H
  rw [mul_comm (ev H) (Δ E)] at hm1
  rw [mul_comm (ev H) (Δ E')] at matrix_linear_eq_zero_lem_508
  unfold submoduleMatrixMatrixDef_2
  rw [map_mul, map_mul, artin_galois_eq_lem_3114 _ _ _ _ _ _ _ _ h_exp_le_hyp_114 hH]
  refine Valuation.map_sub_le _ ?_ ?_
  · have h := combinatorics_graph_prop_of_matrix_lem_18 w (w (p : F) * γ) (Δ (E * H) - ev E * Δ H - Δ E * ev H)
      (ev E' * ev H) (ev E' * ev H) 1 ?_ (div_self (mul_ne_zero h_exp_le_hyp_114 hH))
    · simpa using h
    · calc _ ≤ w (p : F) * (N E * N H) := hm1
        _ ≤ w (p : F) * ((γ * w (ev E')) * w (ev H)) :=
          mul_le_mul_right (mul_le_mul' h_step_hyp_62672 h_abs_hyp_8) _
        _ = w (p : F) * γ * w (ev E' * ev H) := by rw [map_mul]; ac_rfl
  · have h := combinatorics_graph_prop_of_matrix_lem_18 w (w (p : F) * γ)
      (ev E * (Δ (E' * H) - ev E' * Δ H - Δ E' * ev H))
      (ev E' * (ev E' * ev H)) (ev E' * (ev E' * ev H)) 1 ?_
      (div_self (mul_ne_zero h_exp_le_hyp_114 (mul_ne_zero h_exp_le_hyp_114 hH)))
    · simpa using h
    · calc _ = w (ev E) * w (Δ (E' * H) - ev E' * Δ H - Δ E' * ev H) := map_mul _ _ _
        _ ≤ (γ * w (ev E')) * (w (p : F) * (N E' * N H)) := mul_le_mul' he matrix_linear_eq_zero_lem_508
        _ ≤ (γ * w (ev E')) * (w (p : F) * (w (ev E') * w (ev H))) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul' h_le_hyp_12782 h_abs_hyp_8) _) _
        _ = w (p : F) * γ * w (ev E' * (ev E' * ev H)) := by
          rw [map_mul, map_mul]; ac_rfl

theorem artin_galois_le_lem_426 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ArtinGaloisStruct276 p w ev N Δ) (E E' G G' : S) (γ : Γ)
    (h_exp_le_hyp_114 : ev E' ≠ 0) (hG' : ev G' ≠ 0) (heq : ev E * ev G' = ev G * ev E')
    (h_step_hyp_62672 : N E ≤ γ * w (ev E')) (h_le_hyp_12782 : N E' ≤ w (ev E'))
    (h_dvd_hyp_186 : N G ≤ γ * w (ev G')) (h_le_hyp_3140 : N G' ≤ w (ev G')) :
    w (submoduleMatrixMatrixDef_2 ev Δ (E * G') (E' * G') - submoduleMatrixMatrixDef_2 ev Δ (G * E') (G' * E')) ≤ w (p : F) * γ := by
  have hd : ev E' * ev G' ≠ 0 := mul_ne_zero h_exp_le_hyp_114 hG'
  have key : submoduleMatrixMatrixDef_2 ev Δ (E * G') (E' * G') - submoduleMatrixMatrixDef_2 ev Δ (G * E') (G' * E') =
      (Δ (E * G') - Δ (G * E')) / (ev E' * ev G') := by
    unfold submoduleMatrixMatrixDef_2
    rw [mul_comm G' E']
    simp only [map_mul]
    rw [heq]
    field_simp
    ring
  rw [key]
  set T := E * G' - G * E' with hT
  have val_fld_2864 : ev T = 0 := by rw [hT, map_sub, map_mul, map_mul, heq, sub_self]
  have h_ne_zero_hyp_1558 : T + G * E' = E * G' := sub_add_cancel _ _
  have hmax : max (N T) (N (G * E')) ≤ γ * w (ev E' * ev G') := by
    have h1 : N (E * G') ≤ γ * w (ev E' * ev G') := by
      rw [hQ.prop_fld_2236, map_mul, ← mul_assoc]; exact mul_le_mul' h_step_hyp_62672 h_le_hyp_3140
    have h2 : N (G * E') ≤ γ * w (ev E' * ev G') := by
      rw [hQ.prop_fld_2236, map_mul, mul_comm (w (ev E')), ← mul_assoc]; exact mul_le_mul' h_dvd_hyp_186 h_le_hyp_12782
    exact max_le ((hQ.prop_fld_440 _ _).trans (max_le h1 h2)) h2
  have hnum : w (Δ (E * G') - Δ (G * E')) ≤ w (p : F) * γ * w (ev E' * ev G') := by
    have e : Δ (E * G') - Δ (G * E') = (Δ (T + G * E') - Δ T - Δ (G * E')) + Δ T := by
      rw [h_ne_zero_hyp_1558]; ring
    rw [e, mul_assoc]
    refine (Valuation.map_add_le _ (hQ.add T (G * E')) ?_).trans (mul_le_mul_right hmax _)
    exact (hQ.ker T val_fld_2864).trans (mul_le_mul_right (le_max_left _ _) _)
  have h := combinatorics_graph_prop_of_matrix_lem_18 w (w (p : F) * γ) (Δ (E * G') - Δ (G * E')) (ev E' * ev G')
    (ev E' * ev G') 1 hnum (div_self hd)
  simpa using h

theorem artin_galois_le_lem_2778 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ArtinGaloisStruct276 p w ev N Δ) (E E' G G' : S) (γ : Γ)
    (h_exp_le_hyp_114 : ev E' ≠ 0) (hG' : ev G' ≠ 0) (heq : ev E * ev G' = ev G * ev E')
    (h_step_hyp_62672 : N E ≤ γ * w (ev E')) (h_le_hyp_12782 : N E' ≤ w (ev E'))
    (h_dvd_hyp_186 : N G ≤ γ * w (ev G')) (h_le_hyp_3140 : N G' ≤ w (ev G')) :
    w (submoduleMatrixMatrixDef_2 ev Δ E E' - submoduleMatrixMatrixDef_2 ev Δ G G') ≤ w (p : F) * γ := by
  have h1 := artin_galois_le_lem_3386 hQ E E' G' γ h_exp_le_hyp_114 hG' h_step_hyp_62672 h_le_hyp_12782 h_le_hyp_3140
  have h2 := artin_galois_le_lem_3386 hQ G G' E' γ hG' h_exp_le_hyp_114 h_dvd_hyp_186 h_le_hyp_3140 h_le_hyp_12782
  have h3 := artin_galois_le_lem_426 hQ E E' G G' γ h_exp_le_hyp_114 hG' heq h_step_hyp_62672 h_le_hyp_12782 h_dvd_hyp_186 h_le_hyp_3140
  have e : submoduleMatrixMatrixDef_2 ev Δ E E' - submoduleMatrixMatrixDef_2 ev Δ G G' =
      (submoduleMatrixMatrixDef_2 ev Δ (E * G') (E' * G') - submoduleMatrixMatrixDef_2 ev Δ (G * E') (G' * E')) -
        (submoduleMatrixMatrixDef_2 ev Δ (E * G') (E' * G') - submoduleMatrixMatrixDef_2 ev Δ E E') +
        (submoduleMatrixMatrixDef_2 ev Δ (G * E') (G' * E') - submoduleMatrixMatrixDef_2 ev Δ G G') := by ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ h3 h1) h2

theorem artin_galois_le_lem_2638 {F : Type} [Field F] {w : Valuation F Γ} {x y : F} {K : Γ} (hy : y ≠ 0)
    (h : w x ≤ K * w y) : w (x / y) ≤ K := by
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy))]
  exact h

theorem artin_galois_eq_lem_6892 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    w x = w (x / y) * w y := by
  rw [← map_mul, div_mul_cancel₀ x hy]

theorem artin_galois_le_lem_3634 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ArtinGaloisStruct276 p w ev N Δ) (E E' G G' : S)
    (h_exp_le_hyp_114 : ev E' ≠ 0) (hG' : ev G' ≠ 0) (h_step_hyp_62672 : N E ≤ w (ev E)) (h_le_hyp_12782 : N E' ≤ w (ev E'))
    (h_dvd_hyp_186 : N G ≤ w (ev G)) (h_le_hyp_3140 : N G' ≤ w (ev G')) :
    w (submoduleMatrixMatrixDef_2 ev Δ (E * G' + G * E') (E' * G') - submoduleMatrixMatrixDef_2 ev Δ E E' - submoduleMatrixMatrixDef_2 ev Δ G G') ≤
      w (p : F) * max (w (ev E / ev E')) (w (ev G / ev G')) := by
  set M := max (w (ev E / ev E')) (w (ev G / ev G')) with hM
  have hwa : w (ev E) ≤ M * w (ev E') := by
    rw [artin_galois_eq_lem_6892 w h_exp_le_hyp_114]
    exact mul_le_mul_left (le_max_left _ _) _
  have hwc : w (ev G) ≤ M * w (ev G') := by
    rw [artin_galois_eq_lem_6892 w hG']
    exact mul_le_mul_left (le_max_right _ _) _
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ev E' * ev G' ≠ 0 := mul_ne_zero h_exp_le_hyp_114 hG'
  have h1 : N E * N G' ≤ M * (w (ev E') * w (ev G')) :=
    calc N E * N G' ≤ w (ev E) * w (ev G') := mul_le_mul' h_step_hyp_62672 h_le_hyp_3140
      _ ≤ (M * w (ev E')) * w (ev G') := mul_le_mul_left hwa _
      _ = M * (w (ev E') * w (ev G')) := mul_assoc _ _ _
  have h2 : N G * N E' ≤ M * (w (ev E') * w (ev G')) :=
    calc N G * N E' ≤ w (ev G) * w (ev E') := mul_le_mul' h_dvd_hyp_186 h_le_hyp_12782
      _ ≤ (M * w (ev G')) * w (ev E') := mul_le_mul_left hwc _
      _ = M * (w (ev E') * w (ev G')) := by ac_rfl
  have hfin : ∀ X : Γ, X ≤ M * (w (ev E') * w (ev G')) →
      w (p : F) * X ≤ (w (p : F) * M) * w (ev E' * ev G') := by
    intro X hX
    calc w (p : F) * X ≤ w (p : F) * (M * (w (ev E') * w (ev G'))) := mul_le_mul_right hX _
      _ = (w (p : F) * M) * w (ev E' * ev G') := by rw [map_mul]; ac_rfl
  have coreArithmeticDef_2274 := artin_galois_eq_lem_9038 (ev E) (ev E') (ev G) (ev G') (Δ E) (Δ E') (Δ G) (Δ G')
    (Δ (E * G' + G * E')) (Δ (E * G')) (Δ (G * E')) (Δ (E' * G')) h_exp_le_hyp_114 hG'
  simp only [submoduleMatrixMatrixDef_2, map_add, map_mul]
  rw [coreArithmeticDef_2274]
  refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · refine artin_galois_le_lem_2638 supp_coeff_le_of_mvpoly_poly_lem_80 ?_
    refine le_trans (hQ.add _ _) (hfin _ (max_le ?_ ?_))
    · rw [hQ.prop_fld_2236]; exact h1
    · rw [hQ.prop_fld_2236]; exact h2
  · refine artin_galois_le_lem_2638 supp_coeff_le_of_mvpoly_poly_lem_80 ?_
    have e : Δ (E * G') - ev E * Δ G' - Δ E * ev G' =
        Δ (E * G') - ev E * Δ G' - ev G' * Δ E := by ring
    rw [e]
    exact le_trans (hQ.mul _ _) (hfin _ h1)
  · refine artin_galois_le_lem_2638 supp_coeff_le_of_mvpoly_poly_lem_80 ?_
    have e : Δ (G * E') - ev G * Δ E' - Δ G * ev E' =
        Δ (G * E') - ev G * Δ E' - ev E' * Δ G := by ring
    rw [e]
    exact le_trans (hQ.mul _ _) (hfin _ h2)
  · refine artin_galois_le_lem_2638 (mul_ne_zero supp_coeff_le_of_mvpoly_poly_lem_80 supp_coeff_le_of_mvpoly_poly_lem_80) ?_
    have e : Δ (E' * G') - ev E' * Δ G' - Δ E' * ev G' =
        Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E' := by ring
    rw [map_mul, e]
    have hs : w (ev E * ev G' + ev G * ev E') ≤ M * (w (ev E') * w (ev G')) := by
      refine Valuation.map_add_le w ?_ ?_
      · rw [map_mul]
        calc w (ev E) * w (ev G') ≤ (M * w (ev E')) * w (ev G') := mul_le_mul_left hwa _
          _ = M * (w (ev E') * w (ev G')) := mul_assoc _ _ _
      · rw [map_mul]
        calc w (ev G) * w (ev E') ≤ (M * w (ev G')) * w (ev E') := mul_le_mul_left hwc _
          _ = M * (w (ev E') * w (ev G')) := by ac_rfl
    have he : w (Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E') ≤
        w (p : F) * (w (ev E') * w (ev G')) :=
      le_trans (hQ.mul _ _) (mul_le_mul_right (mul_le_mul' h_le_hyp_12782 h_le_hyp_3140) _)
    calc w (ev E * ev G' + ev G * ev E') * w (Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E')
        ≤ (M * (w (ev E') * w (ev G'))) * (w (p : F) * (w (ev E') * w (ev G'))) :=
          mul_le_mul' hs he
      _ = (w (p : F) * M) * w (ev E' * ev G' * (ev E' * ev G')) := by
          rw [map_mul, map_mul]; ac_rfl

theorem artin_galois_le_lem_1596 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (g : Γ)
    (hy : y ≠ 0) (h : w x ≤ g * w y) : w (x / y) ≤ g := by
  have hy' : w y ≠ 0 := (Valuation.ne_zero_iff w).2 hy
  rw [Valuation.map_div, div_eq_mul_inv]
  calc w x * (w y)⁻¹ ≤ g * w y * (w y)⁻¹ := mul_le_mul_left h _
    _ = g := by rw [mul_assoc, mul_inv_cancel₀ hy', mul_one]

theorem artin_galois_eq_lem_4916 {F S : Type} [Field F] [CommRing S] (ev : S →+* F) (Δ : S → F)
    (E E' G G' : S) (h_exp_le_hyp_114 : ev E' ≠ 0) (hG' : ev G' ≠ 0) :
    submoduleMatrixMatrixDef_2 ev Δ (E * G) (E' * G') - ev E / ev E' * submoduleMatrixMatrixDef_2 ev Δ G G' - ev G / ev G' * submoduleMatrixMatrixDef_2 ev Δ E E' =
      (Δ (E * G) - ev E * Δ G - ev G * Δ E) / (ev E' * ev G') -
        ev E / ev E' * (ev G / ev G') *
          ((Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E') / (ev E' * ev G')) := by
  unfold submoduleMatrixMatrixDef_2
  rw [map_mul, map_mul]
  field_simp
  ring

theorem artin_galois_le_lem_1558 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ArtinGaloisStruct276 p w ev N Δ) (E E' G G' : S)
    (h_exp_le_hyp_114 : ev E' ≠ 0) (hG' : ev G' ≠ 0) (h_step_hyp_62672 : N E ≤ w (ev E)) (h_le_hyp_12782 : N E' ≤ w (ev E'))
    (h_dvd_hyp_186 : N G ≤ w (ev G)) (h_le_hyp_3140 : N G' ≤ w (ev G')) :
    w (submoduleMatrixMatrixDef_2 ev Δ (E * G) (E' * G') - ev E / ev E' * submoduleMatrixMatrixDef_2 ev Δ G G' -
        ev G / ev G' * submoduleMatrixMatrixDef_2 ev Δ E E') ≤
      w (p : F) * (w (ev E / ev E') * w (ev G / ev G')) := by
  have coreArithmeticDef_2274 := artin_galois_eq_lem_4916 ev Δ E E' G G' h_exp_le_hyp_114 hG'
  rw [coreArithmeticDef_2274]
  have h_step_hyp_6726 : N E = w (ev E) := le_antisymm h_step_hyp_62672 (hQ.card_norm_le_of_coeff_lem E)
  have h_step_hyp_15250 : N E' = w (ev E') := le_antisymm h_le_hyp_12782 (hQ.card_norm_le_of_coeff_lem E')
  have h_step_hyp_37056 : N G = w (ev G) := le_antisymm h_dvd_hyp_186 (hQ.card_norm_le_of_coeff_lem G)
  have h_step_hyp_30260 : N G' = w (ev G') := le_antisymm h_le_hyp_3140 (hQ.card_norm_le_of_coeff_lem G')
  have hb : w (ev E') ≠ 0 := (Valuation.ne_zero_iff w).2 h_exp_le_hyp_114
  have hd : w (ev G') ≠ 0 := (Valuation.ne_zero_iff w).2 hG'
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ev E' * ev G' ≠ 0 := mul_ne_zero h_exp_le_hyp_114 hG'
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · apply artin_galois_le_lem_1596 w _ _ _ supp_coeff_le_of_mvpoly_poly_lem_80
    have h1 := hQ.mul E G
    rw [h_step_hyp_6726, h_step_hyp_37056] at h1
    refine h1.trans (le_of_eq ?_)
    rw [Valuation.map_div, Valuation.map_div, Valuation.map_mul, div_eq_mul_inv,
      div_eq_mul_inv]
    have key : w (ev E) * (w (ev E'))⁻¹ * (w (ev G) * (w (ev G'))⁻¹) *
        (w (ev E') * w (ev G')) = w (ev E) * w (ev G) := by
      calc _ = w (ev E) * w (ev G) * (w (ev E') * (w (ev E'))⁻¹) *
            (w (ev G') * (w (ev G'))⁻¹) := by ac_rfl
        _ = w (ev E) * w (ev G) := by
          rw [mul_inv_cancel₀ hb, mul_inv_cancel₀ hd, mul_one, mul_one]
    rw [mul_assoc, key]
  · have h2 := hQ.mul E' G'
    rw [h_step_hyp_15250, h_step_hyp_30260, ← Valuation.map_mul] at h2
    have h3 := artin_galois_le_lem_1596 w _ _ _ supp_coeff_le_of_mvpoly_poly_lem_80 h2
    rw [Valuation.map_mul, Valuation.map_mul, mul_comm (w (p : F))]
    exact mul_le_mul_right h3 _

theorem artin_galois_ne_zero_lem_26 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ArtinGaloisStruct276 p w ev N Δ)
    (hrep : ∀ g : F, ∃ E E' : S, ev E' ≠ 0 ∧ g = ev E / ev E' ∧ N E ≤ w (ev E) ∧
      N E' ≤ w (ev E')) :
    ∃ δ : F → F, (∀ g h, w (δ (g + h) - δ g - δ h) ≤ w (p : F) * max (w g) (w h)) ∧
      (∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w (p : F) * (w g * w h)) ∧
      ∀ E E' : S, ev E' ≠ 0 → N E ≤ w (ev E) → N E' ≤ w (ev E') →
        w (δ (ev E / ev E') - submoduleMatrixMatrixDef_2 ev Δ E E') ≤ w (p : F) * w (ev E / ev E') := by
  choose E E' h_exp_le_hyp_114 hg hN hN' using hrep
  have h_le_hyp_11748 : ∀ g, ev (E g) = g * ev (E' g) := fun g =>
    ((eq_div_iff (h_exp_le_hyp_114 g)).mp (hg g)).symm
  have h_val_hyp_36 : ∀ g, w (ev (E g)) = w g * w (ev (E' g)) := fun g => by rw [h_le_hyp_11748 g, map_mul]
  refine ⟨fun g => submoduleMatrixMatrixDef_2 ev Δ (E g) (E' g), ?_, ?_, ?_⟩
  · intro g h
    dsimp only
    have hB : ev (E' g * E' h) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (h_exp_le_hyp_114 g) (h_exp_le_hyp_114 h)
    have heq : ev (E (g + h)) * ev (E' g * E' h) =
        ev (E g * E' h + E h * E' g) * ev (E' (g + h)) := by
      simp only [map_mul, map_add]
      rw [h_le_hyp_11748 (g + h), h_le_hyp_11748 g, h_le_hyp_11748 h]
      ring
    have hN1 : N (E (g + h)) ≤ max (w g) (w h) * w (ev (E' (g + h))) :=
      (hN _).trans (by rw [h_val_hyp_36]; gcongr; exact w.map_add g h)
    have hN2 : N (E g * E' h + E h * E' g) ≤ max (w g) (w h) * w (ev (E' g * E' h)) := by
      refine (hQ.N_add _ _).trans ?_
      rw [hQ.prop_fld_2236, hQ.prop_fld_2236, map_mul, map_mul]
      refine max_le ?_ ?_
      · calc N (E g) * N (E' h) ≤ w (ev (E g)) * w (ev (E' h)) := mul_le_mul' (hN g) (hN' h)
          _ = w g * (w (ev (E' g)) * w (ev (E' h))) := by rw [h_val_hyp_36, mul_assoc]
          _ ≤ _ := by gcongr; exact le_max_left _ _
      · calc N (E h) * N (E' g) ≤ w (ev (E h)) * w (ev (E' g)) := mul_le_mul' (hN h) (hN' g)
          _ = w h * (w (ev (E' g)) * w (ev (E' h))) := by rw [h_val_hyp_36, mul_assoc, mul_comm (w (ev (E' h)))]
          _ ≤ _ := by gcongr; exact le_max_right _ _
    have prop_fld_854 : N (E' g * E' h) ≤ w (ev (E' g * E' h)) := by
      rw [hQ.prop_fld_2236, map_mul, map_mul]; exact mul_le_mul' (hN' g) (hN' h)
    have key := artin_galois_le_lem_2778 hQ (E (g + h)) (E' (g + h)) (E g * E' h + E h * E' g)
      (E' g * E' h) (max (w g) (w h)) (h_exp_le_hyp_114 _) hB heq hN1 (hN' _) hN2 prop_fld_854
    have hH := artin_galois_le_lem_3634 hQ (E g) (E' g) (E h) (E' h) (h_exp_le_hyp_114 g) (h_exp_le_hyp_114 h) (hN g) (hN' g)
      (hN h) (hN' h)
    rw [← hg g, ← hg h] at hH
    have e : submoduleMatrixMatrixDef_2 ev Δ (E (g + h)) (E' (g + h)) - submoduleMatrixMatrixDef_2 ev Δ (E g) (E' g) - submoduleMatrixMatrixDef_2 ev Δ (E h) (E' h) =
        (submoduleMatrixMatrixDef_2 ev Δ (E (g + h)) (E' (g + h)) - submoduleMatrixMatrixDef_2 ev Δ (E g * E' h + E h * E' g) (E' g * E' h))
        + (submoduleMatrixMatrixDef_2 ev Δ (E g * E' h + E h * E' g) (E' g * E' h) - submoduleMatrixMatrixDef_2 ev Δ (E g) (E' g)
          - submoduleMatrixMatrixDef_2 ev Δ (E h) (E' h)) := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le key hH)
  · intro g h
    dsimp only
    have hB : ev (E' g * E' h) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (h_exp_le_hyp_114 g) (h_exp_le_hyp_114 h)
    have heq : ev (E (g * h)) * ev (E' g * E' h) = ev (E g * E h) * ev (E' (g * h)) := by
      simp only [map_mul]
      rw [h_le_hyp_11748 (g * h), h_le_hyp_11748 g, h_le_hyp_11748 h]
      ring
    have hN1 : N (E (g * h)) ≤ w g * w h * w (ev (E' (g * h))) :=
      (hN _).trans (le_of_eq (by rw [h_val_hyp_36, map_mul]))
    have hN2 : N (E g * E h) ≤ w g * w h * w (ev (E' g * E' h)) := by
      rw [hQ.prop_fld_2236, map_mul]
      calc N (E g) * N (E h) ≤ w (ev (E g)) * w (ev (E h)) := mul_le_mul' (hN g) (hN h)
        _ = _ := by rw [h_val_hyp_36, h_val_hyp_36, map_mul]; simp only [mul_comm, mul_assoc, mul_left_comm]
    have prop_fld_854 : N (E' g * E' h) ≤ w (ev (E' g * E' h)) := by
      rw [hQ.prop_fld_2236, map_mul, map_mul]; exact mul_le_mul' (hN' g) (hN' h)
    have key := artin_galois_le_lem_2778 hQ (E (g * h)) (E' (g * h)) (E g * E h) (E' g * E' h)
      (w g * w h) (h_exp_le_hyp_114 _) hB heq hN1 (hN' _) hN2 prop_fld_854
    have hI := artin_galois_le_lem_1558 hQ (E g) (E' g) (E h) (E' h) (h_exp_le_hyp_114 g) (h_exp_le_hyp_114 h) (hN g) (hN' g)
      (hN h) (hN' h)
    rw [← hg g, ← hg h] at hI
    have e : submoduleMatrixMatrixDef_2 ev Δ (E (g * h)) (E' (g * h)) - g * submoduleMatrixMatrixDef_2 ev Δ (E h) (E' h)
        - h * submoduleMatrixMatrixDef_2 ev Δ (E g) (E' g) =
        (submoduleMatrixMatrixDef_2 ev Δ (E (g * h)) (E' (g * h)) - submoduleMatrixMatrixDef_2 ev Δ (E g * E h) (E' g * E' h))
        + (submoduleMatrixMatrixDef_2 ev Δ (E g * E h) (E' g * E' h) - g * submoduleMatrixMatrixDef_2 ev Δ (E h) (E' h)
          - h * submoduleMatrixMatrixDef_2 ev Δ (E g) (E' g)) := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le key hI)
  · intro A A' hA' h_mem_hyp_2742 h_step_hyp_26028
    dsimp only
    generalize hgd : ev A / ev A' = g
    have h_step_hyp_12108 : ev A = g * ev A' := by rw [← hgd, div_mul_cancel₀ _ hA']
    have heq : ev A * ev (E' g) = ev (E g) * ev A' := by rw [h_step_hyp_12108, h_le_hyp_11748 g]; ring
    have h_step_hyp_62672 : N A ≤ w g * w (ev A') := h_mem_hyp_2742.trans (le_of_eq (by rw [h_step_hyp_12108, map_mul]))
    have h_dvd_hyp_186 : N (E g) ≤ w g * w (ev (E' g)) := (hN g).trans (le_of_eq (h_val_hyp_36 g))
    have key := artin_galois_le_lem_2778 hQ A A' (E g) (E' g) (w g) hA' (h_exp_le_hyp_114 g) heq h_step_hyp_62672 h_step_hyp_26028 h_dvd_hyp_186 (hN' g)
    rw [w.map_sub_swap]
    exact key

theorem artin_galois_eq_zero_of_prime_lem_12 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : primePrimeDef_32 l a 0 = 0 := by
  simp [primePrimeDef_32, ex]

theorem artin_galois_eq_of_prime_lem_110 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : primePrimeDef_32 l a 1 = C (l 1) := by
  rw [← C_1, artin_galois_eq_of_prime_lem_154, one_mul]

theorem artin_galois_eq_of_prime_lem_8 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) (P : (PadicAlgCl p)[X]) :
    matrixDef_2 l a (algebraMap (PadicAlgCl p)[X] (coreArithmeticDef_2528 p) P) =
      algebraMap (PadicAlgCl p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l a P - C (l 1) * P) := by
  unfold matrixDef_2
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, artin_galois_eq_of_prime_lem_110]
  simp only [map_one, one_mul, one_pow, div_one, map_sub, map_mul]
  ring

theorem artin_galois_eq_zero_of_prime_lem {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : matrixDef_2 l a 0 = 0 := by
  have h := artin_galois_eq_of_prime_lem_8 l a 0
  rw [map_zero, artin_galois_eq_zero_of_prime_lem_12, mul_zero, sub_zero, map_zero] at h
  exact h

theorem artin_galois_eq_of_prime_lem_62 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a t : PadicAlgCl p) :
    matrixDef_2 l a (algebraMap (PadicAlgCl p) (coreArithmeticDef_2528 p) t) =
      algebraMap (PadicAlgCl p) (coreArithmeticDef_2528 p) (t * l t - t * l 1) := by
  have e : ∀ x : PadicAlgCl p, algebraMap (PadicAlgCl p) (coreArithmeticDef_2528 p) x =
      algebraMap (PadicAlgCl p)[X] (coreArithmeticDef_2528 p) (C x) := fun x => by
    rw [IsScalarTower.algebraMap_apply (PadicAlgCl p) (PadicAlgCl p)[X] (coreArithmeticDef_2528 p),
      Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [e, e, artin_galois_eq_of_prime_lem_8, artin_galois_eq_of_prime_lem_154, ← C_mul, ← C_sub, mul_comm (l 1) t]

theorem artin_galois_eq_zero_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : matrixDef_2 l a 1 = 0 := by
  have h := artin_galois_eq_of_prime_lem_62 l a 1
  rw [map_one, one_mul, sub_self, map_zero] at h
  exact h

theorem artin_galois_eq_zero_of_prime_lem_10 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) :
    matrixDef_2 l a (RatFunc.X - algebraMap (PadicAlgCl p) (coreArithmeticDef_2528 p) a) = 0 := by
  have e : RatFunc.X - algebraMap (PadicAlgCl p) (coreArithmeticDef_2528 p) a =
      algebraMap (PadicAlgCl p)[X] (coreArithmeticDef_2528 p) (X - C a) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rfl
  have hx : ex a (X - C a) = X := by simp [ex]
  have hd : primePrimeDef_32 l a (X - C a) = C (l 1) * (X - C a) := by
    unfold primePrimeDef_32
    rw [hx, Polynomial.sum_X_index (by simp)]
    simp
  rw [e, artin_galois_eq_of_prime_lem_8, hd, sub_self, map_zero]

theorem poly_eq_zero_of_log_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (l : PadicAlgCl p → PadicAlgCl p) (hl : IsNormNeZeroPred12 p l) {z : F}
    (hz : Transcendental (PadicAlgCl p) z) (w : Valuation F Γ) (hr : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0)
    (hn : ∀ t : PadicAlgCl p, matrixLinearDef_900 (w (algebraMap _ F t)) = Real.log ‖t‖) (a : PadicAlgCl p)
    (η s : F) :
    mvpoly_poly_tot_deg_le_lem (matrixDetDef_42 hz).toRingHom (matrixDef_2 l a) η s 1 = 0 ∧
    (∀ e, mvpoly_poly_tot_deg_le_lem (matrixDetDef_42 hz).toRingHom (matrixDef_2 l a) η s (Polynomial.C e) = matrixDetDef_42 hz (matrixDef_2 l a e)) ∧
    (∀ t, w (matrixDetDef_42 hz (matrixDef_2 l a (algebraMap (PadicAlgCl p) (coreArithmeticDef_2528 p) t)) - algebraMap _ F (t * l t)) ≤
      w (p : F) * w (algebraMap _ F t)) ∧
    matrixDetDef_42 hz (matrixDef_2 l a (RatFunc.X - algebraMap (PadicAlgCl p) (coreArithmeticDef_2528 p) a)) = 0 := by
  have hj0 : (matrixDetDef_42 hz).toRingHom (matrixDef_2 l a 0) = 0 := by rw [artin_galois_eq_zero_of_prime_lem, map_zero]
  have hC : ∀ e, mvpoly_poly_tot_deg_le_lem (matrixDetDef_42 hz).toRingHom (matrixDef_2 l a) η s (Polynomial.C e) = matrixDetDef_42 hz (matrixDef_2 l a e) := by
    intro e
    unfold mvpoly_poly_tot_deg_le_lem
    rw [Polynomial.sum_C_index (by rw [hj0, zero_mul]), derivative_C, eval₂_zero, zero_mul,
      add_zero, pow_zero, mul_one]
    rfl
  refine ⟨?_, hC, ?_, ?_⟩
  · rw [← C_1, hC, ← map_one (algebraMap (PadicAlgCl p) (coreArithmeticDef_2528 p)), artin_galois_eq_of_prime_lem_62, one_mul,
      sub_self, map_zero, map_zero]
  · intro t
    rw [artin_galois_eq_of_prime_lem_62, AlgHom.commutes, ← map_sub,
      show t * l t - t * l 1 - t * l t = -(t * l 1) by ring, map_neg, Valuation.map_neg]
    refine polynomial_rings_le_of_poly_coeff_lem w hr hn _ _ ?_
    have h1 : ‖l 1‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖ := by
      have := hl.1 1 1 one_ne_zero one_ne_zero
      rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · rw [artin_galois_eq_zero_of_prime_lem_10, map_zero]

end ArtinGaloisNs2140

theorem ArtinGaloisNs2140 : CoreArithmeticNs144 := by
  intro p _ F _ _ D l z c η Φ hl hE H hF a ρ hA
  have hP : MatrixLinearNs1334 z c η := ArtinGaloisNs2140.ArtinGaloisNs1878 p F D z c η Φ hE H hF
  obtain ⟨j, hj⟩ : ∃ j : ArtinGaloisNs2140.coreArithmeticDef_2528 p →+* F, j = (ArtinGaloisNs2140.matrixDetDef_42 hE.free).toRingHom := ⟨_, rfl⟩
  have hap : ConvexMeasureNs14 p ((H.v a ρ).comap j) (ArtinGaloisNs2140.matrixDef_2 l a) := hj ▸ ArtinGaloisNs2140.artin_galois_prop_lem_502 hl H hE.free hA
  have hη : H.v a ρ η ≤ 1 := (hF.small a ρ hA).le
  obtain ⟨IsPolyCoeffNatDegLePred6, hdvd⟩ := ArtinGaloisNs2140.artin_galois_eq_zero_of_mvpoly_poly_lem_56 hE
  rw [← hj] at hdvd
  obtain ⟨m, hm⟩ : ∃ m : (ArtinGaloisNs2140.coreArithmeticDef_2528 p)[X], m = X - ArtinGaloisNs2140.IsMatrixLinearExistsPred212 c Φ := ⟨_, rfl⟩
  rw [← hm] at IsPolyCoeffNatDegLePred6 hdvd
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : m.eval₂ j η = 0 := by
    have h1 := (ArtinGaloisNs2140.mvpoly_poly_norm_eq_lem_4 hE H hF hA Φ).1
    rw [← hj] at h1
    rw [hm, eval₂_sub, eval₂_X, h1, ← hE.root, sub_self]
  have hm' : (derivative m).eval₂ j η ≠ 0 := by
    intro h0
    have hd := hdvd _ h0
    have coeff_ne_zero_of_val_lem : derivative m ≠ 0 := by
      intro h
      have := Polynomial.derivative_eq_zero.mp h
      omega
    have h1 := natDegree_le_of_dvd hd coeff_ne_zero_of_val_lem
    have h2 := natDegree_derivative_lt (p := m) (by omega)
    omega
  obtain ⟨s, hs⟩ : ∃ s : F, s = -(m.sum fun n e => j (ArtinGaloisNs2140.matrixDef_2 l a e) * η ^ n) /
      (derivative m).eval₂ j η := ⟨_, rfl⟩
  have h_ne_zero_hyp_1882 : ArtinGaloisNs2140.mvpoly_poly_tot_deg_le_lem j (ArtinGaloisNs2140.matrixDef_2 l a) η s m = 0 := by
    rw [ArtinGaloisNs2140.mvpoly_poly_tot_deg_le_lem, hs]
    field_simp
    ring
  obtain ⟨h_step_hyp_11932, hsub, h_step_hyp_5538⟩ := ArtinGaloisNs2140.artin_galois_le_of_prime_lem_50 (H.v a ρ) j (ArtinGaloisNs2140.matrixDef_2 l a) hap η s hη
  have h_eq_hyp_5474 := ArtinGaloisNs2140.artin_galois_le_of_prime_lem_48 (H.v a ρ) j (ArtinGaloisNs2140.matrixDef_2 l a) hap η s hη
  have hQ : ArtinGaloisNs2140.ArtinGaloisStruct276 p (H.v a ρ) (Polynomial.eval₂RingHom j η) (ArtinGaloisNs2140.artinGaloisDef_802 ((H.v a ρ).comap j) 1)
      (ArtinGaloisNs2140.mvpoly_poly_tot_deg_le_lem j (ArtinGaloisNs2140.matrixDef_2 l a) η s) :=
    { card_norm_le_of_coeff_lem := h_step_hyp_11932
      core_arithmetic_eq_lem_10904 := ArtinGaloisNs2140.artin_galois_eq_zero_lem_424 _ _
      prop_fld_440 := hsub
      N_add := ArtinGaloisNs2140.artin_galois_le_lem_2520 _ _
      prop_fld_2236 := ArtinGaloisNs2140.artin_galois_eq_lem_5540 _ one_ne_zero
      add := h_step_hyp_5538
      mul := h_eq_hyp_5474
      ker := by
        intro E h_step_hyp_4904
        obtain ⟨S, rfl⟩ := hdvd E h_step_hyp_4904
        have h1 := h_eq_hyp_5474 m S
        rw [matrix_linear_eq_of_mvpoly_poly_lem_12, h_ne_zero_hyp_1882, zero_mul, mul_zero, sub_zero, sub_zero] at h1
        rwa [ArtinGaloisNs2140.artin_galois_eq_lem_5540 _ one_ne_zero] }
  have hrep : ∀ g : F, ∃ E E' : (ArtinGaloisNs2140.coreArithmeticDef_2528 p)[X], Polynomial.eval₂RingHom j η E' ≠ 0 ∧
      g = Polynomial.eval₂RingHom j η E / Polynomial.eval₂RingHom j η E' ∧
      ArtinGaloisNs2140.artinGaloisDef_802 ((H.v a ρ).comap j) 1 E ≤ H.v a ρ (Polynomial.eval₂RingHom j η E) ∧
      ArtinGaloisNs2140.artinGaloisDef_802 ((H.v a ρ).comap j) 1 E' ≤ H.v a ρ (Polynomial.eval₂RingHom j η E') := by
    intro g
    have h1 := ArtinGaloisNs2140.artin_galois_ne_zero_of_mvpoly_poly_lem_14 hE H hF hA hP g
    rw [← hj] at h1
    simpa using h1
  obtain ⟨δ', matrix_linear_le_lem_250, hmul, hcomp⟩ := ArtinGaloisNs2140.artin_galois_ne_zero_lem_26 hQ hrep
  obtain ⟨hK1, hK2, h_mvpoly_poly_eq_hyp_2, val_fld_1100⟩ := ArtinGaloisNs2140.poly_eq_zero_of_log_prime_lem l hl hE.free (H.v a ρ) (H.real a ρ) (H.norm a ρ) a η s
  rw [← hj] at hK1 hK2
  have h_step_hyp_38906 : ∀ e, ArtinGaloisNs2140.matrixDetDef_42 hE.free e = j e := fun e => by rw [hj]; rfl
  simp only [h_step_hyp_38906] at hK2 h_mvpoly_poly_eq_hyp_2 val_fld_1100
  have matrix_linear_le_lem_796 : ArtinGaloisNs2140.artinGaloisDef_802 ((H.v a ρ).comap j) 1 (1 : (ArtinGaloisNs2140.coreArithmeticDef_2528 p)[X]) ≤
      H.v a ρ (Polynomial.eval₂RingHom j η 1) := by
    rw [← Polynomial.C_1, ArtinGaloisNs2140.poly_eq_lem_50]
    simp
  have key : ∀ e : ArtinGaloisNs2140.coreArithmeticDef_2528 p, H.v a ρ (δ' (j e) - j (ArtinGaloisNs2140.matrixDef_2 l a e)) ≤ H.v a ρ (p : F) * H.v a ρ (j e) := by
    intro e
    have h1 := hcomp (Polynomial.C e) 1 (by simp) (by rw [ArtinGaloisNs2140.poly_eq_lem_50]; simp) matrix_linear_le_lem_796
    simpa [ArtinGaloisNs2140.submoduleMatrixMatrixDef_2, hK1, hK2] using h1
  have hprime : H.v a ρ (δ' p - p) ≤ H.v a ρ (p : F) * H.v a ρ (p : F) := by
    have h1 := key (p : ArtinGaloisNs2140.coreArithmeticDef_2528 p)
    have h2 := hap.prime
    rw [Valuation.comap_apply, Valuation.comap_apply, map_sub, map_natCast] at h2
    rw [map_natCast] at h1
    calc H.v a ρ (δ' p - p) = H.v a ρ ((δ' p - j (ArtinGaloisNs2140.matrixDef_2 l a p)) + (j (ArtinGaloisNs2140.matrixDef_2 l a p) - p)) := by ring_nf
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ _ := max_le h1 h2
  have hc : ∀ t, H.v a ρ (δ' (algebraMap _ F t) - algebraMap _ F (t * l t)) ≤
      H.v a ρ (p : F) * H.v a ρ (algebraMap _ F t) := by
    intro t
    have h1 := key (algebraMap _ (ArtinGaloisNs2140.coreArithmeticDef_2528 p) t)
    have h2 := h_mvpoly_poly_eq_hyp_2 t
    have ht : j (algebraMap _ (ArtinGaloisNs2140.coreArithmeticDef_2528 p) t) = algebraMap _ F t := by
      rw [hj]; exact (ArtinGaloisNs2140.matrixDetDef_42 hE.free).commutes t
    rw [ht] at h1
    calc H.v a ρ (δ' (algebraMap _ F t) - algebraMap _ F (t * l t)) =
        H.v a ρ ((δ' (algebraMap _ F t) - j (ArtinGaloisNs2140.matrixDef_2 l a (algebraMap _ (ArtinGaloisNs2140.coreArithmeticDef_2528 p) t))) +
          (j (ArtinGaloisNs2140.matrixDef_2 l a (algebraMap _ (ArtinGaloisNs2140.coreArithmeticDef_2528 p) t)) - algebraMap _ F (t * l t))) := by ring_nf
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ _ := max_le h1 h2
  have h_step_hyp_21172 : H.v a ρ (δ' (z - algebraMap _ F a)) ≤ H.v a ρ (p : F) * H.v a ρ (z - algebraMap _ F a) := by
    have h1 := key (RatFunc.X - algebraMap _ (ArtinGaloisNs2140.coreArithmeticDef_2528 p) a)
    have h_eq_hyp_6500 : j (RatFunc.X - algebraMap _ (ArtinGaloisNs2140.coreArithmeticDef_2528 p) a) = z - algebraMap _ F a := by
      have hX : ArtinGaloisNs2140.matrixDetDef_42 hE.free RatFunc.X = z := by
        have := ArtinGaloisNs2140.artin_galois_eq_lem_6572 hE.free (Polynomial.X : (PadicAlgCl p)[X])
        rwa [RatFunc.algebraMap_X, aeval_X] at this
      rw [hj]
      show ArtinGaloisNs2140.matrixDetDef_42 hE.free (RatFunc.X - algebraMap _ (ArtinGaloisNs2140.coreArithmeticDef_2528 p) a) = _
      rw [map_sub, hX, AlgHom.commutes]
    rw [h_eq_hyp_6500, val_fld_1100, sub_zero] at h1
    exact h1
  exact ArtinGaloisNs2140.core_arithmetic_prop_of_exp_lem_8 l z hE.free a (H.v a ρ) (H.real a ρ) (H.norm a ρ) hl.2.2 δ' ⟨matrix_linear_le_lem_250, hmul, hprime⟩
    hc h_step_hyp_21172

end Arithmetic2.ArtinGaloisNs304
