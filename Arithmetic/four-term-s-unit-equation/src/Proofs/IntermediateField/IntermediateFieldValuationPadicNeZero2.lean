import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation34

noncomputable section

namespace aux_sym_5167.AuxNs899

open Classical aux_sym_5167.AuxNs3564 Polynomial IntermediateField Module

namespace AuxNs4629

def mk (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem aux_ne_zero_lem_324 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem aux_lem_581 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem aux_lem_19054 {x y : ℝ} {k j : ℤ} : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem aux_sym_10709 {γ : Γ} (h : γ ≠ 0) : γ = mk (aux_sym_6360 γ) (-aux_sym_9748 γ) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [mk, aux_sym_6360, aux_sym_9748]

theorem aux_decl_245 {p : ℕ} {F : Type} [Field F] (w : Valuation F Γ) (δ δ' : F → F)
    (h : aux_sym_49 p w δ') (hd : ∀ g, w (δ g - δ' g) ≤ w p * w g)
    (hp : w (δ p - p) ≤ w p * w p) : aux_sym_49 p w δ where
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

end AuxNs4629

namespace AuxNs4629

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem alg_hom_lem_109 (v : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (ht : t ≠ 0) : v (algebraMap _ F t) = mk (Real.log ‖t‖) 0 := by
  have h0 : v (algebraMap _ F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr ht
  rw [aux_sym_10709 h0, hn, hr, neg_zero]

theorem aux_sym_2040 (v : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap _ F t)) = Real.log ‖t‖) (x t : PadicAlgCl p)
    (h : ‖x‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖ * ‖t‖) :
    v (algebraMap _ F x) ≤ v (p : F) * v (algebraMap _ F t) := by
  by_cases hx : x = 0
  · simp [hx]
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ht : t ≠ 0 := by
    rintro rfl
    simp at h
    exact hx h
  have h_step_38071 : (p : F) = algebraMap _ F ((p : ℕ) : PadicAlgCl p) := (map_natCast _ p).symm
  rw [h_step_38071, alg_hom_lem_109 v hr hn hx, alg_hom_lem_109 v hr hn hp0, alg_hom_lem_109 v hr hn ht, aux_lem_581, aux_lem_19054]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle : Real.log ‖x‖ ≤ Real.log ‖((p : ℕ) : PadicAlgCl p)‖ + Real.log ‖t‖ := by
    rw [← Real.log_mul (norm_ne_zero_iff.mpr hp0) (norm_ne_zero_iff.mpr ht)]
    exact Real.log_le_log hxpos h
  rcases hle.lt_or_eq with hl | hl
  · exact Or.inl hl
  · exact Or.inr ⟨hl, le_rfl⟩

theorem aux_lem_14633 (l : PadicAlgCl p → PadicAlgCl p) (z : F)
    (hz : Transcendental (PadicAlgCl p) z) (a : PadicAlgCl p) (v : Valuation F Γ)
    (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap _ F t)) = Real.log ‖t‖)
    (hl : ‖l p - 1‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖) (δ' : F → F) (h : aux_sym_49 p v δ')
    (hc : ∀ t, v (δ' (algebraMap _ F t) - algebraMap _ F (t * l t)) ≤
      v (p : F) * v (algebraMap _ F t))
    (h_step_18726 : v (δ' (z - algebraMap _ F a)) ≤ v (p : F) * v (z - algebraMap _ F a)) :
    ∃ δ : F → F, aux_sym_49 p v δ ∧ δ (z - algebraMap _ F a) = 0 ∧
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
  have h_step_43703 : δ (z - algebraMap _ F a) = 0 := by
    simp [δ, hnot]
  refine ⟨δ, aux_decl_245 v δ δ' h ?_ ?_, h_step_43703, hcst⟩
  · intro g
    by_cases hg : ∃ t, algebraMap (PadicAlgCl p) F t = g
    · obtain ⟨t, rfl⟩ := hg
      rw [hcst, Valuation.map_sub_swap]
      exact hc t
    · by_cases hg2 : g = z - algebraMap _ F a
      · subst hg2
        rw [h_step_43703, zero_sub, Valuation.map_neg]
        exact h_step_18726
      · simp [δ, hg, hg2]
  · have h_step_38071 : (p : F) = algebraMap _ F ((p : ℕ) : PadicAlgCl p) := (map_natCast _ p).symm
    rw [h_step_38071, hcst, ← map_sub]
    rw [← h_step_38071]
    have := aux_sym_2040 v hr hn (((p : ℕ) : PadicAlgCl p) * l p - ((p : ℕ) : PadicAlgCl p))
      ((p : ℕ) : PadicAlgCl p) (by
        rw [← mul_sub_one, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hl (norm_nonneg _))
    rw [← h_step_38071] at this
    exact this

end AuxNs4629

namespace AuxNs4629

abbrev aux_sym_2706 (p : ℕ) [Fact p.Prime] := PadicAlgCl p

def ex {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (P : (aux_sym_2706 p)[X]) : (aux_sym_2706 p)[X] := P.comp (X + C a)

def aux_sym_10943 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (t : Bool) (s : ℝ) (k : ℤ) (P : (aux_sym_2706 p)[X]) : Γ :=
  (ex a P).support.sup fun n =>
    mk ((if t then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))

def primeNormDef_3 (p : ℕ) [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) : Prop :=
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : aux_sym_2706 p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : aux_sym_2706 p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : aux_sym_2706 p)‖

def primeSumDef_6 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (b : aux_sym_2706 p) (P : (aux_sym_2706 p)[X]) : (aux_sym_2706 p)[X] :=
  ((ex b P).sum fun n c => C (c * l c) * X ^ n).comp (X - C b)

theorem norm_le_of_prime_lem_41 {p : ℕ} [Fact p.Prime] (x y : aux_sym_2706 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem norm_sum_le_of_prime_lem_6 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → aux_sym_2706 p)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (norm_le_of_prime_lem_41 _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem eq_of_prime_lem_146 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (A B : (aux_sym_2706 p)[X]) :
    ex b (A + B) = ex b A + ex b B := by simp [ex, add_comp]

theorem eq_of_prime_lem_7 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (A B : (aux_sym_2706 p)[X]) :
    ex b (A - B) = ex b A - ex b B := by simp [ex, sub_comp]

theorem eq_of_prime_lem_102 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (A B : (aux_sym_2706 p)[X]) :
    ex b (A * B) = ex b A * ex b B := by simp [ex, mul_comp]

theorem coeff_eq_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (b : aux_sym_2706 p)
    (P : (aux_sym_2706 p)[X]) (n : ℕ) :
    (ex b (primeSumDef_6 l b P)).coeff n = (ex b P).coeff n * l ((ex b P).coeff n) := by
  have h1 : ex b (primeSumDef_6 l b P) = (ex b P).sum fun n c => C (c * l c) * X ^ n := by
    simp only [ex, primeSumDef_6, comp_assoc]
    simp
  rw [h1, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h]; simp

theorem eq_of_prime_lem_152 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (b c : aux_sym_2706 p) :
    primeSumDef_6 l b (C c) = C (c * l c) := by
  simp only [primeSumDef_6, ex, C_comp]
  rw [Polynomial.sum_C_index (by simp)]
  simp

theorem aux_le_lem_3252 {x y : ℝ} (k : ℤ) (h : x ≤ y) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem aux_eq_lem_3669 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem norm_log_eq_of_prime_lem_9 {p : ℕ} [Fact p.Prime] (b c : aux_sym_2706 p) (s : ℝ) (k : ℤ) (hc : c ≠ 0) :
    aux_sym_10943 b true s k (C c) = mk (Real.log ‖c‖) 0 := by
  simp [aux_sym_10943, ex, C_comp, Polynomial.support_C hc]

theorem norm_log_le_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) (k : ℤ) (P : (aux_sym_2706 p)[X])
    (n : ℕ) (hn : (ex b P).coeff n ≠ 0) :
    mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ aux_sym_10943 b true s k P := by
  unfold aux_sym_10943
  exact Finset.le_sup (f := fun n =>
    mk ((if true then Real.log ‖(ex b P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ)))
    (Polynomial.mem_support_iff.mpr hn)

theorem le_of_prime_norm_lem_3 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) (k : ℤ) (P : (aux_sym_2706 p)[X])
    (T : Γ) (h : ∀ n, (ex b P).coeff n ≠ 0 →
      mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ T) :
    aux_sym_10943 b true s k P ≤ T := by
  unfold aux_sym_10943
  refine Finset.sup_le fun n hn => ?_
  simpa using h n (Polynomial.mem_support_iff.mp hn)

theorem norm_log_le_of_prime_lem_11 {p : ℕ} [Fact p.Prime] (s : ℝ) (k : ℤ) (n : ℕ) (e a : aux_sym_2706 p)
    (he : e ≠ 0) (ha : a ≠ 0) (h : ‖e‖ ≤ ‖(p : aux_sym_2706 p)‖ * ‖a‖) :
    mk (Real.log ‖e‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤
      mk (Real.log ‖(p : aux_sym_2706 p)‖) 0 * mk (Real.log ‖a‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  have hp : (p : aux_sym_2706 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [aux_eq_lem_3669, zero_add]
  apply aux_le_lem_3252
  have := Real.log_le_log (norm_pos_iff.mpr he) h
  rw [Real.log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr ha)] at this
  linarith

theorem aux_lem_23658 {p : ℕ} [Fact p.Prime] {e a : aux_sym_2706 p} {c : ℝ} (he : e ≠ 0)
    (h : ‖e‖ ≤ c * ‖a‖) : a ≠ 0 := by
  rintro rfl
  rw [norm_zero, mul_zero] at h
  exact he (norm_le_zero_iff.mp h)

theorem norm_sum_le_of_prime_lem_8 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) {ι : Type*}
    (s : Finset ι) (f : ι → aux_sym_2706 p) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : aux_sym_2706 p)‖ * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mul_nonneg (norm_nonneg _) hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hl.2.1 (f a) (∑ i ∈ s, f i)
    have h2 := ih fun i hi => h i (by simp [hi])
    have h3 : ‖∑ i ∈ s, f i‖ ≤ r := norm_sum_le_of_prime_lem_6 s f r hr fun i hi => h i (by simp [hi])
    have h4 : ‖f a‖ ≤ r := h a (by simp)
    have e : (f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) -
        (f a * l (f a) + ∑ i ∈ s, f i * l (f i)) =
        ((f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) - f a * l (f a) -
          (∑ i ∈ s, f i) * l (∑ i ∈ s, f i)) +
        ((∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)) := by ring
    rw [e]
    refine (norm_le_of_prime_lem_41 _ _).trans (max_le (h1.trans ?_) h2)
    exact mul_le_mul_of_nonneg_left (max_le h4 h3) (norm_nonneg _)

theorem norm_log_le_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p)
    (s : ℝ) (k : ℤ) (A B : (aux_sym_2706 p)[X]) :
    aux_sym_10943 b true s k (primeSumDef_6 l b (A + B) - primeSumDef_6 l b A - primeSumDef_6 l b B) ≤
      mk (Real.log ‖(p : aux_sym_2706 p)‖) 0 * max (aux_sym_10943 b true s k A) (aux_sym_10943 b true s k B) := by
  refine le_of_prime_norm_lem_3 b s k _ _ fun n hn => ?_
  have hc : (ex b (primeSumDef_6 l b (A + B) - primeSumDef_6 l b A - primeSumDef_6 l b B)).coeff n =
      ((ex b A).coeff n + (ex b B).coeff n) * l ((ex b A).coeff n + (ex b B).coeff n) -
        (ex b A).coeff n * l ((ex b A).coeff n) - (ex b B).coeff n * l ((ex b B).coeff n) := by
    simp only [eq_of_prime_lem_7, coeff_sub, coeff_eq_of_prime_lem_6, eq_of_prime_lem_146, coeff_add]
  rw [hc] at hn ⊢
  have hb := hl.2.1 ((ex b A).coeff n) ((ex b B).coeff n)
  rcases le_total ‖(ex b A).coeff n‖ ‖(ex b B).coeff n‖ with h | h
  · rw [max_eq_right h] at hb
    have hB : (ex b B).coeff n ≠ 0 := aux_lem_23658 hn hb
    refine (norm_log_le_of_prime_lem_11 s k n _ _ hn hB hb).trans ?_
    exact mul_le_mul_right ((norm_log_le_of_prime_lem_3 b s k B n hB).trans (le_max_right _ _)) _
  · rw [max_eq_left h] at hb
    have hA : (ex b A).coeff n ≠ 0 := aux_lem_23658 hn hb
    refine (norm_log_le_of_prime_lem_11 s k n _ _ hn hA hb).trans ?_
    exact mul_le_mul_right ((norm_log_le_of_prime_lem_3 b s k A n hA).trans (le_max_left _ _)) _

theorem norm_finset_le_of_prime_lem {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l)
    (a h : ℕ → aux_sym_2706 p) (n : ℕ) :
    ∃ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖(∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2) *
          l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2)
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * (h y.2 * l (h y.2))
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * l (a y.1) * h y.2‖ ≤
        ‖(p : aux_sym_2706 p)‖ * ‖a x.1 * h x.2‖ := by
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
  refine (norm_le_of_prime_lem_41 _ _).trans (max_le ?_ ?_)
  · exact norm_sum_le_of_prime_lem_8 l hl S (fun y => a y.1 * h y.2) _ hr hmax
  · refine norm_sum_le_of_prime_lem_6 S _ _ (mul_nonneg (norm_nonneg _) hr) fun y hy => ?_
    by_cases h0 : a y.1 = 0
    · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    by_cases h1 : h y.2 = 0
    · simp only [h1, mul_zero, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hl.1 _ _ h0 h1) (hmax y hy) (norm_nonneg _) (norm_nonneg _)

theorem norm_log_le_of_prime_lem_12 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p)
    (s : ℝ) (k : ℤ) (A H : (aux_sym_2706 p)[X]) :
    aux_sym_10943 b true s k (primeSumDef_6 l b (A * H) - A * primeSumDef_6 l b H - primeSumDef_6 l b A * H) ≤
      mk (Real.log ‖(p : aux_sym_2706 p)‖) 0 * (aux_sym_10943 b true s k A * aux_sym_10943 b true s k H) := by
  refine le_of_prime_norm_lem_3 b s k _ _ fun n hn => ?_
  have hc : (ex b (primeSumDef_6 l b (A * H) - A * primeSumDef_6 l b H - primeSumDef_6 l b A * H)).coeff n =
      (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2) *
        l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2)
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 *
          ((ex b H).coeff y.2 * l ((ex b H).coeff y.2))
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * l ((ex b A).coeff y.1) *
          (ex b H).coeff y.2 := by
    simp only [eq_of_prime_lem_7, coeff_sub, coeff_eq_of_prime_lem_6, eq_of_prime_lem_102, coeff_mul]
  rw [hc] at hn ⊢
  obtain ⟨x, hx, hb⟩ := norm_finset_le_of_prime_lem l hl (fun i => (ex b A).coeff i)
    (fun i => (ex b H).coeff i) n
  have h_step_10372 : (ex b A).coeff x.1 * (ex b H).coeff x.2 ≠ 0 := aux_lem_23658 hn hb
  have hA : (ex b A).coeff x.1 ≠ 0 := left_ne_zero_of_mul h_step_10372
  have hH : (ex b H).coeff x.2 ≠ 0 := right_ne_zero_of_mul h_step_10372
  refine (norm_log_le_of_prime_lem_11 s k n _ _ hn h_step_10372 hb).trans ?_
  refine mul_le_mul_right ?_ _
  have hn' : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have e : mk (Real.log ‖(ex b A).coeff x.1 * (ex b H).coeff x.2‖ + (n : ℝ) * s) (k * (n : ℤ)) =
      mk (Real.log ‖(ex b A).coeff x.1‖ + (x.1 : ℝ) * s) (k * (x.1 : ℤ)) *
        mk (Real.log ‖(ex b H).coeff x.2‖ + (x.2 : ℝ) * s) (k * (x.2 : ℤ)) := by
    rw [aux_eq_lem_3669, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hA)
      (norm_ne_zero_iff.mpr hH), ← hn']
    push_cast
    congr 1 <;> ring
  rw [e]
  exact mul_le_mul' (norm_log_le_of_prime_lem_3 b s k A _ hA) (norm_log_le_of_prime_lem_3 b s k H _ hH)

end AuxNs4629

namespace AuxNs4629

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem aeval_lem_30 {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AuxStruct28 D z c) {a ρ : PadicAlgCl p} (hA : aux_sym_7570 c a ρ) (P : (PadicAlgCl p)[X]) :
    H.v a ρ (aeval z P) = aux_sym_10943 a true (Real.log ‖ρ‖) 0 P := by
  have hρ : ρ ≠ 0 := hA.2.1
  have h_step_5537 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ
  set x := (z - algebraMap _ F a) / algebraMap _ F ρ with hx
  have hz : algebraMap _ F ρ * x + algebraMap _ F a = z := by
    rw [hx, mul_div_cancel₀ _ h_step_5537]; ring
  have e : aeval z P = aeval x ((ex a P).comp (C ρ * X)) := by
    rw [aeval_comp, ex, aeval_comp]
    simp [hz]
  rw [e, H.aux_sym_3533 a ρ hA]
  have hsupp : ((ex a P).comp (C ρ * X)).support = (ex a P).support := by
    ext n
    simp only [Polynomial.mem_support_iff, comp_C_mul_X_coeff, ne_eq, mul_eq_zero, not_or]
    exact ⟨fun h => h.1, fun h => ⟨h, pow_ne_zero _ hρ⟩⟩
  unfold aux_sym_10943
  rw [hsupp]
  refine Finset.sup_congr rfl fun n hn => ?_
  have hc : (ex a P).coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
  rw [comp_C_mul_X_coeff, alg_hom_lem_109 (H.v a ρ) (H.real a ρ) (H.norm a ρ)
    (mul_ne_zero hc (pow_ne_zero _ hρ)), norm_mul, norm_pow,
    Real.log_mul (norm_ne_zero_iff.mpr hc) (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ)),
    Real.log_pow]
  simp

theorem norm_log_eq_of_derivation_lem {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AuxStruct28 D z c) (a ρ : PadicAlgCl p) :
    H.v a ρ (p : F) = mk (Real.log ‖((p : ℕ) : PadicAlgCl p)‖) 0 := by
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← map_natCast (algebraMap (PadicAlgCl p) F) p, alg_hom_lem_109 _ (H.real a ρ) (H.norm a ρ) hp0]

def aux_sym_9322 (l : PadicAlgCl p → PadicAlgCl p) (a : PadicAlgCl p) (z : F) (P : (PadicAlgCl p)[X]) : F :=
  aeval z (primeSumDef_6 l a P)

theorem aeval_le_of_derivation_lem_2 {l : PadicAlgCl p → PadicAlgCl p} (hl : normDef_18 p l)
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AuxStruct28 D z c) {a ρ : PadicAlgCl p} (hA : aux_sym_7570 c a ρ) (A B : (PadicAlgCl p)[X]) :
    H.v a ρ (aux_sym_9322 l a z (A + B) - aux_sym_9322 l a z A - aux_sym_9322 l a z B) ≤
      H.v a ρ (p : F) * max (H.v a ρ (aeval z A)) (H.v a ρ (aeval z B)) := by
  have e : aux_sym_9322 l a z (A + B) - aux_sym_9322 l a z A - aux_sym_9322 l a z B =
      aeval z (primeSumDef_6 l a (A + B) - primeSumDef_6 l a A - primeSumDef_6 l a B) := by
    simp [aux_sym_9322, map_sub]
  rw [e, aeval_lem_30 H hA, aeval_lem_30 H hA, aeval_lem_30 H hA, norm_log_eq_of_derivation_lem H a ρ]
  exact norm_log_le_of_prime_lem_4 l hl a _ 0 A B

theorem aeval_le_of_derivation_lem {l : PadicAlgCl p → PadicAlgCl p} (hl : normDef_18 p l)
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AuxStruct28 D z c) {a ρ : PadicAlgCl p} (hA : aux_sym_7570 c a ρ) (A B : (PadicAlgCl p)[X]) :
    H.v a ρ (aux_sym_9322 l a z (A * B) - aeval z A * aux_sym_9322 l a z B - aux_sym_9322 l a z A * aeval z B) ≤
      H.v a ρ (p : F) * (H.v a ρ (aeval z A) * H.v a ρ (aeval z B)) := by
  have e : aux_sym_9322 l a z (A * B) - aeval z A * aux_sym_9322 l a z B - aux_sym_9322 l a z A * aeval z B =
      aeval z (primeSumDef_6 l a (A * B) - A * primeSumDef_6 l a B - primeSumDef_6 l a A * B) := by
    simp [aux_sym_9322, map_sub, map_mul]
  rw [e, aeval_lem_30 H hA, aeval_lem_30 H hA, aeval_lem_30 H hA, norm_log_eq_of_derivation_lem H a ρ]
  exact norm_log_le_of_prime_lem_12 l hl a _ 0 A B

theorem alg_hom_eq_lem_65 (l : PadicAlgCl p → PadicAlgCl p) (a t : PadicAlgCl p) (z : F) :
    aux_sym_9322 l a z (C t) = algebraMap _ F (t * l t) := by
  simp [aux_sym_9322, eq_of_prime_lem_152]

end AuxNs4629

namespace AuxNs4629

abbrev aux_sym_9571 (p : ℕ) [Fact p.Prime] := RatFunc (PadicAlgCl p)

theorem norm_log_eq_of_valuation_lem {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) (k : ℤ) (w : Valuation (aux_sym_9571 p) Γ)
    (hw : ∀ P, w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) = aux_sym_10943 b true s k P) :
    w (p : aux_sym_9571 p) = mk (Real.log ‖(p : aux_sym_2706 p)‖) 0 := by
  have hp : (p : aux_sym_2706 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : aux_sym_9571 p) = algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (C (p : aux_sym_2706 p)) := by simp
  rw [e, hw, norm_log_eq_of_prime_lem_9 b _ s k hp]


def aux_decl_102 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (b : aux_sym_2706 p) (g : aux_sym_9571 p) : aux_sym_9571 p :=
  (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b g.num) -
    algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b g.denom)) /
    algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom ^ 2

def algHomPrimeDef_10 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (b : aux_sym_2706 p) (A B : (aux_sym_2706 p)[X]) : aux_sym_9571 p :=
  (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) B * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b A) -
    algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) A * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b B)) /
    algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) B ^ 2

theorem eq_of_prime_lem_153 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (b : aux_sym_2706 p) (g : aux_sym_9571 p) :
    aux_decl_102 l b g = algHomPrimeDef_10 l b g.num g.denom := rfl

theorem aux_lem_15216 {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t y z : F)
    (h : v e ≤ c * v t) (hz : t / y = z) : v (e / y) ≤ c * v z := by
  rw [← hz, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_left h _


theorem aux_lem_10186 {F : Type*} [Field F] (x y h aux_sym_3501 aux_sym_8322 aux_sym_1602 h_step_43785 h_step_1172 : F) (hy : y ≠ 0)
    (hh : h ≠ 0) :
    (y * h * h_step_43785 - x * h * h_step_1172) / (y * h) ^ 2 - (y * aux_sym_3501 - x * aux_sym_8322) / y ^ 2 =
      (h_step_43785 - x * aux_sym_1602 - aux_sym_3501 * h) / (y * h) - x * (h_step_1172 - y * aux_sym_1602 - aux_sym_8322 * h) / (y * (y * h)) := by
  field_simp
  ring

theorem alg_hom_le_of_valuation_prime_lem_3 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p) (s : ℝ)
    (k : ℤ) (w : Valuation (aux_sym_9571 p) Γ)
    (hw : ∀ P, w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) = aux_sym_10943 b true s k P)
    (X Y H : (aux_sym_2706 p)[X]) (hY : Y ≠ 0) (hH : H ≠ 0) :
    w (algHomPrimeDef_10 l b (X * H) (Y * H) - algHomPrimeDef_10 l b X Y) ≤
      w (p : aux_sym_9571 p) *
        w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) X / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) Y) := by
  have hY' : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) Y ≠ 0 := by simpa using hY
  have h_step_47210 : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) H ≠ 0 := by simpa using hH
  have hm := norm_log_le_of_prime_lem_12 l hl b s k
  simp only [← hw, map_sub, map_mul] at hm
  unfold algHomPrimeDef_10
  rw [map_mul, map_mul, aux_lem_10186 _ _ _ _ _ _ _ _ hY' h_step_47210]
  refine Valuation.map_sub_le _ ?_ ?_
  · refine aux_lem_15216 _ _ _ (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) X * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) H)
      _ _ ?_ (by field_simp)
    rw [norm_log_eq_of_valuation_lem b s k w hw, map_mul]
    exact hm X H
  · refine aux_lem_15216 _ _ _ (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) X *
      (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) Y * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) H)) _ _ ?_ (by field_simp)
    rw [norm_log_eq_of_valuation_lem b s k w hw, map_mul, map_mul]
    calc _ ≤ w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) X) * (mk (Real.log ‖(p : aux_sym_2706 p)‖) 0 *
          (w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) Y) *
            w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) H))) := mul_le_mul_right (hm Y H) _
      _ = _ := by rw [map_mul]; exact mul_left_comm _ _ _

theorem le_of_valuation_lem_443 {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t1 t2 y aux_sym_7014 aux_sym_619 : F)
    (h : v e ≤ c * max (v t1) (v t2)) (h1 : t1 / y = aux_sym_7014) (h2 : t2 / y = aux_sym_619) :
    v (e / y) ≤ c * max (v aux_sym_7014) (v aux_sym_619) := by
  rcases le_total (v t1) (v t2) with h' | h'
  · rw [max_eq_right h'] at h
    exact (aux_lem_15216 v c e t2 y aux_sym_619 h h2).trans (mul_le_mul_right (le_max_right _ _) _)
  · rw [max_eq_left h'] at h
    exact (aux_lem_15216 v c e t1 y aux_sym_7014 h h1).trans (mul_le_mul_right (le_max_left _ _) _)

theorem alg_hom_le_of_valuation_prime_lem_11 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p) (s : ℝ)
    (k : ℤ) (w : Valuation (aux_sym_9571 p) Γ)
    (hw : ∀ P, w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) = aux_sym_10943 b true s k P) (A B : (aux_sym_2706 p)[X]) (hB : B ≠ 0) :
    w (algHomPrimeDef_10 l b A B -
        aux_decl_102 l b (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) A / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) B)) ≤
      w (p : aux_sym_9571 p) *
        w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) A / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) B) := by
  have hM := RatFunc.denom_ne_zero (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) A / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) B)
  have hB' : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) B ≠ 0 := by simpa using hB
  have h_step_22190 := RatFunc.num_div_denom
    (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) A / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) B)
  set g := algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) A / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) B with hg
  have hM' : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom ≠ 0 := by simpa using hM
  have h_step_9400 : A * g.denom = g.num * B := by
    apply IsFractionRing.injective (aux_sym_2706 p)[X] (aux_sym_9571 p)
    rw [map_mul, map_mul]
    rw [hg, div_eq_div_iff hM' hB'] at h_step_22190
    exact h_step_22190.symm
  have e : algHomPrimeDef_10 l b A B - aux_decl_102 l b g =
      -(algHomPrimeDef_10 l b (A * g.denom) (B * g.denom) - algHomPrimeDef_10 l b A B) +
        (algHomPrimeDef_10 l b (g.num * B) (g.denom * B) - algHomPrimeDef_10 l b g.num g.denom) := by
    rw [eq_of_prime_lem_153, h_step_9400, mul_comm B g.denom]
    ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact alg_hom_le_of_valuation_prime_lem_3 l hl b s k w hw A B g.denom hB hM
  · have := alg_hom_le_of_valuation_prime_lem_3 l hl b s k w hw g.num g.denom B hM hB
    rwa [h_step_22190] at this

theorem aux_lem_28493 {F : Type*} [Field F] (a aux_sym_1749 c e aux_sym_572 aux_sym_3338 aux_sym_7769 de aux_sym_3244 h_step_28988 h_step_53917 h_step_1197 : F)
    (hb : aux_sym_1749 ≠ 0) (he : e ≠ 0) :
    ((aux_sym_1749 * e) * aux_sym_3244 - (a * e + c * aux_sym_1749) * h_step_1197) / (aux_sym_1749 * e) ^ 2 - (aux_sym_1749 * aux_sym_572 - a * aux_sym_3338) / aux_sym_1749 ^ 2 -
        (e * aux_sym_7769 - c * de) / e ^ 2 =
      (aux_sym_3244 - h_step_28988 - h_step_53917) / (aux_sym_1749 * e) + (h_step_28988 - a * de - aux_sym_572 * e) / (aux_sym_1749 * e) +
        (h_step_53917 - c * aux_sym_3338 - aux_sym_7769 * aux_sym_1749) / (aux_sym_1749 * e) -
        (a * e + c * aux_sym_1749) * (h_step_1197 - aux_sym_1749 * de - aux_sym_3338 * e) / ((aux_sym_1749 * e) * (aux_sym_1749 * e)) := by
  field_simp
  ring

theorem aux_lem_16426 {F : Type*} [Field F] (a aux_sym_1749 c e aux_sym_572 aux_sym_3338 aux_sym_7769 de h_step_29207 h_step_1197 : F)
    (hb : aux_sym_1749 ≠ 0) (he : e ≠ 0) :
    ((aux_sym_1749 * e) * h_step_29207 - (a * c) * h_step_1197) / (aux_sym_1749 * e) ^ 2 - a / aux_sym_1749 * ((e * aux_sym_7769 - c * de) / e ^ 2) -
        c / e * ((aux_sym_1749 * aux_sym_572 - a * aux_sym_3338) / aux_sym_1749 ^ 2) =
      (h_step_29207 - a * aux_sym_7769 - aux_sym_572 * c) / (aux_sym_1749 * e) -
        (a * c) * (h_step_1197 - aux_sym_1749 * de - aux_sym_3338 * e) / ((aux_sym_1749 * e) * (aux_sym_1749 * e)) := by
  field_simp
  ring

theorem alg_hom_le_of_valuation_prime_lem {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p)
    (s : ℝ) (k : ℤ) (w : Valuation (aux_sym_9571 p) Γ)
    (hw : ∀ P, w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) = aux_sym_10943 b true s k P) (x : aux_sym_9571 p) (X H : (aux_sym_2706 p)[X]) :
    w (x * (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b (X * H)) -
        algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) X * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b H) -
        algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b X) * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) H)) ≤
      w (p : aux_sym_9571 p) *
        w (x * (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) X * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) H)) := by
  have hm := norm_log_le_of_prime_lem_12 l hl b s k X H
  simp only [← hw, map_sub, map_mul] at hm
  rw [norm_log_eq_of_valuation_lem b s k w hw, map_mul, map_mul]
  calc _ ≤ w x * (mk (Real.log ‖(p : aux_sym_2706 p)‖) 0 *
        (w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) X) *
          w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) H))) := mul_le_mul_right hm _
    _ = _ := by
      rw [Valuation.map_mul (w) (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) X)]
      exact mul_left_comm _ _ _

theorem alg_hom_le_of_valuation_prime_lem_8 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p)
    (s : ℝ) (k : ℤ) (w : Valuation (aux_sym_9571 p) Γ)
    (hw : ∀ P, w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) = aux_sym_10943 b true s k P) (X H : (aux_sym_2706 p)[X]) :
    w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b (X + H)) -
        algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b X) - algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b H)) ≤
      w (p : aux_sym_9571 p) * max (w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) X))
        (w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) H)) := by
  have ha := norm_log_le_of_prime_lem_4 l hl b s k X H
  simp only [← hw, map_sub] at ha
  rwa [norm_log_eq_of_valuation_lem b s k w hw]

theorem le_of_valuation_alg_hom_lem_16 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p)
    (s : ℝ) (k : ℤ) (w : Valuation (aux_sym_9571 p) Γ)
    (hw : ∀ P, w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) = aux_sym_10943 b true s k P) (g h : aux_sym_9571 p) :
    w (aux_decl_102 l b (g + h) - aux_decl_102 l b g - aux_decl_102 l b h) ≤
      w (p : aux_sym_9571 p) * max (w g) (w h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom ≠ 0 := by simpa using hB
  have h_step_42058 : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.denom ≠ 0 := by simpa using hE
  have hsum : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (g.num * h.denom + h.num * g.denom) /
      algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (g.denom * h.denom) = g + h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_add, map_mul]; field_simp
  have hR := alg_hom_le_of_valuation_prime_lem_11 l hl b s k w hw (g.num * h.denom + h.num * g.denom) (g.denom * h.denom)
    (mul_ne_zero hB hE)
  rw [hsum] at hR
  have e : aux_decl_102 l b (g + h) - aux_decl_102 l b g - aux_decl_102 l b h =
      -(algHomPrimeDef_10 l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) - aux_decl_102 l b (g + h)) +
        (algHomPrimeDef_10 l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) -
          algHomPrimeDef_10 l b g.num g.denom - algHomPrimeDef_10 l b h.num h.denom) := by
    rw [eq_of_prime_lem_153 l b g, eq_of_prime_lem_153 l b h]; ring
  rw [e]
  have hmax : w (g + h) ≤ max (w g) (w h) :=
    Valuation.map_add _ _ _
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR.trans (mul_le_mul_right hmax _)
  simp only [algHomPrimeDef_10]
  rw [map_mul (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)) g.denom h.denom,
    map_add (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)) (g.num * h.denom) (h.num * g.denom),
    map_mul (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)) g.num h.denom,
    map_mul (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)) h.num g.denom,
    aux_lem_28493 _ _ _ _ _ _ _ _ _ (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b (g.num * h.denom)))
      (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b (h.num * g.denom))) _ hB' h_step_42058]
  have h_step_52450 : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.denom /
      (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.denom) = g := by
    conv_rhs => rw [← hg]
    field_simp
  have h_step_20032 : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.num * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom /
      (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.denom) = h := by
    conv_rhs => rw [← hh]
    field_simp
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · have ha := alg_hom_le_of_valuation_prime_lem_8 l hl b s k w hw (g.num * h.denom) (h.num * g.denom)
    rw [map_mul (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)) g.num h.denom,
      map_mul (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)) h.num g.denom] at ha
    exact le_of_valuation_lem_443 _ _ _ _ _ _ _ _ ha h_step_52450 h_step_20032
  · have hm := alg_hom_le_of_valuation_prime_lem l hl b s k w hw 1 g.num h.denom
    rw [one_mul, one_mul] at hm
    exact (aux_lem_15216 _ _ _ _ _ _ hm h_step_52450).trans (mul_le_mul_right (le_max_left _ _) _)
  · have hm := alg_hom_le_of_valuation_prime_lem l hl b s k w hw 1 h.num g.denom
    rw [one_mul, one_mul] at hm
    exact (aux_lem_15216 _ _ _ _ _ _ hm h_step_20032).trans (mul_le_mul_right (le_max_right _ _) _)
  · have hm := alg_hom_le_of_valuation_prime_lem l hl b s k w hw
      (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.denom +
        algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.num * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom) g.denom h.denom
    refine (aux_lem_15216 _ _ _ _ _ (g + h) hm ?_).trans (mul_le_mul_right hmax _)
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem le_of_valuation_alg_hom_lem_4 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p)
    (s : ℝ) (k : ℤ) (w : Valuation (aux_sym_9571 p) Γ)
    (hw : ∀ P, w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) = aux_sym_10943 b true s k P) (g h : aux_sym_9571 p) :
    w (aux_decl_102 l b (g * h) - g * aux_decl_102 l b h - h * aux_decl_102 l b g) ≤
      w (p : aux_sym_9571 p) * (w g * w h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom ≠ 0 := by simpa using hB
  have h_step_42058 : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.denom ≠ 0 := by simpa using hE
  have aux_sym_8200 : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (g.num * h.num) /
      algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (g.denom * h.denom) = g * h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_mul]; field_simp
  have hR := alg_hom_le_of_valuation_prime_lem_11 l hl b s k w hw (g.num * h.num) (g.denom * h.denom) (mul_ne_zero hB hE)
  rw [aux_sym_8200] at hR
  rw [← Valuation.map_mul (w) g h]
  have e : aux_decl_102 l b (g * h) - g * aux_decl_102 l b h - h * aux_decl_102 l b g =
      -(algHomPrimeDef_10 l b (g.num * h.num) (g.denom * h.denom) - aux_decl_102 l b (g * h)) +
        (algHomPrimeDef_10 l b (g.num * h.num) (g.denom * h.denom) -
          algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom *
            algHomPrimeDef_10 l b h.num h.denom -
          algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.num / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.denom *
            algHomPrimeDef_10 l b g.num g.denom) := by
    rw [hg, hh, eq_of_prime_lem_153 l b g, eq_of_prime_lem_153 l b h]; ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR
  simp only [algHomPrimeDef_10]
  rw [map_mul (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)) g.denom h.denom,
    map_mul (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)) g.num h.num,
    aux_lem_16426 _ _ _ _ _ _ _ _ _ _ hB' h_step_42058]
  refine Valuation.map_sub_le _ ?_ ?_
  · have hm := alg_hom_le_of_valuation_prime_lem l hl b s k w hw 1 g.num h.num
    rw [one_mul, one_mul] at hm
    refine aux_lem_15216 _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp
  · have hm := alg_hom_le_of_valuation_prime_lem l hl b s k w hw
      (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.num) g.denom h.denom
    refine aux_lem_15216 _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem le_of_valuation_alg_hom_lem_8 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p)
    (s : ℝ) (k : ℤ) (w : Valuation (aux_sym_9571 p) Γ)
    (hw : ∀ P, w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) = aux_sym_10943 b true s k P) :
    w (aux_decl_102 l b (p : aux_sym_9571 p) - p) ≤
      w (p : aux_sym_9571 p) * w (p : aux_sym_9571 p) := by
  have hp0 : (p : aux_sym_2706 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (C (p : aux_sym_2706 p)) / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) 1 =
      (p : aux_sym_9571 p) := by simp
  have hR := alg_hom_le_of_valuation_prime_lem_11 l hl b s k w hw (C (p : aux_sym_2706 p)) 1 one_ne_zero
  rw [hp] at hR
  have hQ : algHomPrimeDef_10 l b (C (p : aux_sym_2706 p)) 1 - (p : aux_sym_9571 p) =
      algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (C ((p : aux_sym_2706 p) * (l p - 1 - l 1))) := by
    unfold algHomPrimeDef_10
    rw [← C_1, eq_of_prime_lem_152, eq_of_prime_lem_152]
    simp only [map_one, one_mul, one_pow, div_one, mul_sub, mul_one, map_sub, map_mul]
    simp
    ring
  have e : aux_decl_102 l b (p : aux_sym_9571 p) - p =
      -(algHomPrimeDef_10 l b (C (p : aux_sym_2706 p)) 1 - aux_decl_102 l b (p : aux_sym_9571 p)) +
        (algHomPrimeDef_10 l b (C (p : aux_sym_2706 p)) 1 - p) := by ring
  rw [e]
  refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact hR) ?_
  rw [hQ, hw, norm_log_eq_of_valuation_lem b s k w hw]
  have h1 : ‖l 1‖ ≤ ‖(p : aux_sym_2706 p)‖ := by
    have := hl.1 1 1 one_ne_zero one_ne_zero
    rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
  have h2 : ‖l p - 1 - l 1‖ ≤ ‖(p : aux_sym_2706 p)‖ := by
    rw [sub_eq_add_neg (l p - 1)]
    exact (norm_le_of_prime_lem_41 _ _).trans (max_le hl.2.2 (by rwa [norm_neg]))
  by_cases he : (p : aux_sym_2706 p) * (l p - 1 - l 1) = 0
  · rw [he, C_0]
    simp [aux_sym_10943, ex]
  rw [norm_log_eq_of_prime_lem_9 b _ s k he]
  have hb : ‖(p : aux_sym_2706 p) * (l p - 1 - l 1)‖ ≤ ‖(p : aux_sym_2706 p)‖ * ‖(p : aux_sym_2706 p)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  simpa using norm_log_le_of_prime_lem_11 s k 0 _ _ he hp0 hb

theorem of_valuation_alg_hom_lem_6 (p : ℕ) [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p) (s : ℝ)
    (k : ℤ) (w : Valuation (aux_sym_9571 p) Γ)
    (hw : ∀ P, w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) = aux_sym_10943 b true s k P) : aux_sym_49 p (w) (aux_decl_102 l b) :=
  ⟨le_of_valuation_alg_hom_lem_16 l hl b s k w hw, le_of_valuation_alg_hom_lem_4 l hl b s k w hw, le_of_valuation_alg_hom_lem_8 l hl b s k w hw⟩


end AuxNs4629

namespace AuxNs4629

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem submonoid_comap_le_lem {z : F} (hz : Transcendental (PadicAlgCl p) z) :
    nonZeroDivisors (PadicAlgCl p)[X] ≤
      Submonoid.comap (aeval (R := PadicAlgCl p) z) (nonZeroDivisors F) := by
  intro P hP
  have hP0 : P ≠ 0 := nonZeroDivisors.ne_zero hP
  refine mem_nonZeroDivisors_of_ne_zero ?_
  intro h0
  exact hP0 (transcendental_iff.mp hz P h0)

def aux_sym_4731 {z : F} (hz : Transcendental (PadicAlgCl p) z) : aux_sym_9571 p →ₐ[PadicAlgCl p] F :=
  RatFunc.liftAlgHom (aeval z) (submonoid_comap_le_lem hz)

theorem alg_hom_aeval_eq_lem_11 {z : F} (hz : Transcendental (PadicAlgCl p) z) (P : (PadicAlgCl p)[X]) :
    aux_sym_4731 hz (algebraMap (PadicAlgCl p)[X] (aux_sym_9571 p) P) = aeval z P := by
  have := RatFunc.liftAlgHom_apply_div (aeval z) (submonoid_comap_le_lem hz) P 1
  simpa [aux_sym_4731] using this

theorem comap_of_derivation_lem {l : PadicAlgCl p → PadicAlgCl p} (hl : normDef_18 p l)
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AuxStruct28 D z c) (hz : Transcendental (PadicAlgCl p) z) {a ρ : PadicAlgCl p}
    (hA : aux_sym_7570 c a ρ) :
    aux_sym_49 p ((H.v a ρ).comap (aux_sym_4731 hz).toRingHom) (aux_decl_102 l a) :=
  of_valuation_alg_hom_lem_6 p l hl a (Real.log ‖ρ‖) 0 _ (fun P => by
    rw [Valuation.comap_apply]
    exact (congrArg (H.v a ρ) (alg_hom_aeval_eq_lem_11 hz P)).trans (aeval_lem_30 H hA P))

end AuxNs4629

namespace AuxNs4629

theorem aux_lt_lem_55 {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    {a b c d : Γ₀} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) :
    a * c < b * d :=
  (mul_le_mul' le_rfl h2).trans_lt (mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hd))


def valuationPolyCoeffDef_2 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) : Γ₀ :=
  P.support.sup fun n => φ (P.coeff n) * g ^ n

theorem coeff_le_of_valuation_poly_lem {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) (n : ℕ) :
    φ (P.coeff n) * g ^ n ≤ valuationPolyCoeffDef_2 φ g P := by
  by_cases hn : n ∈ P.support
  · exact Finset.le_sup (f := fun n => φ (P.coeff n) * g ^ n) hn
  · rw [Polynomial.notMem_support_iff.1 hn, φ.map_zero, zero_mul]
    exact zero_le

theorem ne_zero_of_valuation_poly_lem {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    {P : R[X]} (hP : P ≠ 0) : valuationPolyCoeffDef_2 φ g P ≠ 0 := by
  intro h
  have h1 := coeff_le_of_valuation_poly_lem φ g P P.natDegree
  rw [h, le_zero_iff, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact Polynomial.leadingCoeff_ne_zero.2 hP ((Valuation.zero_iff φ).1 h1)
  · exact pow_ne_zero _ hg h1

theorem eq_zero_of_valuation_lem_17 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) :
    valuationPolyCoeffDef_2 φ g 0 = 0 := by
  simp only [valuationPolyCoeffDef_2, Polynomial.support_zero, Finset.sup_empty]
  exact le_antisymm bot_le zero_le

theorem coeff_lt_of_valuation_poly_lem_3 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P : R[X]) (hP : P ≠ 0) : ∃ n, φ (P.coeff n) * g ^ n = valuationPolyCoeffDef_2 φ g P ∧
      ∀ m < n, φ (P.coeff m) * g ^ m < valuationPolyCoeffDef_2 φ g P := by
  obtain ⟨n0, aux_sym_1930, he⟩ := Finset.exists_mem_eq_sup P.support
    (Polynomial.support_nonempty.2 hP) fun n => φ (P.coeff n) * g ^ n
  let S := P.support.filter fun n => φ (P.coeff n) * g ^ n = valuationPolyCoeffDef_2 φ g P
  have hS : S.Nonempty := ⟨n0, Finset.mem_filter.2 ⟨aux_sym_1930, he.symm⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.1 (S.min'_mem hS)).2, fun m hm => ?_⟩
  refine lt_of_le_of_ne (coeff_le_of_valuation_poly_lem φ g P m) fun h => ?_
  have hm0 : m ∈ P.support := by
    rw [Polynomial.mem_support_iff]
    intro h0
    rw [h0, φ.map_zero, zero_mul] at h
    exact ne_zero_of_valuation_poly_lem φ hg hP h.symm
  exact absurd (S.min'_le m (Finset.mem_filter.2 ⟨hm0, h⟩)) (not_le.2 hm)

theorem le_of_valuation_poly_lem_18 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P Q : R[X]) :
    valuationPolyCoeffDef_2 φ g (P + Q) ≤ max (valuationPolyCoeffDef_2 φ g P) (valuationPolyCoeffDef_2 φ g Q) := by
  refine Finset.sup_le fun n _ => ?_
  rw [Polynomial.coeff_add]
  refine (mul_le_mul' (φ.map_add _ _) le_rfl).trans ?_
  rcases le_total (φ (P.coeff n)) (φ (Q.coeff n)) with h | h
  · rw [max_eq_right h]
    exact (coeff_le_of_valuation_poly_lem φ g Q n).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (coeff_le_of_valuation_poly_lem φ g P n).trans (le_max_left _ _)

theorem le_of_valuation_poly_lem_13 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    valuationPolyCoeffDef_2 φ g (P * Q) ≤ valuationPolyCoeffDef_2 φ g P * valuationPolyCoeffDef_2 φ g Q := by
  refine Finset.sup_le fun n _ => ?_
  have hgn : 0 < g ^ n := zero_lt_iff.2 (pow_ne_zero _ hg)
  rw [← le_mul_inv_iff₀ hgn, Polynomial.coeff_mul]
  refine φ.map_sum_le fun x hx => ?_
  rw [le_mul_inv_iff₀ hgn, φ.map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, pow_add,
    mul_mul_mul_comm]
  exact mul_le_mul' (coeff_le_of_valuation_poly_lem φ g P x.1) (coeff_le_of_valuation_poly_lem φ g Q x.2)

theorem eq_of_valuation_poly_lem {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    valuationPolyCoeffDef_2 φ g (P * Q) = valuationPolyCoeffDef_2 φ g P * valuationPolyCoeffDef_2 φ g Q := by
  by_cases hP : P = 0
  · simp [hP, eq_zero_of_valuation_lem_17]
  by_cases hQ : Q = 0
  · simp [hQ, eq_zero_of_valuation_lem_17]
  refine le_antisymm (le_of_valuation_poly_lem_13 φ hg P Q) ?_
  obtain ⟨i, hi, hi'⟩ := coeff_lt_of_valuation_poly_lem_3 φ hg P hP
  obtain ⟨j, hj, hj'⟩ := coeff_lt_of_valuation_poly_lem_3 φ hg Q hQ
  have hA := ne_zero_of_valuation_poly_lem φ hg hP
  have hB := ne_zero_of_valuation_poly_lem φ hg hQ
  have hgn : 0 < g ^ (i + j) := zero_lt_iff.2 (pow_ne_zero _ hg)
  have aux_sym_8200 : ∀ x y : ℕ, φ (P.coeff x * Q.coeff y) * g ^ (x + y) =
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
    rw [← hs, aux_sym_8200, hs, aux_sym_8200, hi, hj]
    rcases lt_trichotomy x.1 i with h | h | h
    · exact aux_lt_lem_55 (hi' _ h) (coeff_le_of_valuation_poly_lem φ g Q _) hB
    · exfalso
      refine hx2 (Finset.mem_singleton.2 (Prod.ext h ?_))
      simp only
      omega
    · rw [mul_comm, mul_comm (valuationPolyCoeffDef_2 φ g P)]
      exact aux_lt_lem_55 (hj' _ (by omega)) (coeff_le_of_valuation_poly_lem φ g P _) hA
  calc valuationPolyCoeffDef_2 φ g P * valuationPolyCoeffDef_2 φ g Q
      = φ ((P * Q).coeff (i + j)) * g ^ (i + j) := by rw [key, aux_sym_8200, hi, hj]
    _ ≤ valuationPolyCoeffDef_2 φ g (P * Q) := coeff_le_of_valuation_poly_lem φ g _ _

def valuationPolyFinsetDef {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0) :
    Valuation R[X] Γ₀ where
  toFun := valuationPolyCoeffDef_2 φ g
  map_zero' := eq_zero_of_valuation_lem_17 φ g
  map_one' := by
    show valuationPolyCoeffDef_2 φ g 1 = 1
    rw [valuationPolyCoeffDef_2, ← Polynomial.C_1, Polynomial.support_C one_ne_zero, Finset.sup_singleton]
    simp
  map_mul' := eq_of_valuation_poly_lem φ hg
  map_add_le_max' := le_of_valuation_poly_lem_18 φ g


end AuxNs4629

namespace AuxNs4629

def aux_sym_4070 {p : ℕ} [Fact p.Prime] (c : aux_sym_2706 p) (A : MvPolynomial (Fin 3) (aux_sym_2706 p)) : (aux_sym_9571 p)[X] :=
  MvPolynomial.aeval ![Polynomial.C (RatFunc.X : aux_sym_9571 p),
    Polynomial.C (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) c / RatFunc.X), Polynomial.X] A

def aux_decl_278 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (j : aux_sym_9571 p →+* F) (δ0 : aux_sym_9571 p → aux_sym_9571 p)
    (η s : F) (E : (aux_sym_9571 p)[X]) : F :=
  (E.sum fun n e => j (δ0 e) * η ^ n) + (derivative E).eval₂ j η * s

structure ValuationRingHomStruct (p : ℕ) {F S : Type} [Field F] [CommRing S] (w : Valuation F Γ)
    (ev : S →+* F) (N : S → Γ) (Δ : S → F) : Prop where
  aux_sym_8785 : ∀ E, w (ev E) ≤ N E
  aux_sym_4848 : N 0 = 0
  fld_608 : ∀ E G, N (E - G) ≤ max (N E) (N G)
  N_add : ∀ E G, N (E + G) ≤ max (N E) (N G)
  fld_2794 : ∀ E G, N (E * G) = N E * N G
  add : ∀ E G, w (Δ (E + G) - Δ E - Δ G) ≤ w (p : F) * max (N E) (N G)
  mul : ∀ E G, w (Δ (E * G) - ev E * Δ G - ev G * Δ E) ≤ w (p : F) * (N E * N G)
  ker : ∀ E, ev E = 0 → w (Δ E) ≤ w (p : F) * N E

def aux_sym_4062 {F S : Type} [Field F] [CommRing S] (ev : S →+* F) (Δ : S → F) (E E' : S) : F :=
  (ev E' * Δ E - ev E * Δ E') / ev E' ^ 2

theorem poly_eq_of_valuation_lem {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (e : R) : valuationPolyCoeffDef_2 φ 1 (Polynomial.C e) = φ e := by
  by_cases he : e = 0
  · rw [he, map_zero, eq_zero_of_valuation_lem_17, φ.map_zero]
  · rw [valuationPolyCoeffDef_2, Polynomial.support_C he, Finset.sup_singleton]
    simp

namespace AuxNs4121

theorem alg_hom_ne_zero_of_derivation_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : AuxStruct28 D z c)
    {α : PadicAlgCl p} (hα : AuxStruct101 c α) :
    (∀ t : PadicAlgCl p, t ≠ 0 → H.u α (algebraMap (PadicAlgCl p) F t) = 1) ∧
      H.u α (z - algebraMap (PadicAlgCl p) F α) < 1 := by
  obtain ⟨⟨hlg, aux_sym_1338⟩, h1⟩ := H.place α hα
  have one : (1 : Γ) = mk 0 0 := rfl
  constructor
  · intro t ht
    have aux_sym_8036 : H.u α (algebraMap (PadicAlgCl p) F t) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]; simpa using ht
    rw [aux_sym_10709 aux_sym_8036, hlg, aux_sym_1338, one, neg_zero]
  · have aux_sym_8036 : H.u α (z - algebraMap (PadicAlgCl p) F α) ≠ 0 := by
      intro h; rw [h] at h1; simp [aux_sym_9748] at h1
    rw [aux_sym_10709 aux_sym_8036, hlg, h1, one]
    refine lt_of_not_ge fun h => ?_
    rw [aux_lem_19054] at h
    rcases h with h | ⟨-, h⟩
    · exact lt_irrefl _ h
    · omega

theorem ne_zero_of_prime_norm_lem {p : ℕ} [Fact p.Prime] {t : PadicAlgCl p} (ht : ‖t‖ < 1) :
    (1 + t : PadicAlgCl p) ≠ 0 := by
  intro e
  have : t = -1 := by linear_combination e
  rw [this, norm_neg, norm_one] at ht
  exact lt_irrefl _ ht

theorem aeval_ne_zero_of_derivation_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (hz : Transcendental (PadicAlgCl p) z) (H : AuxStruct28 D z c) (g : F) (hg : g ≠ 0) :
    ∃ P Q : (PadicAlgCl p)[X], IsCoprime P Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧
      (∀ a ρ, aux_sym_7570 c a ρ → H.v a ρ (g * aeval z Q / aeval z P) = 1) ∧
      ∀ a, AuxStruct101 c a → H.u a (g * aeval z Q / aeval z P) = 1 := by
  obtain ⟨P, Q, aux_sym_6589, hu⟩ := H.split g hg
  have key : ∀ h : F, (∀ a ρ, aux_sym_7570 c a ρ → H.v a ρ (h - 1) < 1) →
      (∀ a, AuxStruct101 c a → ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
        H.u a (h - 1 - algebraMap (PadicAlgCl p) F t) < 1) →
      (∀ a ρ, aux_sym_7570 c a ρ → H.v a ρ h = 1) ∧ ∀ a, AuxStruct101 c a → H.u a h = 1 := by
    intro h aux_sym_6589 hu
    refine ⟨fun a ρ hA => ?_, fun a ha => ?_⟩
    · have := Valuation.map_eq_of_sub_lt (H.v a ρ) (x := 1) (y := h)
        (by rw [map_one]; exact aux_sym_6589 a ρ hA)
      simpa using this
    · obtain ⟨t, ht, htu⟩ := hu a ha
      have aux_sym_1515 := (alg_hom_ne_zero_of_derivation_prime_lem_2 H ha).1 _ (ne_zero_of_prime_norm_lem ht)
      have e : h - algebraMap (PadicAlgCl p) F (1 + t)
          = h - 1 - algebraMap (PadicAlgCl p) F t := by
        rw [map_add, map_one]; ring
      rw [← aux_sym_1515]
      exact Valuation.map_eq_of_sub_lt _ (by rw [e, aux_sym_1515]; exact htu)
  by_cases hPQ : P ≠ 0 ∧ Q ≠ 0
  · obtain ⟨hP, hQ⟩ := hPQ
    have hd : gcd P Q ≠ 0 := fun h => hQ (zero_dvd_iff.mp (h ▸ gcd_dvd_right P Q))
    have aux_sym_2418 : P = gcd P Q * (P / gcd P Q) :=
      (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left P Q)).symm
    have aux_sym_1855 : Q = gcd P Q * (Q / gcd P Q) :=
      (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right P Q)).symm
    have hP' : P / gcd P Q ≠ 0 := fun h => hP (by rw [aux_sym_2418, h, mul_zero])
    have hQ' : Q / gcd P Q ≠ 0 := fun h => hQ (by rw [aux_sym_1855, h, mul_zero])
    have h_step_24935 : aeval z (gcd P Q) ≠ 0 := fun h => hz ⟨_, hd, h⟩
    have aux_sym_1626 : g * aeval z (Q / gcd P Q) / aeval z (P / gcd P Q)
        = g * aeval z Q / aeval z P := by
      have aux_sym_7430 : aeval z P = aeval z (gcd P Q) * aeval z (P / gcd P Q) := by
        rw [← map_mul, ← aux_sym_2418]
      have aQ : aeval z Q = aeval z (gcd P Q) * aeval z (Q / gcd P Q) := by
        rw [← map_mul, ← aux_sym_1855]
      rw [aux_sym_7430, aQ, mul_left_comm, mul_div_mul_left _ _ h_step_24935]
    refine ⟨P / gcd P Q, Q / gcd P Q, isCoprime_div_gcd_div_gcd hQ, hP', hQ', ?_⟩
    rw [aux_sym_1626]
    exact key _ aux_sym_6589 hu
  · refine ⟨1, 1, isCoprime_one_left, one_ne_zero, one_ne_zero, ?_⟩
    have h0 : g * aeval z Q / aeval z P = 0 := by
      rcases not_and_or.mp hPQ with h | h <;> simp [not_not.mp h]
    refine ⟨fun a ρ hA => ?_, fun a ha => ?_⟩
    · exfalso
      have := aux_sym_6589 a ρ hA
      rw [h0, zero_sub, Valuation.map_neg, map_one] at this
      exact lt_irrefl _ this
    · exfalso
      obtain ⟨t, ht, htu⟩ := hu a ha
      have aux_sym_1515 := (alg_hom_ne_zero_of_derivation_prime_lem_2 H ha).1 _ (ne_zero_of_prime_norm_lem ht)
      have e : (0 : F) - 1 - algebraMap (PadicAlgCl p) F t
          = -algebraMap (PadicAlgCl p) F (1 + t) := by
        rw [map_add, map_one]; ring
      rw [h0, e, Valuation.map_neg, aux_sym_1515] at htu
      exact lt_irrefl _ htu

theorem norm_coeff_le_of_mvpoly_lem_10 {p : ℕ} [Fact p.Prime]
    {A B : MvPolynomial (Fin 3) (PadicAlgCl p)} (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (m : Fin 3 →₀ ℕ) : ‖(A * B).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hA _) (norm_nonneg _) (hB _)

theorem norm_coeff_le_of_mvpoly_lem_4 {p : ℕ} [Fact p.Prime]
    {A B : MvPolynomial (Fin 3) (PadicAlgCl p)} (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (m : Fin 3 →₀ ℕ) : ‖(A + B).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA m) (hB m))

theorem norm_coeff_eq_of_mvpoly_lem {p : ℕ} [Fact p.Prime]
    {A B : MvPolynomial (Fin 3) (PadicAlgCl p)} (hA : ‖A.coeff 0‖ = 1) (hB : ‖B.coeff 0‖ = 1) :
    ‖(A * B).coeff 0‖ = 1 := by
  rw [← MvPolynomial.constantCoeff_eq, map_mul, norm_mul, MvPolynomial.constantCoeff_eq,
    MvPolynomial.constantCoeff_eq, hA, hB, one_mul]

theorem mem_of_prime_lem_13 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {a b : F}
    (ha : a ∈ aux_decl_367 z c η) (hb : b ∈ aux_decl_367 z c η) : a * b ∈ aux_decl_367 z c η := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := ha
  obtain ⟨A', B', hA', hB', h_step_35633, rfl⟩ := hb
  refine ⟨A * A', B * B', norm_coeff_le_of_mvpoly_lem_10 hA hA', norm_coeff_le_of_mvpoly_lem_10 hB hB',
    norm_coeff_eq_of_mvpoly_lem hB0 h_step_35633, ?_⟩
  rw [map_mul, map_mul, mul_div_mul_comm]

theorem mem_of_prime_lem_67 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {a b : F}
    (ha : a ∈ aux_decl_367 z c η) (hb : b ∈ aux_decl_367 z c η) : a + b ∈ aux_decl_367 z c η := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := ha
  obtain ⟨A', B', hA', hB', h_step_35633, rfl⟩ := hb
  by_cases h1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B = 0
  · rw [h1, div_zero, zero_add]; exact ⟨A', B', hA', hB', h_step_35633, rfl⟩
  by_cases h2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B' = 0
  · rw [h2, div_zero, add_zero]; exact ⟨A, B, hA, hB, hB0, rfl⟩
  refine ⟨A * B' + B * A', B * B', norm_coeff_le_of_mvpoly_lem_4 (norm_coeff_le_of_mvpoly_lem_10 hA hB')
    (norm_coeff_le_of_mvpoly_lem_10 hB hA'), norm_coeff_le_of_mvpoly_lem_10 hB hB',
    norm_coeff_eq_of_mvpoly_lem hB0 h_step_35633, ?_⟩
  rw [div_add_div _ _ h1 h2, map_add, map_mul, map_mul, map_mul]

theorem mvpoly_alg_hom_mem_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A ∈ aux_decl_367 z c η := by
  refine ⟨A, 1, hA, fun m => ?_, by rw [MvPolynomial.coeff_zero_one, norm_one],
    by rw [map_one, div_one]⟩
  rw [MvPolynomial.coeff_one]
  split_ifs <;> simp

theorem alg_hom_mem_of_prime_norm_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} (t : PadicAlgCl p)
    (ht : ‖t‖ ≤ 1) : algebraMap (PadicAlgCl p) F t ∈ aux_decl_367 z c η := by
  have h := mvpoly_alg_hom_mem_of_prime_lem_2 (z := z) (c := c) (η := η) (MvPolynomial.C t) fun m => by
    rw [MvPolynomial.coeff_C]; split_ifs <;> simp [ht]
  rwa [MvPolynomial.aeval_C] at h

theorem mem_of_prime_lem_27 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} : z ∈ aux_decl_367 z c η := by
  have h := mvpoly_alg_hom_mem_of_prime_lem_2 (z := z) (c := c) (η := η) (MvPolynomial.X 0) fun m => by
    rw [MvPolynomial.coeff_X']; split_ifs <;> simp
  simpa using h

theorem mem_of_prime_lem_37 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} : η ∈ aux_decl_367 z c η := by
  have h := mvpoly_alg_hom_mem_of_prime_lem_2 (z := z) (c := c) (η := η) (MvPolynomial.X 2) fun m => by
    rw [MvPolynomial.coeff_X']; split_ifs <;> simp
  simpa using h

theorem alg_hom_mem_of_prime_norm_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} (α : PadicAlgCl p)
    (hα : ‖α‖ ≤ 1) : z - algebraMap (PadicAlgCl p) F α ∈ aux_decl_367 z c η := by
  rw [sub_eq_add_neg, ← map_neg]
  exact mem_of_prime_lem_67 mem_of_prime_lem_27
    (alg_hom_mem_of_prime_norm_lem_2 _ (by rwa [norm_neg]))

theorem alg_hom_prod_mem_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {s : List (PadicAlgCl p)}
    (hs : ∀ α ∈ s, AuxStruct101 c α) :
    (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod ∈ aux_decl_367 z c η := by
  induction s with
  | nil =>
    have h := alg_hom_mem_of_prime_norm_lem_2 (z := z) (c := c) (η := η) (1 : PadicAlgCl p) (by simp)
    simpa using h
  | cons a s ih =>
    rw [List.map_cons, List.prod_cons]
    exact mem_of_prime_lem_13 (alg_hom_mem_of_prime_norm_lem_3 a (hs a (by simp)).1.le)
      (ih fun α h => hs α (by simp [h]))

theorem mvpoly_norm_le_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (b : PadicAlgCl p) (i : Fin 3)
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

def algHomPrimeListDef {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z : F) (c : PadicAlgCl p) (η : F) (x : F) : Prop :=
  ∃ (C : PadicAlgCl p) (s : List (PadicAlgCl p)), C ≠ 0 ∧ (∀ α ∈ s, AuxStruct101 c α) ∧
    algebraMap (PadicAlgCl p) F C * (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod * x
      ∈ aux_decl_367 z c η

theorem of_prime_lem_40 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {x : F}
    (hx : x ∈ aux_decl_367 z c η) : algHomPrimeListDef z c η x :=
  ⟨1, [], one_ne_zero, by simp, by simpa using hx⟩

theorem alg_hom_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} (t : PadicAlgCl p) :
    algHomPrimeListDef z c η (algebraMap (PadicAlgCl p) F t) := by
  by_cases ht : t = 0
  · subst ht
    exact of_prime_lem_40 (alg_hom_mem_of_prime_norm_lem_2 0 (by simp))
  refine ⟨t⁻¹, [], inv_ne_zero ht, by simp, ?_⟩
  rw [List.map_nil, List.prod_nil, mul_one, ← map_mul, inv_mul_cancel₀ ht]
  exact alg_hom_mem_of_prime_norm_lem_2 1 (by simp)

theorem of_prime_lem_44 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {x y : F}
    (hx : algHomPrimeListDef z c η x) (hy : algHomPrimeListDef z c η y) :
    algHomPrimeListDef z c η (x * y) := by
  obtain ⟨C, s, hC, hs, hx⟩ := hx
  obtain ⟨C', s', hC', hs', hy⟩ := hy
  refine ⟨C * C', s ++ s', mul_ne_zero hC hC',
    fun α h => (List.mem_append.mp h).elim (hs α) (hs' α), ?_⟩
  rw [List.map_append, List.prod_append, map_mul]
  convert mem_of_prime_lem_13 hx hy using 1
  ring

theorem of_prime_lem_32 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {x y : F}
    (hx : algHomPrimeListDef z c η x) (hy : algHomPrimeListDef z c η y) :
    algHomPrimeListDef z c η (x + y) := by
  obtain ⟨C, s, hC, hs, hx⟩ := hx
  obtain ⟨C', s', hC', hs', hy⟩ := hy
  have hP := alg_hom_prod_mem_of_prime_lem (z := z) (η := η) hs
  have hP' := alg_hom_prod_mem_of_prime_lem (z := z) (η := η) hs'
  have aux_sym_3246 : ∀ α ∈ s ++ s', AuxStruct101 c α := fun α h => (List.mem_append.mp h).elim (hs α) (hs' α)
  rcases le_total ‖C‖ ‖C'‖ with h | h
  · refine ⟨C, s ++ s', hC, aux_sym_3246, ?_⟩
    have hcc : algebraMap (PadicAlgCl p) F (C / C') * algebraMap (PadicAlgCl p) F C' =
        algebraMap (PadicAlgCl p) F C := by rw [← map_mul, div_mul_cancel₀ _ hC']
    have hq : ‖C / C'‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    rw [List.map_append, List.prod_append]
    convert mem_of_prime_lem_67 (mem_of_prime_lem_13 (mem_of_prime_lem_13
      (alg_hom_mem_of_prime_norm_lem_2 _ hq) hP) hy) (mem_of_prime_lem_13 hP' hx) using 1
    linear_combination (-((s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod *
      (s'.map fun α => z - algebraMap (PadicAlgCl p) F α).prod * y)) * hcc
  · refine ⟨C', s ++ s', hC', aux_sym_3246, ?_⟩
    have hcc : algebraMap (PadicAlgCl p) F (C' / C) * algebraMap (PadicAlgCl p) F C =
        algebraMap (PadicAlgCl p) F C' := by rw [← map_mul, div_mul_cancel₀ _ hC]
    have hq : ‖C' / C‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    rw [List.map_append, List.prod_append]
    convert mem_of_prime_lem_67 (mem_of_prime_lem_13 (mem_of_prime_lem_13
      (alg_hom_mem_of_prime_norm_lem_2 _ hq) hP') hx) (mem_of_prime_lem_13 hP hy) using 1
    linear_combination (-((s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod *
      (s'.map fun α => z - algebraMap (PadicAlgCl p) F α).prod * x)) * hcc

theorem alg_hom_of_prime_lem_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    (hz : Transcendental (PadicAlgCl p) z) (β : PadicAlgCl p) :
    algHomPrimeListDef z c η (z - algebraMap (PadicAlgCl p) F β)⁻¹ := by
  have aux_sym_8036 : ∀ t : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F t ≠ 0 := fun t h =>
    hz (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  have h_step_18726 : z ≠ 0 := by simpa using aux_sym_8036 0
  by_cases hIn : AuxStruct101 c β
  · refine ⟨1, [β], one_ne_zero, by simpa using hIn, ?_⟩
    rw [List.map_singleton, List.prod_singleton, map_one, one_mul, mul_inv_cancel₀ (aux_sym_8036 β)]
    simpa using alg_hom_mem_of_prime_norm_lem_2 (z := z) (c := c) (η := η) (1 : PadicAlgCl p) (by simp)
  by_cases hb : 1 ≤ ‖β‖
  · have hβ : β ≠ 0 := by rintro rfl; rw [norm_zero] at hb; linarith
    have hβ' : algebraMap (PadicAlgCl p) F β ≠ 0 := (_root_.map_ne_zero _).mpr hβ
    refine ⟨-β, [], neg_ne_zero.mpr hβ, by simp, ?_⟩
    obtain ⟨hu, hu0⟩ := mvpoly_norm_le_of_prime_lem_2 β⁻¹ 0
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
    have h_step_54648 : ‖β‖ ≤ ‖c‖ := le_of_not_gt fun h => hIn ⟨hlt, Or.inr h⟩
    have hc' : algebraMap (PadicAlgCl p) F c ≠ 0 := (_root_.map_ne_zero _).mpr hc0
    refine ⟨c, [], hc0, by simp, ?_⟩
    obtain ⟨hu, hu0⟩ := mvpoly_norm_le_of_prime_lem_2 (β / c) 1
      (by rw [norm_div]; exact div_le_one_of_le₀ h_step_54648 (norm_nonneg _))
    refine ⟨MvPolynomial.X 1, 1 - MvPolynomial.C (β / c) * MvPolynomial.X 1, fun m => ?_, hu,
      hu0, ?_⟩
    · rw [MvPolynomial.coeff_X']; split_ifs <;> simp
    · have hd : 1 - algebraMap (PadicAlgCl p) F β / algebraMap (PadicAlgCl p) F c *
          (algebraMap (PadicAlgCl p) F c / z) = (z - algebraMap (PadicAlgCl p) F β) / z := by
        field_simp
      simp only [map_one, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        map_div₀, List.map_nil, List.prod_nil, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hd]
      field_simp [aux_sym_8036 β]

theorem mvpoly_poly_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : AuxNs454 z c η Φ) :
    (X - MvPolynomial.aeval ![C z, C (algebraMap (PadicAlgCl p) F c / z), X] Φ : F[X]).coeff 1
      ≠ 0 := by
  intro h0
  have aux_sym_8036 : ∀ t : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F t ≠ 0 := fun t h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  have h_step_18726 : z ≠ 0 := by simpa using aux_sym_8036 0
  set w := algebraMap (PadicAlgCl p) F c / z with hw
  set S1 := Φ.support.filter (fun m => m 2 = 1) with hS1
  have h_step_36023 : (X - MvPolynomial.aeval ![C z, C w, X] Φ : F[X]).coeff 1 =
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
  rw [h_step_36023, sub_eq_zero] at h0
  set N := S1.sup fun m => m 1 with hN
  have hQ : ∀ m ∈ S1, z ^ N * (algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 * w ^ m 1) =
      Polynomial.aeval z
        (C (Φ.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1)) : (PadicAlgCl p)[X]) := by
    intro m hm
    have hle : m 1 ≤ N := Finset.le_sup (f := fun m : Fin 3 →₀ ℕ => m 1) hm
    have h_step_46842 : z ^ N = z ^ (N - m 1) * z ^ m 1 := by rw [← pow_add, Nat.sub_add_cancel hle]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [h_step_46842, hw, div_pow, pow_add]
    field_simp
  have aux_sym_6647 : Polynomial.aeval z (X ^ N - ∑ m ∈ S1, C (Φ.coeff m * c ^ m 1) *
      X ^ (m 0 + (N - m 1)) : (PadicAlgCl p)[X]) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, map_sum, ← Finset.sum_congr rfl hQ,
      ← Finset.mul_sum, ← h0, mul_one, sub_self]
  have aux_sym_8159 := (transcendental_iff.mp hE.free) _ aux_sym_6647
  have h_step_7475 := Polynomial.ext_iff.mp aux_sym_8159 N
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.finsetSum_coeff,
    Polynomial.coeff_zero, sub_eq_zero] at h_step_7475
  simp only [Polynomial.coeff_C_mul_X_pow] at h_step_7475
  have hlt : ‖∑ m ∈ S1, (if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)‖ < 1 := by
    rcases S1.eq_empty_or_nonempty with he | hne1
    · rw [he, Finset.sum_empty, norm_zero]; exact zero_lt_one
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le S1
      (fun m => if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)
    have hi' := hi hne1
    refine lt_of_le_of_lt hle ?_
    have aux_sym_3241 : i 2 = 1 := (Finset.mem_filter.mp hi').2
    split_ifs with h_step_25440
    · have hle' : i 1 ≤ N := Finset.le_sup (f := fun m : Fin 3 →₀ ℕ => m 1) hi'
      have aux_sym_3145 : i 0 = i 1 := by omega
      rw [norm_mul, norm_pow]
      rcases Nat.eq_zero_or_pos (i 1) with h1 | h1
      · have hs : i = Finsupp.single 2 1 := by
          ext j; fin_cases j <;> simp [h1, aux_sym_3145, aux_sym_3241]
        rw [h1, pow_zero, mul_one, hs]
        exact hE.one
      · exact mul_lt_one_of_nonneg_of_lt_one_right (hE.int i) (pow_nonneg (norm_nonneg _) _)
          (pow_lt_one₀ (norm_nonneg _) hE.thin h1.ne')
    · rw [norm_zero]; exact zero_lt_one
  rw [← h_step_7475, norm_one] at hlt
  exact lt_irrefl _ hlt

theorem alg_hom_list_ne_zero_of_mvpoly_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : AuxNs454 z c η Φ) (x : F) :
    ∃ (n : F) (C : PadicAlgCl p) (s : List (PadicAlgCl p)), n ∈ aux_decl_367 z c η ∧ C ≠ 0 ∧
      (∀ α ∈ s, AuxStruct101 c α) ∧
      x = n / (algebraMap (PadicAlgCl p) F C *
        (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod) := by
  have hz := hE.free
  let S : Subalgebra (PadicAlgCl p) F :=
    { carrier := {x | algHomPrimeListDef z c η x}
      mul_mem' := fun ha hb => of_prime_lem_44 ha hb
      add_mem' := fun ha hb => of_prime_lem_32 ha hb
      algebraMap_mem' := fun t => alg_hom_of_prime_lem_4 t }
  have h_step_3067 : z ∈ S := of_prime_lem_40 mem_of_prime_lem_27
  have aux_sym_8159 : ∀ P : (PadicAlgCl p)[X], Polynomial.aeval z P ∈ S := fun P =>
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr h_step_3067)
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
      exact alg_hom_of_prime_lem_5 hz β
  have h_step_47719 : ∀ y ∈ (PadicAlgCl p)⟮z⟯, y ∈ S := by
    intro y hy
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).mp hy
    rw [div_eq_mul_inv]
    exact S.mul_mem (aux_sym_8159 r) (hinv s)
  have aux_sym_8921 := Polynomial.le_natDegree_of_ne_zero (mvpoly_poly_ne_zero_of_prime_lem hE)
  rw [hE.least] at aux_sym_8921
  have : Module.Finite (PadicAlgCl p)⟮z⟯ F := Module.finite_of_finrank_pos aux_sym_8921
  have halg : IsAlgebraic (PadicAlgCl p)⟮z⟯ η := (IsIntegral.of_finite _ η).isAlgebraic
  have hx1 : x ∈ IntermediateField.restrictScalars (PadicAlgCl p) ((PadicAlgCl p)⟮z⟯⟮η⟯) := by
    rw [IntermediateField.adjoin_simple_adjoin_simple, hE.gen]; trivial
  have hx2 : x ∈ ((PadicAlgCl p)⟮z⟯⟮η⟯).toSubalgebra := hx1
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg] at hx2
  let S' : Subalgebra (PadicAlgCl p)⟮z⟯ F :=
    { S.toSubsemiring with algebraMap_mem' := fun r => h_step_47719 r r.2 }
  have h_step_55228 : η ∈ S' := of_prime_lem_40 mem_of_prime_lem_37
  obtain ⟨C, s, hC, hs, hn⟩ : algHomPrimeListDef z c η x :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr h_step_55228) hx2
  have aux_sym_8036 : ∀ t : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F t ≠ 0 := fun t h =>
    hz (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  refine ⟨_, C, s, hn, hC, hs, (mul_div_cancel_left₀ x (mul_ne_zero
    ((_root_.map_ne_zero _).mpr hC) (List.prod_ne_zero fun h => ?_))).symm⟩
  obtain ⟨α, -, hα⟩ := List.mem_map.mp h
  exact aux_sym_8036 α hα

theorem mvpoly_ideal_eq_lem_3 {R : Type} [CommRing R] (A : MvPolynomial (Fin 3) R)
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

theorem mvpoly_norm_le_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (q : Fin 3 → PadicAlgCl p) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (hq : ∀ i, ‖q i‖ ≤ 1) :
    ∃ S : Fin 3 → MvPolynomial (Fin 3) (PadicAlgCl p), (∀ i m, ‖(S i).coeff m‖ ≤ 1) ∧
      A = MvPolynomial.C (MvPolynomial.eval q A) +
        ∑ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * S i ∧
      ((∀ i, ‖q i‖ < 1) → ∀ i, ‖(S i).coeff 0 - A.coeff (Finsupp.single i 1)‖ < 1) := by
  classical
  set R := (Valued.v : Valuation (PadicAlgCl p) NNReal).integer with hR
  have aux_sym_1768 : ∀ x : PadicAlgCl p, x ∈ R ↔ ‖x‖ ≤ 1 := fun x => by
    rw [hR, Valuation.mem_integer_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
    simp
  let f : R →+* PadicAlgCl p := R.subtype
  let A' : MvPolynomial (Fin 3) R :=
    ∑ m ∈ A.support, MvPolynomial.monomial m ⟨A.coeff m, (aux_sym_1768 _).2 (hA m)⟩
  have hA' : MvPolynomial.map f A' = A := by
    simp only [A', map_sum, MvPolynomial.map_monomial]
    exact MvPolynomial.support_sum_monomial_coeff A
  let q' : Fin 3 → R := fun i => ⟨q i, (aux_sym_1768 _).2 (hq i)⟩
  obtain ⟨c, S', hS, hc⟩ := mvpoly_ideal_eq_lem_3 A' q'
  have aux_sym_5060 := congrArg (MvPolynomial.map f) hS
  simp only [map_add, map_sum, map_mul, map_sub, MvPolynomial.map_C, MvPolynomial.map_X,
    hA'] at aux_sym_5060
  have hq' : ∀ i, f (q' i) = q i := fun _ => rfl
  simp only [hq'] at aux_sym_5060
  have aux_sym_398 : MvPolynomial.eval q A = f c := by
    conv_lhs => rw [aux_sym_5060]
    simp
  refine ⟨fun i => MvPolynomial.map f (S' i), fun i m => ?_, ?_, fun hlt i => ?_⟩
  · rw [MvPolynomial.coeff_map]
    exact (aux_sym_1768 _).1 ((S' i).coeff m).2
  · rw [aux_sym_398]
    exact aux_sym_5060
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
        exact (mul_le_of_le_one_left (norm_nonneg _) ((aux_sym_1768 _).1 a.2)).trans_lt hx
    exact key _ (hc i)

theorem norm_coeff_le_of_mvpoly_lem_3 {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P * Q).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_mul]
  refine norm_sum_le_of_prime_lem_6 _ _ 1 zero_le_one fun y _ => ?_
  rw [norm_mul]
  simpa using mul_le_mul (hP y.1) (hQ y.2) (norm_nonneg _) zero_le_one

theorem norm_coeff_le_of_mvpoly_lem_2 {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P + Q).coeff m‖ ≤ 1 :=
  fun m => by rw [MvPolynomial.coeff_add]; exact (norm_le_of_prime_lem_41 _ _).trans (max_le (hP m) (hQ m))

theorem norm_coeff_le_of_mvpoly_lem_5 {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P - Q).coeff m‖ ≤ 1 :=
  fun m => by
    rw [MvPolynomial.coeff_sub, sub_eq_add_neg]
    exact (norm_le_of_prime_lem_41 _ _).trans (max_le (hP m) (by rw [norm_neg]; exact hQ m))

theorem mvpoly_norm_le_of_prime_lem_5 {p : ℕ} [Fact p.Prime] {e : PadicAlgCl p} (he : ‖e‖ ≤ 1) :
    ∀ m, ‖(MvPolynomial.C e : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := fun m => by
  rw [MvPolynomial.coeff_C]; split_ifs <;> simp [he]

theorem mvpoly_norm_le_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (i : Fin 3) :
    ∀ m, ‖(MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := fun m => by
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial]; split_ifs <;> simp

theorem norm_eq_of_prime_lem_17 {p : ℕ} [Fact p.Prime] {s : PadicAlgCl p} (hs : ‖s‖ < 1) :
    ‖1 - s‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [sub_eq_add_neg]
    exact (norm_le_of_prime_lem_41 _ _).trans (max_le (by simp) (by rw [norm_neg]; exact hs.le))
  · by_contra h
    have h2 := norm_le_of_prime_lem_41 (1 - s) s
    rw [sub_add_cancel, norm_one] at h2
    exact lt_irrefl _ (h2.trans_lt (max_lt (lt_of_not_ge h) hs))

theorem mvpoly_norm_lt_of_prime_lem {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (q : Fin 3 → PadicAlgCl p) (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hq : ∀ i, ‖q i‖ < 1) :
    ‖MvPolynomial.eval q P - P.coeff 0‖ < 1 := by
  obtain ⟨S, hS, h_step_32314, -⟩ := mvpoly_norm_le_of_prime_lem_3 P q hP fun i => (hq i).le
  have h0 := congrArg MvPolynomial.constantCoeff h_step_32314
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
  exact (norm_le_of_prime_lem_41 _ _).trans_lt
    (max_lt ((norm_le_of_prime_lem_41 _ _).trans_lt (max_lt (t 0) (t 1))) (t 2))

theorem mvpoly_aeval_le_of_valuation_lem_24 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x : Fin 3 → F)
    (hc : ∀ a : PadicAlgCl p, v (algebraMap (PadicAlgCl p) F a) ≤ 1) (hx : ∀ i, v (x i) ≤ 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) : v (MvPolynomial.aeval x P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact hc a
  | add P Q hP hQ => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hP hQ)
  | mul_X P i hP =>
    rw [map_mul, MvPolynomial.aeval_X, Valuation.map_mul]
    exact (mul_le_of_le_one_right' (hx i)).trans hP

theorem mvpoly_alg_hom_lt_of_valuation_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p)
    (hc : ∀ a : PadicAlgCl p, v (algebraMap (PadicAlgCl p) F a) ≤ 1) (hx : ∀ i, v (x i) ≤ 1)
    (hxq : ∀ i, v (x i - algebraMap (PadicAlgCl p) F (q i)) < 1) (hq : ∀ i, ‖q i‖ ≤ 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (hP : ∀ m, ‖P.coeff m‖ ≤ 1) :
    v (MvPolynomial.aeval x P - algebraMap (PadicAlgCl p) F (MvPolynomial.eval q P)) < 1 := by
  obtain ⟨S, -, h_step_32314, -⟩ := mvpoly_norm_le_of_prime_lem_3 P q hP hq
  have h := congrArg (MvPolynomial.aeval x) h_step_32314
  simp only [map_add, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Fin.sum_univ_three] at h
  rw [h, add_sub_cancel_left]
  have t : ∀ i, v ((x i - algebraMap (PadicAlgCl p) F (q i)) *
      MvPolynomial.aeval x (S i)) < 1 := fun i => by
    rw [Valuation.map_mul]
    exact (mul_le_of_le_one_right' (mvpoly_aeval_le_of_valuation_lem_24 v x hc hx _)).trans_lt (hxq i)
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (t 0) (t 1)) (t 2)

theorem mvpoly_aeval_eq_of_valuation_lem_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p)
    (hc : ∀ a : PadicAlgCl p, a ≠ 0 → v (algebraMap (PadicAlgCl p) F a) = 1)
    (hx : ∀ i, v (x i) ≤ 1) (hxq : ∀ i, v (x i - algebraMap (PadicAlgCl p) F (q i)) < 1)
    (hq : ∀ i, ‖q i‖ < 1) (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (h0 : ‖P.coeff 0‖ = 1) : v (MvPolynomial.aeval x P) = 1 := by
  have hc' : ∀ a : PadicAlgCl p, v (algebraMap (PadicAlgCl p) F a) ≤ 1 := fun a => by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hc a ha).le
  have hr := mvpoly_alg_hom_lt_of_valuation_lem_4 v x q hc' hx hxq (fun i => (hq i).le) P hP
  have he := mvpoly_norm_lt_of_prime_lem P q hP hq
  have aux_sym_8036 : MvPolynomial.eval q P ≠ 0 := by
    intro h; rw [h, zero_sub, norm_neg, h0] at he; exact lt_irrefl _ he
  have h1 := hc _ aux_sym_8036
  rw [← sub_add_cancel (MvPolynomial.aeval x P)
    (algebraMap (PadicAlgCl p) F (MvPolynomial.eval q P)),
    Valuation.map_add_eq_of_lt_right _ (by rw [h1]; exact hr), h1]

theorem alg_hom_ne_zero_of_derivation_mvpoly_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c)
    (hF : H.AuxNs1035 η) {n : F} (hn : n ∈ aux_decl_367 z c η) {α : PadicAlgCl p} (hα : AuxStruct101 c α)
    (hu : H.u α n < 1) :
    ∃ e : PadicAlgCl p, e ≠ 0 ∧
      algebraMap (PadicAlgCl p) F e * n / (z - algebraMap (PadicAlgCl p) F α) ∈ aux_decl_367 z c η := by
  classical
  obtain ⟨hcst, aux_sym_5944⟩ := alg_hom_ne_zero_of_derivation_prime_lem_2 H hα
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hn
  obtain ⟨t, ht, h_step_24286⟩ := hF.value α hα
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → F, x = ![z, algebraMap (PadicAlgCl p) F c / z, η] :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin 3 → PadicAlgCl p, q = ![α, c / α, t] := ⟨_, rfl⟩
  rw [← hx] at hu
  have hx0 : x 0 = z := by rw [hx]; rfl
  have hx1 : x 1 = algebraMap (PadicAlgCl p) F c / z := by rw [hx]; rfl
  have hx2 : x 2 = η := by rw [hx]; rfl
  have aux_sym_2439 : q 0 = α := by rw [hq]; rfl
  have aux_sym_1386 : q 1 = c / α := by rw [hq]; rfl
  have aux_sym_5010 : q 2 = t := by rw [hq]; rfl
  have aux_sym_5102 : η = MvPolynomial.aeval x Φ := by rw [hx]; exact hE.root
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
  have h_step_38746 : ‖e‖ ≤ 1 := by
    rw [he]; split_ifs
    · simp
    · exact hα.1.le
  have h_step_35163 : ‖c / α‖ < 1 := by
    by_cases hc0 : c = 0
    · simp [hc0]
    · rw [norm_div, div_lt_one (norm_pos_iff.mpr (hα0 hc0))]
      exact hα.2.resolve_left hc0
  have aux_sym_5980 : ∀ i, ‖q i‖ < 1 := by
    intro i; fin_cases i
    · show ‖q 0‖ < 1; rw [aux_sym_2439]; exact hα.1
    · show ‖q 1‖ < 1; rw [aux_sym_1386]; exact h_step_35163
    · show ‖q 2‖ < 1; rw [aux_sym_5010]; exact ht
  have h_step_50213 : ∀ i, ‖q i‖ ≤ 1 := fun i => (aux_sym_5980 i).le
  have hw : algebraMap (PadicAlgCl p) F e * (x 1 - algebraMap (PadicAlgCl p) F (q 1)) =
      -x 1 * (z - algebraMap (PadicAlgCl p) F α) := by
    rw [hx1, aux_sym_1386, he]
    split_ifs with hc0
    · simp [hc0]
    · have ha : algebraMap (PadicAlgCl p) F α ≠ 0 := (_root_.map_ne_zero _).mpr (hα0 hc0)
      have h_step_18726 : z ≠ 0 := fun h => hE.free ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h]⟩
      rw [map_div₀]
      field_simp
      ring
  have hcle : ∀ a : PadicAlgCl p, H.u α (algebraMap (PadicAlgCl p) F a) ≤ 1 := fun a => by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hcst a ha).le
  have h_step_46837 : H.u α (x 1 - algebraMap (PadicAlgCl p) F (q 1)) < 1 := by
    by_cases hc0 : c = 0
    · rw [hx1, aux_sym_1386]; subst hc0; simp
    · have hα' := hα0 hc0
      have aux_sym_10234 : H.u α z = 1 := by
        have e1 := Valuation.map_add_eq_of_lt_right (H.u α)
          (show H.u α (z - algebraMap (PadicAlgCl p) F α) <
            H.u α (algebraMap (PadicAlgCl p) F α) by rw [hcst α hα']; exact aux_sym_5944)
        rwa [sub_add_cancel, hcst α hα'] at e1
      have hw1 : H.u α (x 1) ≤ 1 := by
        rw [hx1, Valuation.map_div, hcst c hc0, aux_sym_10234, div_one]
      have h := congrArg (H.u α) hw
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_neg, hcst e he0, one_mul] at h
      rw [h]
      exact (mul_le_of_le_one_left' hw1).trans_lt aux_sym_5944
  have hxq : ∀ i, H.u α (x i - algebraMap (PadicAlgCl p) F (q i)) < 1 := by
    intro i; fin_cases i
    · show H.u α (x 0 - algebraMap (PadicAlgCl p) F (q 0)) < 1; rw [hx0, aux_sym_2439]; exact aux_sym_5944
    · exact h_step_46837
    · show H.u α (x 2 - algebraMap (PadicAlgCl p) F (q 2)) < 1; rw [hx2, aux_sym_5010]; exact h_step_24286
  have h_step_55359 : ∀ i, H.u α (x i) ≤ 1 := fun i => by
    rw [← sub_add_cancel (x i) (algebraMap (PadicAlgCl p) F (q i))]
    exact (Valuation.map_add _ _ _).trans (max_le (hxq i).le (hcle _))
  have h_step_53770 := mvpoly_aeval_eq_of_valuation_lem_5 (H.u α) x q hcst h_step_55359 hxq aux_sym_5980 B hB hB0
  have h_step_3820 : MvPolynomial.aeval x B ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at h_step_53770; exact zero_ne_one h_step_53770
  rw [Valuation.map_div, h_step_53770, div_one] at hu
  have h_step_37854 : MvPolynomial.eval q A = 0 := by
    by_contra h
    have h2 := Valuation.map_sub_lt _ hu (mvpoly_alg_hom_lt_of_valuation_lem_4 _ x q hcle h_step_55359 hxq h_step_50213 A hA)
    rw [sub_sub_cancel, hcst _ h] at h2
    exact lt_irrefl _ h2
  have h_step_43193 : MvPolynomial.eval q Φ = t := by
    have h1 := mvpoly_alg_hom_lt_of_valuation_lem_4 _ x q hcle h_step_55359 hxq h_step_50213 Φ hE.int
    rw [← aux_sym_5102] at h1
    have h2 : H.u α (x 2 - algebraMap (PadicAlgCl p) F (q 2)) < 1 := hxq 2
    rw [hx2, aux_sym_5010] at h2
    have h3 := Valuation.map_sub_lt _ h2 h1
    rw [sub_sub_sub_cancel_left, ← map_sub] at h3
    by_contra h
    rw [hcst _ (sub_ne_zero.mpr h)] at h3
    exact lt_irrefl _ h3
  obtain ⟨S, hS, h_step_109, -⟩ := mvpoly_norm_le_of_prime_lem_3 A q hA h_step_50213
  obtain ⟨T, hT, h_step_30361, aux_sym_4786⟩ := mvpoly_norm_le_of_prime_lem_3 Φ q hE.int h_step_50213
  have aux_sym_10464 : ‖(T 2).coeff 0‖ < 1 := by
    have h := aux_sym_4786 aux_sym_5980 2
    rw [← sub_add_cancel ((T 2).coeff 0) (Φ.coeff (Finsupp.single 2 1))]
    exact (norm_le_of_prime_lem_41 _ _).trans_lt (max_lt h hE.one)
  have eA := congrArg (MvPolynomial.aeval x) h_step_109
  have aux_sym_3847 := congrArg (MvPolynomial.aeval x) h_step_30361
  simp only [map_add, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Fin.sum_univ_three, h_step_37854, h_step_43193, map_zero, zero_add] at eA aux_sym_3847
  rw [← aux_sym_5102] at aux_sym_3847
  rw [hx0, aux_sym_2439, hx2, aux_sym_5010] at eA aux_sym_3847
  have h_step_53592 : ∀ m, ‖(MvPolynomial.C 1 - T 2).coeff m‖ ≤ 1 :=
    norm_coeff_le_of_mvpoly_lem_5 (mvpoly_norm_le_of_prime_lem_5 (by simp)) (hT 2)
  have h_step_10271 : ‖(MvPolynomial.C 1 - T 2).coeff 0‖ = 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_pos rfl]
    exact norm_eq_of_prime_lem_17 aux_sym_10464
  have h_step_4437 := mvpoly_aeval_eq_of_valuation_lem_5 (H.u α) x q hcst h_step_55359 hxq aux_sym_5980 _ h_step_53592 h_step_10271
  have hUne : MvPolynomial.aeval x (MvPolynomial.C 1 - T 2) ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at h_step_4437; exact zero_ne_one h_step_4437
  refine ⟨e, he0, (MvPolynomial.C 1 - T 2) *
      (MvPolynomial.C e * S 0 - MvPolynomial.X 1 * S 1) +
      S 2 * (MvPolynomial.C e * T 0 - MvPolynomial.X 1 * T 1),
    B * (MvPolynomial.C 1 - T 2), ?_, norm_coeff_le_of_mvpoly_lem_3 hB h_step_53592, ?_, ?_⟩
  · exact norm_coeff_le_of_mvpoly_lem_2
      (norm_coeff_le_of_mvpoly_lem_3 h_step_53592 (norm_coeff_le_of_mvpoly_lem_5 (norm_coeff_le_of_mvpoly_lem_3 (mvpoly_norm_le_of_prime_lem_5 h_step_38746)
        (hS 0)) (norm_coeff_le_of_mvpoly_lem_3 (mvpoly_norm_le_of_prime_lem_4 1) (hS 1))))
      (norm_coeff_le_of_mvpoly_lem_3 (hS 2) (norm_coeff_le_of_mvpoly_lem_5 (norm_coeff_le_of_mvpoly_lem_3 (mvpoly_norm_le_of_prime_lem_5 h_step_38746)
        (hT 0)) (norm_coeff_le_of_mvpoly_lem_3 (mvpoly_norm_le_of_prime_lem_4 1) (hT 1))))
  · have h : (B * (MvPolynomial.C 1 - T 2)).coeff 0 =
        B.coeff 0 * (MvPolynomial.C 1 - T 2).coeff 0 :=
      map_mul MvPolynomial.constantCoeff B _
    rw [h, norm_mul, hB0, h_step_10271, one_mul]
  · rw [← hx]
    simp only [map_add, map_mul, map_sub, map_one, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X] at hUne ⊢
    rw [mul_div_assoc', div_div, div_eq_div_iff (mul_ne_zero h_step_3820 hZne) (mul_ne_zero h_step_3820 hUne)]
    linear_combination (MvPolynomial.aeval x B) *
      (algebraMap (PadicAlgCl p) F e * (1 - MvPolynomial.aeval x (T 2)) * eA +
        (1 - MvPolynomial.aeval x (T 2)) * MvPolynomial.aeval x (S 1) * hw +
        algebraMap (PadicAlgCl p) F e * MvPolynomial.aeval x (S 2) * aux_sym_3847 +
        MvPolynomial.aeval x (S 2) * MvPolynomial.aeval x (T 1) * hw)

theorem mem_of_ideal_lem_67 {R : Type} [CommRing R] (I : Ideal R) {Q d y : R} (hQ : Q ∈ I)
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

theorem ideal_mem_lem_5 {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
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

namespace IntermediateFieldValuationNs42

def intermediateFieldSubringPrimeDef {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Subring (PadicAlgCl p) where
  carrier := {x | x ∈ L ∧ ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨L.mul_mem ha.1 hb.1, by
    rw [norm_mul]; exact (mul_le_mul ha.2 hb.2 (norm_nonneg _) zero_le_one).trans (by norm_num)⟩
  one_mem' := ⟨L.one_mem, by simp⟩
  add_mem' {a b} ha hb := ⟨L.add_mem ha.1 hb.1,
    (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨L.zero_mem, by simp⟩
  neg_mem' {a} ha := ⟨L.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

theorem finrank_norm_eq_of_intermediate_field_lem_2 {p : ℕ} [Fact p.Prime]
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
  have aux_sym_5406 : ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
    rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
      Real.rpow_inv_natCast_pow (norm_nonneg _) hpos.ne']
  refine ⟨-((minpoly ℚ_[p] x).coeff 0).valuation * k, ?_⟩
  rw [hk, pow_mul, aux_sym_5406, Padic.norm_eq_zpow_neg_valuation hc, ← zpow_natCast, ← zpow_mul]

theorem eq_of_intermediate_field_prime_lem {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p))
    {x y : PadicAlgCl p} (hx : x ∈ intermediateFieldSubringPrimeDef L) (hy : y ∈ intermediateFieldSubringPrimeDef L)
    (h0 : y ≠ 0) (hxy : ‖x‖ ≤ ‖y‖) : ∃ w ∈ intermediateFieldSubringPrimeDef L, x = y * w := by
  refine ⟨x * y⁻¹, ⟨L.mul_mem hx.1 (L.inv_mem hy.1), ?_⟩, by field_simp⟩
  rw [norm_mul, norm_inv]
  exact mul_inv_le_one_of_le₀ hxy (norm_nonneg _)

theorem of_intermediate_field_prime_lem_3 {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L] :
    IsPrincipalIdealRing (intermediateFieldSubringPrimeDef L) := by
  classical
  constructor
  intro I
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_isPrincipal
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hN : (finrank ℚ_[p] L).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hneg : ∀ (x : intermediateFieldSubringPrimeDef L) (m : ℤ),
      ‖(x : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial = (p : ℝ) ^ m → m ≤ 0 := by
    intro x m hm
    have h1 : (p : ℝ) ^ m ≤ 1 := hm ▸ pow_le_one₀ (norm_nonneg _) x.2.2
    by_contra h
    exact absurd h1 (not_le.mpr (one_lt_zpow₀ hp1 (lt_of_not_ge h)))
  have hex : ∃ k : ℕ, ∃ y ∈ I, y ≠ 0 ∧
      ‖(y : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial = (p : ℝ) ^ (-(k : ℤ)) := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨m, hm⟩ := finrank_norm_eq_of_intermediate_field_lem_2 L y.2.1 (fun h => hy0 (Subtype.ext h))
    have hle := hneg y m hm
    exact ⟨(-m).toNat, y, hy, hy0, by rw [hm]; congr 1; omega⟩
  obtain ⟨y, hy, hy0, hyk⟩ := Nat.find_spec hex
  refine ⟨y, le_antisymm ?_ ?_⟩
  · intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    obtain ⟨m, hm⟩ := finrank_norm_eq_of_intermediate_field_lem_2 L x.2.1 (fun h => hx0 (Subtype.ext h))
    have hle := hneg x m hm
    have aux_sym_2099 := Nat.find_min' hex (m := (-m).toNat) ⟨x, hx, hx0, by rw [hm]; congr 1; omega⟩
    have hxy : ‖(x : PadicAlgCl p)‖ ≤ ‖(y : PadicAlgCl p)‖ := by
      have h2 : ‖(x : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial ≤
          ‖(y : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial := by
        rw [hm, hyk]; exact zpow_le_zpow_right₀ hp1.le (by omega)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hN).mp h2
    obtain ⟨w, hw, hxw⟩ := eq_of_intermediate_field_prime_lem L x.2 y.2
      (fun h => hy0 (Subtype.ext h)) hxy
    rw [Submodule.mem_span_singleton]
    exact ⟨⟨w, hw⟩, Subtype.ext (by simp [hxw, mul_comm])⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hy

theorem subring_norm_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] (S : Finset (PadicAlgCl p)) :
    ∃ O : Subring (PadicAlgCl p), IsNoetherianRing O ∧ (∀ s ∈ S, ‖s‖ ≤ 1 → s ∈ O) ∧
      (∀ x ∈ O, ‖x‖ ≤ 1) ∧ ∀ x ∈ O, ∀ y ∈ O, y ≠ 0 → ‖x‖ ≤ ‖y‖ → ∃ w ∈ O, x = y * w := by
  classical
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (S : Set (PadicAlgCl p))) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have := of_intermediate_field_prime_lem_3 (IntermediateField.adjoin ℚ_[p] (S : Set (PadicAlgCl p)))
  refine ⟨intermediateFieldSubringPrimeDef (IntermediateField.adjoin ℚ_[p] (S : Set (PadicAlgCl p))),
    inferInstance, fun s hs h1 => ⟨IntermediateField.subset_adjoin _ _ hs, h1⟩,
    fun x hx => hx.2, fun x hx y hy h0 hxy => eq_of_intermediate_field_prime_lem _ hx hy h0 hxy⟩

theorem prod_lt_of_valuation_finset_lem_2 {A Γ₀ : Type*} [CommRing A] [LinearOrderedCommGroupWithZero Γ₀]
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

theorem mvpoly_eval_lt_of_valuation_lem_2 {A Γ₀ R : Type*} [CommRing A]
    [LinearOrderedCommGroupWithZero Γ₀] [CommRing R] (v : Valuation A Γ₀) (f : R →+* A)
    (P : MvPolynomial (Fin 3) R) (hP : ∀ m, v (f (P.coeff m)) ≤ 1) (x y : Fin 3 → A)
    (hx : ∀ i, v (x i) ≤ 1) (hy : ∀ i, v (y i) ≤ 1) (hxy : ∀ i, v (x i - y i) < 1) :
    v (MvPolynomial.eval₂ f x P - MvPolynomial.eval₂ f y P) < 1 := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt v one_ne_zero fun d _ => ?_
  rw [← mul_sub, map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hP d)) ?_
  refine prod_lt_of_valuation_finset_lem_2 v Finset.univ (fun i => x i ^ d i) (fun i => y i ^ d i)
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

theorem norm_le_of_prime_lem_9 {p : ℕ} [Fact p.Prime] (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (norm_le_of_prime_lem_41 _ _).trans (max_le ih (by simp))

theorem mvpoly_norm_lt_of_prime_lem_9 {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p))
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
      have aux_sym_8200 : ∏ i, ‖x i ^ d i‖ < 1 := by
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
        _ < 1 := by rw [one_mul]; exact aux_sym_8200
  by_cases hs : P.support = ∅
  · rw [hs]; simp
  · have aux_sym_8036 : P.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    set C := P.support.sup' aux_sym_8036 fun d => ‖P.coeff d * ∏ i, x i ^ d i‖ with hC
    have aux_sym_9197 : C < 1 := (Finset.sup'_lt_iff aux_sym_8036).mpr fun d _ => term d
    have aux_sym_9176 : 0 ≤ C := le_trans (norm_nonneg _)
      (Finset.le_sup' (fun d => ‖P.coeff d * ∏ i, x i ^ d i‖) aux_sym_8036.choose_spec)
    exact lt_of_le_of_lt (norm_sum_le_of_prime_lem_6 _ _ C aux_sym_9176 fun d hd =>
      Finset.le_sup' (fun d => ‖P.coeff d * ∏ i, x i ^ d i‖) hd) aux_sym_9197

theorem mvpoly_norm_lt_of_derivation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : AuxNs454 z (0 : PadicAlgCl p) η Φ)
    (H : AuxStruct28 D z 0) (hF : H.AuxNs1035 η) :
    ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ MvPolynomial.eval ![0, 0, t] Φ = t ∧
      ‖1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)‖ = 1 := by
  classical
  set ι := algebraMap (PadicAlgCl p) F with hι
  have hIn : AuxStruct101 (0 : PadicAlgCl p) 0 := ⟨by simp, Or.inl rfl⟩
  obtain ⟨t, ht, hη⟩ := hF.value 0 hIn
  obtain ⟨hc, hz⟩ := alg_hom_ne_zero_of_derivation_prime_lem_2 H hIn
  rw [map_zero, sub_zero] at hz
  have hc1 : ∀ s : PadicAlgCl p, H.u 0 (ι s) ≤ 1 := by
    intro s
    by_cases hs : s = 0
    · rw [hs, map_zero, Valuation.map_zero]; exact zero_le
    · exact (hc s hs).le
  have h_step_45079 : H.u 0 η ≤ 1 := by
    have e : η = (η - ι t) + ι t := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hη.le (hc1 t))
  have aux_sym_5102 : η = MvPolynomial.eval₂ ι ![z, 0, η] Φ := by
    have := hE.root
    rw [map_zero, zero_div, MvPolynomial.aeval_def] at this
    exact this
  have aux_sym_1515 : ι (MvPolynomial.eval ![0, 0, t] Φ) =
      MvPolynomial.eval₂ ι (ι ∘ ![0, 0, t]) Φ := by
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
    rfl
  have hdiff : H.u 0 (η - ι (MvPolynomial.eval ![0, 0, t] Φ)) < 1 := by
    rw [aux_sym_1515]
    conv_lhs => rw [aux_sym_5102]
    refine mvpoly_eval_lt_of_valuation_lem_2 (H.u 0) ι Φ (fun m => hc1 _) _ _ ?_ ?_ ?_
    · intro i; fin_cases i
      · exact hz.le
      · simp
      · exact h_step_45079
    · intro i; exact hc1 _
    · intro i; fin_cases i
      · simpa using hz
      · simp
      · simpa using hη
  have hfix : MvPolynomial.eval ![0, 0, t] Φ = t := by
    by_contra aux_sym_8036
    have hne' : t - MvPolynomial.eval ![0, 0, t] Φ ≠ 0 := sub_ne_zero.mpr (Ne.symm aux_sym_8036)
    have h1 := hc _ hne'
    have e : ι (t - MvPolynomial.eval ![0, 0, t] Φ) =
        (η - ι (MvPolynomial.eval ![0, 0, t] Φ)) - (η - ι t) := by
      rw [map_sub]; ring
    rw [e] at h1
    have h2 := Valuation.map_sub (H.u 0) (η - ι (MvPolynomial.eval ![0, 0, t] Φ)) (η - ι t)
    rw [h1] at h2
    exact absurd (lt_of_le_of_lt h2 (max_lt hdiff hη)) (lt_irrefl 1)
  refine ⟨t, ht, hfix, ?_⟩
  have h_step_41736 : ‖MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)‖ < 1 := by
    refine mvpoly_norm_lt_of_prime_lem_9 _ (fun m => ?_) ?_ _ ?_
    · rw [MvPolynomial.coeff_pderiv, norm_mul]
      refine (mul_le_mul_of_nonneg_right (hE.int _) (norm_nonneg _)).trans ?_
      rw [one_mul]; exact_mod_cast norm_le_of_prime_lem_9 _
    · rw [MvPolynomial.coeff_pderiv]
      simpa using hE.one
    · intro i; fin_cases i <;> simp [ht]
  set e := MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)
  apply le_antisymm
  · have := norm_le_of_prime_lem_41 (1 : PadicAlgCl p) (-e)
    rw [← sub_eq_add_neg, norm_neg, norm_one] at this
    exact this.trans (max_le le_rfl h_step_41736.le)
  · have := norm_le_of_prime_lem_41 (1 - e) e
    rw [sub_add_cancel, norm_one] at this
    by_contra hlt
    rw [not_le] at hlt
    exact absurd (this.trans_lt (max_lt hlt h_step_41736)) (lt_irrefl 1)

theorem mvpoly_poly_of_ring_hom_lem_3 {R B : Type} [CommRing R] [CommRing B] (ι : R →+* B)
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

theorem mvpoly_poly_lem_25 {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R)
    (E : R[X]) :
    eval E (MvPolynomial.eval₂ (C.comp C) ![C X, C 0, (X : R[X][X])] P) =
      MvPolynomial.eval₂ C ![X, 0, E] P := by
  rw [← coe_evalRingHom, MvPolynomial.hom_eval₂]
  congr 1
  · ext r
    simp
  · funext i
    fin_cases i <;> simp

theorem mvpoly_coeff_eq_of_poly_lem_8 {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R)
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

theorem mvpoly_poly_eq_lem_47 {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R)
    {t w : R} (h0 : MvPolynomial.eval ![0, 0, t] P = t)
    (hu : w * (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 P)) = 1) :
    ∃ E : ℕ → R[X], ∀ N, (E N).coeff 0 = t ∧
      X ^ (N + 1) ∣ MvPolynomial.eval₂ C ![X, 0, E N] P - E N ∧
      X ^ (N + 1) ∣ E (N + 1) - E N := by
  set G : R[X] → R[X] := fun E => MvPolynomial.eval₂ C ![X, 0, E] P - E with hG
  set Ψ : R[X][X] := MvPolynomial.eval₂ (C.comp C) ![C X, C 0, (X : R[X][X])] P with hΨ
  have hg : ∀ E, (Ψ - X).eval E = G E := by
    intro E
    rw [eval_sub, eval_X, hΨ, mvpoly_poly_lem_25]
  have hd : ∀ E, (derivative (Ψ - X)).eval E =
      MvPolynomial.eval₂ C ![X, 0, E] (MvPolynomial.pderiv 2 P) - 1 := by
    intro E
    rw [derivative_sub, derivative_X, hΨ, mvpoly_poly_of_ring_hom_lem_3, eval_sub, eval_one,
      mvpoly_poly_lem_25]
  let E : ℕ → R[X] := fun N => Nat.rec (C t) (fun _ e => e + C w * G e) N
  have h_step_4308 : E 0 = C t := rfl
  have h_step_39188 : ∀ N, E (N + 1) = E N + C w * G (E N) := fun _ => rfl
  have key : ∀ N, (E N).coeff 0 = t ∧ X ^ (N + 1) ∣ G (E N) := by
    intro N
    induction N with
    | zero =>
      refine ⟨by simp [h_step_4308], ?_⟩
      rw [zero_add, pow_one, X_dvd_iff, h_step_4308, hG]
      simp only
      rw [coeff_sub, mvpoly_coeff_eq_of_poly_lem_8 P (coeff_C_zero), h0, coeff_C_zero, sub_self]
    | succ N ih =>
      obtain ⟨hc, h_step_37899⟩ := ih
      have hX : X ∣ G (E N) := (dvd_pow_self X (Nat.succ_ne_zero N)).trans h_step_37899
      have h_step_54353 : (G (E N)).coeff 0 = 0 := X_dvd_iff.mp hX
      refine ⟨?_, ?_⟩
      · rw [h_step_39188, coeff_add, coeff_C_mul, h_step_54353, mul_zero, add_zero, hc]
      · obtain ⟨Q, hQ⟩ := h_step_37899
        have hL : X ∣ 1 + (derivative (Ψ - X)).eval (E N) * C w := by
          rw [X_dvd_iff, hd, coeff_add, coeff_one_zero, mul_comm, coeff_C_mul, coeff_sub,
            coeff_one_zero, mvpoly_coeff_eq_of_poly_lem_8 (MvPolynomial.pderiv 2 P) hc]
          linear_combination -hu
        obtain ⟨L, hL⟩ := hL
        obtain ⟨k, hk⟩ := binomExpansion (Ψ - X) (E N) (C w * G (E N))
        rw [hg, hg, ← h_step_39188] at hk
        rw [hk, hQ]
        exact ⟨Q * L + k * C w ^ 2 * X ^ N * Q ^ 2, by linear_combination (X ^ (N + 1) * Q) * hL⟩
  refine ⟨E, fun N => ⟨(key N).1, (key N).2, ?_⟩⟩
  rw [h_step_39188, add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (key N).2 _

theorem mvpoly_aeval_of_poly_lem_3 {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (P : MvPolynomial (Fin 3) O) (E : O[X]) :
    MvPolynomial.aeval ![X, 0, E.map O.subtype] (MvPolynomial.map O.subtype P) =
      (MvPolynomial.eval₂ C ![X, 0, E] P).map O.subtype := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← coe_mapRingHom, MvPolynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun x => by simp
  · funext i
    fin_cases i <;> simp

theorem mvpoly_eval_of_subring_lem {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (P : MvPolynomial (Fin 3) O) (x : O) :
    MvPolynomial.eval ![0, 0, (x : PadicAlgCl p)] (MvPolynomial.map O.subtype P) =
      O.subtype (MvPolynomial.eval ![0, 0, x] P) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.hom_eval₂]
  congr 1
  funext i
  fin_cases i <;> simp


theorem mvpoly_coeff_eq_of_subring_lem {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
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
  have h_step_51736 : MvPolynomial.eval ![0, 0, (⟨t, ht⟩ : O)] P = ⟨t, ht⟩ :=
    Subtype.ext ((mvpoly_eval_of_subring_lem O P ⟨t, ht⟩).symm.trans h0)
  have hu' : (⟨w, hw⟩ : O) * (1 - MvPolynomial.eval ![0, 0, (⟨t, ht⟩ : O)]
      (MvPolynomial.pderiv 2 P)) = 1 := by
    rw [MvPolynomial.pderiv_map] at hu
    have h := mvpoly_eval_of_subring_lem O (MvPolynomial.pderiv 2 P) ⟨t, ht⟩
    apply Subtype.ext
    push_cast
    rw [h] at hu
    exact hu
  obtain ⟨E, hE⟩ := mvpoly_poly_eq_lem_47 P h_step_51736 hu'
  have hc : ∀ (f : O[X]) n, (f.map O.subtype).coeff n ∈ O := fun f n => by
    rw [coeff_map]
    exact SetLike.coe_mem _
  refine ⟨fun N => (E N).map O.subtype, fun N n => hc _ n, fun N => ?_, fun N => ?_,
    fun N => ?_⟩
  · rw [coeff_map, (hE N).1]
    rfl
  · obtain ⟨Q, hQ⟩ := (hE N).2.1
    refine ⟨(X * Q).map O.subtype, hc _, ?_⟩
    rw [mvpoly_aeval_of_poly_lem_3, ← Polynomial.map_sub, hQ, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_pow, map_X, pow_succ, mul_assoc]
  · obtain ⟨Q, hQ⟩ := (hE N).2.2
    refine ⟨(X * Q).map O.subtype, hc _, ?_⟩
    rw [← Polynomial.map_sub, hQ, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      map_X, pow_succ, mul_assoc]

theorem mvpoly_coeff_le_of_valuation_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (O : Subring (PadicAlgCl p)) (hO : ∀ x ∈ O, ‖x‖ ≤ 1)
    (w : Valuation F Γ) (hw1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → w (algebraMap _ F t) ≤ 1)
    (aux_sym_5848 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → w (algebraMap _ F t) < 1)
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hΦ : ∀ m, Φ.coeff m ∈ O)
    (aux_sym_3753 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) {z η : F} (hz : w z < 1) (hη : w η < 1)
    (aux_sym_5102 : η = MvPolynomial.aeval ![z, 0, η] Φ) (N : ℕ) (e q : (PadicAlgCl p)[X])
    (he : ∀ n, e.coeff n ∈ O) (he0 : ‖e.coeff 0‖ < 1) (hq : ∀ n, q.coeff n ∈ O)
    (hf : MvPolynomial.aeval ![X, 0, e] Φ - e = X ^ N * q) :
    ∃ Q : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, Q.coeff m ∈ O) ∧
      w (MvPolynomial.aeval ![z, 0, η] Q) < 1 ∧
      (1 - MvPolynomial.aeval ![z, 0, η] Q) * (η - aeval z e) = z ^ N * aeval z q ∧
      w (η - aeval z e) ≤ w z ^ N := by
  classical
  set K := PadicAlgCl p
  set S : MvPolynomial (Fin 3) K := Polynomial.aeval (MvPolynomial.X 0) e with h_step_38171
  set Q : MvPolynomial (Fin 3) K := ∑ m ∈ Φ.support, MvPolynomial.C (Φ.coeff m) *
    MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
    ∑ i ∈ Finset.range (m 2), MvPolynomial.X 2 ^ i * S ^ (m 2 - 1 - i) with h_step_49587
  set E : F := aeval z e with h_step_41183
  set T : Subring (MvPolynomial (Fin 3) K) := (MvPolynomial.map O.subtype).range
  have hX : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin 3) K) ∈ T :=
    fun i => ⟨MvPolynomial.X i, MvPolynomial.map_X _ _⟩
  have hC : ∀ c ∈ O, (MvPolynomial.C c : MvPolynomial (Fin 3) K) ∈ T :=
    fun c hc => ⟨MvPolynomial.C ⟨c, hc⟩, MvPolynomial.map_C _ _⟩
  have hS : S ∈ T := by
    rw [h_step_38171, aeval_eq_sum_range]
    refine T.sum_mem fun i _ => ?_
    rw [MvPolynomial.smul_eq_C_mul]
    exact T.mul_mem (hC _ (he i)) (T.pow_mem (hX 0) _)
  have h_step_49029 : Q ∈ T := by
    refine T.sum_mem fun m _ => ?_
    refine T.mul_mem (T.mul_mem (T.mul_mem (hC _ (hΦ m)) (T.pow_mem (hX 0) _))
      (T.pow_mem (hX 1) _)) (T.sum_mem fun i _ => ?_)
    exact T.mul_mem (T.pow_mem (hX 2) _) (T.pow_mem hS _)
  have h_step_35753 : MvPolynomial.aeval ![z, 0, η] S = E := by
    rw [h_step_38171, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    rfl
  have h_step_40344 : MvPolynomial.aeval ![z, 0, η] Q = ∑ m ∈ Φ.support, algebraMap K F (Φ.coeff m) *
      z ^ m 0 * 0 ^ m 1 * ∑ i ∈ Finset.range (m 2), η ^ i * E ^ (m 2 - 1 - i) := by
    simp only [h_step_49587, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, h_step_35753]
    rfl
  have h_step_6565 : ∀ a : Fin 3 → F, MvPolynomial.aeval a Φ = ∑ m ∈ Φ.support,
      algebraMap K F (Φ.coeff m) * (a 0 ^ m 0 * a 1 ^ m 1 * a 2 ^ m 2) := by
    intro a
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
    simp [Fin.prod_univ_three]
    rfl
  have hdiff : MvPolynomial.aeval ![z, 0, η] Q * (η - E) =
      MvPolynomial.aeval ![z, 0, η] Φ - MvPolynomial.aeval ![z, 0, E] Φ := by
    rw [h_step_40344, h_step_6565, h_step_6565, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc, geom_sum₂_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hfv : MvPolynomial.aeval ![z, 0, E] Φ - E = z ^ N * aeval z q := by
    have h := congrArg (Polynomial.aeval z) hf
    rw [map_sub, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, map_mul, map_pow, aeval_X] at h
    have h_step_55675 : (fun i => (Polynomial.aeval z) (![X, 0, e] i)) = ![z, 0, E] := by
      funext i
      fin_cases i <;> simp [h_step_41183]
    rw [h_step_55675] at h
    exact h
  have aux_sym_8526 : (1 - MvPolynomial.aeval ![z, 0, η] Q) * (η - E) = z ^ N * aeval z q := by
    linear_combination aux_sym_5102 - hdiff + hfv
  have hlt : ∀ a b : Γ, a ≤ 1 → b < 1 → a * b < 1 :=
    fun a b ha hb => (mul_le_of_le_one_left' ha).trans_lt hb
  have hlt' : ∀ a b : Γ, a < 1 → b ≤ 1 → a * b < 1 :=
    fun a b ha hb => by rw [mul_comm]; exact hlt b a hb ha
  have hc : ∀ m, w (algebraMap K F (Φ.coeff m)) ≤ 1 := fun m => hw1 _ (hO _ (hΦ m))
  have hE : w E < 1 := by
    rw [h_step_41183, aeval_eq_sum_range]
    refine w.map_sum_lt one_ne_zero fun i _ => ?_
    rw [Algebra.smul_def, w.map_mul, w.map_pow]
    rcases i with _ | i
    · rw [pow_zero, mul_one]
      exact aux_sym_5848 _ he0
    · exact hlt _ _ (hw1 _ (hO _ (he _))) (pow_lt_one' hz (Nat.succ_ne_zero _))
  have hqv : w (aeval z q) ≤ 1 := by
    rw [aeval_eq_sum_range]
    refine w.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, w.map_mul, w.map_pow]
    exact mul_le_one' (hw1 _ (hO _ (hq _))) (pow_le_one' hz.le _)
  have h_step_37359 : w (MvPolynomial.aeval ![z, 0, η] Q) < 1 := by
    rw [h_step_40344]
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
          simpa using aux_sym_5848 _ aux_sym_3753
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
  have h_step_4173 : w (1 - MvPolynomial.aeval ![z, 0, η] Q) = 1 := w.map_one_sub_of_lt h_step_37359
  refine ⟨Q, ?_, h_step_37359, aux_sym_8526, ?_⟩
  · obtain ⟨Q', hQ'⟩ := h_step_49029
    intro m
    rw [← hQ', MvPolynomial.coeff_map]
    exact (Q'.coeff m).2
  · have h := congrArg w aux_sym_8526
    rw [w.map_mul, h_step_4173, one_mul, w.map_mul, w.map_pow] at h
    rw [h]
    exact mul_le_of_le_one_right' hqv

theorem of_prime_lem_138 {p : ℕ} [Fact p.Prime] (e : ℕ → (PadicAlgCl p)[X])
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

theorem mvpoly_coeff_eq_of_prime_lem_5 {p : ℕ} [Fact p.Prime]
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (a b : (PadicAlgCl p)[X]) (N : ℕ)
    (h : X ^ N ∣ a - b) (n : ℕ) (hn : n < N) :
    (MvPolynomial.aeval ![X, 0, a] A).coeff n = (MvPolynomial.aeval ![X, 0, b] A).coeff n := by
  have hab : Ideal.Quotient.mkₐ (PadicAlgCl p) (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) a =
      Ideal.Quotient.mkₐ (PadicAlgCl p) (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) b := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact h
  have h_step_55675 : (fun i => Ideal.Quotient.mkₐ (PadicAlgCl p)
      (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) (![X, 0, a] i)) =
      fun i => Ideal.Quotient.mkₐ (PadicAlgCl p)
        (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) (![X, 0, b] i) := by
    funext i
    fin_cases i <;> simp [hab]
  have h2 := MvPolynomial.comp_aeval_apply ![X, 0, a]
    (Ideal.Quotient.mkₐ (PadicAlgCl p) (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N})) A
  rw [h_step_55675, ← MvPolynomial.comp_aeval_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at h2
  have h3 := Polynomial.X_pow_dvd_iff.mp h2 n hn
  rw [Polynomial.coeff_sub, sub_eq_zero] at h3
  exact h3

theorem mvpoly_aeval_le_of_valuation_lem_21 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, v (algebraMap (PadicAlgCl p) F (A.coeff m)) ≤ 1) (x y : Fin 3 → F) (c : Γ)
    (hx : ∀ i, v (x i) ≤ 1) (hy : ∀ i, v (y i) ≤ 1) (hxy : ∀ i, v (x i - y i) ≤ c) :
    v (MvPolynomial.aeval x A - MvPolynomial.aeval y A) ≤ c := by
  let S : Submonoid (F × F) :=
    { carrier := {q | v q.1 ≤ 1 ∧ v q.2 ≤ 1 ∧ v (q.1 - q.2) ≤ c}
      one_mem' := by simp
      mul_mem' := by
        rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨ha, ha', aux_sym_9233⟩ ⟨hb, hb', h_step_51704⟩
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
            calc v a * v (b - b') ≤ 1 * c := mul_le_mul' ha h_step_51704
              _ = c := one_mul c
          · rw [map_mul]
            calc v (a - a') * v b' ≤ c * 1 := mul_le_mul' aux_sym_9233 hb'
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

theorem alg_hom_norm_iff_of_valuation_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap _ F t)) = Real.log ‖t‖)
    (s t : PadicAlgCl p) :
    v (algebraMap _ F s) ≤ v (algebraMap _ F t) ↔ ‖s‖ ≤ ‖t‖ := by
  by_cases hs : s = 0
  · simp [hs]
  by_cases ht : t = 0
  · simp [ht, hs]
  rw [alg_hom_lem_109 v hr hn hs, alg_hom_lem_109 v hr hn ht, aux_lem_19054]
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

theorem mvpoly_norm_le_of_derivation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    (H : AuxStruct28 D z 0) (hF : H.AuxNs1035 η) (e : ℕ → (PadicAlgCl p)[X])
    (he : ∀ N n, ‖(e N).coeff n‖ ≤ 1)
    (hs : ∀ N, ∃ q : (PadicAlgCl p)[X], (∀ n, ‖q.coeff n‖ ≤ 1) ∧ e (N + 1) - e N = X ^ N * q)
    (h_step_18966 : ∀ N (ρ : PadicAlgCl p), aux_sym_7570 0 0 ρ →
      H.v 0 ρ (η - aeval z (e N)) ≤ H.v 0 ρ z ^ N)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) {C : PadicAlgCl p}
    (hC : C ≠ 0) (aux_sym_6589 : ∀ ρ : PadicAlgCl p, aux_sym_7570 0 0 ρ →
      H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] A) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F C))
    (N n : ℕ) (hn : n < N) :
    ‖(MvPolynomial.aeval ![X, 0, e N] A).coeff n‖ ≤ ‖C‖ := by
  have hs' : ∀ K, ∃ q : (PadicAlgCl p)[X], e (K + 1) - e K = X ^ K * q :=
    fun K => (hs K).imp fun q hq => hq.2
  set f : ℕ → (PadicAlgCl p)[X] := fun M => MvPolynomial.aeval ![X, 0, e M] A with h_step_21895
  show ‖(f N).coeff n‖ ≤ ‖C‖
  have h_step_9145 : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have key : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → ‖(f N).coeff n‖ * ‖ρ‖ ^ n ≤ ‖C‖ := by
    intro ρ h_step_22640 h_step_36804
    have h_step_37854 : aux_sym_7570 0 0 ρ := ⟨Or.inr rfl, h_step_22640, h_step_36804, by simpa using norm_pos_iff.mpr h_step_22640⟩
    obtain ⟨M0, aux_sym_7333⟩ := exists_pow_lt_of_lt_one h_step_9145 h_step_36804
    have h_step_42645 : ‖ρ‖ ^ (max N M0) ≤ ‖C‖ :=
      (pow_le_pow_of_le_one (norm_nonneg _) h_step_36804.le (le_max_right _ _)).trans aux_sym_7333.le
    have hr := H.real 0 ρ
    have hnm := H.norm 0 ρ
    have hcmp := alg_hom_norm_iff_of_valuation_lem_2 (H.v 0 ρ) hr hnm
    have aux_sym_3753 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v 0 ρ (algebraMap _ F t) ≤ 1 := fun t ht => by
      have h1 := (hcmp t 1).mpr (by simpa using ht)
      simpa using h1
    have hz : H.v 0 ρ z = H.v 0 ρ (algebraMap _ F ρ) := by
      have h1 := aeval_lem_30 H h_step_37854 X
      rw [aeval_X] at h1
      rw [h1, alg_hom_lem_109 (H.v 0 ρ) hr hnm h_step_22640]
      simp [aux_sym_10943, ex]
    have aux_sym_10234 : H.v 0 ρ z ≤ 1 := by
      rw [hz]
      exact aux_sym_3753 ρ h_step_36804.le
    have aux_sym_8159 : ∀ P : (PadicAlgCl p)[X], (∀ k, ‖P.coeff k‖ ≤ 1) → H.v 0 ρ (aeval z P) ≤ 1 := by
      intro P hP
      rw [aeval_eq_sum_range]
      refine (H.v 0 ρ).map_sum_le fun k _ => ?_
      rw [Algebra.smul_def, map_mul, map_pow]
      exact mul_le_one' (aux_sym_3753 _ (hP k)) (pow_le_one' aux_sym_10234 _)
    have h_step_51645 : (fun i => aeval z (![X, 0, e (max N M0)] i)) =
        ![z, 0, aeval z (e (max N M0))] := by
      funext i
      fin_cases i <;> simp
    have hfM : aeval z (f (max N M0)) = MvPolynomial.aeval ![z, 0, aeval z (e (max N M0))] A := by
      show aeval z (MvPolynomial.aeval ![X, 0, e (max N M0)] A) = _
      rw [MvPolynomial.comp_aeval_apply, h_step_51645]
    have hdiff : H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] A - aeval z (f (max N M0))) ≤
        H.v 0 ρ (algebraMap _ F (ρ ^ (max N M0))) := by
      rw [hfM, map_pow, map_pow, ← hz]
      refine (mvpoly_aeval_le_of_valuation_lem_21 (H.v 0 ρ) A (fun m => aux_sym_3753 _ (hA m)) _ _ _ ?_ ?_ ?_).trans
        (h_step_18966 (max N M0) ρ h_step_37854)
      · intro i
        fin_cases i
        · simpa using aux_sym_10234
        · simp
        · simpa using (hF.small 0 ρ h_step_37854).le
      · intro i
        fin_cases i
        · simpa using aux_sym_10234
        · simp
        · simpa using aux_sym_8159 (e (max N M0)) (he (max N M0))
      · intro i
        fin_cases i <;> simp
    have h_step_1309 : H.v 0 ρ (aeval z (f (max N M0))) ≤
        max (H.v 0 ρ (algebraMap _ F C)) (H.v 0 ρ (algebraMap _ F (ρ ^ (max N M0)))) := by
      have e' : aeval z (f (max N M0)) = MvPolynomial.aeval ![z, 0, η] A -
          (MvPolynomial.aeval ![z, 0, η] A - aeval z (f (max N M0))) := by ring
      rw [e']
      exact ((H.v 0 ρ).map_sub _ _).trans (max_le_max (aux_sym_6589 ρ h_step_37854) hdiff)
    by_cases ha : (f N).coeff n = 0
    · rw [ha, norm_zero, zero_mul]
      exact h_step_9145.le
    have haM : (f (max N M0)).coeff n = (f N).coeff n :=
      mvpoly_coeff_eq_of_prime_lem_5 A (e (max N M0)) (e N) N
        (of_prime_lem_138 e hs' N (max N M0) (le_max_left _ _)) n hn
    have hex : ex 0 (f (max N M0)) = f (max N M0) := by simp [ex]
    have hle := norm_log_le_of_prime_lem_3 (0 : PadicAlgCl p) (Real.log ‖ρ‖) 0 (f (max N M0)) n
      (by rw [hex, haM]; exact ha)
    rw [hex, haM, ← aeval_lem_30 H h_step_37854] at hle
    have aux_sym_1515 : H.v 0 ρ (algebraMap _ F ((f N).coeff n * ρ ^ n)) =
        mk (Real.log ‖(f N).coeff n‖ + (n : ℝ) * Real.log ‖ρ‖) ((0 : ℤ) * (n : ℤ)) := by
      rw [alg_hom_lem_109 (H.v 0 ρ) hr hnm (mul_ne_zero ha (pow_ne_zero _ h_step_22640)), norm_mul, norm_pow,
        Real.log_mul (norm_ne_zero_iff.mpr ha) (pow_ne_zero _ (norm_ne_zero_iff.mpr h_step_22640)),
        Real.log_pow, zero_mul]
    rw [← aux_sym_1515] at hle
    rcases le_max_iff.mp (hle.trans h_step_1309) with h | h
    · rw [← norm_pow, ← norm_mul]
      exact (hcmp _ _).mp h
    · rw [← norm_pow, ← norm_mul]
      exact ((hcmp _ _).mp h).trans (by rw [norm_pow]; exact h_step_42645)
  refine not_lt.mp fun hlt => ?_
  obtain ⟨q, aux_sym_2439, aux_sym_1386⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hr1 : 1 < ‖(f N).coeff n‖ / ‖C‖ := (one_lt_div h_step_9145).mpr hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((‖q‖ ^ n)⁻¹) hr1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq q (Nat.succ_pos k)
  have h_step_54782 : ‖ρ‖ ^ (k + 1) = ‖q‖ := by rw [← norm_pow, hρ]
  have h_step_22640 : ρ ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (Nat.succ_ne_zero k)] at h_step_54782
    rw [← h_step_54782] at aux_sym_2439
    exact lt_irrefl _ aux_sym_2439
  have h_step_36804 : ‖ρ‖ < 1 := by
    refine not_le.mp fun h1 => ?_
    have := one_le_pow₀ (n := k + 1) h1
    rw [h_step_54782] at this
    exact absurd aux_sym_1386 (not_lt.mpr this)
  have h_step_11414 : ‖(f N).coeff n‖ ^ (k + 1) * ‖q‖ ^ n ≤ ‖C‖ ^ (k + 1) := by
    calc ‖(f N).coeff n‖ ^ (k + 1) * ‖q‖ ^ n = (‖(f N).coeff n‖ * ‖ρ‖ ^ n) ^ (k + 1) := by
          rw [mul_pow, ← pow_mul, mul_comm n, pow_mul, h_step_54782]
      _ ≤ ‖C‖ ^ (k + 1) := pow_le_pow_left₀ (by positivity) (key ρ h_step_22640 h_step_36804) (k + 1)
  have aux_sym_5980 : 0 < ‖q‖ ^ n := pow_pos aux_sym_2439 n
  have h1 : (‖q‖ ^ n)⁻¹ < (‖(f N).coeff n‖ / ‖C‖) ^ (k + 1) :=
    hk.trans_le (pow_le_pow_right₀ hr1.le (Nat.le_succ k))
  have h2 : 1 < (‖(f N).coeff n‖ / ‖C‖) ^ (k + 1) * ‖q‖ ^ n := by
    calc (1 : ℝ) = (‖q‖ ^ n)⁻¹ * ‖q‖ ^ n := (inv_mul_cancel₀ aux_sym_5980.ne').symm
      _ < _ := mul_lt_mul_of_pos_right h1 aux_sym_5980
  have h3 : (‖(f N).coeff n‖ / ‖C‖) ^ (k + 1) * ‖q‖ ^ n ≤ 1 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_one (pow_pos h_step_9145 _)]
    exact h_step_11414
  exact absurd h2 (not_lt.mpr h3)

theorem mvpoly_eq_of_subring_coeff_lem_2 {K : Type} [CommRing K] (O : Subring K)
    (A : MvPolynomial (Fin 3) K) (hA : ∀ m, A.coeff m ∈ O) :
    ∃ A' : MvPolynomial (Fin 3) O, MvPolynomial.map O.subtype A' = A := by
  refine ⟨∑ m ∈ A.support, MvPolynomial.monomial m ⟨A.coeff m, hA m⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.as_sum A]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial]
  rfl

theorem poly_eq_of_subring_coeff_lem {K : Type} [CommRing K] (O : Subring K) (e : K[X])
    (he : ∀ n, e.coeff n ∈ O) : ∃ e' : O[X], Polynomial.map O.subtype e' = e :=
  (Polynomial.mem_lifts e).1 ((Polynomial.lifts_iff_coeff_lifts e).2 fun n => ⟨⟨_, he n⟩, rfl⟩)

theorem mvpoly_aeval_eq_lem_7 {R : Type} [CommRing R] (A : MvPolynomial (Fin 3) R)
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

theorem mvpoly_aeval_of_ring_hom_lem_3 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (w : Fin 3 → S) (v : Fin 3 → MvPolynomial (Fin 3) R) (P : MvPolynomial (Fin 3) R) :
    MvPolynomial.eval₂Hom φ w (MvPolynomial.aeval v P) =
      MvPolynomial.eval₂ φ (fun i => MvPolynomial.eval₂Hom φ w (v i)) P := by
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.eval₂Hom_bind₁, MvPolynomial.coe_eval₂Hom]

theorem mvpoly_coeff_eq_of_subring_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (O : Subring (PadicAlgCl p))
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, A.coeff m ∈ O)
    (e : (PadicAlgCl p)[X]) (he : ∀ n, e.coeff n ∈ O) (z η : F) :
    (∀ n, (MvPolynomial.aeval ![X, 0, e] A).coeff n ∈ O) ∧
      ∃ G : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, G.coeff m ∈ O) ∧
        MvPolynomial.aeval ![z, 0, η] A = aeval z (MvPolynomial.aeval ![X, 0, e] A) +
          (η - aeval z e) * MvPolynomial.aeval ![z, 0, η] G := by
  obtain ⟨A', rfl⟩ := mvpoly_eq_of_subring_coeff_lem_2 O A hA
  obtain ⟨e', rfl⟩ := poly_eq_of_subring_coeff_lem O e he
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
  obtain ⟨G', hG'⟩ := mvpoly_aeval_eq_lem_7 A'
    (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) e')
  refine ⟨MvPolynomial.map O.subtype G', fun m => ?_, ?_⟩
  · rw [MvPolynomial.coeff_map]
    exact SetLike.coe_mem _
  have hC : (MvPolynomial.eval₂Hom φ ![z, 0, η]).comp MvPolynomial.C = φ :=
    RingHom.ext fun x => by simp
  have aux_sym_5060 : ∀ P : MvPolynomial (Fin 3) O, MvPolynomial.aeval ![z, 0, η]
      (MvPolynomial.map O.subtype P) = MvPolynomial.eval₂ φ ![z, 0, η] P := fun P => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  have aux_sym_7719 : aeval z (Polynomial.map O.subtype e') = Polynomial.eval₂ φ z e' := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hE : MvPolynomial.eval₂Hom φ ![z, 0, η]
      (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) e') = Polynomial.eval₂ φ z e' := by
    rw [Polynomial.hom_eval₂, hC]
    simp
  have aux_sym_398 := congrArg (MvPolynomial.eval₂Hom φ ![z, 0, η]) hG'
  rw [map_sub, map_mul, map_sub, mvpoly_aeval_of_ring_hom_lem_3, mvpoly_aeval_of_ring_hom_lem_3, hE] at aux_sym_398
  have h_step_35130 : aeval z (Polynomial.map O.subtype (MvPolynomial.aeval ![X, 0, e'] A')) =
      MvPolynomial.eval₂ φ ![z, 0, Polynomial.eval₂ φ z e'] A' := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← Polynomial.coe_eval₂RingHom,
      MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun x => by simp [hφ]
    · funext i
      fin_cases i <;> simp
  have h_step_29447 : (fun i => MvPolynomial.eval₂Hom φ ![z, 0, η]
      (![MvPolynomial.X 0, 0, MvPolynomial.X 2] i)) = ![z, 0, η] := by
    funext i
    fin_cases i <;> simp
  have h_step_13197 : (fun i => MvPolynomial.eval₂Hom φ ![z, 0, η]
      (![MvPolynomial.X 0, 0, Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) e'] i)) =
      ![z, 0, Polynomial.eval₂ φ z e'] := by
    funext i
    fin_cases i
    · simp
    · simp
    · exact hE
  rw [h_step_29447, h_step_13197, MvPolynomial.eval₂Hom_X', MvPolynomial.coe_eval₂Hom] at aux_sym_398
  rw [h1, aux_sym_5060, aux_sym_5060, h_step_35130, aux_sym_7719]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at aux_sym_398
  linear_combination aux_sym_398

theorem poly_coeff_eq_of_subring_lem {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (aux_sym_2075 : ∀ x ∈ O, ∀ y ∈ O, y ≠ 0 → ‖x‖ ≤ ‖y‖ → ∃ w ∈ O, x = y * w)
    (f : (PadicAlgCl p)[X]) (hf : ∀ n, f.coeff n ∈ O) {C : PadicAlgCl p} (hC : C ∈ O)
    (aux_sym_9176 : C ≠ 0) (N : ℕ) (hN : ∀ n < N, ‖f.coeff n‖ ≤ ‖C‖) :
    ∃ P R : (PadicAlgCl p)[X], (∀ n, P.coeff n ∈ O) ∧ (∀ n, R.coeff n ∈ O) ∧
      f = Polynomial.C C * P + X ^ N * R := by
  have key : ∀ n, ∃ w ∈ O, n < N → f.coeff n = C * w := by
    intro n
    by_cases h : n < N
    · obtain ⟨w, hw, e⟩ := aux_sym_2075 _ (hf n) C hC aux_sym_9176 (hN n h)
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

theorem lt_of_valuation_subring_lem {F : Type} [Field F] (T : Subring F) [IsNoetherianRing T]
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
    obtain ⟨q, hq, aux_sym_1386, P, hP, R, hR, hqa⟩ := h N
    have h_step_18367 : (⟨y, hy⟩ : T) ^ N ∈ I ^ N :=
      Ideal.pow_mem_pow (show (⟨y, hy⟩ : T) ∈ I from hy1) N
    have h1 : (1 - (⟨q, hq⟩ : T)) * ⟨a, ha⟩ ∈ Ideal.span {(⟨c, hc⟩ : T)} ⊔ I ^ N := by
      have e : (1 - (⟨q, hq⟩ : T)) * ⟨a, ha⟩ =
          (⟨c, hc⟩ : T) * ⟨P, hP⟩ + (⟨y, hy⟩ : T) ^ N * ⟨R, hR⟩ :=
        Subtype.ext (by push_cast; exact hqa)
      rw [e]
      exact Ideal.add_mem _
        (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ h_step_18367))
    have h_step_23624 : (⟨q, hq⟩ : T) ^ N * ⟨a, ha⟩ ∈ Ideal.span {(⟨c, hc⟩ : T)} ⊔ I ^ N :=
      Ideal.mem_sup_right (Ideal.mul_mem_right _ _
        (Ideal.pow_mem_pow (show (⟨q, hq⟩ : T) ∈ I from aux_sym_1386) N))
    have e2 : (⟨a, ha⟩ : T) = (∑ i ∈ Finset.range N, (⟨q, hq⟩ : T) ^ i) *
        ((1 - ⟨q, hq⟩) * ⟨a, ha⟩) + (⟨q, hq⟩ : T) ^ N * ⟨a, ha⟩ := by
      rw [← mul_assoc, geom_sum_mul_neg]; ring
    rw [e2]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) h_step_23624
  obtain ⟨r, hr, hrx⟩ := ideal_mem_lem_5 I (⟨c, hc⟩ : T) ⟨a, ha⟩ key
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp hrx
  refine ⟨((1 - r : T) : F), (1 - r : T).2, (m : F), m.2, ?_, ?_⟩
  · have e : ((1 - r : T) : F) - 1 = -(r : F) := by push_cast; ring
    rw [e, Valuation.map_neg]
    exact hr
  · have e := congrArg (fun t : T => (t : F)) hm
    push_cast at e ⊢
    linear_combination -e

theorem mvpoly_alg_hom_eq_of_subring_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (O : Subring (PadicAlgCl p)) (z η : F) :
    (IsNoetherianRing O → IsNoetherianRing (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range) ∧
      (∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, P.coeff m ∈ O) →
        MvPolynomial.aeval ![z, 0, η] P ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range) ∧
      (∀ f : (PadicAlgCl p)[X], (∀ n, f.coeff n ∈ O) → aeval z f ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range) ∧
      ∀ g ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range, ∃ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, P.coeff m ∈ O) ∧
        g = MvPolynomial.aeval ![z, 0, η] P := by
  set ev := MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]
    with aux_sym_398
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
      ⟨MvPolynomial.C ⟨_, hf n⟩, by simp [aux_sym_398]⟩
    have hz : z ∈ ev.range := ⟨MvPolynomial.X 0, by simp [aux_sym_398]⟩
    rw [Algebra.smul_def]
    exact Subring.mul_mem _ hc (Subring.pow_mem _ hz n)
  · rintro g ⟨Q, rfl⟩
    refine ⟨MvPolynomial.map O.subtype Q, fun m => ?_, key Q⟩
    rw [MvPolynomial.coeff_map]
    exact (Q.coeff m).2

theorem mvpoly_aeval_le_of_valuation_lem_14 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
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

theorem alg_hom_norm_le_of_valuation_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap _ F t)) = Real.log ‖t‖) (t : PadicAlgCl p) :
    (‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1) ∧ (‖t‖ < 1 → v (algebraMap _ F t) < 1) := by
  by_cases ht : t = 0
  · simp [ht]
  rw [alg_hom_lem_109 v hr hn ht]
  have one : (1 : Γ) = mk 0 0 := rfl
  have hpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [one, aux_lem_19054]
    rcases (Real.log_nonpos hpos.le h).lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_rfl⟩
  · refine lt_of_not_ge fun h' => ?_
    rw [one, aux_lem_19054] at h'
    have := Real.log_neg hpos h
    rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem lt_of_derivation_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AuxStruct28 D z c) {ρ : PadicAlgCl p} (hρ : aux_sym_7570 c 0 ρ) : H.v 0 ρ z < 1 := by
  have h_step_22640 : ρ ≠ 0 := hρ.2.1
  have h_step_5537 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr h_step_22640
  have hg := H.aux_sym_3533 0 ρ hρ X
  simp only [aeval_X, map_zero, sub_zero, support_X, Finset.sup_singleton, coeff_X_one,
    map_one] at hg
  have hz : H.v 0 ρ z = H.v 0 ρ (z / algebraMap _ F ρ) * H.v 0 ρ (algebraMap _ F ρ) := by
    rw [← Valuation.map_mul, div_mul_cancel₀ _ h_step_5537]
  rw [hz, hg, one_mul]
  exact ((alg_hom_norm_le_of_valuation_lem_2 _ (H.real 0 ρ) (H.norm 0 ρ) ρ).2 hρ.2.2.1)

theorem mvpoly_aeval_lt_of_valuation_lem_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ)
    (h1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1)
    (h2 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → v (algebraMap _ F t) < 1) (x : Fin 3 → F)
    (hx : ∀ i, v (x i) < 1) (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (h0 : ‖P.coeff 0‖ < 1) : v (MvPolynomial.aeval x P) < 1 := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine v.map_sum_lt one_ne_zero fun d _ => ?_
  by_cases aux_sym_6653 : d = 0
  · subst aux_sym_6653
    simp only [Finsupp.support_zero, Finset.prod_empty, mul_one]
    exact h2 _ h0
  obtain ⟨j, hj⟩ : ∃ j, j ∈ d.support := by
    by_contra hc
    push Not at hc
    apply aux_sym_6653
    ext i
    simpa using hc i
  have hdj : d j ≠ 0 := Finsupp.mem_support_iff.mp hj
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdj
  have h_step_3961 : v (x j ^ d j) < 1 := by
    rw [v.map_pow, hk, pow_succ]
    calc v (x j) ^ k * v (x j) ≤ 1 * v (x j) := mul_le_mul' (pow_le_one' (hx j).le k) le_rfl
      _ < 1 := by rw [one_mul]; exact hx j
  have h_step_12352 : v (∏ i ∈ d.support.erase j, x i ^ d i) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one fun i _ => by rw [v.map_pow]; exact pow_le_one' (hx i).le _
  rw [← Finset.mul_prod_erase _ _ hj, v.map_mul, v.map_mul]
  calc v (algebraMap _ F (P.coeff d)) * (v (x j ^ d j) * v (∏ i ∈ d.support.erase j, x i ^ d i))
      ≤ 1 * (v (x j ^ d j) * 1) := mul_le_mul' (h1 _ (hP d)) (mul_le_mul' le_rfl h_step_12352)
    _ < 1 := by rw [one_mul, mul_one]; exact h_step_3961

theorem mvpoly_alg_hom_mem_of_derivation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    (H : AuxStruct28 D z 0) (hF : H.AuxNs1035 η) {ρ : PadicAlgCl p} (hρ : aux_sym_7570 0 0 ρ)
    (O : Subring (PadicAlgCl p)) (hO : ∀ x ∈ O, ‖x‖ ≤ 1)
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p)) (hB : ∀ m, ‖B.coeff m‖ ≤ 1)
    (hB0 : ‖B.coeff 0‖ = 1) {C : PadicAlgCl p} (hC : C ≠ 0) {s m : F}
    (hs : s ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range)
    (hm : m ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range)
    (hs1 : H.v 0 ρ (s - 1) < 1)
    (heq : s * MvPolynomial.aeval ![z, 0, η] A = algebraMap (PadicAlgCl p) F C * m) :
    MvPolynomial.aeval ![z, 0, η] A / MvPolynomial.aeval ![z, 0, η] B /
      algebraMap (PadicAlgCl p) F C ∈ aux_decl_367 z (0 : PadicAlgCl p) η := by
  classical
  set x : Fin 3 → F := ![z, 0, η] with hx
  have hcon := alg_hom_norm_le_of_valuation_lem_2 (H.v 0 ρ) (H.real 0 ρ) (H.norm 0 ρ)
  have hxi : ∀ i, H.v 0 ρ (x i) < 1 := by
    intro i
    fin_cases i
    · exact lt_of_derivation_prime_lem H hρ
    · simp [hx]
    · exact hF.small 0 ρ hρ
  have hx0 : (![z, algebraMap (PadicAlgCl p) F 0 / z, η] : Fin 3 → F) = x := by simp [hx]
  obtain ⟨S, rfl⟩ := hs
  obtain ⟨M, rfl⟩ := hm
  have aux_sym_398 : ∀ P : MvPolynomial (Fin 3) O,
      MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) x P =
        MvPolynomial.aeval x (MvPolynomial.map O.subtype P) := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  have hcoeff : ∀ (P : MvPolynomial (Fin 3) O) m, ‖(MvPolynomial.map O.subtype P).coeff m‖ ≤ 1 :=
    fun P m => by rw [MvPolynomial.coeff_map]; exact hO _ (P.coeff m).2
  rw [aux_sym_398 S] at hs1
  rw [aux_sym_398 S, aux_sym_398 M] at heq
  have h_step_55128 : (0 : F) ∈ aux_decl_367 z (0 : PadicAlgCl p) η := by
    refine ⟨0, 1, by simp, fun m => ?_, by simp, by simp⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have hs0 : MvPolynomial.aeval x (MvPolynomial.map O.subtype S) ≠ 0 := by
    intro h
    rw [h, zero_sub, Valuation.map_neg, Valuation.map_one] at hs1
    exact lt_irrefl _ hs1
  have hS0 : ‖(MvPolynomial.map O.subtype S).coeff 0‖ = 1 := by
    refine le_antisymm (hcoeff S 0) (le_of_not_gt fun hlt => ?_)
    have aux_sym_4595 := mvpoly_aeval_lt_of_valuation_lem_5 (H.v 0 ρ) (fun t => (hcon t).1) (fun t => (hcon t).2)
      x hxi (MvPolynomial.map O.subtype S) (hcoeff S) hlt
    have he := Valuation.map_eq_of_sub_lt (H.v 0 ρ) (by rw [Valuation.map_one]; exact hs1)
    rw [he, Valuation.map_one] at aux_sym_4595
    exact lt_irrefl _ aux_sym_4595
  by_cases hb : MvPolynomial.aeval x B = 0
  · rw [hb, div_zero, zero_div]
    exact h_step_55128
  have h_step_33746 : algebraMap (PadicAlgCl p) F C ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hC
  refine ⟨MvPolynomial.map O.subtype M, MvPolynomial.map O.subtype S * B, hcoeff M,
    fun m => ?_, ?_, ?_⟩
  · rw [MvPolynomial.coeff_mul]
    refine norm_sum_le_of_prime_lem_6 _ _ 1 zero_le_one fun i _ => ?_
    rw [norm_mul]
    exact (mul_le_mul (hcoeff S _) (hB _) (norm_nonneg _) zero_le_one).trans (by norm_num)
  · rw [← MvPolynomial.constantCoeff_eq, map_mul, norm_mul, MvPolynomial.constantCoeff_eq,
      MvPolynomial.constantCoeff_eq, hS0, hB0, one_mul]
  · rw [hx0, map_mul]
    field_simp
    linear_combination heq

theorem norm_lt_of_prime_lem {p : ℕ} [Fact p.Prime] :
    ‖((p : ℕ) : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem alg_hom_norm_le_of_valuation_lem_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap _ F t)) = Real.log ‖t‖) :
    (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1) ∧
      (∀ t : PadicAlgCl p, ‖t‖ < 1 → v (algebraMap _ F t) < 1) := by
  have h1 : (1 : Γ) = mk 0 0 := rfl
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · by_cases h0 : t = 0
    · simp [h0]
    rw [alg_hom_lem_109 v hr hn h0, h1, aux_lem_19054]
    rcases (Real.log_nonpos (norm_nonneg t) ht).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩
  · by_cases h0 : t = 0
    · simp [h0]
    rw [alg_hom_lem_109 v hr hn h0, h1, ← not_le, aux_lem_19054]
    have : Real.log ‖t‖ < 0 := Real.log_neg (norm_pos_iff.mpr h0) ht
    rintro (h | ⟨h, -⟩) <;> linarith

theorem alg_hom_norm_le_of_derivation_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : AuxStruct28 D z 0) :
    (∃ ρ : PadicAlgCl p, aux_sym_7570 0 0 ρ) ∧ ∀ ρ : PadicAlgCl p, aux_sym_7570 0 0 ρ →
      (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v 0 ρ (algebraMap _ F t) ≤ 1) ∧
      (∀ t : PadicAlgCl p, ‖t‖ < 1 → H.v 0 ρ (algebraMap _ F t) < 1) ∧ H.v 0 ρ z < 1 := by
  have hp := norm_lt_of_prime_lem (p := p)
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨⟨(p : PadicAlgCl p), Or.inr rfl, hp0, hp, ?_⟩, fun ρ hρ => ?_⟩
  · rw [norm_zero, max_eq_right (norm_nonneg _)]
    exact norm_pos_iff.mpr hp0
  obtain ⟨hle, hlt⟩ := alg_hom_norm_le_of_valuation_lem_5 (H.v 0 ρ) (H.real 0 ρ) (H.norm 0 ρ)
  refine ⟨hle, hlt, ?_⟩
  have h_step_22640 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ.2.1
  have hg := H.aux_sym_3533 0 ρ hρ X
  simp only [aeval_X, map_zero, sub_zero, support_X, Finset.sup_singleton, coeff_X_one,
    map_one] at hg
  calc H.v 0 ρ z = H.v 0 ρ (z / algebraMap _ F ρ * algebraMap _ F ρ) := by
        rw [div_mul_cancel₀ z h_step_22640]
    _ = H.v 0 ρ (algebraMap _ F ρ) := by rw [map_mul, hg, one_mul]
    _ < 1 := hlt ρ hρ.2.2.1

end IntermediateFieldValuationNs42

theorem alg_hom_mem_of_derivation_mvpoly_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : AuxNs454 z (0 : PadicAlgCl p) η Φ)
    (H : AuxStruct28 D z 0) (hF : H.AuxNs1035 η) {n : F} (hn : n ∈ aux_decl_367 z (0 : PadicAlgCl p) η)
    {C : PadicAlgCl p} (hC : C ≠ 0)
    (aux_sym_6589 : ∀ a ρ, aux_sym_7570 0 a ρ → H.v a ρ (n / algebraMap (PadicAlgCl p) F C) ≤ 1) :
    n / algebraMap (PadicAlgCl p) F C ∈ aux_decl_367 z (0 : PadicAlgCl p) η := by
  classical
  simp only [aux_decl_367, Set.mem_ofPred_eq] at hn
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hn
  have hx : (![z, algebraMap (PadicAlgCl p) F 0 / z, η] : Fin 3 → F) = ![z, 0, η] := by
    simp
  rw [hx] at aux_sym_6589 ⊢
  obtain ⟨⟨ρ₀, h_step_8417⟩, h_step_27226⟩ := IntermediateFieldValuationNs42.alg_hom_norm_le_of_derivation_lem_6 H
  by_cases h_step_24503 : MvPolynomial.aeval ![z, 0, η] B = 0
  · rw [h_step_24503, div_zero, zero_div]
    simp only [aux_decl_367, Set.mem_ofPred_eq]
    refine ⟨0, 1, fun m => by simp, fun m => ?_, by simp, by simp⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have h_step_9271 : algebraMap (PadicAlgCl p) F C ≠ 0 := by simpa using hC
  have h_step_3190 : ∀ ρ : PadicAlgCl p, aux_sym_7570 0 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] A) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F C) := by
    intro ρ hρ
    obtain ⟨h1, -, h3⟩ := h_step_27226 ρ hρ
    have hB1 : H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] B) ≤ 1 :=
      IntermediateFieldValuationNs42.mvpoly_aeval_le_of_valuation_lem_14 (H.v 0 ρ) h1 B hB _ (fun i => by
        fin_cases i <;> simp [h3.le, (hF.small 0 ρ hρ).le])
    have e : MvPolynomial.aeval ![z, 0, η] A = (MvPolynomial.aeval ![z, 0, η] A /
        MvPolynomial.aeval ![z, 0, η] B / algebraMap (PadicAlgCl p) F C) *
        algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, 0, η] B := by
      field_simp
    rw [e, map_mul, map_mul]
    calc _ ≤ 1 * H.v 0 ρ (algebraMap (PadicAlgCl p) F C) * 1 :=
          mul_le_mul' (mul_le_mul' (aux_sym_6589 0 ρ hρ) le_rfl) hB1
      _ = _ := by rw [one_mul, mul_one]
  obtain ⟨t, ht, aux_sym_5102, hunit⟩ := IntermediateFieldValuationNs42.mvpoly_norm_lt_of_derivation_lem hE H hF
  have hκ : (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hunit
    exact zero_ne_one hunit
  obtain ⟨O, h_step_23016, h_step_45050, h_step_33471, aux_sym_2075⟩ := IntermediateFieldValuationNs42.subring_norm_ne_zero_of_prime_lem
    (Φ.coeffs ∪ A.coeffs ∪
      {t, (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ))⁻¹, C, C⁻¹})
  have h_step_146 : ∀ m, Φ.coeff m ∈ O := by
    intro m
    by_cases h0 : Φ.coeff m = 0
    · rw [h0]; exact O.zero_mem
    · exact h_step_45050 _ (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
        (MvPolynomial.coeff_mem_coeffs m h0))))) (hE.int m)
  have h_step_16159 : ∀ m, A.coeff m ∈ O := by
    intro m
    by_cases h0 : A.coeff m = 0
    · rw [h0]; exact O.zero_mem
    · exact h_step_45050 _ (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
        (MvPolynomial.coeff_mem_coeffs m h0))))) (hA m)
  have h_step_38711 : t ∈ O := h_step_45050 t (by simp) ht.le
  have h_step_18087 : (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ))⁻¹ ∈ O :=
    h_step_45050 _ (by simp) (by rw [norm_inv, hunit, inv_one])
  obtain ⟨e, h_step_32639, he0, hfe, aux_sym_7598⟩ := IntermediateFieldValuationNs42.mvpoly_coeff_eq_of_subring_lem O Φ h_step_146 h_step_38711 h_step_18087 aux_sym_5102
    (inv_mul_cancel₀ hκ)
  have h_step_5919 : η = MvPolynomial.aeval ![z, 0, η] Φ := by
    have h := hE.root
    rwa [hx] at h
  have h_step_18966 : ∀ N (ρ : PadicAlgCl p), aux_sym_7570 0 0 ρ →
      H.v 0 ρ (η - aeval z (e N)) ≤ H.v 0 ρ z ^ N := by
    intro N ρ hρ
    obtain ⟨h1, h2, h3⟩ := h_step_27226 ρ hρ
    obtain ⟨q, h_step_54392, hq⟩ := hfe N
    obtain ⟨Q, -, -, -, hb⟩ := IntermediateFieldValuationNs42.mvpoly_coeff_le_of_valuation_lem_2 O h_step_33471 (H.v 0 ρ) h1 h2 Φ h_step_146
      hE.one h3 (hF.small 0 ρ hρ) h_step_5919 N (e N) q (h_step_32639 N) (by rw [he0 N]; exact ht) h_step_54392 hq
    exact hb
  have h_step_36023 : ∀ N n, n < N → ‖(MvPolynomial.aeval ![X, 0, e N] A).coeff n‖ ≤ ‖C‖ :=
    fun N n hn => IntermediateFieldValuationNs42.mvpoly_norm_le_of_derivation_lem H hF e (fun N n => h_step_33471 _ (h_step_32639 N n))
      (fun N => by
        obtain ⟨q, h_step_54392, hq⟩ := aux_sym_7598 N
        exact ⟨q, fun n => h_step_33471 _ (h_step_54392 n), hq⟩)
      h_step_18966 A hA hC h_step_3190 N n hn
  obtain ⟨h_step_30236, h_step_13802, h_step_16102, h_step_7668⟩ := IntermediateFieldValuationNs42.mvpoly_alg_hom_eq_of_subring_lem (F := F) O z η
  have := h_step_30236 h_step_23016
  obtain ⟨g1, g2, aux_sym_8244⟩ := h_step_27226 ρ₀ h_step_8417
  have h_step_33833 : ∀ g ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range, H.v 0 ρ₀ g ≤ 1 := by
    intro g hg
    obtain ⟨P, hP, rfl⟩ := h_step_7668 g hg
    exact IntermediateFieldValuationNs42.mvpoly_aeval_le_of_valuation_lem_14 (H.v 0 ρ₀) g1 P (fun m => h_step_33471 _ (hP m)) _
      (fun i => by fin_cases i <;> simp [aux_sym_8244.le, (hF.small 0 ρ₀ h_step_8417).le])
  by_cases aux_sym_9197 : ‖C‖ < 1
  · have aux_sym_8237 : C ∈ O := h_step_45050 C (by simp) aux_sym_9197.le
    have h_step_14040 : algebraMap (PadicAlgCl p) F C ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range := by
      simpa using h_step_13802 (MvPolynomial.C C) (fun m => by
        rw [MvPolynomial.coeff_C]
        split_ifs
        exacts [aux_sym_8237, O.zero_mem])
    have h_step_36618 : z ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range := by
      simpa using h_step_13802 (MvPolynomial.X 0) (fun m => by
        rw [MvPolynomial.coeff_X']
        split_ifs
        exacts [O.one_mem, O.zero_mem])
    obtain ⟨s, hs, m, hm, hs1, heq⟩ := IntermediateFieldValuationNs42.lt_of_valuation_subring_lem _ (H.v 0 ρ₀) h_step_33833
      (h_step_13802 A h_step_16159) h_step_14040 h_step_36618 aux_sym_8244 (fun N => by
        obtain ⟨q, h_step_54392, hq⟩ := hfe N
        obtain ⟨Q, h_step_54020, h_step_8187, h_step_52439, -⟩ := IntermediateFieldValuationNs42.mvpoly_coeff_le_of_valuation_lem_2 O h_step_33471 (H.v 0 ρ₀)
          g1 g2 Φ h_step_146 hE.one aux_sym_8244 (hF.small 0 ρ₀ h_step_8417) h_step_5919 N (e N) q (h_step_32639 N)
          (by rw [he0 N]; exact ht) h_step_54392 hq
        obtain ⟨h_step_24803, G, h_step_41784, h_step_25880⟩ :=
          IntermediateFieldValuationNs42.mvpoly_coeff_eq_of_subring_lem_2 O A h_step_16159 (e N) (h_step_32639 N) z η
        obtain ⟨aux_sym_918, aux_sym_6736, hP1, hR1, hsplit⟩ :=
          IntermediateFieldValuationNs42.poly_coeff_eq_of_subring_lem O aux_sym_2075 _ h_step_24803 aux_sym_8237 hC N (h_step_36023 N)
        refine ⟨_, h_step_13802 Q h_step_54020, h_step_8187, _, mul_mem (sub_mem (one_mem _) (h_step_13802 Q h_step_54020)) (h_step_16102 aux_sym_918 hP1), _,
          add_mem (mul_mem (sub_mem (one_mem _) (h_step_13802 Q h_step_54020)) (h_step_16102 aux_sym_6736 hR1))
            (mul_mem (h_step_16102 q h_step_54392) (h_step_13802 G h_step_41784)), ?_⟩
        have hfz : aeval z (MvPolynomial.aeval ![X, 0, e N] A) =
            algebraMap (PadicAlgCl p) F C * aeval z aux_sym_918 + z ^ N * aeval z aux_sym_6736 := by
          rw [hsplit]
          simp
        linear_combination (1 - MvPolynomial.aeval ![z, 0, η] Q) * h_step_25880 +
          (1 - MvPolynomial.aeval ![z, 0, η] Q) * hfz + MvPolynomial.aeval ![z, 0, η] G * h_step_52439)
    exact IntermediateFieldValuationNs42.mvpoly_alg_hom_mem_of_derivation_lem H hF h_step_8417 O h_step_33471 A B hB hB0 hC hs hm hs1 heq
  · have h_step_38903 : ‖C⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (not_lt.mp aux_sym_9197)
    have h_step_13969 : C⁻¹ ∈ O := h_step_45050 _ (by simp) h_step_38903
    refine IntermediateFieldValuationNs42.mvpoly_alg_hom_mem_of_derivation_lem H hF h_step_8417 O h_step_33471 A B hB hB0 hC (one_mem _)
      (h_step_13802 (C⁻¹ • A) (fun m => by
        rw [MvPolynomial.coeff_smul, smul_eq_mul]
        exact mul_mem h_step_13969 (h_step_16159 m))) (by simp) ?_
    rw [map_smul, one_mul, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hC, map_one,
      one_mul]

namespace AuxNs2256

def aux_decl_322 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (k : ℤ) : PadicAlgCl p :=
  ∑ m ∈ G.support.filter (fun m => (m 0 : ℤ) - m 1 = k), G.coeff m * c ^ min (m 0) (m 1)

def wt {p : ℕ} [Fact p.Prime] (c ρ : PadicAlgCl p) (k : ℤ) : ℝ :=
  if 0 ≤ k then ‖ρ‖ ^ k.toNat else (‖c‖ / ‖ρ‖) ^ (-k).toNat

theorem norm_le_of_subring_prime_lem {p : ℕ} [Fact p.Prime] {S : Set (PadicAlgCl p)} (hS : ∀ s ∈ S, ‖s‖ ≤ 1)
    {x : PadicAlgCl p} (hx : x ∈ Subring.closure S) : ‖x‖ ≤ 1 := by
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS x hx
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact (norm_le_of_prime_lem_41 x y).trans (max_le hx hy)
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy => rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg y]

theorem subring_coeff_mem_of_mvpoly_lem {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (S : Set (PadicAlgCl p))
    (h : ((P.support.image P.coeff : Finset (PadicAlgCl p)) : Set (PadicAlgCl p)) ⊆ S) (m : Fin 3 →₀ ℕ) :
    P.coeff m ∈ Subring.closure S := by
  by_cases hm : m ∈ P.support
  · exact Subring.subset_closure (h (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hm)))
  · rw [show P.coeff m = 0 from by simpa [MvPolynomial.mem_support_iff] using hm]
    exact zero_mem _

theorem coeff_mem_lem_28 {p : ℕ} [Fact p.Prime] (aux_sym_7579 : Subring (PadicAlgCl p)) (P Q : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, P.coeff m ∈ aux_sym_7579) (hQ : ∀ m, Q.coeff m ∈ aux_sym_7579) (m : Fin 3 →₀ ℕ) :
    (P * Q).coeff m ∈ aux_sym_7579 := by
  rw [MvPolynomial.coeff_mul]
  exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hP _) (hQ _)

theorem aux_lem_20898 {p : ℕ} [Fact p.Prime] (M : ℕ) (P Q : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m ∈ P.support, M ≤ m 0 + m 1) : ∀ m ∈ (P * Q).support, M ≤ m 0 + m 1 := by
  intro m hm
  obtain ⟨a, ha, b, -, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
  have := hP a ha
  simp only [Finsupp.add_apply]
  omega

theorem aux_lem_25787 {p : ℕ} [Fact p.Prime] (M : ℕ) (P Q : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m ∈ P.support, M ≤ m 0 + m 1) (hQ : ∀ m ∈ Q.support, M ≤ m 0 + m 1) :
    ∀ m ∈ (P + Q).support, M ≤ m 0 + m 1 := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h
  · exact hQ m h

theorem norm_eq_of_prime_lem_24 {p : ℕ} [Fact p.Prime] {x : PadicAlgCl p} (hx : ‖x‖ < 1) : ‖1 - x‖ = 1 := by
  apply le_antisymm
  · have := norm_le_of_prime_lem_41 (p := p) 1 (-x)
    rw [← sub_eq_add_neg, norm_neg, norm_one] at this
    exact this.trans (max_le le_rfl hx.le)
  · have := norm_le_of_prime_lem_41 (p := p) (1 - x) x
    rw [sub_add_cancel, norm_one] at this
    rcases le_max_iff.mp this with h | h
    · exact h
    · exact absurd h (not_le.mpr hx)

theorem exists_of_prime_norm_lem {p : ℕ} [Fact p.Prime] {c : PadicAlgCl p} (hc : c ≠ 0) (hc1 : ‖c‖ < 1) :
    ∃ ρ : PadicAlgCl p, aux_sym_7570 c 0 ρ := by
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have h_step_22640 : ρ ≠ 0 := by
    rintro rfl
    exact hc (by rw [← hρ]; simp)
  have hn : ‖ρ‖ ^ 2 = ‖c‖ := by rw [← norm_pow, hρ]
  have hpos : 0 < ‖ρ‖ := norm_pos_iff.mpr h_step_22640
  have h1 : ‖ρ‖ < 1 := by nlinarith
  refine ⟨ρ, Or.inr rfl, h_step_22640, h1, ?_⟩
  rw [norm_zero, max_eq_right hpos.le]
  nlinarith

theorem norm_coeff_le_of_mvpoly_lem_6 {p : ℕ} [Fact p.Prime]
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) : ∀ m, ‖(A * B).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_mul]
  refine norm_sum_le_of_prime_lem_6 _ _ 1 zero_le_one fun x _ => ?_
  rw [norm_mul]
  simpa using mul_le_mul (hA x.1) (hB x.2) (norm_nonneg _) zero_le_one

theorem norm_coeff_le_of_mvpoly_lem_14 {p : ℕ} [Fact p.Prime]
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) : ∀ m, ‖(A + B).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_add]
  exact (norm_le_of_prime_lem_41 _ _).trans (max_le (hA m) (hB m))

theorem norm_coeff_eq_of_mvpoly_lem_3 {p : ℕ} [Fact p.Prime]
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ‖A.coeff 0‖ = 1) (hB : ‖B.coeff 0‖ = 1) : ‖(A * B).coeff 0‖ = 1 := by
  rw [← MvPolynomial.constantCoeff_eq] at hA hB ⊢
  rw [map_mul, norm_mul, hA, hB, one_mul]

theorem mem_of_prime_lem_51 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} : (0 : F) ∈ aux_decl_367 z c η := by
  refine ⟨0, 1, fun m => by simp, fun m => ?_, by simp, by simp⟩
  rw [MvPolynomial.coeff_one]
  split_ifs <;> simp

theorem mem_of_prime_lem_45 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {x y : F} (hx : x ∈ aux_decl_367 z c η) (hy : y ∈ aux_decl_367 z c η) :
    x * y ∈ aux_decl_367 z c η ∧ x + y ∈ aux_decl_367 z c η := by
  obtain ⟨A1, aux_sym_10729, hA1, hB1, hc1, rfl⟩ := hx
  obtain ⟨A2, aux_sym_7296, hA2, aux_sym_4104, aux_sym_514, rfl⟩ := hy
  by_cases h1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] aux_sym_10729 = 0
  · rw [h1, div_zero, zero_mul, zero_add]
    exact ⟨mem_of_prime_lem_51, A2, aux_sym_7296, hA2, aux_sym_4104, aux_sym_514, rfl⟩
  by_cases h2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] aux_sym_7296 = 0
  · rw [h2, div_zero, mul_zero, add_zero]
    exact ⟨mem_of_prime_lem_51, A1, aux_sym_10729, hA1, hB1, hc1, rfl⟩
  refine ⟨⟨A1 * A2, aux_sym_10729 * aux_sym_7296, norm_coeff_le_of_mvpoly_lem_6 _ _ hA1 hA2,
    norm_coeff_le_of_mvpoly_lem_6 _ _ hB1 aux_sym_4104, norm_coeff_eq_of_mvpoly_lem_3 _ _ hc1 aux_sym_514, ?_⟩,
    ⟨A1 * aux_sym_7296 + A2 * aux_sym_10729, aux_sym_10729 * aux_sym_7296, norm_coeff_le_of_mvpoly_lem_14 _ _
      (norm_coeff_le_of_mvpoly_lem_6 _ _ hA1 aux_sym_4104) (norm_coeff_le_of_mvpoly_lem_6 _ _ hA2 hB1),
    norm_coeff_le_of_mvpoly_lem_6 _ _ hB1 aux_sym_4104, norm_coeff_eq_of_mvpoly_lem_3 _ _ hc1 aux_sym_514, ?_⟩⟩
  · rw [map_mul, map_mul, div_mul_div_comm]
  · rw [div_add_div _ _ h1 h2]
    simp only [map_add, map_mul]
    ring

theorem alg_hom_le_of_derivation_prime_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AuxStruct28 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : ‖t‖ ≤ 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
  by_cases h0 : t = 0
  · simp [h0]
  rw [alg_hom_lem_109 (H.v a ρ) (H.real a ρ) (H.norm a ρ) h0, show (1 : Γ) = mk 0 0 from rfl, aux_lem_19054]
  rcases (Real.log_nonpos (norm_nonneg t) ht).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem alg_hom_lt_of_derivation_prime_lem_9 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AuxStruct28 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : ‖t‖ < 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) < 1 := by
  by_cases h0 : t = 0
  · simp [h0]
  rw [alg_hom_lem_109 (H.v a ρ) (H.real a ρ) (H.norm a ρ) h0, show (1 : Γ) = mk 0 0 from rfl,
    lt_iff_not_ge, aux_lem_19054]
  have hl := Real.log_neg (norm_pos_iff.mpr h0) ht
  rintro (h | ⟨h, -⟩) <;> linarith

theorem alg_hom_eq_of_derivation_prime_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AuxStruct28 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : ‖t‖ = 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) = 1 := by
  have h0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  rw [alg_hom_lem_109 (H.v a ρ) (H.real a ρ) (H.norm a ρ) h0, ht, Real.log_one]
  rfl

theorem alg_hom_eq_of_derivation_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AuxStruct28 D z c) {ρ : PadicAlgCl p} (hρ : aux_sym_7570 c 0 ρ) :
    H.v 0 ρ (z / algebraMap (PadicAlgCl p) F ρ) = 1 := by
  have h := H.aux_sym_3533 0 ρ hρ X
  rw [aeval_X, map_zero, sub_zero, Polynomial.support_X, Finset.sup_singleton, coeff_X_one,
    map_one, map_one] at h
  exact h

theorem mvpoly_aeval_le_of_valuation_lem_19 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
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

theorem mvpoly_alg_hom_le_of_derivation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    (H : AuxStruct28 D z c) (hF : H.AuxNs1035 η) {ρ : PadicAlgCl p} (hρ : aux_sym_7570 c 0 ρ)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ 1 ∧
      (‖A.coeff 0‖ = 1 → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) = 1) ∧
      ∀ N : ℕ, (∀ m ∈ A.support, N < m 0 + m 1) →
        H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ^ (N + 1) := by
  have hc1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => alg_hom_le_of_derivation_prime_lem_3 H 0 ρ ht
  have h_step_22640 : ρ ≠ 0 := hρ.2.1
  have h_step_5537 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr h_step_22640
  have hq := alg_hom_eq_of_derivation_prime_lem H hρ
  have h_step_27208 : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) :=
    calc H.v 0 ρ z
        = H.v 0 ρ (z / algebraMap (PadicAlgCl p) F ρ * algebraMap (PadicAlgCl p) F ρ) := by
          rw [div_mul_cancel₀ _ h_step_5537]
      _ = _ := by rw [map_mul, hq, one_mul]
  have h_step_31771 : H.v 0 ρ z < 1 := h_step_27208 ▸ alg_hom_lt_of_derivation_prime_lem_9 H 0 ρ hρ.2.2.1
  have h_step_30987 : ‖c / ρ‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr h_step_22640)]
    have := hρ.2.2.2
    rwa [norm_zero, max_eq_right (norm_nonneg _)] at this
  have hvc : H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z) < 1 := by
    have e : algebraMap (PadicAlgCl p) F c / z =
        algebraMap (PadicAlgCl p) F (c / ρ) / (z / algebraMap (PadicAlgCl p) F ρ) := by
      rw [map_div₀, div_div_div_cancel_right₀ h_step_5537]
    rw [e, map_div₀, hq, div_one]
    exact alg_hom_lt_of_derivation_prime_lem_9 H 0 ρ h_step_30987
  have hη := hF.small 0 ρ hρ
  have h_step_37396 : max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ≤ 1 :=
    max_le h_step_31771.le hvc.le
  have key := mvpoly_aeval_le_of_valuation_lem_19 (H.v 0 ρ) z (algebraMap (PadicAlgCl p) F c / z) η
    (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)))
    (le_max_left _ _) (le_max_right _ _) hc1
  refine ⟨key A hA 1 fun m _ => mul_le_one' (pow_le_one' h_step_37396 _) (pow_le_one' hη.le _), ?_, ?_⟩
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
      max_lt (max_lt h_step_31771 hvc) hη
    have hlt : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (A - MvPolynomial.C (A.coeff 0))) < 1 := by
      refine lt_of_le_of_lt (key _ hA' _ fun m hm => ?_) hμ
      by_cases hs : m 0 + m 1 = 0
      · have aux_sym_3668 : m 2 ≠ 0 := by
          intro h2
          apply hsupp m hm
          ext i
          fin_cases i <;> simp <;> omega
        rw [hs, pow_zero, one_mul]
        exact ((pow_le_pow_right_of_le_one' hη.le (Nat.one_le_iff_ne_zero.mpr aux_sym_3668)).trans_eq
          (pow_one _)).trans (le_max_right _ _)
      · exact mul_le_one' (((pow_le_pow_right_of_le_one' h_step_37396
          (Nat.one_le_iff_ne_zero.mpr hs)).trans_eq (pow_one _)).trans (le_max_left _ _))
          (pow_le_one' hη.le _)
    have hsplit : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A =
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
          (A - MvPolynomial.C (A.coeff 0)) + algebraMap (PadicAlgCl p) F (A.coeff 0) := by
      rw [map_sub, MvPolynomial.aeval_C, sub_add_cancel]
    have h_step_48525 := alg_hom_eq_of_derivation_prime_lem_6 H 0 ρ h1
    rw [hsplit, (H.v 0 ρ).map_add_eq_of_lt_right (hlt.trans_eq h_step_48525.symm), h_step_48525]
  · intro N hN
    exact key A hA _ fun m hm =>
      mul_le_one' (pow_le_pow_right_of_le_one' h_step_37396 (hN m hm)) (pow_le_one' hη.le _)

theorem norm_coeff_le_of_prime_lem_14 {p : ℕ} [Fact p.Prime] (s : Multiset (PadicAlgCl p))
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
    refine (norm_le_of_prime_lem_41 _ _).trans (max_le ?_ ?_)
    · nlinarith [norm_nonneg (P.coeff 0)]
    · rw [norm_neg, norm_mul]
      nlinarith [norm_nonneg a]

theorem norm_lt_of_prime_coeff_lem {p : ℕ} [Fact p.Prime] (f : (PadicAlgCl p)[X])
    (h1 : ‖f.coeff 1‖ = 1) (h0 : ‖f.coeff 0‖ < 1) : ∃ r ∈ f.roots, ‖r‖ < 1 := by
  by_contra! hno
  have hf := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := PadicAlgCl p) (p := f))
  have hP := norm_coeff_le_of_prime_lem_14 f.roots hno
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

def mvpolyPrimeCoeffDef_13 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (PadicAlgCl p)[X] :=
  ∑ d ∈ Φ.support, C (Φ.coeff d * 0 ^ d 0 * 0 ^ d 1) * X ^ d 2

theorem mvpoly_eval_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (t : PadicAlgCl p) : (mvpolyPrimeCoeffDef_13 Φ).eval t = MvPolynomial.eval ![0, 0, t] Φ := by
  rw [MvPolynomial.eval_eq', mvpolyPrimeCoeffDef_13, eval_finsetSum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Fin.prod_univ_three, mul_assoc]

theorem coeff_finsupp_eq_of_mvpoly_lem_4 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (k : ℕ) : (mvpolyPrimeCoeffDef_13 Φ).coeff k = Φ.coeff (Finsupp.single 2 k) := by
  rw [mvpolyPrimeCoeffDef_13, finsetSum_coeff]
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

theorem mvpoly_norm_lt_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1)
    (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) :
    ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ MvPolynomial.eval ![0, 0, t] Φ = t := by
  obtain ⟨r, hr, hr1⟩ := norm_lt_of_prime_coeff_lem (X - mvpolyPrimeCoeffDef_13 Φ) (by
      rw [coeff_sub, coeff_X_one, coeff_finsupp_eq_of_mvpoly_lem_4]
      exact norm_eq_of_prime_lem_24 h1) (by
      rw [coeff_sub, coeff_X_zero, coeff_finsupp_eq_of_mvpoly_lem_4, Finsupp.single_zero, zero_sub,
        norm_neg]
      exact h0)
  refine ⟨r, hr1, ?_⟩
  have := (mem_roots'.mp hr).2
  rw [IsRoot, eval_sub, eval_X, mvpoly_eval_eq_of_prime_lem_4, sub_eq_zero] at this
  exact this.symm

def mvpolySubringPrimeDef {p : ℕ} [Fact p.Prime] (aux_sym_7579 : Subring (PadicAlgCl p)) :
    Subring (MvPolynomial (Fin 3) (PadicAlgCl p)) where
  carrier := {P | (∀ m, P.coeff m ∈ aux_sym_7579) ∧ ∀ m ∈ P.support, m 2 = 0}
  mul_mem' {a b} ha hb := by
    refine ⟨coeff_mem_lem_28 aux_sym_7579 a b ha.1 hb.1, fun m hm => ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b hm)
    simp [ha.2 x hx, hb.2 y hy]
  one_mem' := by
    refine ⟨fun m => ?_, fun m hm => ?_⟩
    · rw [MvPolynomial.coeff_one]
      split_ifs
      · exact aux_sym_7579.one_mem
      · exact aux_sym_7579.zero_mem
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
      split_ifs at hm with h
      · rw [← h]; rfl
      · exact absurd rfl hm
  add_mem' {a b} ha hb := by
    refine ⟨fun m => ?_, fun m hm => ?_⟩
    · rw [MvPolynomial.coeff_add]; exact aux_sym_7579.add_mem (ha.1 m) (hb.1 m)
    · rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
      · exact ha.2 m h
      · exact hb.2 m h
  zero_mem' := ⟨fun m => by simp [aux_sym_7579.zero_mem], fun m hm => by simp at hm⟩
  neg_mem' {a} ha := ⟨fun m => by rw [MvPolynomial.coeff_neg]; exact aux_sym_7579.neg_mem (ha.1 m),
    fun m hm => ha.2 m (by simpa using hm)⟩

theorem coeff_iff_of_mvpoly_subring_lem {p : ℕ} [Fact p.Prime] (aux_sym_7579 : Subring (PadicAlgCl p))
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    P ∈ mvpolySubringPrimeDef aux_sym_7579 ↔ (∀ m, P.coeff m ∈ aux_sym_7579) ∧ ∀ m ∈ P.support, m 2 = 0 :=
  Iff.rfl

theorem mvpoly_mem_of_subring_prime_lem_2 {p : ℕ} [Fact p.Prime] (aux_sym_7579 : Subring (PadicAlgCl p))
    {a : PadicAlgCl p} (ha : a ∈ aux_sym_7579) : MvPolynomial.C a ∈ mvpolySubringPrimeDef aux_sym_7579 := by
  refine (coeff_iff_of_mvpoly_subring_lem aux_sym_7579 _).mpr ⟨fun m => ?_, fun m hm => ?_⟩
  · rw [MvPolynomial.coeff_C]
    split_ifs
    · exact ha
    · exact aux_sym_7579.zero_mem
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    split_ifs at hm with h
    · rw [← h]; rfl
    · exact absurd rfl hm

theorem mvpoly_mem_of_subring_prime_lem_3 {p : ℕ} [Fact p.Prime] (aux_sym_7579 : Subring (PadicAlgCl p))
    (i : Fin 3) (hi : i ≠ 2) : MvPolynomial.X i ∈ mvpolySubringPrimeDef aux_sym_7579 := by
  refine (coeff_iff_of_mvpoly_subring_lem aux_sym_7579 _).mpr ⟨fun m => ?_, fun m hm => ?_⟩
  · rw [MvPolynomial.coeff_X']
    split_ifs
    · exact aux_sym_7579.one_mem
    · exact aux_sym_7579.zero_mem
  · rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
    rw [hm, Finsupp.single_apply, if_neg hi]

theorem mvpoly_mem_of_subring_prime_lem {p : ℕ} [Fact p.Prime] (aux_sym_7579 : Subring (PadicAlgCl p))
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hΦ : ∀ m, Φ.coeff m ∈ aux_sym_7579)
    (e : MvPolynomial (Fin 3) (PadicAlgCl p)) (he : e ∈ mvpolySubringPrimeDef aux_sym_7579) :
    MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)),
      MvPolynomial.X 1, e] Φ ∈ mvpolySubringPrimeDef aux_sym_7579 := by
  rw [Φ.as_sum, map_sum]
  refine Subring.sum_mem _ fun m _ => ?_
  rw [MvPolynomial.bind₁_monomial]
  refine Subring.mul_mem _ (mvpoly_mem_of_subring_prime_lem_2 aux_sym_7579 (hΦ m))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  fin_cases i
  · exact mvpoly_mem_of_subring_prime_lem_3 aux_sym_7579 0 (by decide)
  · exact mvpoly_mem_of_subring_prime_lem_3 aux_sym_7579 1 (by decide)
  · exact he

theorem le_of_mvpoly_prime_lem_2 {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (P Q : MvPolynomial (Fin 3) (PadicAlgCl p)) (hP : ∀ m ∈ P.support, a ≤ m 0 + m 1)
    (hQ : ∀ m ∈ Q.support, b ≤ m 0 + m 1) : ∀ m ∈ (P * Q).support, a + b ≤ m 0 + m 1 := by
  intro m hm
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
  have := hP x hx
  have := hQ y hy
  simp only [Finsupp.add_apply]
  omega

def mvpolyIdealPrimeDef (p : ℕ) [Fact p.Prime] : Ideal (MvPolynomial (Fin 3) (PadicAlgCl p)) :=
  Ideal.span (MvPolynomial.X '' ({0, 1} : Set (Fin 3)))

theorem iff_of_mvpoly_prime_lem_2 {p : ℕ} [Fact p.Prime]
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    P ∈ mvpolyIdealPrimeDef p ↔ ∀ m ∈ P.support, 1 ≤ m 0 + m 1 := by
  rw [mvpolyIdealPrimeDef, MvPolynomial.mem_ideal_span_X_image]
  refine forall₂_congr fun m _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨i, hi, hm⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl <;> omega
  · by_cases h0 : m 0 = 0
    · exact ⟨1, by simp, by omega⟩
    · exact ⟨0, by simp, h0⟩

def mvpolyPolyPrimeDef_2 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    Polynomial (MvPolynomial (Fin 3) (PadicAlgCl p)) :=
  MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
    Polynomial.X] Φ

def mvpolyPolyPrimeDef_8 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    Polynomial (PadicAlgCl p) :=
  MvPolynomial.aeval ![0, 0, Polynomial.X] Φ

theorem mvpoly_eval_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (e : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (mvpolyPolyPrimeDef_2 Φ).eval e = MvPolynomial.bind₁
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

theorem mvpoly_eval_eq_of_prime_lem {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (s : PadicAlgCl p) :
    (mvpolyPolyPrimeDef_8 Φ).eval s = MvPolynomial.eval ![0, 0, s] Φ := by
  have h : (Polynomial.evalRingHom s).comp (MvPolynomial.aeval ![0, 0, Polynomial.X] :
      MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p] Polynomial (PadicAlgCl p)).toRingHom =
      MvPolynomial.eval ![0, 0, s] := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      fin_cases i <;> simp
  exact RingHom.congr_fun h Φ

theorem mvpoly_ideal_of_prime_lem {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (mvpolyPolyPrimeDef_2 Φ).map (Ideal.Quotient.mk (mvpolyIdealPrimeDef p)) =
      (mvpolyPolyPrimeDef_8 Φ).map
        ((Ideal.Quotient.mk (mvpolyIdealPrimeDef p)).comp MvPolynomial.C) := by
  have h0 : Ideal.Quotient.mk (mvpolyIdealPrimeDef p) (MvPolynomial.X 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, by simp, rfl⟩)
  have h1 : Ideal.Quotient.mk (mvpolyIdealPrimeDef p) (MvPolynomial.X 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨1, by simp, rfl⟩)
  have h : (Polynomial.mapRingHom (Ideal.Quotient.mk (mvpolyIdealPrimeDef p))).comp
      (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
        Polynomial.X] : MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p]
          Polynomial (MvPolynomial (Fin 3) (PadicAlgCl p))).toRingHom =
      (Polynomial.mapRingHom ((Ideal.Quotient.mk (mvpolyIdealPrimeDef p)).comp
        MvPolynomial.C)).comp (MvPolynomial.aeval ![0, 0, Polynomial.X] :
          MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p]
            Polynomial (PadicAlgCl p)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Polynomial.algebraMap_apply]
    · intro i
      fin_cases i <;> simp [h0, h1]
  exact RingHom.congr_fun h Φ

theorem mvpoly_eval_mem_of_poly_lem {p : ℕ} [Fact p.Prime]
    (aux_sym_7951 : Polynomial (MvPolynomial (Fin 3) (PadicAlgCl p))) (φ : Polynomial (PadicAlgCl p))
    (h : aux_sym_7951.map (Ideal.Quotient.mk (mvpolyIdealPrimeDef p)) =
      φ.map ((Ideal.Quotient.mk (mvpolyIdealPrimeDef p)).comp MvPolynomial.C))
    (s : PadicAlgCl p) :
    aux_sym_7951.eval (MvPolynomial.C s) - MvPolynomial.C (φ.eval s) ∈ mvpolyIdealPrimeDef p := by
  rw [← Ideal.Quotient.eq]
  have h1 := Polynomial.eval₂_hom (p := aux_sym_7951) (Ideal.Quotient.mk (mvpolyIdealPrimeDef p))
    (MvPolynomial.C s)
  have h2 := Polynomial.eval₂_hom (p := φ)
    ((Ideal.Quotient.mk (mvpolyIdealPrimeDef p)).comp MvPolynomial.C) s
  rw [← Polynomial.eval_map] at h1 h2
  rw [← h1, h]
  exact h2

theorem coeff_finsupp_eq_of_mvpoly_lem_18 {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (k : ℕ) :
    (mvpolyPolyPrimeDef_8 Φ).coeff k = Φ.coeff (Finsupp.single 2 k) := by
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
  unfold mvpolyPolyPrimeDef_8
  conv_lhs => rw [Φ.as_sum]
  rw [map_sum, Polynomial.finset_sum_coeff, Finset.sum_congr rfl fun m _ => key m,
    Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp h).symm

theorem norm_sum_lt_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → PadicAlgCl p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (norm_le_of_prime_lem_41 _ _).trans_lt (max_lt (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem norm_eval_lt_of_mvpoly_lem {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) (t : PadicAlgCl p)
    (ht : ‖t‖ < 1) : ‖(mvpolyPolyPrimeDef_8 Φ).derivative.eval t‖ < 1 := by
  rw [Polynomial.eval_eq_sum_range]
  apply norm_sum_lt_of_prime_lem_4
  intro i _
  rw [Polynomial.coeff_derivative, coeff_finsupp_eq_of_mvpoly_lem_18, norm_mul, norm_mul, norm_pow]
  have hn : ‖((i : PadicAlgCl p) + 1)‖ ≤ 1 :=
    norm_le_of_subring_prime_lem (S := ∅) (by simp)
      (Subring.add_mem _ (natCast_mem _ i) (Subring.one_mem _))
  rcases i with _ | i
  · simpa using h1
  · calc ‖Φ.coeff (Finsupp.single 2 (i + 1 + 1))‖ * ‖((((i + 1 : ℕ)) : PadicAlgCl p) + 1)‖ *
          ‖t‖ ^ (i + 1) ≤ 1 * 1 * ‖t‖ ^ (i + 1) := by
          gcongr
          exact hint _
      _ < 1 := by simpa using pow_lt_one₀ (norm_nonneg t) ht (Nat.succ_ne_zero i)

def mvpolyPrimeEvalDef {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (t v : PadicAlgCl p) : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p)
  | 0 => MvPolynomial.C t
  | N + 1 => mvpolyPrimeEvalDef Φ t v N + MvPolynomial.C v *
      ((mvpolyPolyPrimeDef_2 Φ).eval (mvpolyPrimeEvalDef Φ t v N) -
        mvpolyPrimeEvalDef Φ t v N)

theorem mvpoly_eval_le_of_subring_lem {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (aux_sym_7579 : Subring (PadicAlgCl p)) (hΦ : ∀ m, Φ.coeff m ∈ aux_sym_7579) (t v : PadicAlgCl p)
    (ht : t ∈ aux_sym_7579) (aux_sym_6589 : v ∈ aux_sym_7579) (aux_sym_5102 : MvPolynomial.eval ![0, 0, t] Φ = t)
    (huv : v * (1 - (mvpolyPolyPrimeDef_8 Φ).derivative.eval t) = 1) (N : ℕ) :
    mvpolyPrimeEvalDef Φ t v N ∈ mvpolySubringPrimeDef aux_sym_7579 ∧
      mvpolyPrimeEvalDef Φ t v N - MvPolynomial.C t ∈ mvpolyIdealPrimeDef p ∧
      ∀ m ∈ ((mvpolyPolyPrimeDef_2 Φ).eval (mvpolyPrimeEvalDef Φ t v N) -
        mvpolyPrimeEvalDef Φ t v N).support, N + 1 ≤ m 0 + m 1 := by
  induction N with
  | zero =>
    refine ⟨mvpoly_mem_of_subring_prime_lem_2 aux_sym_7579 ht, by simp [mvpolyPrimeEvalDef], ?_⟩
    rw [zero_add, ← iff_of_mvpoly_prime_lem_2]
    have := mvpoly_eval_mem_of_poly_lem _ _ (mvpoly_ideal_of_prime_lem Φ) t
    rwa [mvpoly_eval_eq_of_prime_lem, aux_sym_5102] at this
  | succ N ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have aux_sym_4735 : (mvpolyPolyPrimeDef_2 Φ).eval (mvpolyPrimeEvalDef Φ t v N) -
        mvpolyPrimeEvalDef Φ t v N ∈ mvpolyIdealPrimeDef p :=
      (iff_of_mvpoly_prime_lem_2 _).mpr fun m hm => le_trans (by omega) (h3 m hm)
    have h_step_25955 : (mvpolyPolyPrimeDef_2 Φ).eval (mvpolyPrimeEvalDef Φ t v N) -
        mvpolyPrimeEvalDef Φ t v N ∈ mvpolySubringPrimeDef aux_sym_7579 := by
      refine Subring.sub_mem _ ?_ h1
      rw [mvpoly_eval_eq_of_prime_lem_2]
      exact mvpoly_mem_of_subring_prime_lem aux_sym_7579 Φ hΦ _ h1
    have aux_sym_5024 : mvpolyPrimeEvalDef Φ t v (N + 1) = mvpolyPrimeEvalDef Φ t v N +
        MvPolynomial.C v * ((mvpolyPolyPrimeDef_2 Φ).eval (mvpolyPrimeEvalDef Φ t v N) -
          mvpolyPrimeEvalDef Φ t v N) := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [aux_sym_5024]
      exact Subring.add_mem _ h1 (Subring.mul_mem _ (mvpoly_mem_of_subring_prime_lem_2 aux_sym_7579 aux_sym_6589) h_step_25955)
    · rw [aux_sym_5024, add_sub_right_comm]
      exact Ideal.add_mem _ h2 (Ideal.mul_mem_left _ _ aux_sym_4735)
    · obtain ⟨k, hk⟩ := Polynomial.binomExpansion (mvpolyPolyPrimeDef_2 Φ)
        (mvpolyPrimeEvalDef Φ t v N) (MvPolynomial.C v *
          ((mvpolyPolyPrimeDef_2 Φ).eval (mvpolyPrimeEvalDef Φ t v N) -
            mvpolyPrimeEvalDef Φ t v N))
      have hQ : (mvpolyPolyPrimeDef_2 Φ).derivative.eval (mvpolyPrimeEvalDef Φ t v N) -
          MvPolynomial.C ((mvpolyPolyPrimeDef_8 Φ).derivative.eval t) ∈
            mvpolyIdealPrimeDef p := by
        have hsplit := Ideal.add_mem _ (show (mvpolyPolyPrimeDef_2 Φ).derivative.eval
            (mvpolyPrimeEvalDef Φ t v N) - (mvpolyPolyPrimeDef_2 Φ).derivative.eval
              (MvPolynomial.C t) ∈ mvpolyIdealPrimeDef p from by
            obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub (mvpolyPrimeEvalDef Φ t v N)
              (MvPolynomial.C t) (mvpolyPolyPrimeDef_2 Φ).derivative
            rw [hc]
            exact Ideal.mul_mem_right _ _ h2)
          (mvpoly_eval_mem_of_poly_lem (mvpolyPolyPrimeDef_2 Φ).derivative
            (mvpolyPolyPrimeDef_8 Φ).derivative (by
            rw [← Polynomial.derivative_map, mvpoly_ideal_of_prime_lem,
              Polynomial.derivative_map]) t)
        rwa [sub_add_sub_cancel] at hsplit
      have huv' : MvPolynomial.C v *
          (1 - MvPolynomial.C ((mvpolyPolyPrimeDef_8 Φ).derivative.eval t)) =
            (1 : MvPolynomial (Fin 3) (PadicAlgCl p)) := by
        have := congrArg (MvPolynomial.C (σ := Fin 3)) huv
        simpa [map_mul, map_sub] using this
      rw [aux_sym_5024]
      have aux_sym_8526 : (mvpolyPolyPrimeDef_2 Φ).eval (mvpolyPrimeEvalDef Φ t v N +
          MvPolynomial.C v * ((mvpolyPolyPrimeDef_2 Φ).eval (mvpolyPrimeEvalDef Φ t v N) -
            mvpolyPrimeEvalDef Φ t v N)) - (mvpolyPrimeEvalDef Φ t v N +
          MvPolynomial.C v * ((mvpolyPolyPrimeDef_2 Φ).eval (mvpolyPrimeEvalDef Φ t v N) -
            mvpolyPrimeEvalDef Φ t v N)) =
          ((mvpolyPolyPrimeDef_2 Φ).eval (mvpolyPrimeEvalDef Φ t v N) -
            mvpolyPrimeEvalDef Φ t v N) *
            (((mvpolyPolyPrimeDef_2 Φ).derivative.eval (mvpolyPrimeEvalDef Φ t v N) -
              MvPolynomial.C ((mvpolyPolyPrimeDef_8 Φ).derivative.eval t)) *
                MvPolynomial.C v) +
          ((mvpolyPolyPrimeDef_2 Φ).eval (mvpolyPrimeEvalDef Φ t v N) -
            mvpolyPrimeEvalDef Φ t v N) *
            (((mvpolyPolyPrimeDef_2 Φ).eval (mvpolyPrimeEvalDef Φ t v N) -
              mvpolyPrimeEvalDef Φ t v N) * (k * MvPolynomial.C v ^ 2)) := by
        linear_combination hk - ((mvpolyPolyPrimeDef_2 Φ).eval (mvpolyPrimeEvalDef Φ t v N) -
          mvpolyPrimeEvalDef Φ t v N) * huv'
      rw [aux_sym_8526]
      apply aux_lem_25787
      · have := le_of_mvpoly_prime_lem_2 _ _ h3
          (aux_lem_20898 1 _ (MvPolynomial.C v) ((iff_of_mvpoly_prime_lem_2 _).mp hQ))
        intro m hm
        have := this m hm
        omega
      · have := le_of_mvpoly_prime_lem_2 _ _ h3 (aux_lem_20898 (N + 1) _ (k * MvPolynomial.C v ^ 2) h3)
        intro m hm
        have := this m hm
        omega

theorem mvpoly_subring_eq_zero_of_prime_lem {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) (t : PadicAlgCl p)
    (ht : ‖t‖ < 1) (aux_sym_5102 : MvPolynomial.eval ![0, 0, t] Φ = t) :
    ∃ S : Set (PadicAlgCl p), S.Finite ∧ (∀ s ∈ S, ‖s‖ ≤ 1) ∧
      ∃ e : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p),
        (∀ N m, (e N).coeff m ∈ Subring.closure S) ∧ (∀ N m, ‖(e N).coeff m‖ ≤ 1) ∧
        (∀ N, ∀ m ∈ (e N).support, m 2 = 0) ∧ (∀ N, ‖(e N).coeff 0‖ < 1) ∧
        (∀ N m, m 0 + m 1 ≤ N → (e (N + 1)).coeff m = (e N).coeff m) ∧
        ∀ N m, m 0 + m 1 ≤ N → (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N).coeff m = 0 := by
  have hd := norm_eval_lt_of_mvpoly_lem Φ hint h1 t ht
  have hu : ‖1 - (mvpolyPolyPrimeDef_8 Φ).derivative.eval t‖ = 1 := norm_eq_of_prime_lem_24 hd
  have hu0 : 1 - (mvpolyPolyPrimeDef_8 Φ).derivative.eval t ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  have huv : (1 - (mvpolyPolyPrimeDef_8 Φ).derivative.eval t)⁻¹ *
      (1 - (mvpolyPolyPrimeDef_8 Φ).derivative.eval t) = 1 := inv_mul_cancel₀ hu0
  have h_step_48820 : ‖(1 - (mvpolyPolyPrimeDef_8 Φ).derivative.eval t)⁻¹‖ ≤ 1 := by
    rw [norm_inv, hu, inv_one]
  set v := (1 - (mvpolyPolyPrimeDef_8 Φ).derivative.eval t)⁻¹ with h_step_46596
  set S : Set (PadicAlgCl p) :=
    ((Φ.support.image Φ.coeff : Finset (PadicAlgCl p)) : Set (PadicAlgCl p)) ∪ {t, v} with hS
  have hSn : ∀ s ∈ S, ‖s‖ ≤ 1 := by
    intro s hs
    simp only [hS, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_image,
      Set.mem_image, Finset.mem_coe] at hs
    rcases hs with ⟨m, -, rfl⟩ | rfl | rfl
    · exact hint m
    · exact ht.le
    · exact h_step_48820
  have h_step_47923 : ∀ m, Φ.coeff m ∈ Subring.closure S :=
    subring_coeff_mem_of_mvpoly_lem Φ S Set.subset_union_left
  have hinv := fun N => mvpoly_eval_le_of_subring_lem Φ (Subring.closure S) h_step_47923 t v
    (Subring.subset_closure (by simp [hS])) (Subring.subset_closure (by simp [hS])) aux_sym_5102 huv N
  refine ⟨S, (Finset.finite_toSet _).union (Set.toFinite _), hSn,
    mvpolyPrimeEvalDef Φ t v, fun N m => ((hinv N).1.1 m),
    fun N m => norm_le_of_subring_prime_lem hSn ((hinv N).1.1 m), fun N => (hinv N).1.2, ?_, ?_, ?_⟩
  · intro N
    have h := (iff_of_mvpoly_prime_lem_2 _).mp (hinv N).2.1
    have h0 : (mvpolyPrimeEvalDef Φ t v N - MvPolynomial.C t).coeff 0 = 0 := by
      by_contra aux_sym_8036
      have := h 0 (MvPolynomial.mem_support_iff.mpr aux_sym_8036)
      simp at this
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_pos rfl, sub_eq_zero] at h0
    rw [h0]
    exact ht
  · intro N m hm
    have aux_sym_8976 := aux_lem_20898 (N + 1) _ (MvPolynomial.C v) (hinv N).2.2
    have hz : (((mvpolyPolyPrimeDef_2 Φ).eval (mvpolyPrimeEvalDef Φ t v N) -
        mvpolyPrimeEvalDef Φ t v N) * MvPolynomial.C v).coeff m = 0 := by
      by_contra aux_sym_8036
      have := aux_sym_8976 m (MvPolynomial.mem_support_iff.mpr aux_sym_8036)
      omega
    show (mvpolyPrimeEvalDef Φ t v N + MvPolynomial.C v *
      ((mvpolyPolyPrimeDef_2 Φ).eval (mvpolyPrimeEvalDef Φ t v N) -
        mvpolyPrimeEvalDef Φ t v N)).coeff m = _
    rw [MvPolynomial.coeff_add, mul_comm, hz, add_zero]
  · intro N m hm
    rw [← mvpoly_eval_eq_of_prime_lem_2]
    by_contra aux_sym_8036
    have := (hinv N).2.2 m (MvPolynomial.mem_support_iff.mpr aux_sym_8036)
    omega

theorem mvpoly_coeff_iff_of_subring_lem {p : ℕ} [Fact p.Prime] (aux_sym_7579 : Subring (aux_sym_2706 p))
    (P : MvPolynomial (Fin 3) (aux_sym_2706 p)) :
    P ∈ (MvPolynomial.map aux_sym_7579.subtype).range ↔ ∀ m, P.coeff m ∈ aux_sym_7579 := by
  rw [RingHom.mem_range, ← Set.mem_range, MvPolynomial.mem_range_map_iff_coeffs_subset]
  constructor
  · intro h m
    by_cases hm : P.coeff m = 0
    · rw [hm]
      exact aux_sym_7579.zero_mem
    · obtain ⟨y, hy⟩ := h (MvPolynomial.coeff_mem_coeffs m hm)
      rw [← hy]
      exact y.2
  · intro h c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_, h n⟩, rfl⟩

theorem mvpoly_iff_of_prime_lem {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (aux_sym_2706 p)) :
    P ∈ MvPolynomial.supported (aux_sym_2706 p) {i : Fin 3 | i ≠ 2} ↔ ∀ m ∈ P.support, m 2 = 0 := by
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

theorem mvpoly_coeff_mem_of_prime_lem {p : ℕ} [Fact p.Prime] (e A : MvPolynomial (Fin 3) (aux_sym_2706 p)) :
    MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (aux_sym_2706 p)), MvPolynomial.X 1, e] A =
      ∑ m ∈ A.support, MvPolynomial.C (A.coeff m) *
        (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * e ^ m 2) := by
  rw [MvPolynomial.bind₁, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_three, MvPolynomial.algebraMap_eq, mul_assoc]

theorem mvpoly_coeff_eq_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (aux_sym_2706 p)) :
    A = ∑ m ∈ A.support, MvPolynomial.C (A.coeff m) *
      (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2) := by
  rw [← mvpoly_coeff_mem_of_prime_lem]
  have hX : (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] :
      Fin 3 → MvPolynomial (Fin 3) (aux_sym_2706 p)) = MvPolynomial.X := by
    funext i
    fin_cases i <;> rfl
  rw [hX, MvPolynomial.bind₁_X_left, AlgHom.id_apply]

theorem norm_sum_lt_of_prime_lem_3 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → aux_sym_2706 p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (norm_le_of_prime_lem_41 _ _).trans_lt
      (max_lt (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem coeff_finsupp_eq_of_mvpoly_lem_20 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (aux_sym_2706 p)) :
    A.coeff (Finsupp.single 2 1) =
      ∑ m ∈ A.support, A.coeff m * if m = Finsupp.single 2 1 then 1 else 0 := by
  classical
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact MvPolynomial.notMem_support_iff.mp h

theorem mvpoly_norm_eq_zero_of_subring_lem {p : ℕ} [Fact p.Prime] (aux_sym_7579 : Subring (PadicAlgCl p)) (A e : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, A.coeff m ∈ aux_sym_7579) (he : ∀ m, e.coeff m ∈ aux_sym_7579) :
    ∃ S : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, S.coeff m ∈ aux_sym_7579) ∧ (∀ m, (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e] A).coeff m ∈ aux_sym_7579) ∧
      A = MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e] A + (MvPolynomial.X 2 - e) * S ∧
      ((∀ m ∈ e.support, m 2 = 0) → ∀ m ∈ (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e] A).support, m 2 = 0) ∧
      ((∀ m, ‖A.coeff m‖ ≤ 1) → (∀ m, ‖e.coeff m‖ ≤ 1) → ‖e.coeff 0‖ < 1 →
        ‖S.coeff 0 - A.coeff (Finsupp.single 2 1)‖ < 1) := by
  classical
  have hT : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, P.coeff m ∈ aux_sym_7579) →
      P ∈ (MvPolynomial.map aux_sym_7579.subtype).range := fun P h => (mvpoly_coeff_iff_of_subring_lem aux_sym_7579 P).mpr h
  have hC : ∀ m, (MvPolynomial.C (A.coeff m) : MvPolynomial (Fin 3) (PadicAlgCl p)) ∈
      (MvPolynomial.map aux_sym_7579.subtype).range := by
    intro m
    refine hT _ fun n => ?_
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact hA m
    · exact aux_sym_7579.zero_mem
  have hX : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ∈
      (MvPolynomial.map aux_sym_7579.subtype).range := fun i => ⟨MvPolynomial.X i, MvPolynomial.map_X _ _⟩
  have hE : e ∈ (MvPolynomial.map aux_sym_7579.subtype).range := hT e he
  refine ⟨∑ m ∈ A.support, MvPolynomial.C (A.coeff m) * (MvPolynomial.X 0 ^ m 0 *
      MvPolynomial.X 1 ^ m 1 * ∑ i ∈ Finset.range (m 2), MvPolynomial.X 2 ^ i * e ^ (m 2 - 1 - i)),
    ?_, ?_, ?_, ?_, ?_⟩
  · refine (mvpoly_coeff_iff_of_subring_lem aux_sym_7579 _).mp ?_
    refine Subring.sum_mem _ fun m _ => mul_mem (hC m) (mul_mem (mul_mem (pow_mem (hX 0) _)
      (pow_mem (hX 1) _)) (Subring.sum_mem _ fun i _ => mul_mem (pow_mem (hX 2) _)
      (pow_mem hE _)))
  · refine (mvpoly_coeff_iff_of_subring_lem aux_sym_7579 _).mp ?_
    rw [mvpoly_coeff_mem_of_prime_lem]
    exact Subring.sum_mem _ fun m _ => mul_mem (hC m) (mul_mem (mul_mem (pow_mem (hX 0) _)
      (pow_mem (hX 1) _)) (pow_mem hE _))
  · conv_lhs => rw [mvpoly_coeff_eq_of_prime_lem_3 A]
    rw [mvpoly_coeff_mem_of_prime_lem, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    linear_combination (-(MvPolynomial.C (A.coeff m) * MvPolynomial.X 0 ^ m 0 *
      MvPolynomial.X 1 ^ m 1)) * geom_sum₂_mul (MvPolynomial.X 2) e (m 2)
  · intro aux_sym_5187
    refine (mvpoly_iff_of_prime_lem _).mp ?_
    have h_step_42058 := (mvpoly_iff_of_prime_lem e).mpr aux_sym_5187
    have hX' : ∀ i : Fin 3, i ≠ 2 → (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ∈
        MvPolynomial.supported (PadicAlgCl p) {i : Fin 3 | i ≠ 2} :=
      fun i hi => MvPolynomial.X_mem_supported.mpr hi
    rw [mvpoly_coeff_mem_of_prime_lem]
    refine Subalgebra.sum_mem _ fun m _ => mul_mem ?_ (mul_mem (mul_mem
      (pow_mem (hX' 0 (by decide)) _) (pow_mem (hX' 1 (by decide)) _)) (pow_mem h_step_42058 _))
    rw [← MvPolynomial.algebraMap_eq]
    exact Subalgebra.algebraMap_mem _ _
  · intro hA1 _ he0
    rw [← MvPolynomial.constantCoeff_eq] at he0 ⊢
    simp only [map_sum, map_mul, map_pow, MvPolynomial.constantCoeff_C,
      MvPolynomial.constantCoeff_X]
    rw [coeff_finsupp_eq_of_mvpoly_lem_20 A, ← Finset.sum_sub_distrib]
    refine norm_sum_lt_of_prime_lem_3 _ _ fun m _ => ?_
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
    refine norm_sum_lt_of_prime_lem_3 _ _ fun i hi => ?_
    rcases i with _ | i
    · rw [Finset.mem_range] at hi
      rw [pow_zero, one_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) he0 (by omega)
    · simp

def mvpolyIdealPrimeDef_5 {p : ℕ} [Fact p.Prime] (N : ℕ) :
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

theorem iff_of_mvpoly_prime_lem {p : ℕ} [Fact p.Prime] (N : ℕ)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    P ∈ mvpolyIdealPrimeDef_5 N ↔ ∀ m ∈ P.support, N < m 0 + m 1 :=
  Iff.rfl

theorem le_of_mvpoly_prime_lem_3 {p : ℕ} [Fact p.Prime]
    (e : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p))
    (he : ∀ N m, m 0 + m 1 ≤ N → (e (N + 1)).coeff m = (e N).coeff m) (N : ℕ) :
    ∀ N', N ≤ N' → e N' - e N ∈ mvpolyIdealPrimeDef_5 N := by
  intro N' hN
  induction N', hN using Nat.le_induction with
  | base => rw [sub_self]; exact Ideal.zero_mem _
  | succ k hk ih =>
    have aux_sym_5024 : e (k + 1) - e k ∈ mvpolyIdealPrimeDef_5 (p := p) N := by
      rw [iff_of_mvpoly_prime_lem]
      intro m hm
      by_contra h
      rw [not_lt] at h
      apply MvPolynomial.mem_support_iff.1 hm
      rw [MvPolynomial.coeff_sub, he k m (by omega), sub_self]
    have := Ideal.add_mem _ aux_sym_5024 ih
    rwa [sub_add_sub_cancel] at this

theorem mvpoly_coeff_le_of_prime_lem {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (e : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p))
    (he : ∀ N m, m 0 + m 1 ≤ N → (e (N + 1)).coeff m = (e N).coeff m) :
    ∀ N N' m, N ≤ N' → m 0 + m 1 ≤ N →
      (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N'] A).coeff m = (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A).coeff m := by
  intro N N' m hN hm
  set J := mvpolyIdealPrimeDef_5 (p := p) N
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
    · simpa using le_of_mvpoly_prime_lem_3 e he N N' hN
  have h2 := congrArg (fun φ => φ A) key
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h2
  have hmem := Ideal.Quotient.eq.1 h2
  rw [← sub_eq_zero, ← MvPolynomial.coeff_sub]
  by_contra h
  have := (iff_of_mvpoly_prime_lem N _).1 hmem m (MvPolynomial.mem_support_iff.2 h)
  omega

def expDef_51 (γ : Γ) : ℝ := if γ = 0 then 0 else Real.exp (aux_sym_6360 γ)

theorem aux_eq_lem_8503 (x : ℝ) (k : ℤ) : aux_sym_6360 (mk x k) = x := by
  simp [aux_sym_6360, mk]

theorem exp_eq_lem_31 (x : ℝ) (k : ℤ) :
    expDef_51 (mk x k) = Real.exp x := by
  rw [expDef_51, if_neg (aux_ne_zero_lem_324 x k), aux_eq_lem_8503]

theorem aux_mono_lem_20 : Monotone expDef_51 := by
  intro a b h
  by_cases ha : a = 0
  · rw [expDef_51, if_pos ha]
    unfold expDef_51
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm h zero_le')
  have h' : mk (aux_sym_6360 a) (-aux_sym_9748 a) ≤ mk (aux_sym_6360 b) (-aux_sym_9748 b) := by rwa [← aux_sym_10709 ha, ← aux_sym_10709 hb]
  rw [aux_sym_10709 ha, aux_sym_10709 hb, exp_eq_lem_31, exp_eq_lem_31]
  rw [aux_lem_19054] at h'
  rcases h' with h' | ⟨h', -⟩
  · exact Real.exp_le_exp.mpr h'.le
  · exact Real.exp_le_exp.mpr h'.le

theorem aux_eq_lem_8770 (a b : Γ) :
    expDef_51 (a * b) = expDef_51 a * expDef_51 b := by
  by_cases ha : a = 0
  · simp [expDef_51, ha]
  by_cases hb : b = 0
  · simp [expDef_51, hb]
  rw [aux_sym_10709 ha, aux_sym_10709 hb, aux_lem_581, exp_eq_lem_31, exp_eq_lem_31,
    exp_eq_lem_31, Real.exp_add]

theorem aux_eq_lem_15242 (a : Γ) (n : ℕ) :
    expDef_51 (a ^ n) = expDef_51 a ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, show (1 : Γ) = mk 0 0 from rfl, exp_eq_lem_31,
      Real.exp_zero]
  | succ n ih => rw [pow_succ, pow_succ, aux_eq_lem_8770, ih]

theorem aux_eq_lem_4465 (a b : Γ) (hb : b ≠ 0) :
    expDef_51 (a / b) = expDef_51 a / expDef_51 b := by
  have hpos : 0 < expDef_51 b := by
    rw [expDef_51, if_neg hb]; exact Real.exp_pos _
  rw [eq_div_iff hpos.ne', ← aux_eq_lem_8770, div_mul_cancel₀ a hb]

theorem alg_hom_norm_eq_of_valuation_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap _ F t)) = Real.log ‖t‖) (t : PadicAlgCl p) :
    expDef_51 (v (algebraMap (PadicAlgCl p) F t)) = ‖t‖ := by
  by_cases ht : t = 0
  · simp [ht, expDef_51]
  have h0 : v (algebraMap (PadicAlgCl p) F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr ht
  rw [expDef_51, if_neg h0, hn, Real.exp_log (norm_pos_iff.mpr ht)]

theorem norm_le_of_derivation_mvpoly_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : AuxStruct28 D z c) {ρ : PadicAlgCl p}
    (hρ : aux_sym_7570 c 0 ρ) (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (hG : ∀ m ∈ G.support, m 2 = 0) (η : F) (C : PadicAlgCl p) (N : ℕ)
    (h : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] G) ≤
      max (H.v 0 ρ (algebraMap (PadicAlgCl p) F C)) (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ^ (N + 1))) :
    ∀ k : ℤ, ‖aux_decl_322 c G k‖ * wt c ρ k ≤ max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := by
  intro k
  have h_step_22640 : ρ ≠ 0 := hρ.2.1
  have h_step_30987 : ‖c‖ < ‖ρ‖ := by
    have := hρ.2.2.2
    rwa [norm_zero, max_eq_right (norm_nonneg _)] at this
  have h_step_4685 : 0 < ‖ρ‖ := norm_pos_iff.mpr h_step_22640
  have h_step_5537 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr h_step_22640
  have h_step_25268 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_5537
  have h_step_27208 : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    have h1 := H.aux_sym_3533 0 ρ hρ X
    simp only [Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one, map_one,
      aeval_X, map_zero, sub_zero, map_div₀] at h1
    exact (div_eq_one_iff_eq h_step_25268).mp h1
  have h_step_18726 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at h_step_27208
    exact h_step_25268 h_step_27208.symm
  have h_step_9591 : H.v 0 ρ z ≠ 0 := by rw [h_step_27208]; exact h_step_25268
  have h_step_26252 : expDef_51 (H.v 0 ρ z) = ‖ρ‖ := by
    rw [h_step_27208, alg_hom_norm_eq_of_valuation_lem_3 _ (H.norm 0 ρ)]
  have h_step_24593 : expDef_51 (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) =
      ‖c‖ / ‖ρ‖ := by
    rw [map_div₀, aux_eq_lem_4465 _ _ h_step_9591, alg_hom_norm_eq_of_valuation_lem_3 _ (H.norm 0 ρ), h_step_26252]
  have aux_sym_7917 := aux_mono_lem_20 h
  rw [aux_mono_lem_20.map_max, aux_eq_lem_15242, aux_mono_lem_20.map_max,
    alg_hom_norm_eq_of_valuation_lem_3 _ (H.norm 0 ρ), h_step_26252, h_step_24593] at aux_sym_7917
  obtain ⟨M, hM1, hMk⟩ : ∃ M : ℕ, (∀ m ∈ G.support, m 1 ≤ M) ∧ k.natAbs ≤ M :=
    ⟨G.support.sup (fun m => m 1) + k.natAbs,
      fun m hm => le_add_right (Finset.le_sup (f := fun m => m 1) hm), le_add_left le_rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = M + k := ⟨(M + k).toNat, Int.toNat_of_nonneg (by omega)⟩
  let P : (PadicAlgCl p)[X] :=
    ∑ m ∈ G.support, Polynomial.C (G.coeff m * c ^ m 1) * X ^ (M + m 0 - m 1)
  have h_step_43576 : P.coeff n = aux_decl_322 c G k * c ^ (-k).toNat := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [aux_decl_322, Finset.sum_mul, ← Finset.sum_filter]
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
    have h_step_9658 : z ^ m 1 ≠ 0 := pow_ne_zero _ h_step_18726
    rw [div_pow, pow_add]
    field_simp
    ring
  have hex : ex 0 P = P := by simp [ex]
  have key : ‖P.coeff n‖ * ‖ρ‖ ^ n ≤
      ‖ρ‖ ^ M * max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := by
    by_cases h0 : P.coeff n = 0
    · rw [h0, norm_zero, zero_mul]
      exact mul_nonneg (pow_nonneg h_step_4685.le _) ((norm_nonneg _).trans (le_max_left _ _))
    have hle := norm_log_le_of_prime_lem_3 0 (Real.log ‖ρ‖) 0 P n (by rwa [hex])
    rw [← aeval_lem_30 H hρ P, hP, map_mul, map_pow, hex] at hle
    have h3 := aux_mono_lem_20 hle
    rw [exp_eq_lem_31, aux_eq_lem_8770, aux_eq_lem_15242, h_step_26252,
      Real.exp_add, Real.exp_log (norm_pos_iff.mpr h0), ← Real.log_pow,
      Real.exp_log (pow_pos h_step_4685 n)] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left aux_sym_7917 (pow_nonneg h_step_4685.le _))
  have hM : ‖aux_decl_322 c G k‖ * wt c ρ k * ‖ρ‖ ^ M = ‖P.coeff n‖ * ‖ρ‖ ^ n := by
    rw [h_step_43576, norm_mul, norm_pow, wt]
    split_ifs with hk
    · have ht : (-k).toNat = 0 := by omega
      have hn' : n = M + k.toNat := by omega
      rw [ht, hn', pow_zero, mul_one, pow_add]
      ring
    · have hn' : M = n + (-k).toNat := by omega
      rw [hn', pow_add, div_pow]
      field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos h_step_4685 M)
  calc ‖aux_decl_322 c G k‖ * wt c ρ k * ‖ρ‖ ^ M = ‖P.coeff n‖ * ‖ρ‖ ^ n := hM
    _ ≤ ‖ρ‖ ^ M * max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := key
    _ = _ := mul_comm _ _

theorem coeff_sum_eq_of_mvpoly_lem_29 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p)
    (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (k : ℤ) (S : Finset (Fin 3 →₀ ℕ))
    (hS : G.support ⊆ S) :
    aux_decl_322 c G k = ∑ m ∈ S.filter (fun m => (m 0 : ℤ) - m 1 = k),
      G.coeff m * c ^ min (m 0) (m 1) := by
  unfold aux_decl_322
  apply Finset.sum_subset (Finset.filter_subset_filter _ hS)
  intro m h_step_19773 hm
  have hk := (Finset.mem_filter.mp h_step_19773).2
  have hG : m ∉ G.support := fun h => hm (Finset.mem_filter.mpr ⟨h, hk⟩)
  rw [show G.coeff m = 0 from by simpa [MvPolynomial.mem_support_iff] using hG, zero_mul]

theorem norm_le_of_mvpoly_prime_lem_2 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (hc1 : ‖c‖ < 1)
    (G : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p)) (hint : ∀ N m, ‖(G N).coeff m‖ ≤ 1)
    (hstab : ∀ N N' m, N ≤ N' → m 0 + m 1 ≤ N → (G N').coeff m = (G N).coeff m)
    (N N' t : ℕ) (k : ℤ) (hN : N ≤ N') (hk : (k.natAbs : ℤ) + 2 * t ≤ N) :
    ‖aux_decl_322 c (G N') k - aux_decl_322 c (G N) k‖ ≤ ‖c‖ ^ t := by
  rw [coeff_sum_eq_of_mvpoly_lem_29 c (G N') k ((G N).support ∪ (G N').support)
      Finset.subset_union_right,
    coeff_sum_eq_of_mvpoly_lem_29 c (G N) k ((G N).support ∪ (G N').support)
      Finset.subset_union_left, ← Finset.sum_sub_distrib]
  apply norm_sum_le_of_prime_lem_6 _ _ _ (pow_nonneg (norm_nonneg _) _)
  intro m hm
  have aux_sym_1068 := (Finset.mem_filter.mp hm).2
  rw [← sub_mul]
  by_cases aux_sym_8976 : m 0 + m 1 ≤ N
  · rw [hstab N N' m hN aux_sym_8976, sub_self, zero_mul, norm_zero]
    exact pow_nonneg (norm_nonneg _) _
  · rw [norm_mul, norm_pow]
    have h1 : ‖(G N').coeff m - (G N).coeff m‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (norm_le_of_prime_lem_41 _ _).trans (max_le (hint _ _) (by rw [norm_neg]; exact hint _ _))
    have h2 : t ≤ min (m 0) (m 1) := by omega
    have h3 : ‖c‖ ^ min (m 0) (m 1) ≤ ‖c‖ ^ t :=
      pow_le_pow_of_le_one (norm_nonneg _) hc1.le h2
    calc ‖(G N').coeff m - (G N).coeff m‖ * ‖c‖ ^ min (m 0) (m 1) ≤ 1 * ‖c‖ ^ t :=
          mul_le_mul h1 h3 (pow_nonneg (norm_nonneg _) _) zero_le_one
      _ = ‖c‖ ^ t := one_mul _

theorem norm_lt_of_prime_lem_12 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (hc : c ≠ 0)
    (hc1 : ‖c‖ < 1) (k : ℤ) {q : ℝ} (hq : q < 1) :
    ∃ ρ : PadicAlgCl p, ‖c‖ < ‖ρ‖ ∧ ‖ρ‖ < 1 ∧ q < wt c ρ k := by
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h_step_54076 : 0 < ‖c‖ ^ k.natAbs := pow_pos hc0 _
  have hq' : max q 0 < 1 := max_lt hq one_pos
  obtain ⟨aux_sym_3336, hj0⟩ := exists_pow_lt_of_lt_one h_step_54076 hq'
  have hj : max q 0 ^ (aux_sym_3336 + 2) < ‖c‖ ^ k.natAbs :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (le_max_right _ _) hq'.le (by omega)) hj0
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < aux_sym_3336 + 2 by omega)
  have hxn : ‖x‖ ^ (aux_sym_3336 + 2) = ‖c‖ := by rw [← norm_pow, hx]
  have hx0 : 0 < ‖x‖ := by
    refine norm_pos_iff.mpr ?_
    rintro rfl
    exact hc (by rw [← hx]; simp)
  have hx1 : ‖x‖ < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow₀ h (n := aux_sym_3336 + 2)
    linarith
  have hcx : ‖c‖ < ‖x‖ := by
    rw [← hxn, pow_succ]
    have := pow_lt_one₀ hx0.le hx1 (show aux_sym_3336 + 1 ≠ 0 by omega)
    nlinarith
  have hw : q < ‖x‖ ^ k.natAbs := by
    by_contra h
    push Not at h
    have h' := pow_le_pow_left₀ (pow_nonneg hx0.le _) (h.trans (le_max_left q 0)) (aux_sym_3336 + 2)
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

theorem norm_le_of_mvpoly_prime_lem {p : ℕ} [Fact p.Prime] (c C : PadicAlgCl p) (hc : c ≠ 0) (hc1 : ‖c‖ < 1)
    (hC : C ≠ 0) (G : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p)) (hint : ∀ N m, ‖(G N).coeff m‖ ≤ 1)
    (hstab : ∀ N N' m, N ≤ N' → m 0 + m 1 ≤ N → (G N').coeff m = (G N).coeff m)
    (hb : ∀ N (ρ : PadicAlgCl p), ‖c‖ < ‖ρ‖ → ‖ρ‖ < 1 →
      ∀ k : ℤ, ‖aux_decl_322 c (G N) k‖ * wt c ρ k ≤ max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1))) :
    ∀ M : ℕ, ∃ N, M ≤ N ∧ ∀ k : ℤ, |k| ≤ M → ‖aux_decl_322 c (G N) k‖ ≤ ‖C‖ := by
  intro M
  have aux_sym_9176 : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one aux_sym_9176 hc1
  refine ⟨M + 2 * t, by omega, fun k hk => ?_⟩
  have hk' : (k.natAbs : ℤ) ≤ M := by rw [Int.natCast_natAbs]; exact hk
  by_contra hcon
  push Not at hcon
  have h_step_14704 : 0 < ‖aux_decl_322 c (G (M + 2 * t)) k‖ := aux_sym_9176.trans hcon
  obtain ⟨ρ, h_step_36804, h_step_18911, hw⟩ :=
    norm_lt_of_prime_lem_12 c hc hc1 k (q := ‖C‖ / ‖aux_decl_322 c (G (M + 2 * t)) k‖)
      ((div_lt_one h_step_14704).mpr hcon)
  have h_step_22640 : 0 < ‖ρ‖ := hc0.trans h_step_36804
  have hr1 : max ‖ρ‖ (‖c‖ / ‖ρ‖) < 1 := max_lt h_step_18911 ((div_lt_one h_step_22640).mpr h_step_36804)
  have hr0 : 0 ≤ max ‖ρ‖ (‖c‖ / ‖ρ‖) := (norm_nonneg _).trans (le_max_left _ _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one aux_sym_9176 hr1
  have hrN : max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (M + 2 * t + n + 1) ≤ ‖C‖ :=
    (pow_le_pow_of_le_one hr0 hr1.le (by omega)).trans hn.le
  have hb' : ‖aux_decl_322 c (G (M + 2 * t + n)) k‖ * wt c ρ k ≤ ‖C‖ :=
    (hb (M + 2 * t + n) ρ h_step_36804 h_step_18911 k).trans (max_le le_rfl hrN)
  have hd := norm_le_of_mvpoly_prime_lem_2 c hc1 G hint hstab (M + 2 * t) (M + 2 * t + n) t k
    (by omega) (by push_cast; omega)
  have hle : ‖aux_decl_322 c (G (M + 2 * t)) k‖ ≤ ‖aux_decl_322 c (G (M + 2 * t + n)) k‖ := by
    have e : aux_decl_322 c (G (M + 2 * t)) k = aux_decl_322 c (G (M + 2 * t + n)) k +
        -(aux_decl_322 c (G (M + 2 * t + n)) k - aux_decl_322 c (G (M + 2 * t)) k) := by ring
    have h := norm_le_of_prime_lem_41 (aux_decl_322 c (G (M + 2 * t + n)) k)
      (-(aux_decl_322 c (G (M + 2 * t + n)) k - aux_decl_322 c (G (M + 2 * t)) k))
    rw [← e, norm_neg] at h
    rcases le_max_iff.mp h with h | h
    · exact h
    · exact absurd (h.trans (hd.trans ht.le)) (not_le.mpr hcon)
  have hw0 : 0 ≤ wt c ρ k := by
    unfold wt
    split_ifs <;> positivity
  have h2 := (div_lt_iff₀ h_step_14704).mp hw
  nlinarith [mul_le_mul_of_nonneg_right hle hw0]

theorem aux_le_lem_7181 {F : Type} [Field F] (z c : F) (hz : z ≠ 0) (a b : ℕ) :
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

theorem mvpoly_coeff_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (G : MvPolynomial (Fin 3) (PadicAlgCl p))
    (s : Finset (Fin 3 →₀ ℕ)) (m : Fin 3 →₀ ℕ) :
    (∑ n ∈ s, MvPolynomial.monomial n (G.coeff n)).coeff m = if m ∈ s then G.coeff m else 0 := by
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

theorem mvpoly_alg_hom_le_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z η : F) (hz : z ≠ 0) (c : PadicAlgCl p)
    (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (hG : ∀ m ∈ G.support, m 2 = 0) (M : ℕ) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
      (∑ n ∈ G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M),
        MvPolynomial.monomial n (G.coeff n)) =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M, algebraMap (PadicAlgCl p) F (aux_decl_322 c G k) *
        (if 0 ≤ k then z ^ k.toNat else (algebraMap (PadicAlgCl p) F c / z) ^ (-k).toNat) := by
  rw [map_sum]
  have h_step_12338 : ∀ m ∈ G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M),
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
    rw [aux_le_lem_7181 _ _ hz, map_mul, map_pow]
    ring
  rw [Finset.sum_congr rfl h_step_12338]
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
    rw [hs, aux_decl_322, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
  · intro m hm
    exact Finset.mem_Icc.mpr (abs_le.mp (Finset.mem_filter.mp hm).2)

theorem mvpoly_alg_hom_eq_zero_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (hz : z ≠ 0) (c C : PadicAlgCl p) (hC : C ≠ 0) (G : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hG : ∀ m ∈ G.support, m 2 = 0) (M : ℕ) (hb : ∀ k : ℤ, |k| ≤ M → ‖aux_decl_322 c G k‖ ≤ ‖C‖) :
    ∃ aux_sym_6592 : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, aux_sym_6592.coeff m = 0 ∨ aux_sym_6592.coeff m = G.coeff m) ∧
      (∀ m ∈ aux_sym_6592.support, M < m 0 + m 1) ∧
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (G - aux_sym_6592) / algebraMap (PadicAlgCl p) F C ∈ aux_decl_367 z c η := by
  classical
  set s := G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M) with hs
  set t := G.support.filter (fun m => ¬ |(m 0 : ℤ) - m 1| ≤ M) with ht
  refine ⟨∑ n ∈ t, MvPolynomial.monomial n (G.coeff n), ?_, ?_, ?_⟩
  · intro m
    rw [mvpoly_coeff_eq_of_prime_lem_4]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro m hm
    rw [MvPolynomial.mem_support_iff, mvpoly_coeff_eq_of_prime_lem_4] at hm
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
    rw [hsplit, mvpoly_alg_hom_le_of_prime_lem z η hz c G hG M]
    set L : MvPolynomial (Fin 3) (PadicAlgCl p) := ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      MvPolynomial.monomial
        (if 0 ≤ k then Finsupp.single 0 k.toNat else Finsupp.single 1 (-k).toNat)
        (aux_decl_322 c G k / C) with hL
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

theorem subring_norm_le_of_prime_lem {p : ℕ} [Fact p.Prime] {S : Set (PadicAlgCl p)}
    (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1) : ∀ x ∈ Subring.closure S, ‖x‖ ≤ 1 := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS1 x hx
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact (norm_le_of_prime_lem_41 x y).trans (max_le hx hy)
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy => rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

def mvpolyIdealSubalgebraDef {p : ℕ} [Fact p.Prime] (aux_sym_7579 : Subalgebra ℤ (PadicAlgCl p))
    (h : ∀ x ∈ aux_sym_7579, ‖x‖ ≤ 1) : Ideal (MvPolynomial (Fin 3) aux_sym_7579) where
  carrier := {Q | ‖((MvPolynomial.constantCoeff Q : aux_sym_7579) : PadicAlgCl p)‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add, Subalgebra.coe_add] at *
    exact (norm_le_of_prime_lem_41 _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' a b hb := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, Subalgebra.coe_mul, norm_mul] at *
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (h _ (MvPolynomial.constantCoeff a).2)).trans_lt hb

theorem aux_sym_6818 {p : ℕ} [Fact p.Prime] {aux_sym_7579 : Subalgebra ℤ (PadicAlgCl p)}
    {h : ∀ x ∈ aux_sym_7579, ‖x‖ ≤ 1} {Q : MvPolynomial (Fin 3) aux_sym_7579} :
    Q ∈ mvpolyIdealSubalgebraDef aux_sym_7579 h ↔
      ‖((MvPolynomial.constantCoeff Q : aux_sym_7579) : PadicAlgCl p)‖ < 1 :=
  Iff.rfl

theorem of_subalgebra_prime_lem {p : ℕ} [Fact p.Prime] (aux_sym_7579 : Subalgebra ℤ (PadicAlgCl p))
    (h : ∀ x ∈ aux_sym_7579, ‖x‖ ≤ 1) : (mvpolyIdealSubalgebraDef aux_sym_7579 h).IsPrime := by
  refine ⟨?_, fun {a b} hab => ?_⟩
  · rw [Ideal.ne_top_iff_one, aux_sym_6818]
    simp
  · rw [aux_sym_6818, aux_sym_6818]
    rw [aux_sym_6818, map_mul, Subalgebra.coe_mul, norm_mul] at hab
    by_contra hc
    push_neg at hc
    exact absurd hab (not_lt.mpr (one_le_mul_of_one_le_of_one_le hc.1 hc.2))

def idealRingHomDef_11 {L F : Type} [CommRing L] [Field F] (f : L →+* F) (T : Set F)
    (h0 : (0 : F) ∈ T) (h_step_35653 : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T ∧ x + y ∈ T)
    (hf : ∀ y, f y ∈ T) (C : F) : Ideal L where
  carrier := {x | f x / C ∈ T}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add, add_div] at *
    exact (h_step_35653 _ ha _ hb).2
  zero_mem' := by simp [h0]
  smul_mem' a b hb := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, mul_div_assoc] at *
    exact (h_step_35653 _ (hf a) _ hb).1

theorem iff_of_ring_hom_lem_32 {L F : Type} [CommRing L] [Field F] {f : L →+* F} {T : Set F}
    {h0 : (0 : F) ∈ T} {h_step_35653 : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T ∧ x + y ∈ T}
    {hf : ∀ y, f y ∈ T} {C : F} {x : L} :
    x ∈ idealRingHomDef_11 f T h0 h_step_35653 hf C ↔ f x / C ∈ T :=
  Iff.rfl

theorem localization_alg_hom_mem_of_ideal_lem {R : Type} [CommRing R] [IsNoetherianRing R] (P : Ideal R)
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
    obtain ⟨b, t, hb, ht, aux_sym_5952⟩ := h M
    rw [map_sub, map_mul] at aux_sym_5952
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
      (J.mul_mem_right _ aux_sym_5952), zero_add]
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

theorem mvpoly_ideal_mem_lem {R : Type} [CommRing R] (M : ℕ) (t : MvPolynomial (Fin 3) R)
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
  have aux_sym_3145 := Ideal.mul_mem_mul (Ideal.pow_mem_pow hx0 (m 0)) (Ideal.pow_mem_pow hx1 (m 1))
  rw [← pow_add] at aux_sym_3145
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
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (ht m hm) aux_sym_3145)


theorem mvpoly_alg_hom_mem_of_subring_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) (S : Set (PadicAlgCl p)) (hS : S.Finite) (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1)
    (h_step_35653 : ∀ x ∈ aux_decl_367 z c η, ∀ y ∈ aux_decl_367 z c η, x * y ∈ aux_decl_367 z c η ∧ x + y ∈ aux_decl_367 z c η)
    (hB : ∀ B : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, B.coeff m ∈ Subring.closure S) → ‖B.coeff 0‖ = 1 →
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ≠ 0)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, A.coeff m ∈ Subring.closure S) (C : PadicAlgCl p)
    (h : ∀ M : ℕ, ∃ B t : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ q ∈ aux_decl_367 z c η,
      (∀ m, B.coeff m ∈ Subring.closure S) ∧ (∀ m, t.coeff m ∈ Subring.closure S) ∧
      ‖B.coeff 0‖ = 1 ∧ (∀ m ∈ t.support, M ≤ m 0 + m 1) ∧
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B = algebraMap (PadicAlgCl p) F C * q + MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] t) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C ∈ aux_decl_367 z c η := by
  classical
  have h_step_7947 : (0 : F) ∈ aux_decl_367 z c η := by
    refine ⟨0, 1, fun m => by simp, fun m => ?_, by simp, by simp⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  by_cases hC : C = 0
  · subst hC
    rw [map_zero, div_zero]
    exact h_step_7947
  have hC' : algebraMap (PadicAlgCl p) F C ≠ 0 := (_root_.map_ne_zero _).mpr hC
  obtain ⟨aux_sym_7579, h_step_12408, hft⟩ : ∃ aux_sym_7579 : Subalgebra ℤ (PadicAlgCl p),
      (∀ x, x ∈ Subring.closure S ↔ x ∈ aux_sym_7579) ∧ Algebra.FiniteType ℤ aux_sym_7579 := by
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
  haveI : IsNoetherianRing aux_sym_7579 := Algebra.FiniteType.isNoetherianRing ℤ aux_sym_7579
  have hint : ∀ x ∈ aux_sym_7579, ‖x‖ ≤ 1 := fun x hx =>
    subring_norm_le_of_prime_lem hS1 x ((h_step_12408 x).mpr hx)
  haveI hP := of_subalgebra_prime_lem aux_sym_7579 hint
  have hlift : ∀ Q : MvPolynomial (Fin 3) (PadicAlgCl p),
      (∀ m, Q.coeff m ∈ Subring.closure S) →
        ∃ Q' : MvPolynomial (Fin 3) aux_sym_7579, MvPolynomial.map aux_sym_7579.val.toRingHom Q' = Q := by
    intro Q hQ
    refine (MvPolynomial.mem_range_map_iff_coeffs_subset (f := aux_sym_7579.val.toRingHom)).mpr ?_
    intro x hx
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hx
    exact ⟨⟨_, (h_step_12408 _).mp (hQ m)⟩, rfl⟩
  obtain ⟨e0, he0⟩ : ∃ e0 : MvPolynomial (Fin 3) aux_sym_7579 →+* F, ∀ Q, e0 Q =
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (MvPolynomial.map aux_sym_7579.val.toRingHom Q) :=
    ⟨(MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]).toRingHom.comp
      (MvPolynomial.map aux_sym_7579.val.toRingHom), fun Q => rfl⟩
  have h_step_36023 : ∀ (Q : MvPolynomial (Fin 3) aux_sym_7579) m,
      (MvPolynomial.map aux_sym_7579.val.toRingHom Q).coeff m = (Q.coeff m : PadicAlgCl p) :=
    fun Q m => MvPolynomial.coeff_map _ _ _
  have h_step_22795 : ∀ (Q : MvPolynomial (Fin 3) aux_sym_7579) m,
      (MvPolynomial.map aux_sym_7579.val.toRingHom Q).coeff m ∈ Subring.closure S := fun Q m => by
    rw [h_step_36023]
    exact (h_step_12408 _).mpr (Q.coeff m).2
  have h_step_26042 : ∀ (Q : MvPolynomial (Fin 3) aux_sym_7579) m,
      ‖(MvPolynomial.map aux_sym_7579.val.toRingHom Q).coeff m‖ ≤ 1 := fun Q m => by
    rw [h_step_36023]
    exact hint _ (Q.coeff m).2
  have aux_sym_8036 : ∀ Q ∉ mvpolyIdealSubalgebraDef aux_sym_7579 hint,
      ‖(MvPolynomial.map aux_sym_7579.val.toRingHom Q).coeff 0‖ = 1 := by
    intro Q hQ
    rw [aux_sym_6818, not_lt] at hQ
    rw [h_step_36023]
    exact le_antisymm (hint _ (Q.coeff 0).2) hQ
  have hunit : ∀ y : (mvpolyIdealSubalgebraDef aux_sym_7579 hint).primeCompl, IsUnit (e0 y) := fun y => by
    rw [isUnit_iff_ne_zero, he0]
    exact hB _ (h_step_22795 _) (aux_sym_8036 _ y.2)
  obtain ⟨f, hf, h_step_50622⟩ : ∃ f : Localization.AtPrime (mvpolyIdealSubalgebraDef aux_sym_7579 hint) →+* F,
      (∀ r, f (algebraMap _ _ r) = e0 r) ∧ ∀ y, f y ∈ aux_decl_367 z c η := by
    refine ⟨IsLocalization.lift hunit, fun r => IsLocalization.lift_eq hunit r, fun y => ?_⟩
    obtain ⟨⟨a, s⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (mvpolyIdealSubalgebraDef aux_sym_7579 hint).primeCompl y
    have hs : e0 s ≠ 0 := (hunit s).ne_zero
    have e : IsLocalization.lift hunit
        (IsLocalization.mk' (Localization.AtPrime (mvpolyIdealSubalgebraDef aux_sym_7579 hint)) a s) =
          e0 a / e0 s :=
      (IsLocalization.lift_mk'_spec hunit a _ s).mpr (mul_div_cancel₀ _ hs).symm
    rw [e, he0, he0]
    exact ⟨_, _, h_step_26042 a, h_step_26042 s, aux_sym_8036 _ s.2, rfl⟩
  obtain ⟨A', rfl⟩ := hlift A hA
  have hI : (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
      Ideal (MvPolynomial (Fin 3) aux_sym_7579)) ≤ mvpolyIdealSubalgebraDef aux_sym_7579 hint := by
    rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | rfl <;> simp [aux_sym_6818]
  have key := localization_alg_hom_mem_of_ideal_lem (mvpolyIdealSubalgebraDef aux_sym_7579 hint) _ hI
    (idealRingHomDef_11 f (aux_decl_367 z c η) h_step_7947 h_step_35653 h_step_50622 (algebraMap (PadicAlgCl p) F C))
    A' ?_
  · rwa [iff_of_ring_hom_lem_32, hf, he0] at key
  · intro M
    obtain ⟨B, t, q, hq, hBS, htS, hB1, h_step_14942, heq⟩ := h M
    obtain ⟨B', rfl⟩ := hlift B hBS
    obtain ⟨t', rfl⟩ := hlift t htS
    have h_step_16759 : t' ∈ (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
        Ideal (MvPolynomial (Fin 3) aux_sym_7579)) ^ M := by
      apply mvpoly_ideal_mem_lem
      intro m hm
      apply h_step_14942
      rw [MvPolynomial.mem_support_iff, h_step_36023]
      intro h0
      exact (MvPolynomial.mem_support_iff.mp hm) (ZeroMemClass.coe_eq_zero.mp h0)
    refine ⟨B', t', ?_, h_step_16759, ?_⟩
    · rw [aux_sym_6818, not_lt]
      rw [h_step_36023] at hB1
      exact hB1.ge
    · have e : ∀ x, f x = algebraMap (PadicAlgCl p) F C * q → x ∈
          idealRingHomDef_11 f (aux_decl_367 z c η) h_step_7947 h_step_35653 h_step_50622 (algebraMap (PadicAlgCl p) F C) :=
        fun x hx => by
          rw [iff_of_ring_hom_lem_32, hx, mul_div_cancel_left₀ _ hC']
          exact hq
      apply e
      rw [hf, he0, map_sub, map_mul, map_sub, map_mul, heq, add_sub_cancel_right]

end AuxNs2256

theorem AuxNs2256 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hc : c ≠ 0) (hE : AuxNs454 z c η Φ)
    (H : AuxStruct28 D z c) (hF : H.AuxNs1035 η) {n : F} (hn : n ∈ aux_decl_367 z c η) {C : PadicAlgCl p}
    (hC : C ≠ 0) (aux_sym_6589 : ∀ a ρ, aux_sym_7570 c a ρ → H.v a ρ (n / algebraMap (PadicAlgCl p) F C) ≤ 1) :
    n / algebraMap (PadicAlgCl p) F C ∈ aux_decl_367 z c η := by
  obtain ⟨A, B, h_step_51209, hBi, hB0, rfl⟩ := hn
  obtain ⟨aux_sym_9724, h_step_22640⟩ := AuxNs2256.exists_of_prime_norm_lem hc hE.thin
  have hz : z ≠ 0 := by
    intro h; apply hE.free; rw [h]; exact isAlgebraic_zero
  have aux_sym_7015 : ∀ ρ, aux_sym_7570 c 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B) = 1 := fun ρ hρ =>
    (AuxNs2256.mvpoly_alg_hom_le_of_derivation_lem H hF hρ B hBi).2.1 hB0
  have h_step_3820 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ≠ 0 := by
    intro h
    have := aux_sym_7015 aux_sym_9724 h_step_22640
    rw [h, map_zero] at this
    exact zero_ne_one this
  have h_step_9271 : algebraMap (PadicAlgCl p) F C ≠ 0 := (_root_.map_ne_zero _).mpr hC
  have h_step_3190 : ∀ ρ, aux_sym_7570 c 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C) ≤ 1 := by
    intro ρ hρ
    have e1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B / algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B := by
      field_simp
    rw [e1, map_mul, aux_sym_7015 ρ hρ, mul_one]
    exact aux_sym_6589 0 ρ hρ
  have h_step_35653 : ∀ x ∈ aux_decl_367 z c η, ∀ y ∈ aux_decl_367 z c η, x * y ∈ aux_decl_367 z c η ∧ x + y ∈ aux_decl_367 z c η :=
    fun x hx y hy => AuxNs2256.mem_of_prime_lem_45 hx hy
  have one_le : ∀ m, ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
    intro m
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have aux_sym_5071 : ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff 0‖ = 1 := by simp
  suffices h_step_7688 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C ∈ aux_decl_367 z c η by
    have h1B : 1 / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ∈ aux_decl_367 z c η := ⟨1, B, one_le, hBi, hB0, by rw [map_one]⟩
    have hm := (h_step_35653 _ h_step_7688 _ h1B).1
    have e1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B / algebraMap (PadicAlgCl p) F C = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C * (1 / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B) := by ring
    rw [e1]
    exact hm
  obtain ⟨t0, aux_sym_9449, h_step_54229⟩ := AuxNs2256.mvpoly_norm_lt_of_prime_lem_4 Φ hE.int hE.zero hE.one
  obtain ⟨S0, h_step_8976, h_step_19049, e, aux_sym_10470, heI, heX, he0, h_step_27711, h_step_33543⟩ :=
    AuxNs2256.mvpoly_subring_eq_zero_of_prime_lem Φ hE.int hE.one t0 aux_sym_9449 h_step_54229
  obtain ⟨S, h_step_38171⟩ : ∃ S : Set (PadicAlgCl p),
      S = S0 ∪ ↑(A.support.image A.coeff) ∪ ↑(Φ.support.image Φ.coeff) := ⟨_, rfl⟩
  have h_step_24276 : S.Finite := by
    rw [h_step_38171]
    exact (h_step_8976.union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
  have hS1 : ∀ s ∈ S, ‖s‖ ≤ 1 := by
    intro s hs
    rw [h_step_38171] at hs
    rcases hs with (hs | hs) | hs
    · exact h_step_19049 s hs
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      exact h_step_51209 m
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      exact hE.int m
  have h_step_109 : ∀ m, A.coeff m ∈ Subring.closure S :=
    AuxNs2256.subring_coeff_mem_of_mvpoly_lem A S (fun x hx => by rw [h_step_38171]; exact Or.inl (Or.inr hx))
  have h_step_47923 : ∀ m, Φ.coeff m ∈ Subring.closure S :=
    AuxNs2256.subring_coeff_mem_of_mvpoly_lem Φ S (fun x hx => by rw [h_step_38171]; exact Or.inr hx)
  have h_step_31560 : ∀ N m, (e N).coeff m ∈ Subring.closure S := fun N m =>
    Subring.closure_mono (fun x hx => by rw [h_step_38171]; exact Or.inl (Or.inl hx)) (aux_sym_10470 N m)
  have ub : ∀ x ∈ Subring.closure S, ‖x‖ ≤ 1 := fun x hx => AuxNs2256.norm_le_of_subring_prime_lem hS1 hx
  choose h_step_48949 h_step_14289 h_step_14444 h_step_10206 h_step_52457 h_step_33511 using fun N =>
    AuxNs2256.mvpoly_norm_eq_zero_of_subring_lem (Subring.closure S) Φ (e N) h_step_47923 (h_step_31560 N)
  choose aux_sym_8085 h_step_33905 h_step_39906 h_step_8097 h_step_30471 h_step_54585 using fun N =>
    AuxNs2256.mvpoly_norm_eq_zero_of_subring_lem (Subring.closure S) A (e N) h_step_109 (h_step_31560 N)
  have hX2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.X 2 : MvPolynomial (Fin 3) (PadicAlgCl p)) = η := by simp
  have h_step_41308 : ∀ N, ‖(1 - h_step_48949 N).coeff 0‖ = 1 := by
    intro N
    have h := h_step_33511 N hE.int (heI N) (he0 N)
    have hs : ‖(h_step_48949 N).coeff 0‖ < 1 := by
      have := norm_le_of_prime_lem_41 (p := p) ((h_step_48949 N).coeff 0 - Φ.coeff (Finsupp.single 2 1))
        (Φ.coeff (Finsupp.single 2 1))
      rw [sub_add_cancel] at this
      exact this.trans_lt (max_lt h hE.one)
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_zero_one]
    exact AuxNs2256.norm_eq_of_prime_lem_24 hs
  have h_step_27849 : ∀ N m, (1 - h_step_48949 N).coeff m ∈ Subring.closure S := by
    intro N m
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one]
    refine sub_mem ?_ (h_step_14289 N m)
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  have h_step_535 : ∀ N, (η - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (e N)) * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_step_48949 N) = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N) := by
    intro N
    have h := congrArg (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]) (h_step_10206 N)
    simp only [map_add, map_mul, map_sub, hX2] at h
    rw [map_sub, map_sub, map_one]
    have hr : η = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] Φ := hE.root
    linear_combination hr + h
  have h_step_35703 : ∀ N, ∀ m ∈ (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N).support, N < m 0 + m 1 := by
    intro N m hm
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hm) (h_step_33543 N m (by omega))
  have h_step_32914 : ∀ N m, (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N).coeff m ∈ Subring.closure S := by
    intro N m
    rw [MvPolynomial.coeff_sub]
    exact sub_mem (h_step_14444 N m) (h_step_31560 N m)
  have h_step_29469 : ∀ N ρ, aux_sym_7570 c 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A)) ≤
      max (H.v 0 ρ (algebraMap (PadicAlgCl p) F C)) (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ^ (N + 1)) := by
    intro N ρ hρ
    have hB := AuxNs2256.mvpoly_alg_hom_le_of_derivation_lem H hF hρ
    have v1 : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_step_48949 N)) = 1 := (hB _ (fun m => ub _ (h_step_27849 N m))).2.1 (h_step_41308 N)
    have aux_sym_10081 := (hB _ (fun m => ub _ (h_step_32914 N m))).2.2 N (h_step_35703 N)
    have vS := (hB _ (fun m => ub _ (h_step_33905 N m))).1
    have aux_sym_10892 : H.v 0 ρ (η - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (e N)) = H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N)) := by
      rw [← h_step_535 N, map_mul, v1, mul_one]
    have vA : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F C) := by
      have e1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C * algebraMap (PadicAlgCl p) F C := by field_simp
      rw [e1, map_mul]
      exact mul_le_of_le_one_left' (h_step_3190 ρ hρ)
    have hA' := congrArg (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]) (h_step_8097 N)
    simp only [map_add, map_mul, map_sub, hX2] at hA'
    have h_step_37178 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A - (η - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (e N)) * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (aux_sym_8085 N) := by
      linear_combination -hA'
    rw [h_step_37178]
    refine (Valuation.map_sub _ _ _).trans (max_le_max vA ?_)
    rw [map_mul, aux_sym_10892]
    exact (mul_le_of_le_one_right' vS).trans aux_sym_10081
  have hb : ∀ N (ρ : PadicAlgCl p), ‖c‖ < ‖ρ‖ → ‖ρ‖ < 1 → ∀ k : ℤ,
      ‖AuxNs2256.aux_decl_322 c (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) k‖ * AuxNs2256.wt c ρ k ≤
        max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := by
    intro N ρ h1 h2
    have hρ : aux_sym_7570 c 0 ρ := by
      refine ⟨Or.inr rfl, ?_, h2, ?_⟩
      · rintro rfl
        rw [norm_zero] at h1
        exact absurd h1 (not_lt.mpr (norm_nonneg _))
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact h1
    exact AuxNs2256.norm_le_of_derivation_mvpoly_lem_2 H hρ _ (h_step_30471 N (heX N)) η C N (h_step_29469 N ρ hρ)
  have h_step_36023 := AuxNs2256.norm_le_of_mvpoly_prime_lem c C hc hE.thin hC (fun N => MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A)
    (fun N m => ub _ (h_step_39906 N m)) (AuxNs2256.mvpoly_coeff_le_of_prime_lem A e h_step_27711) hb
  refine AuxNs2256.mvpoly_alg_hom_mem_of_subring_lem z η c S h_step_24276 hS1 h_step_35653 ?_ A h_step_109 C ?_
  · intro B' hB' h_step_1735 h0
    have := (AuxNs2256.mvpoly_alg_hom_le_of_derivation_lem H hF h_step_22640 B' (fun m => ub _ (hB' m))).2.1 h_step_1735
    rw [h0, map_zero] at this
    exact zero_ne_one this
  · intro M
    obtain ⟨N, hMN, hk⟩ := h_step_36023 M
    obtain ⟨aux_sym_6592, h_step_51623, h_step_54494, hlo⟩ :=
      AuxNs2256.mvpoly_alg_hom_eq_zero_of_prime_lem z η hz c C hC (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) (h_step_30471 N (heX N)) M hk
    have h_step_15695 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_step_48949 N) ∈ aux_decl_367 z c η :=
      ⟨1 - h_step_48949 N, 1, fun m => ub _ (h_step_27849 N m), one_le, aux_sym_5071, by rw [map_one, div_one]⟩
    refine ⟨1 - h_step_48949 N, aux_sym_6592 * (1 - h_step_48949 N) + (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N) * aux_sym_8085 N,
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A - aux_sym_6592) / algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_step_48949 N),
      (h_step_35653 _ hlo _ h_step_15695).1, h_step_27849 N, ?_, h_step_41308 N, ?_, ?_⟩
    · intro m
      rw [MvPolynomial.coeff_add]
      refine add_mem (AuxNs2256.coeff_mem_lem_28 _ _ _ ?_ (h_step_27849 N) m)
        (AuxNs2256.coeff_mem_lem_28 _ _ _ (h_step_32914 N) (h_step_33905 N) m)
      intro m'
      rcases h_step_51623 m' with h | h <;> rw [h]
      · exact zero_mem _
      · exact h_step_39906 N m'
    · refine AuxNs2256.aux_lem_25787 M _ _ (AuxNs2256.aux_lem_20898 M _ _ fun m hm => (h_step_54494 m hm).le)
        (AuxNs2256.aux_lem_20898 M _ _ fun m hm => ?_)
      exact hMN.trans (h_step_35703 N m hm).le
    · have hA' := congrArg (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]) (h_step_8097 N)
      simp only [map_add, map_mul, map_sub, hX2] at hA'
      have hq : algebraMap (PadicAlgCl p) F C * (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A - aux_sym_6592) / algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_step_48949 N)) =
          (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] aux_sym_6592) * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_step_48949 N) := by
        rw [map_sub]
        field_simp
      rw [map_add, map_mul, map_mul, hq]
      linear_combination (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_step_48949 N)) * hA' + (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (aux_sym_8085 N)) * h_step_535 N

theorem aux_sym_216 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c)
    (hF : H.AuxNs1035 η) (x : F) (aux_sym_6589 : ∀ a ρ, aux_sym_7570 c a ρ → H.v a ρ x ≤ 1)
    (hu : ∀ a, AuxStruct101 c a → H.u a x ≤ 1) : x ∈ aux_decl_367 z c η := by
  have hz : ∀ β : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F β ≠ 0 := fun β h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap β)
  have aux_sym_8200 : ∀ l : List (PadicAlgCl p),
      (l.map fun β => z - algebraMap (PadicAlgCl p) F β).prod ≠ 0 := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih => simp only [List.map_cons, List.prod_cons]; exact mul_ne_zero (hz b) ih
  obtain ⟨n, C, s, hn, hC, hs, rfl⟩ := alg_hom_list_ne_zero_of_mvpoly_lem hE x
  induction s generalizing n C with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one] at aux_sym_6589 hu ⊢
    by_cases hc : c = 0
    · subst hc
      exact alg_hom_mem_of_derivation_mvpoly_lem_3 hE H hF hn hC aux_sym_6589
    · exact AuxNs2256 hc hE H hF hn hC aux_sym_6589
  | cons α s ih =>
    have hα : AuxStruct101 c α := hs α List.mem_cons_self
    have hs' : ∀ β ∈ s, AuxStruct101 c β := fun β hβ => hs β (List.mem_cons_of_mem _ hβ)
    obtain ⟨h1, h2⟩ := alg_hom_ne_zero_of_derivation_prime_lem_2 H hα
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
    have h_step_39703 : ∀ l : List (PadicAlgCl p),
        H.u α ((l.map fun β => z - algebraMap (PadicAlgCl p) F β).prod) ≤ 1 := by
      intro l
      induction l with
      | nil => simp
      | cons b l ihl =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        exact mul_le_one' (hzb b) ihl
    set aux_sym_7730 := (s.map fun β => z - algebraMap (PadicAlgCl p) F β).prod with h_step_50477
    have h_step_9271 : algebraMap (PadicAlgCl p) F C ≠ 0 := by simpa using hC
    have hnlt : H.u α n < 1 := by
      have hx := hu α hα
      simp only [List.map_cons, List.prod_cons] at hx
      rw [← h_step_50477] at hx
      have e : n = n / (algebraMap (PadicAlgCl p) F C * ((z - algebraMap (PadicAlgCl p) F α) * aux_sym_7730)) *
          (algebraMap (PadicAlgCl p) F C * ((z - algebraMap (PadicAlgCl p) F α) * aux_sym_7730)) := by
        rw [div_mul_cancel₀]
        exact mul_ne_zero h_step_9271 (mul_ne_zero (hz α) (aux_sym_8200 s))
      rw [e, map_mul, map_mul, map_mul, h1 C hC, one_mul]
      calc _ ≤ 1 * (H.u α (z - algebraMap (PadicAlgCl p) F α) * H.u α aux_sym_7730) :=
            by gcongr
        _ ≤ 1 * (H.u α (z - algebraMap (PadicAlgCl p) F α) * 1) :=
            by gcongr; exact h_step_39703 s
        _ < 1 := by rw [one_mul, mul_one]; exact h2
    obtain ⟨e, he, hmem⟩ := alg_hom_ne_zero_of_derivation_mvpoly_lem_2 hE H hF hn hα hnlt
    have heq : n / (algebraMap (PadicAlgCl p) F C *
        ((α :: s).map fun β => z - algebraMap (PadicAlgCl p) F β).prod) =
        algebraMap (PadicAlgCl p) F e * n / (z - algebraMap (PadicAlgCl p) F α) /
          (algebraMap (PadicAlgCl p) F (e * C) * aux_sym_7730) := by
      have h_step_52456 : algebraMap (PadicAlgCl p) F e ≠ 0 := by simpa using he
      simp only [List.map_cons, List.prod_cons]
      rw [← h_step_50477, map_mul]
      field_simp [hz α, aux_sym_8200 s, h_step_9271, h_step_52456]
    rw [heq] at aux_sym_6589 hu ⊢
    exact ih _ _ hmem (mul_ne_zero he hC) hs' aux_sym_6589 hu

end AuxNs4121

theorem AuxNs4121 : auxDef_11759 := by
  intro p _ F _ _ D z c η Φ hE H hF g hg
  obtain ⟨P, Q, hcop, hP, hQ, aux_sym_6589, hu⟩ := AuxNs4121.aeval_ne_zero_of_derivation_prime_lem hE.free H g hg
  refine ⟨P, Q, hcop, hP, hQ, AuxNs4121.aux_sym_216 hE H hF _ (fun a ρ h => (aux_sym_6589 a ρ h).le)
    (fun a h => (hu a h).le), ?_⟩
  rw [← inv_div]
  exact AuxNs4121.aux_sym_216 hE H hF _ (fun a ρ h => by rw [map_inv₀, aux_sym_6589 a ρ h, inv_one])
    (fun a h => by rw [map_inv₀, hu a h, inv_one])

theorem eq_zero_of_valuation_prime_lem {p : ℕ} [Fact p.Prime] (φ : Valuation (aux_sym_9571 p) Γ) (δ0 : aux_sym_9571 p → aux_sym_9571 p)
    (hδ : aux_sym_49 p φ δ0) : δ0 0 = 0 := by
  have h := hδ.add 0 0
  rw [φ.map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff, add_zero, sub_self,
    zero_sub, neg_eq_zero] at h
  exact h

theorem coeff_comap_le_of_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : aux_sym_9571 p →+* F) (E : (aux_sym_9571 p)[X]) (n : ℕ) :
    w (j (E.coeff n)) ≤ valuationPolyCoeffDef_2 (w.comap j) 1 E := by
  have h := coeff_le_of_valuation_poly_lem (w.comap j) 1 E n
  rwa [one_pow, mul_one, Valuation.comap_apply] at h

theorem comap_eval_le_of_valuation_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : aux_sym_9571 p →+* F) (δ0 : aux_sym_9571 p → aux_sym_9571 p) (hδ : aux_sym_49 p (w.comap j) δ0) (η s : F)
    (hη : w η ≤ 1) :
    (∀ E : (aux_sym_9571 p)[X], w (E.eval₂ j η) ≤ valuationPolyCoeffDef_2 (w.comap j) 1 E) ∧
    (∀ E G : (aux_sym_9571 p)[X], valuationPolyCoeffDef_2 (w.comap j) 1 (E - G) ≤
      max (valuationPolyCoeffDef_2 (w.comap j) 1 E) (valuationPolyCoeffDef_2 (w.comap j) 1 G)) ∧
    ∀ E G : (aux_sym_9571 p)[X], w (aux_decl_278 j δ0 η s (E + G) - aux_decl_278 j δ0 η s E - aux_decl_278 j δ0 η s G) ≤
      w (p : F) * max (valuationPolyCoeffDef_2 (w.comap j) 1 E) (valuationPolyCoeffDef_2 (w.comap j) 1 G) := by
  have h0 : δ0 0 = 0 := eq_zero_of_valuation_prime_lem _ δ0 hδ
  refine ⟨fun E => ?_, fun E G => ?_, fun E G => ?_⟩
  · rw [eval₂_eq_sum, Polynomial.sum_def]
    refine Valuation.map_sum_le _ fun n _ => ?_
    rw [map_mul, map_pow]
    calc w (j (E.coeff n)) * w η ^ n ≤ w (j (E.coeff n)) * 1 :=
          mul_le_mul' le_rfl (pow_le_one' hη n)
      _ = w (j (E.coeff n)) := mul_one _
      _ ≤ _ := coeff_comap_le_of_valuation_lem w j E n
  · refine Finset.sup_le fun n _ => ?_
    rw [coeff_sub]
    refine (mul_le_mul' (Valuation.map_sub _ _ _) le_rfl).trans ?_
    rcases le_total ((w.comap j) (E.coeff n)) ((w.comap j) (G.coeff n)) with h | h
    · rw [max_eq_right h]
      exact (coeff_le_of_valuation_poly_lem _ 1 G n).trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact (coeff_le_of_valuation_poly_lem _ 1 E n).trans (le_max_left _ _)
  · unfold aux_decl_278
    rw [derivative_add, eval₂_add]
    have hs : ∀ P : (aux_sym_9571 p)[X], P.support ⊆ E.support ∪ G.support →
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
          (max_le_max (coeff_comap_le_of_valuation_lem w j E n) (coeff_comap_le_of_valuation_lem w j G n))

theorem eq_zero_of_valuation_lem_6 {p : ℕ} {K : Type} [Field K] {φ : Valuation K Γ} {δ : K → K}
    (hδ : aux_sym_49 p φ δ) : δ 0 = 0 := by
  have h := hδ.add 0 0
  rw [add_zero, φ.map_zero, max_self, mul_zero, le_zero_iff, sub_self, zero_sub,
    Valuation.map_neg, Valuation.zero_iff] at h
  exact h

theorem sum_le_of_valuation_finset_lem {p : ℕ} {K : Type} [Field K] {φ : Valuation K Γ} {δ : K → K}
    (hδ : aux_sym_49 p φ δ) {ι : Type} (s : Finset ι) (f : ι → K) (M : Γ)
    (hf : ∀ x ∈ s, φ (f x) ≤ M) : φ (δ (∑ x ∈ s, f x) - ∑ x ∈ s, δ (f x)) ≤ φ p * M := by
  induction s using Finset.induction_on with
  | empty => simp [eq_zero_of_valuation_lem_6 hδ]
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

theorem coeff_sum_eq_of_poly_lem_17 {K : Type} [Field K] (δ : K → K) (h0 : δ 0 = 0) (E : K[X])
    (m : ℕ) : (E.sum fun n e => monomial n (δ e)).coeff m = δ (E.coeff m) := by
  rw [Polynomial.sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, h0]

theorem eval_sum_eq_of_poly_lem_6 {K F : Type} [Field K] [Field F] (j : K →+* F) (δ : K → K) (η : F)
    (E : K[X]) :
    (E.sum fun n e => monomial n (δ e)).eval₂ j η = E.sum fun n e => j (δ e) * η ^ n := by
  simp only [Polynomial.sum, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]

theorem eval_le_of_valuation_poly_lem_5 {K F : Type} [Field K] [Field F] (w : Valuation F Γ) (j : K →+* F)
    (η : F) (hη : w η ≤ 1) (P : K[X]) (C : Γ) (h : ∀ n, w (j (P.coeff n)) ≤ C) :
    w (P.eval₂ j η) ≤ C := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
  refine w.map_sum_le fun n _ => ?_
  rw [w.map_mul, w.map_pow]
  exact mul_le_of_le_of_le_one (h n) (pow_le_one' hη n)

theorem comap_eval_le_of_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : aux_sym_9571 p →+* F) (δ0 : aux_sym_9571 p → aux_sym_9571 p) (hδ : aux_sym_49 p (w.comap j) δ0) (η s : F)
    (hη : w η ≤ 1) (E G : (aux_sym_9571 p)[X]) :
    w (aux_decl_278 j δ0 η s (E * G) - E.eval₂ j η * aux_decl_278 j δ0 η s G - G.eval₂ j η * aux_decl_278 j δ0 η s E) ≤
      w (p : F) * (valuationPolyCoeffDef_2 (w.comap j) 1 E * valuationPolyCoeffDef_2 (w.comap j) 1 G) := by
  have h0 := eq_zero_of_valuation_lem_6 hδ
  have hp : (w.comap j) (p : aux_sym_9571 p) = w (p : F) := by
    rw [Valuation.comap_apply, map_natCast]
  have hE : ∀ i, (w.comap j) (E.coeff i) ≤ valuationPolyCoeffDef_2 (w.comap j) 1 E := fun i => by
    simpa using coeff_le_of_valuation_poly_lem (w.comap j) 1 E i
  have hG : ∀ i, (w.comap j) (G.coeff i) ≤ valuationPolyCoeffDef_2 (w.comap j) 1 G := fun i => by
    simpa using coeff_le_of_valuation_poly_lem (w.comap j) 1 G i
  have hb : ∀ x : ℕ × ℕ, (w.comap j) (E.coeff x.1 * G.coeff x.2) ≤
      valuationPolyCoeffDef_2 (w.comap j) 1 E * valuationPolyCoeffDef_2 (w.comap j) 1 G := fun x => by
    rw [Valuation.map_mul]
    exact mul_le_mul' (hE x.1) (hG x.2)
  have key : aux_decl_278 j δ0 η s (E * G) - E.eval₂ j η * aux_decl_278 j δ0 η s G -
      G.eval₂ j η * aux_decl_278 j δ0 η s E =
      ((E * G).sum (fun n e => monomial n (δ0 e)) - E * G.sum (fun n e => monomial n (δ0 e))
        - E.sum (fun n e => monomial n (δ0 e)) * G).eval₂ j η := by
    unfold aux_decl_278
    rw [← eval_sum_eq_of_poly_lem_6 j δ0 η (E * G), ← eval_sum_eq_of_poly_lem_6 j δ0 η E,
      ← eval_sum_eq_of_poly_lem_6 j δ0 η G]
    simp only [Polynomial.derivative_mul, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul]
    ring
  rw [key]
  refine eval_le_of_valuation_poly_lem_5 w j η hη _ _ fun n => ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul,
    coeff_sum_eq_of_poly_lem_17 δ0 h0, ← hp]
  simp only [coeff_sum_eq_of_poly_lem_17 δ0 h0]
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
  · exact sum_le_of_valuation_finset_lem hδ _ _ _ fun x _ => hb x
  · refine (w.comap j).map_sum_le fun x _ => ?_
    have hm := hδ.mul (E.coeff x.1) (G.coeff x.2)
    rw [mul_comm (G.coeff x.2)] at hm
    exact hm.trans (mul_le_mul_right (by rw [← Valuation.map_mul]; exact hb x) _)

theorem norm_sum_lt_of_prime_lem_7 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → PadicAlgCl p) {r : ℝ}
    (hr : 0 < r) (hf : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt (norm_le_of_prime_lem_41 _ _) (max_lt (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem alg_hom_coeff_mem_of_mvpoly_lem_3 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (N : ℕ) (hN : ∀ m ∈ A.support, m 1 ≤ N) :
    (∑ m ∈ A.support, C (C (A.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1))) * X ^ m 2 :
        (PadicAlgCl p)[X][X]).map (algebraMap (PadicAlgCl p)[X] (aux_sym_9571 p)) =
      C (RatFunc.X ^ N) * aux_sym_4070 c A := by
  conv_rhs => rw [aux_sym_4070, A.as_sum, map_sum, Finset.mul_sum]
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hN m hm)
  have hX : (RatFunc.X : aux_sym_9571 p) ≠ 0 := RatFunc.X_ne_zero
  have key : algebraMap (PadicAlgCl p)[X] (aux_sym_9571 p) (C (A.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1)))
      = RatFunc.X ^ N * (algebraMap (PadicAlgCl p) (aux_sym_9571 p) (A.coeff m) * (RatFunc.X ^ m 0 *
        (algebraMap (PadicAlgCl p) (aux_sym_9571 p) c / RatFunc.X) ^ m 1)) := by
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

theorem ne_zero_of_mvpoly_prime_lem_2 {p : ℕ} [Fact p.Prime] {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (thin : ‖c‖ < 1) (int : ∀ m, ‖Φ.coeff m‖ ≤ 1)
    (one : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) : (X - aux_sym_4070 c Φ : (aux_sym_9571 p)[X]) ≠ 0 := by
  intro h0
  obtain ⟨t, aux_sym_9449, aux_sym_799, htc⟩ : ∃ t : PadicAlgCl p, 0 < ‖t‖ ∧ ‖t‖ < 1 ∧ ‖c‖ ≤ ‖t‖ ^ 2 := by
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
  set N := Φ.support.sup (fun m => m 1) with h_step_50861
  have aux_sym_3877 : aux_sym_4070 c Φ = X := (sub_eq_zero.mp h0).symm
  have hP := alg_hom_coeff_mem_of_mvpoly_lem_3 c Φ N (fun m hm => Finset.le_sup (f := fun m => m 1) hm)
  rw [aux_sym_3877] at hP
  have hP2 : (∑ m ∈ Φ.support, C (C (Φ.coeff m * c ^ m 1) *
      X ^ (m 0 + (N - m 1))) * X ^ m 2 : (PadicAlgCl p)[X][X]) = C (X ^ N) * X := by
    apply Polynomial.map_injective _ (IsFractionRing.injective (PadicAlgCl p)[X] (aux_sym_9571 p))
    rw [hP, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    congr 2
    rw [map_pow, RatFunc.algebraMap_X]
  have aux_sym_398 := congrArg (fun Q : (PadicAlgCl p)[X][X] => (Q.coeff 1).eval t) hP2
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.eval_finsetSum, apply_ite (Polynomial.eval t),
    Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, ite_true] at aux_sym_398
  have hlt : ‖t ^ N‖ < ‖t‖ ^ N := by
    rw [← aux_sym_398]
    refine norm_sum_lt_of_prime_lem_7 _ _ (pow_pos aux_sym_9449 N) (fun m hm => ?_)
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
      by_cases aux_sym_3145 : m 0 + m 1 = 0
      · have hm1 : m = Finsupp.single 2 1 := by
          ext i
          fin_cases i <;> simp <;> omega
        rw [aux_sym_3145, add_zero, hm1]
        exact mul_lt_of_lt_one_left (pow_pos aux_sym_9449 N) one
      · calc ‖Φ.coeff m‖ * ‖t‖ ^ (N + (m 0 + m 1)) ≤ 1 * ‖t‖ ^ (N + 1) :=
              mul_le_mul (int m) (pow_le_pow_of_le_one (norm_nonneg t) aux_sym_799.le (by omega))
                (by positivity) zero_le_one
          _ < ‖t‖ ^ N := by
              rw [one_mul, pow_succ]
              exact mul_lt_of_lt_one_right (pow_pos aux_sym_9449 N) aux_sym_799
    · simpa using pow_pos aux_sym_9449 N
  rw [norm_pow] at hlt
  exact lt_irrefl _ hlt

theorem mvpoly_alg_hom_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} (hz : Transcendental (PadicAlgCl p) z) (c : PadicAlgCl p)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (aux_sym_4070 c A).map (aux_sym_4731 hz).toRingHom = MvPolynomial.aeval
      ![C z, C (algebraMap (PadicAlgCl p) F c / z), X] A := by
  have hX : aux_sym_4731 hz (RatFunc.X : aux_sym_9571 p) = z := by
    rw [← RatFunc.algebraMap_X, alg_hom_aeval_eq_lem_11]
    simp
  have h1 : (aux_sym_4070 c A).map (aux_sym_4731 hz).toRingHom = Polynomial.mapAlgHom (aux_sym_4731 hz) (aux_sym_4070 c A) := rfl
  rw [h1, aux_sym_4070, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (fun f => MvPolynomial.aeval f A) ?_
  funext i
  have hc : aux_sym_4731 hz (RatFunc.C c) = algebraMap (PadicAlgCl p) F c := by
    rw [← RatFunc.algebraMap_eq_C]
    exact (aux_sym_4731 hz).commutes c
  fin_cases i <;> simp [hX, hc, map_div₀]

theorem mvpoly_aeval_eq_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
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

theorem mem_of_prime_lem_81 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} (hz : Transcendental (PadicAlgCl p) z) (r : aux_sym_9571 p) :
    aux_sym_4731 hz r ∈ (PadicAlgCl p)⟮z⟯ := by
  have h : ∀ P : (PadicAlgCl p)[X], aeval z P ∈ (PadicAlgCl p)⟮z⟯ := fun P => by
    rw [Polynomial.aeval_eq_sum_range]
    exact sum_mem (fun i _ => IntermediateField.smul_mem _
      (pow_mem (IntermediateField.mem_adjoin_simple_self _ z) _))
  rw [aux_sym_4731, RatFunc.liftAlgHom_apply]
  exact div_mem (h _) (h _)


theorem poly_eval_eq_zero_of_mvpoly_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : AuxNs454 z c η Φ) :
    0 < (X - aux_sym_4070 c Φ).natDegree ∧ ∀ E : (aux_sym_9571 p)[X],
      E.eval₂ (aux_sym_4731 hE.free).toRingHom η = 0 → (X - aux_sym_4070 c Φ) ∣ E := by
  have hm0 : (X - aux_sym_4070 c Φ : (aux_sym_9571 p)[X]) ≠ 0 := ne_zero_of_mvpoly_prime_lem_2 hE.thin hE.int hE.one
  have aux_sym_5060 : (X - aux_sym_4070 c Φ).map (aux_sym_4731 hE.free).toRingHom =
      (X - MvPolynomial.aeval ![C z, C (algebraMap (PadicAlgCl p) F c / z), X] Φ : F[X]) := by
    rw [Polynomial.map_sub, Polynomial.map_X, mvpoly_alg_hom_eq_of_prime_lem_2]
  have aux_sym_5102 : (X - aux_sym_4070 c Φ).eval₂ (aux_sym_4731 hE.free).toRingHom η = 0 := by
    rw [← Polynomial.eval_map, aux_sym_5060, eval_sub, eval_X, mvpoly_aeval_eq_of_prime_lem]
    exact sub_eq_zero.mpr hE.root
  refine ⟨Polynomial.natDegree_pos_of_eval₂_root hm0 _ aux_sym_5102
    (fun x hx => (map_eq_zero _).mp hx), fun E h_step_4308 => ?_⟩
  let L := (PadicAlgCl p)⟮z⟯
  let aux_sym_3518 : aux_sym_9571 p →+* L := (aux_sym_4731 hE.free).toRingHom.codRestrict L (mem_of_prime_lem_81 hE.free)
  have hcomp : (algebraMap L F).comp aux_sym_3518 = (aux_sym_4731 hE.free).toRingHom := by
    ext r
    rfl
  have aux_sym_398 : ∀ Q : (aux_sym_9571 p)[X], aeval η (Q.map aux_sym_3518) = Q.eval₂ (aux_sym_4731 hE.free).toRingHom η := by
    intro Q
    rw [aeval_def, eval₂_map, hcomp]
  have h_step_55389 : (X - aux_sym_4070 c Φ).map aux_sym_3518 ≠ 0 := Polynomial.map_ne_zero hm0
  have aux_sym_8921 : ((X - aux_sym_4070 c Φ).map aux_sym_3518).natDegree = Module.finrank L F := by
    rw [natDegree_map, ← natDegree_map (f := (aux_sym_4731 hE.free).toRingHom), aux_sym_5060]
    exact hE.least
  have hu : ((X - aux_sym_4070 c Φ).map aux_sym_3518).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (leadingCoeff_ne_zero.mpr h_step_55389)
  have h_step_16576 : ((X - aux_sym_4070 c Φ).map aux_sym_3518 * C ((X - aux_sym_4070 c Φ).map aux_sym_3518).leadingCoeff⁻¹).Monic :=
    Polynomial.monic_mul_leadingCoeff_inv h_step_55389
  have h_step_6557 : aeval η ((X - aux_sym_4070 c Φ).map aux_sym_3518 * C ((X - aux_sym_4070 c Φ).map aux_sym_3518).leadingCoeff⁻¹) = 0 := by
    rw [map_mul, aux_sym_398, aux_sym_5102, zero_mul]
  have hint : IsIntegral L η := ⟨_, h_step_16576, by rwa [← aeval_def]⟩
  have htop : L⟮η⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective (PadicAlgCl p)
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
    exact hE.gen
  have hfr : (minpoly L η).natDegree = Module.finrank L F := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have heq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) h_step_16576
    (minpoly.dvd L η h_step_6557) (by rw [natDegree_mul_C hu, aux_sym_8921, hfr])
  have hdvd : (X - aux_sym_4070 c Φ).map aux_sym_3518 ∣ E.map aux_sym_3518 := by
    have h2 : minpoly L η ∣ E.map aux_sym_3518 := minpoly.dvd L η (by rw [aux_sym_398]; exact h_step_4308)
    rw [← heq] at h2
    exact (dvd_mul_right _ _).trans h2
  exact (Polynomial.map_dvd_map' aux_sym_3518).mp hdvd

theorem aux_eq_lem_12428 : mk 0 0 = 1 := rfl

theorem alg_hom_norm_le_of_valuation_lem_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap _ F t)) = Real.log ‖t‖) (t : PadicAlgCl p) :
    (‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1) ∧ (‖t‖ < 1 → v (algebraMap _ F t) < 1) ∧
      (‖t‖ = 1 → v (algebraMap _ F t) = 1) := by
  by_cases ht : t = 0
  · subst ht
    simp
  have hpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  rw [alg_hom_lem_109 v hr hn ht, ← aux_eq_lem_12428]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [aux_lem_19054]
    rcases (Real.log_nonpos hpos.le h).lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_rfl⟩
  · refine lt_of_not_ge fun h' => ?_
    rw [aux_lem_19054] at h'
    have := Real.log_neg hpos h
    rcases h' with h' | ⟨h', -⟩ <;> linarith
  · rw [h, Real.log_one]

theorem alg_hom_lt_of_valuation_prime_lem_11 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap _ F t)) = Real.log ‖t‖) {s t : PadicAlgCl p}
    (aux_sym_1270 : ‖t‖ < ‖s‖) : v (algebraMap _ F t) < v (algebraMap _ F s) := by
  have hs : s ≠ 0 := by
    rintro rfl
    rw [norm_zero] at aux_sym_1270
    exact absurd aux_sym_1270 (not_lt.mpr (norm_nonneg t))
  by_cases ht : t = 0
  · subst ht
    rw [map_zero, v.map_zero]
    exact zero_lt_iff.mpr (alg_hom_lem_109 v hr hn hs ▸ aux_ne_zero_lem_324 _ _)
  rw [alg_hom_lem_109 v hr hn ht, alg_hom_lem_109 v hr hn hs]
  refine lt_of_not_ge fun h' => ?_
  rw [aux_lem_19054] at h'
  have := Real.log_lt_log (norm_pos_iff.mpr ht) aux_sym_1270
  rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem mvpoly_aeval_le_of_valuation_lem_3 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) ≤ 1)
    (m : Fin 3 →₀ ℕ) (k : PadicAlgCl p) (hk : ψ (algebraMap _ R k) ≤ 1) :
    ψ (MvPolynomial.aeval f (MvPolynomial.monomial m k)) ≤ 1 := by
  rw [MvPolynomial.aeval_monomial, ψ.map_mul, Finsupp.prod, map_prod]
  refine mul_le_one' hk (Finset.prod_le_one' fun i _ => ?_)
  rw [ψ.map_pow]
  exact pow_le_one' (hf i) _

theorem mvpoly_aeval_lt_of_valuation_lem_3 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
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

theorem mvpoly_aeval_le_of_valuation_lem_18 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) ≤ 1)
    (hc : ∀ k : PadicAlgCl p, ‖k‖ ≤ 1 → ψ (algebraMap _ R k) ≤ 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    ψ (MvPolynomial.aeval f A) ≤ 1 := by
  conv_lhs => rw [MvPolynomial.as_sum A]
  rw [map_sum]
  exact ψ.map_sum_le fun m _ => mvpoly_aeval_le_of_valuation_lem_3 ψ f hf m _ (hc _ (hA m))

theorem mvpoly_aeval_eq_of_valuation_lem_4 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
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
  have h_step_12352 : ψ (MvPolynomial.aeval f (∑ m ∈ A.support.erase 0,
      MvPolynomial.monomial m (A.coeff m))) < 1 := by
    rw [map_sum]
    exact ψ.map_sum_lt one_ne_zero fun m hm =>
      mvpoly_aeval_lt_of_valuation_lem_3 ψ f hf m (Finset.ne_of_mem_erase hm) _ (hc _ (hA m))
  have e0 : MvPolynomial.aeval f (MvPolynomial.monomial 0 (A.coeff 0)) =
      algebraMap _ R (A.coeff 0) := by
    simp [MvPolynomial.aeval_monomial]
  have h1 := hc1 _ h0
  conv_lhs => rw [MvPolynomial.as_sum A, ← Finset.add_sum_erase _ _ hmem]
  rw [map_add, e0, ψ.map_add_eq_of_lt_left (h1.symm ▸ h_step_12352), h1]

theorem eq_of_prime_lem_24 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} (hz : Transcendental (PadicAlgCl p) z) : aux_sym_4731 hz RatFunc.X = z := by
  rw [← RatFunc.algebraMap_X, alg_hom_aeval_eq_lem_11, aeval_X]

theorem alg_hom_lt_of_derivation_prime_lem_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : AuxStruct28 D z c)
    {a ρ : PadicAlgCl p} (hA : aux_sym_7570 c a ρ) :
    H.v a ρ z < 1 ∧ H.v a ρ (algebraMap _ F c / z) < 1 := by
  have hρ : ρ ≠ 0 := hA.2.1
  have h_step_5537 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ
  have hcst := alg_hom_norm_le_of_valuation_lem_7 (H.v a ρ) (H.real a ρ) (H.norm a ρ)
  set P : (PadicAlgCl p)[X] := C a + C ρ * X with hP
  have hx : aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) P = z := by
    rw [hP]
    simp only [map_add, map_mul, aeval_C, aeval_X]
    rw [mul_div_cancel₀ _ h_step_5537]
    ring
  have hg := H.aux_sym_3533 a ρ hA P
  rw [hx] at hg
  have aux_sym_4153 : ‖a‖ < 1 := hA.1.elim (fun h => h.1) (fun h => by simp [h])
  have h_step_36023 : ∀ n, ‖P.coeff n‖ < 1 := by
    intro n
    rcases n with _ | _ | n
    · simpa [hP] using aux_sym_4153
    · simpa [hP] using hA.2.2.1
    · simp [hP]
  have hle : ∀ n, P.coeff n ≠ 0 → H.v a ρ (algebraMap _ F (P.coeff n)) ≤ H.v a ρ z := by
    intro n hn
    rw [hg]
    exact Finset.le_sup (f := fun n => H.v a ρ (algebraMap _ F (P.coeff n)))
      (Polynomial.mem_support_iff.mpr hn)
  have aux_sym_10234 : H.v a ρ z < 1 := by
    rw [hg, Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (by simp))]
    exact fun n _ => (hcst _).2.1 (h_step_36023 n)
  refine ⟨aux_sym_10234, ?_⟩
  by_cases hc : c = 0
  · simp [hc]
  have hlt : H.v a ρ (algebraMap _ F c) < H.v a ρ z := by
    rcases lt_max_iff.mp hA.2.2.2 with h | h
    · have ha : a ≠ 0 := by
        rintro rfl
        rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
      have e : P.coeff 0 = a := by simp [hP]
      refine lt_of_lt_of_le (alg_hom_lt_of_valuation_prime_lem_11 _ (H.real a ρ) (H.norm a ρ) h) ?_
      have h' := hle 0 (by rw [e]; exact ha)
      rwa [e] at h'
    · have e : P.coeff 1 = ρ := by simp [hP]
      refine lt_of_lt_of_le (alg_hom_lt_of_valuation_prime_lem_11 _ (H.real a ρ) (H.norm a ρ) h) ?_
      have h' := hle 1 (by rw [e]; exact hρ)
      rwa [e] at h'
  rw [Valuation.map_div, div_lt_one₀ (lt_of_le_of_lt zero_le hlt)]
  exact hlt

theorem mvpoly_alg_hom_le_of_derivation_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c)
    (hF : H.AuxNs1035 η) {a ρ : PadicAlgCl p} (hA : aux_sym_7570 c a ρ) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (aux_sym_4070 c A).eval₂ (aux_sym_4731 hE.free).toRingHom η =
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A ∧
    ((∀ m, ‖A.coeff m‖ ≤ 1) →
      valuationPolyCoeffDef_2 ((H.v a ρ).comap (aux_sym_4731 hE.free).toRingHom) 1 (aux_sym_4070 c A) ≤ 1) ∧
    ((∀ m, ‖A.coeff m‖ ≤ 1) → ‖A.coeff 0‖ = 1 →
      H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) = 1) := by
  set j := (aux_sym_4731 hE.free).toRingHom with hj
  have h_step_34167 : j RatFunc.X = z := eq_of_prime_lem_24 hE.free
  have hjc : ∀ k : PadicAlgCl p, j (algebraMap _ (aux_sym_9571 p) k) = algebraMap _ F k :=
    fun k => (aux_sym_4731 hE.free).commutes k
  have h_step_36087 : j (algebraMap _ (aux_sym_9571 p) c / RatFunc.X) = algebraMap _ F c / z := by
    rw [map_div₀, h_step_34167, hjc]
  have hcst := alg_hom_norm_le_of_valuation_lem_7 (H.v a ρ) (H.real a ρ) (H.norm a ρ)
  obtain ⟨aux_sym_10234, h_step_42472⟩ := alg_hom_lt_of_derivation_prime_lem_5 H hA
  have h_step_21851 : H.v a ρ η < 1 := hF.small a ρ hA
  refine ⟨?_, fun hA1 => ?_, fun hA1 h0 => ?_⟩
  · unfold aux_sym_4070
    induction A using MvPolynomial.induction_on with
    | C k =>
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, eval₂_C]
      exact hjc k
    | add A B hA' hB' => rw [map_add, eval₂_add, hA', hB', map_add]
    | mul_X A i hA' =>
      rw [map_mul, eval₂_mul, hA', map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      congr 1
      fin_cases i
      · exact (eval₂_C j η).trans h_step_34167
      · exact (eval₂_C j η).trans h_step_36087
      · exact eval₂_X j η
  · let φ := (H.v a ρ).comap j
    show valuationPolyFinsetDef φ one_ne_zero (aux_sym_4070 c A) ≤ 1
    have hφ : ∀ e : aux_sym_9571 p, valuationPolyFinsetDef φ one_ne_zero (Polynomial.C e) = H.v a ρ (j e) := fun e =>
      (poly_eq_of_valuation_lem φ e).trans (Valuation.comap_apply _ _ _)
    refine mvpoly_aeval_le_of_valuation_lem_18 _ _ (fun i => ?_) (fun k hk => ?_) A hA1
    · fin_cases i
      · exact (hφ RatFunc.X).trans_le (by rw [h_step_34167]; exact aux_sym_10234.le)
      · exact (hφ (algebraMap (PadicAlgCl p) (aux_sym_9571 p) c / RatFunc.X)).trans_le
          (by rw [h_step_36087]; exact h_step_42472.le)
      · show valuationPolyCoeffDef_2 φ 1 X ≤ 1
        rw [valuationPolyCoeffDef_2, Polynomial.support_X]
        simp
    · rw [Polynomial.algebraMap_apply, hφ, hjc]
      exact (hcst k).1 hk
  · refine mvpoly_aeval_eq_of_valuation_lem_4 _ _ (fun i => ?_) (fun k hk => (hcst k).1 hk)
      (fun k hk => (hcst k).2.2 hk) A hA1 h0
    fin_cases i
    · exact aux_sym_10234
    · exact h_step_42472
    · exact h_step_21851

theorem comap_eval_le_of_valuation_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : aux_sym_9571 p →+* F) (η : F) (hη : w η ≤ 1) (E : (aux_sym_9571 p)[X]) :
    w (E.eval₂ j η) ≤ valuationPolyCoeffDef_2 (w.comap j) 1 E := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine w.map_sum_le fun n _ => ?_
  rw [w.map_mul, w.map_pow]
  calc w (j (E.coeff n)) * w η ^ n ≤ w (j (E.coeff n)) :=
        mul_le_of_le_one_right' (pow_le_one' hη n)
    _ = (w.comap j) (E.coeff n) * 1 ^ n := by rw [Valuation.comap_apply, one_pow, mul_one]
    _ ≤ valuationPolyCoeffDef_2 (w.comap j) 1 E := coeff_le_of_valuation_poly_lem _ _ _ n

theorem comap_eval_ne_zero_of_derivation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c)
    (hF : H.AuxNs1035 η) {a ρ : PadicAlgCl p} (hA : aux_sym_7570 c a ρ) (hP : AuxNs3358 z c η) (g : F) :
    ∃ E E' : (aux_sym_9571 p)[X], E'.eval₂ (aux_sym_4731 hE.free).toRingHom η ≠ 0 ∧
      g = E.eval₂ (aux_sym_4731 hE.free).toRingHom η / E'.eval₂ (aux_sym_4731 hE.free).toRingHom η ∧
      valuationPolyCoeffDef_2 ((H.v a ρ).comap (aux_sym_4731 hE.free).toRingHom) 1 E ≤
        H.v a ρ (E.eval₂ (aux_sym_4731 hE.free).toRingHom η) ∧
      valuationPolyCoeffDef_2 ((H.v a ρ).comap (aux_sym_4731 hE.free).toRingHom) 1 E' ≤
        H.v a ρ (E'.eval₂ (aux_sym_4731 hE.free).toRingHom η) := by
  by_cases hg : g = 0
  · refine ⟨0, 1, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [hg]
    · rw [eq_zero_of_valuation_lem_17]
      exact zero_le
    · rw [Polynomial.eval₂_one, Valuation.map_one, ← Polynomial.C_1, poly_eq_of_valuation_lem, Valuation.map_one]
  have hη : H.v a ρ η ≤ 1 := le_of_lt (hF.small a ρ hA)
  obtain ⟨P0, aux_sym_9284, -, hP0, h_step_17208, hu, hu'⟩ := hP g hg
  obtain ⟨A, B, h_step_51209, hBi, hB0, hAB⟩ := hu
  obtain ⟨A', B', h_step_15182, h_step_17380, h_step_35633, hAB'⟩ := hu'
  have h_step_11949 : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ 1 := by
    intro A hA'
    rw [← (mvpoly_alg_hom_le_of_derivation_lem_2 hE H hF hA A).1]
    exact (comap_eval_le_of_valuation_lem_3 _ _ η hη _).trans ((mvpoly_alg_hom_le_of_derivation_lem_2 hE H hF hA A).2.1 hA')
  have aux_sym_7015 := (mvpoly_alg_hom_le_of_derivation_lem_2 hE H hF hA B).2.2 hBi hB0
  have h_step_18132 := (mvpoly_alg_hom_le_of_derivation_lem_2 hE H hF hA B').2.2 h_step_17380 h_step_35633
  have h_step_3820 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at aux_sym_7015
    exact zero_ne_one aux_sym_7015
  have hPz : aeval z P0 ≠ 0 := fun h => hP0 (transcendental_iff.mp hE.free P0 h)
  have hQz : aeval z aux_sym_9284 ≠ 0 := fun h => h_step_17208 (transcendental_iff.mp hE.free aux_sym_9284 h)
  have hu0 : g * aeval z aux_sym_9284 / aeval z P0 ≠ 0 := div_ne_zero (mul_ne_zero hg hQz) hPz
  have h1 : H.v a ρ (g * aeval z aux_sym_9284 / aeval z P0) ≤ 1 := by
    rw [hAB, map_div₀, aux_sym_7015, div_one]
    exact h_step_11949 A h_step_51209
  have h2 : H.v a ρ (g * aeval z aux_sym_9284 / aeval z P0)⁻¹ ≤ 1 := by
    rw [inv_div, hAB', map_div₀, h_step_18132, div_one]
    exact h_step_11949 A' h_step_15182
  have aux_sym_7407 : H.v a ρ (g * aeval z aux_sym_9284 / aeval z P0) = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : Γ)
        = H.v a ρ ((g * aeval z aux_sym_9284 / aeval z P0) * (g * aeval z aux_sym_9284 / aeval z P0)⁻¹) := by
          rw [mul_inv_cancel₀ hu0, Valuation.map_one]
      _ = H.v a ρ (g * aeval z aux_sym_9284 / aeval z P0) * H.v a ρ (g * aeval z aux_sym_9284 / aeval z P0)⁻¹ :=
          Valuation.map_mul _ _ _
      _ ≤ H.v a ρ (g * aeval z aux_sym_9284 / aeval z P0) * 1 := mul_le_mul' le_rfl h2
      _ = H.v a ρ (g * aeval z aux_sym_9284 / aeval z P0) := mul_one _
  have h_step_25880 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A =
      (g * aeval z aux_sym_9284 / aeval z P0) *
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B := by
    rw [hAB, div_mul_cancel₀ _ h_step_3820]
  have vA : H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) = 1 := by
    rw [h_step_25880, Valuation.map_mul, aux_sym_7407, aux_sym_7015, mul_one]
  set r : aux_sym_9571 p := algebraMap (PadicAlgCl p)[X] (aux_sym_9571 p) P0 / algebraMap (PadicAlgCl p)[X] (aux_sym_9571 p) aux_sym_9284
    with hr
  have h_step_39101 : (aux_sym_4731 hE.free).toRingHom r = aeval z P0 / aeval z aux_sym_9284 := by
    rw [hr, map_div₀]
    exact congrArg₂ (· / ·) (alg_hom_aeval_eq_lem_11 hE.free P0) (alg_hom_aeval_eq_lem_11 hE.free aux_sym_9284)
  refine ⟨Polynomial.C r * aux_sym_4070 c A, aux_sym_4070 c B, ?_, ?_, ?_, ?_⟩
  · rw [(mvpoly_alg_hom_le_of_derivation_lem_2 hE H hF hA B).1]
    exact h_step_3820
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, (mvpoly_alg_hom_le_of_derivation_lem_2 hE H hF hA A).1,
      (mvpoly_alg_hom_le_of_derivation_lem_2 hE H hF hA B).1, h_step_39101, h_step_25880]
    field_simp
  · rw [eq_of_valuation_poly_lem _ one_ne_zero, poly_eq_of_valuation_lem, Valuation.comap_apply, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, (mvpoly_alg_hom_le_of_derivation_lem_2 hE H hF hA A).1, Valuation.map_mul, vA, mul_one]
    exact mul_le_of_le_one_right' ((mvpoly_alg_hom_le_of_derivation_lem_2 hE H hF hA A).2.1 h_step_51209)
  · rw [(mvpoly_alg_hom_le_of_derivation_lem_2 hE H hF hA B).1, aux_sym_7015]
    exact (mvpoly_alg_hom_le_of_derivation_lem_2 hE H hF hA B).2.1 hBi

theorem le_of_valuation_ring_hom_lem_4 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuationRingHomStruct p w ev N Δ) (E E' H : S) (γ : Γ)
    (h_step_42058 : ev E' ≠ 0) (hH : ev H ≠ 0) (h_step_55487 : N E ≤ γ * w (ev E'))
    (h_step_45927 : N E' ≤ w (ev E')) (h_step_3066 : N H ≤ w (ev H)) :
    w (aux_sym_4062 ev Δ (E * H) (E' * H) - aux_sym_4062 ev Δ E E') ≤ w (p : F) * γ := by
  have he : w (ev E) ≤ γ * w (ev E') := (hQ.aux_sym_8785 E).trans h_step_55487
  have hm1 := hQ.mul E H
  have aux_sym_3668 := hQ.mul E' H
  rw [mul_comm (ev H) (Δ E)] at hm1
  rw [mul_comm (ev H) (Δ E')] at aux_sym_3668
  unfold aux_sym_4062
  rw [map_mul, map_mul, aux_lem_10186 _ _ _ _ _ _ _ _ h_step_42058 hH]
  refine Valuation.map_sub_le _ ?_ ?_
  · have h := aux_lem_15216 w (w (p : F) * γ) (Δ (E * H) - ev E * Δ H - Δ E * ev H)
      (ev E' * ev H) (ev E' * ev H) 1 ?_ (div_self (mul_ne_zero h_step_42058 hH))
    · simpa using h
    · calc _ ≤ w (p : F) * (N E * N H) := hm1
        _ ≤ w (p : F) * ((γ * w (ev E')) * w (ev H)) :=
          mul_le_mul_right (mul_le_mul' h_step_55487 h_step_3066) _
        _ = w (p : F) * γ * w (ev E' * ev H) := by rw [map_mul]; ac_rfl
  · have h := aux_lem_15216 w (w (p : F) * γ)
      (ev E * (Δ (E' * H) - ev E' * Δ H - Δ E' * ev H))
      (ev E' * (ev E' * ev H)) (ev E' * (ev E' * ev H)) 1 ?_
      (div_self (mul_ne_zero h_step_42058 (mul_ne_zero h_step_42058 hH)))
    · simpa using h
    · calc _ = w (ev E) * w (Δ (E' * H) - ev E' * Δ H - Δ E' * ev H) := map_mul _ _ _
        _ ≤ (γ * w (ev E')) * (w (p : F) * (N E' * N H)) := mul_le_mul' he aux_sym_3668
        _ ≤ (γ * w (ev E')) * (w (p : F) * (w (ev E') * w (ev H))) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul' h_step_45927 h_step_3066) _) _
        _ = w (p : F) * γ * w (ev E' * (ev E' * ev H)) := by
          rw [map_mul, map_mul]; ac_rfl

theorem le_of_valuation_ring_hom_lem {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuationRingHomStruct p w ev N Δ) (E E' G G' : S) (γ : Γ)
    (h_step_42058 : ev E' ≠ 0) (hG' : ev G' ≠ 0) (heq : ev E * ev G' = ev G * ev E')
    (h_step_55487 : N E ≤ γ * w (ev E')) (h_step_45927 : N E' ≤ w (ev E'))
    (h_step_41074 : N G ≤ γ * w (ev G')) (h_step_11553 : N G' ≤ w (ev G')) :
    w (aux_sym_4062 ev Δ (E * G') (E' * G') - aux_sym_4062 ev Δ (G * E') (G' * E')) ≤ w (p : F) * γ := by
  have hd : ev E' * ev G' ≠ 0 := mul_ne_zero h_step_42058 hG'
  have key : aux_sym_4062 ev Δ (E * G') (E' * G') - aux_sym_4062 ev Δ (G * E') (G' * E') =
      (Δ (E * G') - Δ (G * E')) / (ev E' * ev G') := by
    unfold aux_sym_4062
    rw [mul_comm G' E']
    simp only [map_mul]
    rw [heq]
    field_simp
    ring
  rw [key]
  set T := E * G' - G * E' with hT
  have aux_sym_4786 : ev T = 0 := by rw [hT, map_sub, map_mul, map_mul, heq, sub_self]
  have h_step_42701 : T + G * E' = E * G' := sub_add_cancel _ _
  have hmax : max (N T) (N (G * E')) ≤ γ * w (ev E' * ev G') := by
    have h1 : N (E * G') ≤ γ * w (ev E' * ev G') := by
      rw [hQ.fld_2794, map_mul, ← mul_assoc]; exact mul_le_mul' h_step_55487 h_step_11553
    have h2 : N (G * E') ≤ γ * w (ev E' * ev G') := by
      rw [hQ.fld_2794, map_mul, mul_comm (w (ev E')), ← mul_assoc]; exact mul_le_mul' h_step_41074 h_step_45927
    exact max_le ((hQ.fld_608 _ _).trans (max_le h1 h2)) h2
  have hnum : w (Δ (E * G') - Δ (G * E')) ≤ w (p : F) * γ * w (ev E' * ev G') := by
    have e : Δ (E * G') - Δ (G * E') = (Δ (T + G * E') - Δ T - Δ (G * E')) + Δ T := by
      rw [h_step_42701]; ring
    rw [e, mul_assoc]
    refine (Valuation.map_add_le _ (hQ.add T (G * E')) ?_).trans (mul_le_mul_right hmax _)
    exact (hQ.ker T aux_sym_4786).trans (mul_le_mul_right (le_max_left _ _) _)
  have h := aux_lem_15216 w (w (p : F) * γ) (Δ (E * G') - Δ (G * E')) (ev E' * ev G')
    (ev E' * ev G') 1 hnum (div_self hd)
  simpa using h

theorem le_of_valuation_ring_hom_lem_3 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuationRingHomStruct p w ev N Δ) (E E' G G' : S) (γ : Γ)
    (h_step_42058 : ev E' ≠ 0) (hG' : ev G' ≠ 0) (heq : ev E * ev G' = ev G * ev E')
    (h_step_55487 : N E ≤ γ * w (ev E')) (h_step_45927 : N E' ≤ w (ev E'))
    (h_step_41074 : N G ≤ γ * w (ev G')) (h_step_11553 : N G' ≤ w (ev G')) :
    w (aux_sym_4062 ev Δ E E' - aux_sym_4062 ev Δ G G') ≤ w (p : F) * γ := by
  have h1 := le_of_valuation_ring_hom_lem_4 hQ E E' G' γ h_step_42058 hG' h_step_55487 h_step_45927 h_step_11553
  have h2 := le_of_valuation_ring_hom_lem_4 hQ G G' E' γ hG' h_step_42058 h_step_41074 h_step_11553 h_step_45927
  have h3 := le_of_valuation_ring_hom_lem hQ E E' G G' γ h_step_42058 hG' heq h_step_55487 h_step_45927 h_step_41074 h_step_11553
  have e : aux_sym_4062 ev Δ E E' - aux_sym_4062 ev Δ G G' =
      (aux_sym_4062 ev Δ (E * G') (E' * G') - aux_sym_4062 ev Δ (G * E') (G' * E')) -
        (aux_sym_4062 ev Δ (E * G') (E' * G') - aux_sym_4062 ev Δ E E') +
        (aux_sym_4062 ev Δ (G * E') (G' * E') - aux_sym_4062 ev Δ G G') := by ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ h3 h1) h2

theorem le_of_valuation_lem_334 {F : Type} [Field F] {w : Valuation F Γ} {x y : F} {K : Γ} (hy : y ≠ 0)
    (h : w x ≤ K * w y) : w (x / y) ≤ K := by
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy))]
  exact h

theorem eq_of_valuation_lem_317 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    w x = w (x / y) * w y := by
  rw [← map_mul, div_mul_cancel₀ x hy]

theorem le_of_valuation_ring_hom_lem_5 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuationRingHomStruct p w ev N Δ) (E E' G G' : S)
    (h_step_42058 : ev E' ≠ 0) (hG' : ev G' ≠ 0) (h_step_55487 : N E ≤ w (ev E)) (h_step_45927 : N E' ≤ w (ev E'))
    (h_step_41074 : N G ≤ w (ev G)) (h_step_11553 : N G' ≤ w (ev G')) :
    w (aux_sym_4062 ev Δ (E * G' + G * E') (E' * G') - aux_sym_4062 ev Δ E E' - aux_sym_4062 ev Δ G G') ≤
      w (p : F) * max (w (ev E / ev E')) (w (ev G / ev G')) := by
  set M := max (w (ev E / ev E')) (w (ev G / ev G')) with hM
  have hwa : w (ev E) ≤ M * w (ev E') := by
    rw [eq_of_valuation_lem_317 w h_step_42058]
    exact mul_le_mul_left (le_max_left _ _) _
  have hwc : w (ev G) ≤ M * w (ev G') := by
    rw [eq_of_valuation_lem_317 w hG']
    exact mul_le_mul_left (le_max_right _ _) _
  have aux_sym_7917 : ev E' * ev G' ≠ 0 := mul_ne_zero h_step_42058 hG'
  have h1 : N E * N G' ≤ M * (w (ev E') * w (ev G')) :=
    calc N E * N G' ≤ w (ev E) * w (ev G') := mul_le_mul' h_step_55487 h_step_11553
      _ ≤ (M * w (ev E')) * w (ev G') := mul_le_mul_left hwa _
      _ = M * (w (ev E') * w (ev G')) := mul_assoc _ _ _
  have h2 : N G * N E' ≤ M * (w (ev E') * w (ev G')) :=
    calc N G * N E' ≤ w (ev G) * w (ev E') := mul_le_mul' h_step_41074 h_step_45927
      _ ≤ (M * w (ev G')) * w (ev E') := mul_le_mul_left hwc _
      _ = M * (w (ev E') * w (ev G')) := by ac_rfl
  have hfin : ∀ X : Γ, X ≤ M * (w (ev E') * w (ev G')) →
      w (p : F) * X ≤ (w (p : F) * M) * w (ev E' * ev G') := by
    intro X hX
    calc w (p : F) * X ≤ w (p : F) * (M * (w (ev E') * w (ev G'))) := mul_le_mul_right hX _
      _ = (w (p : F) * M) * w (ev E' * ev G') := by rw [map_mul]; ac_rfl
  have aux_sym_8526 := aux_lem_28493 (ev E) (ev E') (ev G) (ev G') (Δ E) (Δ E') (Δ G) (Δ G')
    (Δ (E * G' + G * E')) (Δ (E * G')) (Δ (G * E')) (Δ (E' * G')) h_step_42058 hG'
  simp only [aux_sym_4062, map_add, map_mul]
  rw [aux_sym_8526]
  refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · refine le_of_valuation_lem_334 aux_sym_7917 ?_
    refine le_trans (hQ.add _ _) (hfin _ (max_le ?_ ?_))
    · rw [hQ.fld_2794]; exact h1
    · rw [hQ.fld_2794]; exact h2
  · refine le_of_valuation_lem_334 aux_sym_7917 ?_
    have e : Δ (E * G') - ev E * Δ G' - Δ E * ev G' =
        Δ (E * G') - ev E * Δ G' - ev G' * Δ E := by ring
    rw [e]
    exact le_trans (hQ.mul _ _) (hfin _ h1)
  · refine le_of_valuation_lem_334 aux_sym_7917 ?_
    have e : Δ (G * E') - ev G * Δ E' - Δ G * ev E' =
        Δ (G * E') - ev G * Δ E' - ev E' * Δ G := by ring
    rw [e]
    exact le_trans (hQ.mul _ _) (hfin _ h2)
  · refine le_of_valuation_lem_334 (mul_ne_zero aux_sym_7917 aux_sym_7917) ?_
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
      le_trans (hQ.mul _ _) (mul_le_mul_right (mul_le_mul' h_step_45927 h_step_11553) _)
    calc w (ev E * ev G' + ev G * ev E') * w (Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E')
        ≤ (M * (w (ev E') * w (ev G'))) * (w (p : F) * (w (ev E') * w (ev G'))) :=
          mul_le_mul' hs he
      _ = (w (p : F) * M) * w (ev E' * ev G' * (ev E' * ev G')) := by
          rw [map_mul, map_mul]; ac_rfl

theorem le_of_valuation_lem_198 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (g : Γ)
    (hy : y ≠ 0) (h : w x ≤ g * w y) : w (x / y) ≤ g := by
  have hy' : w y ≠ 0 := (Valuation.ne_zero_iff w).2 hy
  rw [Valuation.map_div, div_eq_mul_inv]
  calc w x * (w y)⁻¹ ≤ g * w y * (w y)⁻¹ := mul_le_mul_left h _
    _ = g := by rw [mul_assoc, mul_inv_cancel₀ hy', mul_one]

theorem of_ring_hom_lem_112 {F S : Type} [Field F] [CommRing S] (ev : S →+* F) (Δ : S → F)
    (E E' G G' : S) (h_step_42058 : ev E' ≠ 0) (hG' : ev G' ≠ 0) :
    aux_sym_4062 ev Δ (E * G) (E' * G') - ev E / ev E' * aux_sym_4062 ev Δ G G' - ev G / ev G' * aux_sym_4062 ev Δ E E' =
      (Δ (E * G) - ev E * Δ G - ev G * Δ E) / (ev E' * ev G') -
        ev E / ev E' * (ev G / ev G') *
          ((Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E') / (ev E' * ev G')) := by
  unfold aux_sym_4062
  rw [map_mul, map_mul]
  field_simp
  ring

theorem le_of_valuation_ring_hom_lem_2 {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuationRingHomStruct p w ev N Δ) (E E' G G' : S)
    (h_step_42058 : ev E' ≠ 0) (hG' : ev G' ≠ 0) (h_step_55487 : N E ≤ w (ev E)) (h_step_45927 : N E' ≤ w (ev E'))
    (h_step_41074 : N G ≤ w (ev G)) (h_step_11553 : N G' ≤ w (ev G')) :
    w (aux_sym_4062 ev Δ (E * G) (E' * G') - ev E / ev E' * aux_sym_4062 ev Δ G G' -
        ev G / ev G' * aux_sym_4062 ev Δ E E') ≤
      w (p : F) * (w (ev E / ev E') * w (ev G / ev G')) := by
  have aux_sym_8526 := of_ring_hom_lem_112 ev Δ E E' G G' h_step_42058 hG'
  rw [aux_sym_8526]
  have h_step_5879 : N E = w (ev E) := le_antisymm h_step_55487 (hQ.aux_sym_8785 E)
  have h_step_13475 : N E' = w (ev E') := le_antisymm h_step_45927 (hQ.aux_sym_8785 E')
  have h_step_32735 : N G = w (ev G) := le_antisymm h_step_41074 (hQ.aux_sym_8785 G)
  have h_step_26709 : N G' = w (ev G') := le_antisymm h_step_11553 (hQ.aux_sym_8785 G')
  have hb : w (ev E') ≠ 0 := (Valuation.ne_zero_iff w).2 h_step_42058
  have hd : w (ev G') ≠ 0 := (Valuation.ne_zero_iff w).2 hG'
  have aux_sym_7917 : ev E' * ev G' ≠ 0 := mul_ne_zero h_step_42058 hG'
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · apply le_of_valuation_lem_198 w _ _ _ aux_sym_7917
    have h1 := hQ.mul E G
    rw [h_step_5879, h_step_32735] at h1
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
    rw [h_step_13475, h_step_26709, ← Valuation.map_mul] at h2
    have h3 := le_of_valuation_lem_198 w _ _ _ aux_sym_7917 h2
    rw [Valuation.map_mul, Valuation.map_mul, mul_comm (w (p : F))]
    exact mul_le_mul_right h3 _

theorem ne_zero_of_valuation_ring_hom_lem {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : ValuationRingHomStruct p w ev N Δ)
    (hrep : ∀ g : F, ∃ E E' : S, ev E' ≠ 0 ∧ g = ev E / ev E' ∧ N E ≤ w (ev E) ∧
      N E' ≤ w (ev E')) :
    ∃ δ : F → F, (∀ g h, w (δ (g + h) - δ g - δ h) ≤ w (p : F) * max (w g) (w h)) ∧
      (∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w (p : F) * (w g * w h)) ∧
      ∀ E E' : S, ev E' ≠ 0 → N E ≤ w (ev E) → N E' ≤ w (ev E') →
        w (δ (ev E / ev E') - aux_sym_4062 ev Δ E E') ≤ w (p : F) * w (ev E / ev E') := by
  choose E E' h_step_42058 hg hN hN' using hrep
  have h_step_42209 : ∀ g, ev (E g) = g * ev (E' g) := fun g =>
    ((eq_div_iff (h_step_42058 g)).mp (hg g)).symm
  have h_step_5862 : ∀ g, w (ev (E g)) = w g * w (ev (E' g)) := fun g => by rw [h_step_42209 g, map_mul]
  refine ⟨fun g => aux_sym_4062 ev Δ (E g) (E' g), ?_, ?_, ?_⟩
  · intro g h
    dsimp only
    have hB : ev (E' g * E' h) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (h_step_42058 g) (h_step_42058 h)
    have heq : ev (E (g + h)) * ev (E' g * E' h) =
        ev (E g * E' h + E h * E' g) * ev (E' (g + h)) := by
      simp only [map_mul, map_add]
      rw [h_step_42209 (g + h), h_step_42209 g, h_step_42209 h]
      ring
    have hN1 : N (E (g + h)) ≤ max (w g) (w h) * w (ev (E' (g + h))) :=
      (hN _).trans (by rw [h_step_5862]; gcongr; exact w.map_add g h)
    have hN2 : N (E g * E' h + E h * E' g) ≤ max (w g) (w h) * w (ev (E' g * E' h)) := by
      refine (hQ.N_add _ _).trans ?_
      rw [hQ.fld_2794, hQ.fld_2794, map_mul, map_mul]
      refine max_le ?_ ?_
      · calc N (E g) * N (E' h) ≤ w (ev (E g)) * w (ev (E' h)) := mul_le_mul' (hN g) (hN' h)
          _ = w g * (w (ev (E' g)) * w (ev (E' h))) := by rw [h_step_5862, mul_assoc]
          _ ≤ _ := by gcongr; exact le_max_left _ _
      · calc N (E h) * N (E' g) ≤ w (ev (E h)) * w (ev (E' g)) := mul_le_mul' (hN h) (hN' g)
          _ = w h * (w (ev (E' g)) * w (ev (E' h))) := by rw [h_step_5862, mul_assoc, mul_comm (w (ev (E' h)))]
          _ ≤ _ := by gcongr; exact le_max_right _ _
    have aux_sym_4271 : N (E' g * E' h) ≤ w (ev (E' g * E' h)) := by
      rw [hQ.fld_2794, map_mul, map_mul]; exact mul_le_mul' (hN' g) (hN' h)
    have key := le_of_valuation_ring_hom_lem_3 hQ (E (g + h)) (E' (g + h)) (E g * E' h + E h * E' g)
      (E' g * E' h) (max (w g) (w h)) (h_step_42058 _) hB heq hN1 (hN' _) hN2 aux_sym_4271
    have hH := le_of_valuation_ring_hom_lem_5 hQ (E g) (E' g) (E h) (E' h) (h_step_42058 g) (h_step_42058 h) (hN g) (hN' g)
      (hN h) (hN' h)
    rw [← hg g, ← hg h] at hH
    have e : aux_sym_4062 ev Δ (E (g + h)) (E' (g + h)) - aux_sym_4062 ev Δ (E g) (E' g) - aux_sym_4062 ev Δ (E h) (E' h) =
        (aux_sym_4062 ev Δ (E (g + h)) (E' (g + h)) - aux_sym_4062 ev Δ (E g * E' h + E h * E' g) (E' g * E' h))
        + (aux_sym_4062 ev Δ (E g * E' h + E h * E' g) (E' g * E' h) - aux_sym_4062 ev Δ (E g) (E' g)
          - aux_sym_4062 ev Δ (E h) (E' h)) := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le key hH)
  · intro g h
    dsimp only
    have hB : ev (E' g * E' h) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (h_step_42058 g) (h_step_42058 h)
    have heq : ev (E (g * h)) * ev (E' g * E' h) = ev (E g * E h) * ev (E' (g * h)) := by
      simp only [map_mul]
      rw [h_step_42209 (g * h), h_step_42209 g, h_step_42209 h]
      ring
    have hN1 : N (E (g * h)) ≤ w g * w h * w (ev (E' (g * h))) :=
      (hN _).trans (le_of_eq (by rw [h_step_5862, map_mul]))
    have hN2 : N (E g * E h) ≤ w g * w h * w (ev (E' g * E' h)) := by
      rw [hQ.fld_2794, map_mul]
      calc N (E g) * N (E h) ≤ w (ev (E g)) * w (ev (E h)) := mul_le_mul' (hN g) (hN h)
        _ = _ := by rw [h_step_5862, h_step_5862, map_mul]; simp only [mul_comm, mul_assoc, mul_left_comm]
    have aux_sym_4271 : N (E' g * E' h) ≤ w (ev (E' g * E' h)) := by
      rw [hQ.fld_2794, map_mul, map_mul]; exact mul_le_mul' (hN' g) (hN' h)
    have key := le_of_valuation_ring_hom_lem_3 hQ (E (g * h)) (E' (g * h)) (E g * E h) (E' g * E' h)
      (w g * w h) (h_step_42058 _) hB heq hN1 (hN' _) hN2 aux_sym_4271
    have hI := le_of_valuation_ring_hom_lem_2 hQ (E g) (E' g) (E h) (E' h) (h_step_42058 g) (h_step_42058 h) (hN g) (hN' g)
      (hN h) (hN' h)
    rw [← hg g, ← hg h] at hI
    have e : aux_sym_4062 ev Δ (E (g * h)) (E' (g * h)) - g * aux_sym_4062 ev Δ (E h) (E' h)
        - h * aux_sym_4062 ev Δ (E g) (E' g) =
        (aux_sym_4062 ev Δ (E (g * h)) (E' (g * h)) - aux_sym_4062 ev Δ (E g * E h) (E' g * E' h))
        + (aux_sym_4062 ev Δ (E g * E h) (E' g * E' h) - g * aux_sym_4062 ev Δ (E h) (E' h)
          - h * aux_sym_4062 ev Δ (E g) (E' g)) := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le key hI)
  · intro A A' hA' h_step_35558 h_step_23013
    dsimp only
    generalize hgd : ev A / ev A' = g
    have h_step_10671 : ev A = g * ev A' := by rw [← hgd, div_mul_cancel₀ _ hA']
    have heq : ev A * ev (E' g) = ev (E g) * ev A' := by rw [h_step_10671, h_step_42209 g]; ring
    have h_step_55487 : N A ≤ w g * w (ev A') := h_step_35558.trans (le_of_eq (by rw [h_step_10671, map_mul]))
    have h_step_41074 : N (E g) ≤ w g * w (ev (E' g)) := (hN g).trans (le_of_eq (h_step_5862 g))
    have key := le_of_valuation_ring_hom_lem_3 hQ A A' (E g) (E' g) (w g) hA' (h_step_42058 g) heq h_step_55487 h_step_23013 h_step_41074 (hN' g)
    rw [w.map_sub_swap]
    exact key

theorem eq_zero_of_prime_lem_15 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : primeSumDef_6 l a 0 = 0 := by
  simp [primeSumDef_6, ex]

theorem eq_of_prime_lem_105 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : primeSumDef_6 l a 1 = C (l 1) := by
  rw [← C_1, eq_of_prime_lem_152, one_mul]

theorem alg_hom_of_prime_lem {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) (P : (PadicAlgCl p)[X]) :
    aux_decl_102 l a (algebraMap (PadicAlgCl p)[X] (aux_sym_9571 p) P) =
      algebraMap (PadicAlgCl p)[X] (aux_sym_9571 p) (primeSumDef_6 l a P - C (l 1) * P) := by
  unfold aux_decl_102
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, eq_of_prime_lem_105]
  simp only [map_one, one_mul, one_pow, div_one, map_sub, map_mul]
  ring

theorem eq_zero_of_prime_lem {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : aux_decl_102 l a 0 = 0 := by
  have h := alg_hom_of_prime_lem l a 0
  rw [map_zero, eq_zero_of_prime_lem_15, mul_zero, sub_zero, map_zero] at h
  exact h

theorem alg_hom_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a t : PadicAlgCl p) :
    aux_decl_102 l a (algebraMap (PadicAlgCl p) (aux_sym_9571 p) t) =
      algebraMap (PadicAlgCl p) (aux_sym_9571 p) (t * l t - t * l 1) := by
  have e : ∀ x : PadicAlgCl p, algebraMap (PadicAlgCl p) (aux_sym_9571 p) x =
      algebraMap (PadicAlgCl p)[X] (aux_sym_9571 p) (C x) := fun x => by
    rw [IsScalarTower.algebraMap_apply (PadicAlgCl p) (PadicAlgCl p)[X] (aux_sym_9571 p),
      Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [e, e, alg_hom_of_prime_lem, eq_of_prime_lem_152, ← C_mul, ← C_sub, mul_comm (l 1) t]

theorem eq_zero_of_prime_lem_7 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : aux_decl_102 l a 1 = 0 := by
  have h := alg_hom_of_prime_lem_3 l a 1
  rw [map_one, one_mul, sub_self, map_zero] at h
  exact h

theorem alg_hom_eq_zero_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) :
    aux_decl_102 l a (RatFunc.X - algebraMap (PadicAlgCl p) (aux_sym_9571 p) a) = 0 := by
  have e : RatFunc.X - algebraMap (PadicAlgCl p) (aux_sym_9571 p) a =
      algebraMap (PadicAlgCl p)[X] (aux_sym_9571 p) (X - C a) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rfl
  have hx : ex a (X - C a) = X := by simp [ex]
  have hd : primeSumDef_6 l a (X - C a) = C (l 1) * (X - C a) := by
    unfold primeSumDef_6
    rw [hx, Polynomial.sum_X_index (by simp)]
    simp
  rw [e, alg_hom_of_prime_lem, hd, sub_self, map_zero]

theorem poly_alg_hom_eq_zero_of_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (l : PadicAlgCl p → PadicAlgCl p) (hl : normDef_18 p l) {z : F}
    (hz : Transcendental (PadicAlgCl p) z) (w : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (w g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (w (algebraMap _ F t)) = Real.log ‖t‖) (a : PadicAlgCl p)
    (η s : F) :
    aux_decl_278 (aux_sym_4731 hz).toRingHom (aux_decl_102 l a) η s 1 = 0 ∧
    (∀ e, aux_decl_278 (aux_sym_4731 hz).toRingHom (aux_decl_102 l a) η s (Polynomial.C e) = aux_sym_4731 hz (aux_decl_102 l a e)) ∧
    (∀ t, w (aux_sym_4731 hz (aux_decl_102 l a (algebraMap (PadicAlgCl p) (aux_sym_9571 p) t)) - algebraMap _ F (t * l t)) ≤
      w (p : F) * w (algebraMap _ F t)) ∧
    aux_sym_4731 hz (aux_decl_102 l a (RatFunc.X - algebraMap (PadicAlgCl p) (aux_sym_9571 p) a)) = 0 := by
  have hj0 : (aux_sym_4731 hz).toRingHom (aux_decl_102 l a 0) = 0 := by rw [eq_zero_of_prime_lem, map_zero]
  have hC : ∀ e, aux_decl_278 (aux_sym_4731 hz).toRingHom (aux_decl_102 l a) η s (Polynomial.C e) = aux_sym_4731 hz (aux_decl_102 l a e) := by
    intro e
    unfold aux_decl_278
    rw [Polynomial.sum_C_index (by rw [hj0, zero_mul]), derivative_C, eval₂_zero, zero_mul,
      add_zero, pow_zero, mul_one]
    rfl
  refine ⟨?_, hC, ?_, ?_⟩
  · rw [← C_1, hC, ← map_one (algebraMap (PadicAlgCl p) (aux_sym_9571 p)), alg_hom_of_prime_lem_3, one_mul,
      sub_self, map_zero, map_zero]
  · intro t
    rw [alg_hom_of_prime_lem_3, AlgHom.commutes, ← map_sub,
      show t * l t - t * l 1 - t * l t = -(t * l 1) by ring, map_neg, Valuation.map_neg]
    refine aux_sym_2040 w hr hn _ _ ?_
    have h1 : ‖l 1‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖ := by
      have := hl.1 1 1 one_ne_zero one_ne_zero
      rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · rw [alg_hom_eq_zero_of_prime_lem_3, map_zero]

end AuxNs4629

theorem AuxNs4629 : AuxNs289 := by
  intro p _ F _ _ D l z c η Φ hl hE H hF a ρ hA
  have hP : AuxNs3358 z c η := AuxNs4629.AuxNs4121 p F D z c η Φ hE H hF
  obtain ⟨j, hj⟩ : ∃ j : AuxNs4629.aux_sym_9571 p →+* F, j = (AuxNs4629.aux_sym_4731 hE.free).toRingHom := ⟨_, rfl⟩
  have hap : aux_sym_49 p ((H.v a ρ).comap j) (AuxNs4629.aux_decl_102 l a) := hj ▸ AuxNs4629.comap_of_derivation_lem hl H hE.free hA
  have hη : H.v a ρ η ≤ 1 := (hF.small a ρ hA).le
  obtain ⟨aux_sym_8921, hdvd⟩ := AuxNs4629.poly_eval_eq_zero_of_mvpoly_lem hE
  rw [← hj] at hdvd
  obtain ⟨m, hm⟩ : ∃ m : (AuxNs4629.aux_sym_9571 p)[X], m = X - AuxNs4629.aux_sym_4070 c Φ := ⟨_, rfl⟩
  rw [← hm] at aux_sym_8921 hdvd
  have aux_sym_398 : m.eval₂ j η = 0 := by
    have h1 := (AuxNs4629.mvpoly_alg_hom_le_of_derivation_lem_2 hE H hF hA Φ).1
    rw [← hj] at h1
    rw [hm, eval₂_sub, eval₂_X, h1, ← hE.root, sub_self]
  have hm' : (derivative m).eval₂ j η ≠ 0 := by
    intro h0
    have hd := hdvd _ h0
    have aux_sym_8036 : derivative m ≠ 0 := by
      intro h
      have := Polynomial.derivative_eq_zero.mp h
      omega
    have h1 := natDegree_le_of_dvd hd aux_sym_8036
    have h2 := natDegree_derivative_lt (p := m) (by omega)
    omega
  obtain ⟨s, hs⟩ : ∃ s : F, s = -(m.sum fun n e => j (AuxNs4629.aux_decl_102 l a e) * η ^ n) /
      (derivative m).eval₂ j η := ⟨_, rfl⟩
  have h_step_50283 : AuxNs4629.aux_decl_278 j (AuxNs4629.aux_decl_102 l a) η s m = 0 := by
    rw [AuxNs4629.aux_decl_278, hs]
    field_simp
    ring
  obtain ⟨h_step_10518, hsub, h_step_4863⟩ := AuxNs4629.comap_eval_le_of_valuation_lem_2 (H.v a ρ) j (AuxNs4629.aux_decl_102 l a) hap η s hη
  have h_step_31516 := AuxNs4629.comap_eval_le_of_valuation_lem (H.v a ρ) j (AuxNs4629.aux_decl_102 l a) hap η s hη
  have hQ : AuxNs4629.ValuationRingHomStruct p (H.v a ρ) (Polynomial.eval₂RingHom j η) (AuxNs4629.valuationPolyCoeffDef_2 ((H.v a ρ).comap j) 1)
      (AuxNs4629.aux_decl_278 j (AuxNs4629.aux_decl_102 l a) η s) :=
    { aux_sym_8785 := h_step_10518
      aux_sym_4848 := AuxNs4629.eq_zero_of_valuation_lem_17 _ _
      fld_608 := hsub
      N_add := AuxNs4629.le_of_valuation_poly_lem_18 _ _
      fld_2794 := AuxNs4629.eq_of_valuation_poly_lem _ one_ne_zero
      add := h_step_4863
      mul := h_step_31516
      ker := by
        intro E h_step_4308
        obtain ⟨S, rfl⟩ := hdvd E h_step_4308
        have h1 := h_step_31516 m S
        rw [aux_sym_398, h_step_50283, zero_mul, mul_zero, sub_zero, sub_zero] at h1
        rwa [AuxNs4629.eq_of_valuation_poly_lem _ one_ne_zero] }
  have hrep : ∀ g : F, ∃ E E' : (AuxNs4629.aux_sym_9571 p)[X], Polynomial.eval₂RingHom j η E' ≠ 0 ∧
      g = Polynomial.eval₂RingHom j η E / Polynomial.eval₂RingHom j η E' ∧
      AuxNs4629.valuationPolyCoeffDef_2 ((H.v a ρ).comap j) 1 E ≤ H.v a ρ (Polynomial.eval₂RingHom j η E) ∧
      AuxNs4629.valuationPolyCoeffDef_2 ((H.v a ρ).comap j) 1 E' ≤ H.v a ρ (Polynomial.eval₂RingHom j η E') := by
    intro g
    have h1 := AuxNs4629.comap_eval_ne_zero_of_derivation_lem hE H hF hA hP g
    rw [← hj] at h1
    simpa using h1
  obtain ⟨δ', aux_sym_1264, hmul, hcomp⟩ := AuxNs4629.ne_zero_of_valuation_ring_hom_lem hQ hrep
  obtain ⟨hK1, hK2, h_step_2971, aux_sym_2065⟩ := AuxNs4629.poly_alg_hom_eq_zero_of_valuation_lem l hl hE.free (H.v a ρ) (H.real a ρ) (H.norm a ρ) a η s
  rw [← hj] at hK1 hK2
  have h_step_34372 : ∀ e, AuxNs4629.aux_sym_4731 hE.free e = j e := fun e => by rw [hj]; rfl
  simp only [h_step_34372] at hK2 h_step_2971 aux_sym_2065
  have aux_sym_3753 : AuxNs4629.valuationPolyCoeffDef_2 ((H.v a ρ).comap j) 1 (1 : (AuxNs4629.aux_sym_9571 p)[X]) ≤
      H.v a ρ (Polynomial.eval₂RingHom j η 1) := by
    rw [← Polynomial.C_1, AuxNs4629.poly_eq_of_valuation_lem]
    simp
  have key : ∀ e : AuxNs4629.aux_sym_9571 p, H.v a ρ (δ' (j e) - j (AuxNs4629.aux_decl_102 l a e)) ≤ H.v a ρ (p : F) * H.v a ρ (j e) := by
    intro e
    have h1 := hcomp (Polynomial.C e) 1 (by simp) (by rw [AuxNs4629.poly_eq_of_valuation_lem]; simp) aux_sym_3753
    simpa [AuxNs4629.aux_sym_4062, hK1, hK2] using h1
  have hprime : H.v a ρ (δ' p - p) ≤ H.v a ρ (p : F) * H.v a ρ (p : F) := by
    have h1 := key (p : AuxNs4629.aux_sym_9571 p)
    have h2 := hap.prime
    rw [Valuation.comap_apply, Valuation.comap_apply, map_sub, map_natCast] at h2
    rw [map_natCast] at h1
    calc H.v a ρ (δ' p - p) = H.v a ρ ((δ' p - j (AuxNs4629.aux_decl_102 l a p)) + (j (AuxNs4629.aux_decl_102 l a p) - p)) := by ring_nf
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ _ := max_le h1 h2
  have hc : ∀ t, H.v a ρ (δ' (algebraMap _ F t) - algebraMap _ F (t * l t)) ≤
      H.v a ρ (p : F) * H.v a ρ (algebraMap _ F t) := by
    intro t
    have h1 := key (algebraMap _ (AuxNs4629.aux_sym_9571 p) t)
    have h2 := h_step_2971 t
    have ht : j (algebraMap _ (AuxNs4629.aux_sym_9571 p) t) = algebraMap _ F t := by
      rw [hj]; exact (AuxNs4629.aux_sym_4731 hE.free).commutes t
    rw [ht] at h1
    calc H.v a ρ (δ' (algebraMap _ F t) - algebraMap _ F (t * l t)) =
        H.v a ρ ((δ' (algebraMap _ F t) - j (AuxNs4629.aux_decl_102 l a (algebraMap _ (AuxNs4629.aux_sym_9571 p) t))) +
          (j (AuxNs4629.aux_decl_102 l a (algebraMap _ (AuxNs4629.aux_sym_9571 p) t)) - algebraMap _ F (t * l t))) := by ring_nf
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ _ := max_le h1 h2
  have h_step_18726 : H.v a ρ (δ' (z - algebraMap _ F a)) ≤ H.v a ρ (p : F) * H.v a ρ (z - algebraMap _ F a) := by
    have h1 := key (RatFunc.X - algebraMap _ (AuxNs4629.aux_sym_9571 p) a)
    have h_step_37400 : j (RatFunc.X - algebraMap _ (AuxNs4629.aux_sym_9571 p) a) = z - algebraMap _ F a := by
      have hX : AuxNs4629.aux_sym_4731 hE.free RatFunc.X = z := by
        have := AuxNs4629.alg_hom_aeval_eq_lem_11 hE.free (Polynomial.X : (PadicAlgCl p)[X])
        rwa [RatFunc.algebraMap_X, aeval_X] at this
      rw [hj]
      show AuxNs4629.aux_sym_4731 hE.free (RatFunc.X - algebraMap _ (AuxNs4629.aux_sym_9571 p) a) = _
      rw [map_sub, hX, AlgHom.commutes]
    rw [h_step_37400, aux_sym_2065, sub_zero] at h1
    exact h1
  exact AuxNs4629.aux_lem_14633 l z hE.free a (H.v a ρ) (H.real a ρ) (H.norm a ρ) hl.2.2 δ' ⟨aux_sym_1264, hmul, hprime⟩
    hc h_step_18726

end aux_sym_5167.AuxNs899
