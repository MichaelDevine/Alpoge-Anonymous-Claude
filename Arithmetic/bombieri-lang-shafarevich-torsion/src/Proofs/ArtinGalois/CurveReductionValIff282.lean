import Proofs.PolynomialRings.CurveReductionMatrixLinearNs1270

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.CurveReduction
open MvPolynomial

variable {σ L : Type} [Field L]

theorem val_iff_lem_282 {s : Set L} {a : L} : a ∈ IC s ↔ ∀ O : ValuationSubring L, (∀ x ∈ s, x ∈ O) → a ∈ O := by
  rw [IC, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  exact ⟨fun h O hO => h ⟨O, hO⟩, fun h O => h O.1 O.2⟩

theorem artin_galois_iff_lem_492 {R : Type} [CommRing R] (j : R →+* L) {a : L} :
    a ∈ IC (Set.range j) ↔ j.IsIntegralElem a := by
  have e : Subring.closure (Set.range j) = j.range := by rw [← RingHom.coe_range, Subring.closure_eq]
  unfold IC; rw [e]
  have hc : (algebraMap j.range L).comp j.rangeRestrict = j := rfl
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := j.rangeRestrict)
      ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ j.rangeRestrict_surjective p)) hp
    refine ⟨q, hm, ?_⟩
    rw [← hq, Polynomial.eval₂_map, hc] at h
    exact h
  · rintro ⟨p, hp, h⟩
    exact ⟨p.map j.rangeRestrict, hp.map _, by rw [Polynomial.eval₂_map, hc]; exact h⟩

theorem artin_galois_iff_lem_806 {R : Type} [CommRing R] (j : R →+* L) {a : L} :
    j.IsIntegralElem a ↔ ∀ O : ValuationSubring L, (∀ x, j x ∈ O) → a ∈ O := by
  rw [← artin_galois_iff_lem_492, val_iff_lem_282]; simp only [Set.forall_mem_range]

theorem artin_galois_iff_lem_48 {T : σ → L} {a : L} : a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T ↔ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → a ∈ O := by
  rw [polynomial_rings_mem_of_mvpoly_poly_lem_112, val_iff_lem_282]; simp only [Set.forall_mem_range]

theorem artin_galois_mem_lem_256 {T : σ → L} {a : L} :
    a ∈ mvpolyPolyDef_588 T ↔ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → (∀ q : ℚ, (q : L) ∈ O) → a ∈ O := by
  rw [mvpolyPolyDef_588, val_iff_lem_282]
  refine forall_congr' fun O => ⟨fun h h1 h2 => h ?_, fun h h1 => h (fun i => h1 _ (.inl ⟨i, rfl⟩)) fun q => h1 _ (.inr ⟨q, rfl⟩)⟩
  rintro x (⟨i, rfl⟩ | ⟨q, rfl⟩)
  exacts [h1 i, h2 q]

theorem artin_galois_mem_lem_1018 {T : σ → L} {a : L} (h : a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) : a ∈ mvpolyPolyDef_588 T := artin_galois_mem_lem_256.2 fun O h1 _ => artin_galois_iff_lem_48.1 h O h1
theorem artin_galois_mem_lem_346 (T : σ → L) (i : σ) : T i ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := artin_galois_iff_lem_48.2 fun _ h => h i
theorem artin_galois_mem_lem_198 (T : σ → L) (i : σ) : T i ∈ mvpolyPolyDef_588 T := artin_galois_mem_lem_1018 (artin_galois_mem_lem_346 T i)
theorem mvpoly_poly_mem_lem_24 (T : σ → L) (q : ℚ) : (q : L) ∈ mvpolyPolyDef_588 T := artin_galois_mem_lem_256.2 fun _ _ h => h q

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {S : Type} [SetLike S L] [SubringClass S L] (A : S) {x : σ → L} (hx : ∀ i, x i ∈ A)
    (f : MvPolynomial σ ℤ) : aeval x f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem A a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hx i)

@[simp] theorem artin_galois_iff_of_mvpoly_poly_lem_54 (T : σ → L) (f : MvPolynomial σ ℤ) : mvpolyPolyDef_146 T f = aeval T f := rfl

theorem poly_coeff_iff_lem_4 {T : σ → L} {a : L} : a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T ↔ (mvpolyPolyDef_146 T).IsIntegralElem a := by
  rw [artin_galois_iff_lem_48, artin_galois_iff_lem_806]
  exact forall_congr' fun O => ⟨fun h h1 => h fun i => by simpa using h1 (X i), fun h h1 => h fun f => artin_galois_mem_of_mvpoly_poly_lem_90 O h1 f⟩

theorem artin_galois_mem_of_poly_coeff_lem_8 (O : ValuationSubring L) {p : Polynomial L} (hp : p.Monic) (hc : ∀ k, p.coeff k ∈ O) {a : L}
    (h : p.eval a = 0) : a ∈ O := by
  have : O.subtype.IsIntegralElem a := by
    obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := O.subtype)
      ((Polynomial.lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hc k⟩, rfl⟩) hp
    exact ⟨q, hm, by rw [← Polynomial.eval_map, hq, h]⟩
  exact (artin_galois_iff_lem_806 _).1 this O fun x => x.2

theorem artin_galois_mem_of_poly_coeff_lem_12 {s : Set L} {p : Polynomial L} (hp : p.Monic) (hc : ∀ k, p.coeff k ∈ IC s) {a : L}
    (h : p.eval a = 0) : a ∈ IC s :=
  val_iff_lem_282.2 fun O hO => artin_galois_mem_of_poly_coeff_lem_8 O hp (fun k => val_iff_lem_282.1 (hc k) O hO) h

theorem abs_lt_lem_536 {T : σ → L} (g : L →+* L) (hg : ∀ i, g (T i) = T i) {a : L} (h : a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) : g a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T :=
  artin_galois_iff_lem_48.2 fun O h1 => ValuationSubring.mem_comap.1 <| artin_galois_iff_lem_48.1 h (O.comap g) fun i =>
    ValuationSubring.mem_comap.2 (by rw [hg]; exact h1 i)

theorem abs_lt_lem_94 {T : σ → L} (g : L →+* L) (hg : ∀ i, g (T i) = T i) {a : L} (h : a ∈ mvpolyPolyDef_588 T) : g a ∈ mvpolyPolyDef_588 T :=
  artin_galois_mem_lem_256.2 fun O h1 h2 => ValuationSubring.mem_comap.1 <| artin_galois_mem_lem_256.1 h (O.comap g)
    (fun i => ValuationSubring.mem_comap.2 (by rw [hg]; exact h1 i))
    fun q => ValuationSubring.mem_comap.2 (by rw [map_ratCast]; exact h2 q)

section val
variable {F : Type} [Field F] {A : Subring L} (φ : A →+* F) {a b : L}
theorem artin_galois_eq_lem_2930 (h : a ∈ A) : val φ a = φ ⟨a, h⟩ := dif_pos h
@[simp] theorem matrix_linear_eq_lem_10 (x : A) : val φ (x : L) = φ x := dif_pos x.2
theorem artin_galois_mem_lem_22 (ha : a ∈ A) (hb : b ∈ A) : val φ (a + b) = val φ a + val φ b := by
  rw [artin_galois_eq_lem_2930 φ ha, artin_galois_eq_lem_2930 φ hb, ← map_add]; exact artin_galois_eq_lem_2930 φ (add_mem ha hb)
theorem artin_galois_mem_lem_24 (ha : a ∈ A) (hb : b ∈ A) : val φ (a * b) = val φ a * val φ b := by
  rw [artin_galois_eq_lem_2930 φ ha, artin_galois_eq_lem_2930 φ hb, ← map_mul]; exact artin_galois_eq_lem_2930 φ (mul_mem ha hb)
theorem artin_galois_mem_lem_14 (ha : a ∈ A) (hb : b ∈ A) : val φ (a - b) = val φ a - val φ b := by
  rw [artin_galois_eq_lem_2930 φ ha, artin_galois_eq_lem_2930 φ hb, ← map_sub]; exact artin_galois_eq_lem_2930 φ (sub_mem ha hb)
theorem artin_galois_mem_lem_6 (ha : a ∈ A) : val φ (-a) = -val φ a := by
  rw [artin_galois_eq_lem_2930 φ ha, ← map_neg]; exact artin_galois_eq_lem_2930 φ (neg_mem ha)
theorem artin_galois_eq_zero_lem_8 (ha : a ∈ A) (n : ℕ) : val φ (a ^ n) = val φ a ^ n := by
  rw [artin_galois_eq_lem_2930 φ ha, ← map_pow]; exact artin_galois_eq_lem_2930 φ (pow_mem ha n)
@[simp] theorem artin_galois_eq_zero_lem_6 : val φ 0 = 0 := by rw [← map_zero φ]; exact artin_galois_eq_lem_2930 φ (zero_mem A)
@[simp] theorem tensor_liouville_eq_zero_lem_2 : val φ 1 = 1 := by rw [← map_one φ]; exact artin_galois_eq_lem_2930 φ (one_mem A)
@[simp] theorem artin_galois_eq_lem_28 (n : ℤ) : val φ (n : L) = n := by
  rw [← map_intCast φ n]; exact artin_galois_eq_lem_2930 φ (intCast_mem A n)
@[simp] theorem sum_mem_lem (n : ℕ) : val φ (n : L) = n := by
  rw [← map_natCast φ n]; exact artin_galois_eq_lem_2930 φ (natCast_mem A n)
theorem sum_mem_lem_4 {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, f i ∈ A) :
    val φ (∑ i ∈ s, f i) = ∑ i ∈ s, val φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' : ∀ k ∈ s, f k ∈ A := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, artin_galois_mem_lem_22 φ (h i (Finset.mem_insert_self _ _)) (sum_mem h'), ih h']
theorem prod_mem_lem_162 {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, f i ∈ A) :
    val φ (∏ i ∈ s, f i) = ∏ i ∈ s, val φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' : ∀ k ∈ s, f k ∈ A := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, artin_galois_mem_lem_24 φ (h i (Finset.mem_insert_self _ _)) (prod_mem h'), ih h']
theorem mvpoly_poly_mem_lem_304 {x : σ → L} (hx : ∀ i, x i ∈ A) (f : MvPolynomial σ ℤ) :
    val φ (aeval x f) = aeval (fun i => val φ (x i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, artin_galois_mem_lem_22 φ (artin_galois_mem_of_mvpoly_poly_lem_90 A hx p) (artin_galois_mem_of_mvpoly_poly_lem_90 A hx q), hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, aeval_X, artin_galois_mem_lem_24 φ (artin_galois_mem_of_mvpoly_poly_lem_90 A hx p) (hx i), hp]
end val

theorem artin_galois_le_lem_50 {x B B' ρ : ℝ} {D D' : ℕ} (h0 : 0 ≤ x) (h : x ≤ B * ρ ^ D) (hρ : 1 ≤ ρ) (hD : D ≤ D') (hB : B ≤ B') :
    x ≤ B' * ρ ^ D' := by
  have hp : 0 < ρ ^ D := pow_pos (by linarith) D
  have hB0 : 0 ≤ B := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) hp
    linarith
  exact h.trans (mul_le_mul hB (pow_le_pow_right₀ hρ hD) hp.le (hB0.trans hB))

theorem norm_le_lem_362 {x y : ℂ} {B B' ρ : ℝ} {D D' : ℕ} (h : ‖x‖ ≤ B * ρ ^ D) (h' : ‖y‖ ≤ B' * ρ ^ D') :
    ‖x * y‖ ≤ B * B' * ρ ^ (D + D') := by
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h)

namespace MatrixLinearNs1270
variable {f g : MvPolynomial σ ℤ} {D D' : ℕ} {B B' : ℝ}
theorem mono (h : MatrixLinearNs1270 f D B) (hD : D ≤ D') (hB : B ≤ B') : MatrixLinearNs1270 f D' B' :=
  fun t ρ h1 h2 => artin_galois_le_lem_50 (norm_nonneg _) (h t ρ h1 h2) h1 hD hB
theorem tensor_liouville_le_lem_6 (h : MatrixLinearNs1270 f D B) : 0 ≤ B := by
  have := (norm_nonneg _).trans (h 0 1 le_rfl (by simp)); simpa using this
theorem add (h : MatrixLinearNs1270 f D B) (h' : MatrixLinearNs1270 g D B') : MatrixLinearNs1270 (f + g) D (B + B') := fun t ρ h1 h2 => by
  rw [map_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add (h t ρ h1 h2) (h' t ρ h1 h2))
theorem core_arithmetic_prop_lem_12 (h : MatrixLinearNs1270 f D B) (h' : MatrixLinearNs1270 g D B') : MatrixLinearNs1270 (f - g) D (B + B') := fun t ρ h1 h2 => by
  rw [map_sub, add_mul]; exact (norm_sub_le _ _).trans (add_le_add (h t ρ h1 h2) (h' t ρ h1 h2))
theorem mul (h : MatrixLinearNs1270 f D B) (h' : MatrixLinearNs1270 g D' B') : MatrixLinearNs1270 (f * g) (D + D') (B * B') := fun t ρ h1 h2 => by
  rw [map_mul]; exact norm_le_lem_362 (h t ρ h1 h2) (h' t ρ h1 h2)
theorem X (i : σ) : MatrixLinearNs1270 (X i) 1 1 := fun t ρ _ h2 => by simpa using h2 i
theorem C (n : ℤ) : MatrixLinearNs1270 (C n : MvPolynomial σ ℤ) 0 |(n : ℝ)| := fun t ρ _ _ => by simp
theorem mvpoly_poly_eq_lem : MatrixLinearNs1270 (1 : MvPolynomial σ ℤ) 0 1 := fun t ρ _ _ => by simp
theorem pow (h : MatrixLinearNs1270 f D B) (n : ℕ) : MatrixLinearNs1270 (f ^ n) (n * D) (B ^ n) := by
  induction n with
  | zero => simpa using mvpoly_poly_eq_lem
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul h
theorem core_arithmetic_prop_lem_8 {ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ s, MatrixLinearNs1270 (f i) D B) :
    MatrixLinearNs1270 (∑ i ∈ s, f i) D (s.card * B) := fun t ρ h1 h2 => by
  rw [map_sum, mul_assoc, ← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => h i hi t ρ h1 h2)
theorem comp {τ : Type} {x : σ → MvPolynomial τ ℤ} {E : ℕ} {W : ℝ} (h : MatrixLinearNs1270 f D B) (hW : 1 ≤ W)
    (hx : ∀ i, MatrixLinearNs1270 (x i) E W) : MatrixLinearNs1270 (aeval x f) (E * D) (B * W ^ D) := fun t ρ h1 h2 => by
  have := h (fun i => aeval t (x i)) (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ h1))
    fun i => hx i t ρ h1 h2
  rw [mul_pow, ← pow_mul, ← mul_assoc, ← comp_aeval_apply] at this
  exact this
end MatrixLinearNs1270

namespace CoreArithmeticNs1650
variable {T : σ → L} {a b : L} {D D' : ℕ} {B B' : ℝ}
theorem artin_galois_le_lem_2152 (h : CoreArithmeticNs1650 T a D B) : a ∈ mvpolyPolyDef_588 T := artin_galois_mem_lem_1018 h.1
theorem mono (h : CoreArithmeticNs1650 T a D B) (hD : D ≤ D') (hB : B ≤ B') : CoreArithmeticNs1650 T a D' B' :=
  ⟨h.1, fun φ ρ h1 h2 => artin_galois_le_lem_50 (norm_nonneg _) (h.2 φ ρ h1 h2) h1 hD hB⟩
theorem add (h : CoreArithmeticNs1650 T a D B) (h' : CoreArithmeticNs1650 T b D B') : CoreArithmeticNs1650 T (a + b) D (B + B') :=
  ⟨add_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [artin_galois_mem_lem_22 φ h.artin_galois_le_lem_2152 h'.artin_galois_le_lem_2152, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2))⟩
theorem core_arithmetic_prop_lem_12 (h : CoreArithmeticNs1650 T a D B) (h' : CoreArithmeticNs1650 T b D B') : CoreArithmeticNs1650 T (a - b) D (B + B') :=
  ⟨sub_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [artin_galois_mem_lem_14 φ h.artin_galois_le_lem_2152 h'.artin_galois_le_lem_2152, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2))⟩
theorem mvpoly_poly_eq_lem_14 (h : CoreArithmeticNs1650 T a D B) : CoreArithmeticNs1650 T (-a) D B :=
  ⟨neg_mem h.1, fun φ ρ h1 h2 => by rw [artin_galois_mem_lem_6 φ h.artin_galois_le_lem_2152, norm_neg]; exact h.2 φ ρ h1 h2⟩
theorem mul (h : CoreArithmeticNs1650 T a D B) (h' : CoreArithmeticNs1650 T b D' B') : CoreArithmeticNs1650 T (a * b) (D + D') (B * B') :=
  ⟨mul_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [artin_galois_mem_lem_24 φ h.artin_galois_le_lem_2152 h'.artin_galois_le_lem_2152]; exact norm_le_lem_362 (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2)⟩
theorem mvpoly_poly_eq_lem : CoreArithmeticNs1650 T 1 0 1 := ⟨one_mem _, fun φ ρ _ _ => by simp⟩
theorem combinatorics_graph_eq_lem_22 (n : ℤ) : CoreArithmeticNs1650 T (n : L) 0 |(n : ℝ)| := ⟨intCast_mem _ n, fun φ ρ _ _ => by simp⟩
theorem natCast (n : ℕ) : CoreArithmeticNs1650 T (n : L) 0 n := ⟨natCast_mem _ n, fun φ ρ _ _ => by simp⟩
theorem polynomialRingsDef_42 (i : σ) : CoreArithmeticNs1650 T (T i) 1 1 := ⟨artin_galois_mem_lem_346 T i, fun φ ρ _ h2 => by simpa using h2 i⟩
theorem pow (h : CoreArithmeticNs1650 T a D B) (n : ℕ) : CoreArithmeticNs1650 T (a ^ n) (n * D) (B ^ n) := by
  induction n with
  | zero => simpa using mvpoly_poly_eq_lem
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul h
theorem core_arithmetic_prop_lem_8 {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, CoreArithmeticNs1650 T (f i) D B) :
    CoreArithmeticNs1650 T (∑ i ∈ s, f i) D (s.card * B) :=
  ⟨sum_mem fun i hi => (h i hi).1, fun φ ρ h1 h2 => by
    rw [sum_mem_lem_4 φ s fun i hi => (h i hi).artin_galois_le_lem_2152, mul_assoc, ← nsmul_eq_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2 φ ρ h1 h2)⟩
theorem sum_prod_mem_of_mvpoly_poly_lem {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, CoreArithmeticNs1650 T (f i) D B) :
    CoreArithmeticNs1650 T (∏ i ∈ s, f i) (s.card * D) (B ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ', Nat.succ_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
theorem comp {τ : Type} {f : MvPolynomial τ ℤ} {x : τ → L} {E : ℕ} {W : ℝ} (h : MatrixLinearNs1270 f D B) (hW : 1 ≤ W)
    (hx : ∀ i, CoreArithmeticNs1650 T (x i) E W) : CoreArithmeticNs1650 T (aeval x f) (E * D) (B * W ^ D) :=
  ⟨artin_galois_mem_of_mvpoly_poly_lem_90 _ (fun i => (hx i).1) f, fun φ ρ h1 h2 => by
    have := h (fun i => val φ (x i)) (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ h1))
      fun i => (hx i).2 φ ρ h1 h2
    rw [mul_pow, ← pow_mul, ← mul_assoc] at this
    rw [mvpoly_poly_mem_lem_304 φ fun i => (hx i).artin_galois_le_lem_2152]
    exact this⟩
theorem witt_subspace_eq_of_mvpoly_poly_lem {f : MvPolynomial σ ℤ} (h : MatrixLinearNs1270 f D B) : CoreArithmeticNs1650 T (aeval T f) D B := by
  simpa using comp h le_rfl (polynomialRingsDef_42 (T := T))
theorem map (h : CoreArithmeticNs1650 T a D B) (g : L →+* L) (hg : ∀ i, g (T i) = T i) : CoreArithmeticNs1650 T (g a) D B := by
  refine ⟨abs_lt_lem_536 g hg h.1, fun φ ρ h1 h2 => ?_⟩
  have e : ∀ b ∈ mvpolyPolyDef_588 T, val (φ.comp (g.restrict (mvpolyPolyDef_588 T) (mvpolyPolyDef_588 T) fun x hx => abs_lt_lem_94 g hg hx)) b = val φ (g b) :=
    fun b hb => by rw [artin_galois_eq_lem_2930 _ hb, artin_galois_eq_lem_2930 _ (abs_lt_lem_94 g hg hb)]; rfl
  rw [← e a h.artin_galois_le_lem_2152]
  exact h.2 _ ρ h1 fun i => by rw [e _ (artin_galois_mem_lem_198 T i), hg]; exact h2 i
end CoreArithmeticNs1650

section
variable [CharZero L] {T : σ → L}
theorem artin_galois_mem_lem_278 (T : σ → L) (i : σ) : T i ∈ CoreArithmeticNs98 T := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
theorem artin_galois_eq_lem_5568 (g : L ≃ₐ[CoreArithmeticNs98 T] L) (i : σ) : g (T i) = T i := g.commutes ⟨T i, artin_galois_mem_lem_278 T i⟩
theorem CoreArithmeticNs1650.polynomial_rings_eq_lem_90 {a : L} {D : ℕ} {B : ℝ} (h : CoreArithmeticNs1650 T a D B) (g : L ≃ₐ[CoreArithmeticNs98 T] L) : CoreArithmeticNs1650 T (g a) D B :=
  h.map (g : L →+* L) (artin_galois_eq_lem_5568 g)
theorem inj_eq_lem_172 (h : AlgebraicIndependent ℚ T) : Function.Injective (mvpolyPolyDef_146 T) :=
  algebraicIndependent_iff_injective_aeval.1 (h.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int)
end

end MatrixLinearNs2372.CurveReduction
