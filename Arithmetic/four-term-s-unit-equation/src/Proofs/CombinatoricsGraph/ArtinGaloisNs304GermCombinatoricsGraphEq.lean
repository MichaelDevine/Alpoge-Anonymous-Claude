import Proofs.CoreArithmetic.ArtinGaloisNs304DetEq342

noncomputable section
namespace Arithmetic2.ArtinGaloisNs304
open Arithmetic2.CoreArithmeticNs2070 Classical
namespace CombinatoricsGraphNs606

theorem combinatorics_graph_eq_lem_3296 (x : Γ) (hx : x ≠ 0) :
    x = ((Multiplicative.ofAdd (toLex (matrixLinearDef_900 x, -IsPolynomialRingsIffPred48 x)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  unfold matrixLinearDef_900 IsPolynomialRingsIffPred48
  rw [dif_neg hx, dif_neg hx, neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero hx]
  rfl

theorem combinatorics_graph_eq_lem_1266 (r : ℝ) (n : ℤ) :
    matrixLinearDef_900 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold matrixLinearDef_900
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem combinatorics_graph_eq_lem_1500 (r : ℝ) (n : ℤ) :
    IsPolynomialRingsIffPred48 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem combinatorics_graph_eq_lem_5830 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  rw [combinatorics_graph_eq_lem_3296 x hx, combinatorics_graph_eq_lem_3296 y hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, combinatorics_graph_eq_lem_1266, combinatorics_graph_eq_lem_1500]
  exact ⟨trivial, by ring⟩

theorem combinatorics_graph_iff_lem_286 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ matrixLinearDef_900 x < matrixLinearDef_900 y ∨ (matrixLinearDef_900 x = matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 y ≤ IsPolynomialRingsIffPred48 x) := by
  rw [combinatorics_graph_eq_lem_3296 x hx, combinatorics_graph_eq_lem_3296 y hy, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [combinatorics_graph_eq_lem_1266, combinatorics_graph_eq_lem_1500, neg_le_neg_iff]

theorem combinatorics_graph_eq_zero_lem_122 : matrixLinearDef_900 1 = 0 ∧ IsPolynomialRingsIffPred48 1 = 0 := by
  have h : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, combinatorics_graph_eq_lem_1266, combinatorics_graph_eq_lem_1500]
  simp

theorem combinatorics_graph_iff_lem_156 : matrixLinearDef_900 0 = 0 ∧ IsPolynomialRingsIffPred48 0 = 0 := by
  unfold matrixLinearDef_900 IsPolynomialRingsIffPred48
  simp

theorem combinatorics_graph_iff_lem_132 {x : Γ} (hx : x ≠ 0) (h0 : matrixLinearDef_900 x = 0) : x ≤ 1 ↔ 0 ≤ IsPolynomialRingsIffPred48 x := by
  rw [combinatorics_graph_iff_lem_286 hx one_ne_zero, combinatorics_graph_eq_zero_lem_122.1, combinatorics_graph_eq_zero_lem_122.2, h0]
  simp

theorem combinatorics_graph_lt_lem_360 {x : Γ} (hx : x ≠ 0) (h0 : matrixLinearDef_900 x = 0) (h1 : IsPolynomialRingsIffPred48 x = 0) : x = 1 := by
  rw [combinatorics_graph_eq_lem_3296 x hx, h0, h1, neg_zero]
  rfl

theorem combinatorics_graph_eq_lem_3950 {F : Type} [Field F] (v : Valuation F Γ) {x : F} (h : v (x - 1) < 1) :
    v x = 1 := by
  have e : x = (x - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right v (by rw [map_one]; exact h), map_one]


theorem poly_eq_lem_118 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (z : F)
    (P : Polynomial K) : Polynomial.aeval z P =
      algebraMap K F P.leadingCoeff * (P.roots.map fun α => z - algebraMap K F α).prod := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun α _ => ?_
  simp


theorem log_norm_ne_zero_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : CoreArithmeticNs228 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : t ≠ 0) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 ∧
      matrixLinearDef_900 (H.v a ρ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  refine ⟨?_, H.norm a ρ t⟩
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact ht

theorem combinatorics_graph_lt_of_prime_norm_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : CoreArithmeticNs228 D z c) (a ρ : PadicAlgCl p) {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact lt_of_le_of_ne zero_le' (log_norm_ne_zero_of_prime_lem_8 H a ρ ht).1.symm
  rw [← not_le]
  intro hle
  rw [combinatorics_graph_iff_lem_286 (log_norm_ne_zero_of_prime_lem_8 H a ρ ht).1 (log_norm_ne_zero_of_prime_lem_8 H a ρ hs).1,
    (log_norm_ne_zero_of_prime_lem_8 H a ρ ht).2, (log_norm_ne_zero_of_prime_lem_8 H a ρ hs).2] at hle
  have := Real.log_lt_log (norm_pos_iff.2 hs) h
  rcases hle with hle | ⟨hle, -⟩ <;> linarith

theorem log_prime_val_iff_lem (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  simp

theorem log_iff_of_prime_lem_6 (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    t ^ q.den < (p : ℝ) ^ q.num ↔ Real.log t < q * Real.log p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (pow_pos ht _) (zpow_pos hp _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem log_iff_of_prime_lem (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    (p : ℝ) ^ q.num < t ^ q.den ↔ q * Real.log p < Real.log t := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (zpow_pos hp _) (pow_pos ht _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, div_lt_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem norm_lt_of_prime_lem_36 (p : ℕ) [Fact p.Prime] (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    ∃ ρ : PadicAlgCl p, x < ‖ρ‖ ∧ ‖ρ‖ < y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have combinatorics_graph_ne_zero_lem_98 : 0 < Real.log p := Real.log_pos hp1
  have hy : 0 < y := hx.trans hxy
  obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right combinatorics_graph_ne_zero_lem_98).2 (Real.log_lt_log hx hxy))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (((p : PadicAlgCl p)⁻¹) ^ q.num) q.den_pos
  have hnorm : ‖ρ‖ ^ q.den = (p : ℝ) ^ q.num := by
    rw [← norm_pow, hρ, norm_zpow, norm_inv, log_prime_val_iff_lem, inv_inv]
  refine ⟨ρ, lt_of_pow_lt_pow_left₀ q.den (norm_nonneg _) ?_,
    lt_of_pow_lt_pow_left₀ q.den hy.le ?_⟩
  · rw [hnorm, log_iff_of_prime_lem_6 p q x hx]
    exact (div_lt_iff₀ combinatorics_graph_ne_zero_lem_98).1 polynomial_rings_eq_lem_774
  · rw [hnorm, log_iff_of_prime_lem p q y hy]
    exact (lt_div_iff₀ combinatorics_graph_ne_zero_lem_98).1 norm_le_lem_540


section Germ
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
  (H : ComplexAnalyticNs64 l D z c) {a ρ : PadicAlgCl p} (h : ConvexMeasureNs1540 c a ρ) (o : Bool)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem combinatorics_graph_iff_lem_192 (v : Valuation F Γ) {g : F} (hg : g ≠ 0) : v g ≠ 0 := by rwa [Ne, Valuation.zero_iff]

theorem abs_lt_lem_12 {g k : F} {σ : K} (hk : k ≠ 0) (hg : g ≠ 0) :
    H.v a σ k < H.v a σ g ↔ matrixLinearDef_900 (H.v a σ k) < matrixLinearDef_900 (H.v a σ g) := by
  rw [← not_le, combinatorics_graph_iff_lem_286 (combinatorics_graph_iff_lem_192 _ hg) (combinatorics_graph_iff_lem_192 _ hk), H.real, H.real]
  constructor
  · intro h; by_contra h'; exact h ((not_lt.1 h').lt_or_eq.imp id fun e => ⟨e, le_rfl⟩)
  · rintro h (h' | h') <;> linarith [h'] <;> linarith [h'.1]

include h in
theorem val_lt_lem_14 (α : K) : H.v a ρ (z - ι α) = H.v a ρ (ι (if ‖α - a‖ ≤ ‖ρ‖ then ρ else α - a)) := by
  have hρ : ι ρ ≠ 0 := by simpa using h.2.1
  have lo : ∀ β : K, H.v a ρ (ι ρ) ≤ H.v a ρ (z - ι β) := fun β => by
    have e := H.matrix_linear_dvd_of_ideal_prime_lem a ρ h (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β))
    have e' : Polynomial.aeval ((z - ι a) / ι ρ) (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)) =
        z - ι β := by simp; field_simp; ring
    have c1 : (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)).coeff 1 = ρ := by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
    rw [← e', e]
    refine le_trans (le_of_eq (by rw [c1])) (Finset.le_sup (f := fun n => H.v a ρ (ι
      ((Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)).coeff n))) (b := 1) ?_)
    rw [Polynomial.mem_support_iff, c1]; exact h.2.1
  have s : H.v a ρ (z - ι a) = H.v a ρ (ι ρ) := by
    have e := H.matrix_linear_dvd_of_ideal_prime_lem a ρ h Polynomial.X
    rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
      map_one, map_one, map_div₀] at e
    exact (div_eq_one_iff_eq (combinatorics_graph_iff_lem_192 _ hρ)).1 e
  have e : z - ι α = (z - ι a) - ι (α - a) := by rw [map_sub]; ring
  split_ifs with hα
  · refine le_antisymm ?_ (lo α)
    rw [e]
    refine (Valuation.map_sub _ _ _).trans (max_le s.le (not_lt.1 fun hlt => ?_))
    have h0 : α - a ≠ 0 := fun h0 => by simp [h0] at hlt
    rw [abs_lt_lem_12 H hρ ((map_ne_zero _).2 h0), H.norm, H.norm] at hlt
    exact absurd (Real.log_le_log (norm_pos_iff.2 h0) hα) (not_le.2 hlt)
  · rw [e, Valuation.map_sub_eq_of_lt_right _ (s ▸ combinatorics_graph_lt_of_prime_norm_lem_6 H.toCoreArithmeticNs228 a ρ (not_le.1 hα))]

include H h in
theorem mvpoly_poly_tot_deg_exists_lem_10 (α : K) : z - ι α ≠ 0 := fun e => by
  have := val_lt_lem_14 H h α
  rw [e, map_zero, eq_comm, Valuation.zero_iff, map_eq_zero] at this
  split_ifs at this with hα
  · exact h.2.1 this
  · exact hα (by simp [this])

include h in
theorem propIndicator (M : F → Prop) (m1 : ∀ t : K, t ≠ 0 → M (ι t)) (log_sum_prod_exists_lem : ∀ α : K, M (z - ι α))
    (abelian_heights_eq_lem_2914 : ∀ x, (∀ b σ, ConvexMeasureNs1540 c b σ → H.v b σ (x - 1) < 1) → M x)
    (val_fld_1812 : ∀ x y, x ≠ 0 → y ≠ 0 → M x → M y → M (x * y)) (val_fld_5106 : ∀ x, x ≠ 0 → M x → M x⁻¹) (g : F) (hg : g ≠ 0) :
    M g := by
  have ms : ∀ s : Multiset K, (s.map fun α => z - ι α).prod ≠ 0 ∧ M (s.map fun α => z - ι α).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using m1 1 one_ne_zero
    | cons α s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact ⟨mul_ne_zero (mvpoly_poly_tot_deg_exists_lem_10 H h α) ih.1, val_fld_1812 _ _ (mvpoly_poly_tot_deg_exists_lem_10 H h α) ih.1 (log_sum_prod_exists_lem α) ih.2⟩
  have mp : ∀ P : Polynomial K, Polynomial.aeval z P ≠ 0 → M (Polynomial.aeval z P) := fun P hP => by
    have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 fun e => hP (by simp [e])
    rw [poly_eq_lem_118]
    exact val_fld_1812 _ _ (by simpa using hl) (ms _).1 (m1 _ hl) (ms _).2
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  have hx : g * Polynomial.aeval z Q / Polynomial.aeval z P ≠ 0 := fun e => by
    have := h1 a ρ h
    simp [e] at this
  have hP : Polynomial.aeval z P ≠ 0 := fun e => hx (by simp [e])
  have hQ : Polynomial.aeval z Q ≠ 0 := fun e => hx (by simp [e])
  have := val_fld_1812 _ _ (mul_ne_zero hx hP) (inv_ne_zero hQ) (val_fld_1812 _ _ hx hP (abelian_heights_eq_lem_2914 _ h1) (mp P hP)) (val_fld_5106 _ hQ (mp Q hQ))
  rwa [div_mul_cancel₀ _ hP, mul_inv_cancel_right₀ hQ] at this

def PolynomialRingsNs1928 (c a ρ : K) (o : Bool) (P : K → Prop) : Prop := ∃ ε > (0 : ℝ), ∀ σ, ConvexMeasureNs1540 c a σ →
  (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) → |Real.log ‖σ‖ - Real.log ‖ρ‖| < ε → P σ

variable {o} in
theorem PolynomialRingsNs1928.core_arithmetic_eq_lem_264 {P P' : K → Prop} (h1 : PolynomialRingsNs1928 c a ρ o P) (h2 : PolynomialRingsNs1928 c a ρ o P') : PolynomialRingsNs1928 c a ρ o fun σ => P σ ∧ P' σ := by
  obtain ⟨ε, e, h1⟩ := h1
  obtain ⟨ε', e', h2⟩ := h2
  exact ⟨min ε ε', lt_min e e', fun σ x y t =>
    ⟨h1 σ x y (t.trans_le (min_le_left _ _)), h2 σ x y (t.trans_le (min_le_right _ _))⟩⟩

variable {o} in
include h in
theorem PolynomialRingsNs1928.core_arithmetic_exists_lem_24 {P : K → Prop} (h1 : PolynomialRingsNs1928 c a ρ o P) :
    ∃ σ, ConvexMeasureNs1540 c a σ ∧ 0 < |Real.log ‖σ‖ - Real.log ‖ρ‖| ∧ P σ := by
  obtain ⟨ε, e, h1⟩ := h1
  have abelianHeightsDef_526 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have e1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 e
  cases o
  · have hc : (if ‖c‖ < ‖a‖ then 0 else ‖c‖) < ‖ρ‖ := by
      split_ifs with h'
      exacts [abelianHeightsDef_526, (lt_max_iff.1 h.2.2.2).resolve_left h']
    have q0 : 0 < ‖ρ‖ / Real.exp ε := by positivity
    obtain ⟨σ, s1, s2⟩ := norm_lt_of_prime_lem_36 p _ _ (lt_max_of_lt_left q0) (max_lt (div_lt_self abelianHeightsDef_526 e1) hc)
    rw [max_lt_iff] at s1
    have s0 := q0.trans s1.1
    have l1 := Real.log_lt_log s0 s2
    have sqrtNormIntegralDef := Real.log_lt_log q0 s1.1
    rw [Real.log_div abelianHeightsDef_526.ne' (Real.exp_ne_zero _), Real.log_exp] at sqrtNormIntegralDef
    have ad : ConvexMeasureNs1540 c a σ := ⟨h.1, norm_pos_iff.1 s0, s2.trans h.2.2.1, by
      have := s1.2
      split_ifs at this with h'
      exacts [lt_max_of_lt_left h', lt_max_of_lt_right this]⟩
    exact ⟨σ, ad, abs_pos.2 (by linarith), h1 σ ad (by simpa using s2) (abs_lt.2 ⟨by linarith, by linarith⟩)⟩
  · obtain ⟨σ, s1, s2⟩ := norm_lt_of_prime_lem_36 p _ _ abelianHeightsDef_526 (lt_min h.2.2.1 (lt_mul_of_one_lt_right abelianHeightsDef_526 e1))
    rw [lt_min_iff] at s2
    have l1 := Real.log_lt_log abelianHeightsDef_526 s1
    have sqrtNormIntegralDef := Real.log_lt_log (abelianHeightsDef_526.trans s1) s2.2
    rw [Real.log_mul abelianHeightsDef_526.ne' (Real.exp_ne_zero _), Real.log_exp] at sqrtNormIntegralDef
    have ad : ConvexMeasureNs1540 c a σ := ⟨h.1, norm_pos_iff.1 (abelianHeightsDef_526.trans s1), s2.1, h.2.2.2.trans_le (max_le_max le_rfl s1.le)⟩
    exact ⟨σ, ad, abs_pos.2 (by linarith), h1 σ ad (by simpa using s1) (abs_lt.2 ⟨by linarith, by linarith⟩)⟩

variable (a ρ) in
def PolynomialRingsNs1906 (g : F) (n : ℤ) : Prop := PolynomialRingsNs1928 c a ρ o fun σ =>
  matrixLinearDef_900 (H.v a σ g) = matrixLinearDef_900 (H.v a ρ g) - n * |Real.log ‖σ‖ - Real.log ‖ρ‖|

theorem matrix_eq_lem_2122 {x y : F} {m n : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : PolynomialRingsNs1906 H a ρ o x m) (h2 : PolynomialRingsNs1906 H a ρ o y n) :
    PolynomialRingsNs1906 H a ρ o (x * y) (m + n) := by
  obtain ⟨ε, e, h3⟩ := h1.core_arithmetic_eq_lem_264 h2
  refine ⟨ε, e, fun σ s1 s2 witt_subspace_eq_lem_2272 => ?_⟩
  obtain ⟨e1, e2⟩ := h3 σ s1 s2 witt_subspace_eq_lem_2272
  rw [map_mul, map_mul, (combinatorics_graph_eq_lem_5830 (combinatorics_graph_iff_lem_192 _ hx) (combinatorics_graph_iff_lem_192 _ hy)).1, (combinatorics_graph_eq_lem_5830 (combinatorics_graph_iff_lem_192 _ hx) (combinatorics_graph_iff_lem_192 _ hy)).1, e1, e2]
  push_cast; ring

theorem combinatorics_graph_eq_lem_3772 (v : Valuation F Γ) {x : F} (hx : x ≠ 0) : matrixLinearDef_900 (v x⁻¹) = -matrixLinearDef_900 (v x) ∧ IsPolynomialRingsIffPred48 (v x⁻¹) = -IsPolynomialRingsIffPred48 (v x) := by
  have := combinatorics_graph_eq_lem_5830 (combinatorics_graph_iff_lem_192 v hx) (combinatorics_graph_iff_lem_192 v (inv_ne_zero hx))
  rw [← map_mul, mul_inv_cancel₀ hx, map_one, combinatorics_graph_eq_zero_lem_122.1, combinatorics_graph_eq_zero_lem_122.2] at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem combinatorics_graph_lt_lem_382 (t : K) : PolynomialRingsNs1906 H a ρ o (ι t) 0 := ⟨1, one_pos, fun σ _ _ _ => by simp [H.norm]⟩

include h in
theorem artin_galois_eq_zero_lem_276 {x : F} (hx : ∀ b σ, ConvexMeasureNs1540 c b σ → H.v b σ (x - 1) < 1) : PolynomialRingsNs1906 H a ρ o x 0 :=
  ⟨1, one_pos, fun σ s _ _ => by simp [combinatorics_graph_eq_lem_3950 _ (hx a σ s), combinatorics_graph_eq_lem_3950 _ (hx a ρ h)]⟩

include h in
theorem norm_le_lem_268 (α : K) : PolynomialRingsNs1906 H a ρ o (z - ι α)
    (if o then (if ‖α - a‖ ≤ ‖ρ‖ then -1 else 0) else if ‖α - a‖ < ‖ρ‖ then 1 else 0) := by
  have abelianHeightsDef_526 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  refine ⟨if α - a = 0 ∨ ‖α - a‖ = ‖ρ‖ then 1 else |Real.log ‖α - a‖ - Real.log ‖ρ‖|, ?_, fun σ s1 s2 witt_subspace_eq_lem_2272 => ?_⟩
  · split_ifs with h'
    · exact one_pos
    · push_neg at h'
      exact abs_pos.2 (sub_ne_zero.2 fun e => h'.2 (Real.log_injOn_pos (norm_pos_iff.2 h'.1) abelianHeightsDef_526 e))
  have s0 : 0 < ‖σ‖ := norm_pos_iff.2 s1.2.1
  beta_reduce
  rw [val_lt_lem_14 H s1, val_lt_lem_14 H h, H.norm, H.norm]
  cases o
  · have s2 : ‖σ‖ < ‖ρ‖ := by simpa using s2
    have l1 := Real.log_lt_log s0 s2
    rw [abs_of_neg (by linarith)] at witt_subspace_eq_lem_2272 ⊢
    rcases lt_trichotomy ‖α - a‖ ‖ρ‖ with t | t | t
    · have : ‖α - a‖ ≤ ‖σ‖ := not_lt.1 fun t' => by
        have sqrtNormIntegralDef := Real.log_lt_log s0 t'
        have core_arithmetic_le_lem_1308 := Real.log_lt_log (s0.trans t') t
        rw [if_neg (not_or.2 ⟨norm_pos_iff.1 (s0.trans t'), t.ne⟩), abs_of_neg (by linarith)] at witt_subspace_eq_lem_2272
        linarith
      simp [this, t, t.le]
    · simp [t, s2.not_ge]
    · simp [t.not_ge, (s2.trans t).not_ge, t.not_gt]
  · have s2 : ‖ρ‖ < ‖σ‖ := by simpa using s2
    have l1 := Real.log_lt_log abelianHeightsDef_526 s2
    rw [abs_of_pos (by linarith)] at witt_subspace_eq_lem_2272 ⊢
    by_cases t : ‖α - a‖ ≤ ‖ρ‖
    · simp [t, t.trans s2.le]
    · have t' := not_le.1 t
      have : ¬ ‖α - a‖ ≤ ‖σ‖ := fun t'' => by
        have sqrtNormIntegralDef := Real.log_le_log (abelianHeightsDef_526.trans t') t''
        have core_arithmetic_le_lem_1308 := Real.log_lt_log abelianHeightsDef_526 t'
        rw [if_neg (not_or.2 ⟨norm_pos_iff.1 (abelianHeightsDef_526.trans t'), t'.ne'⟩), abs_of_pos (by linarith)] at witt_subspace_eq_lem_2272
        linarith
      simp [t, this]

include h in
theorem combinatorics_graph_exists_lem_210 (g : F) (hg : g ≠ 0) : ∃ n, PolynomialRingsNs1906 H a ρ o g n := by
  refine propIndicator H h (fun g => ∃ n, PolynomialRingsNs1906 H a ρ o g n) (fun t _ => ⟨_, combinatorics_graph_lt_lem_382 H o t⟩) (fun α => ⟨_, norm_le_lem_268 H h o α⟩)
    (fun x hx => ⟨_, artin_galois_eq_zero_lem_276 H h o hx⟩) (fun x y hx hy ⟨_, h1⟩ ⟨_, h2⟩ => ⟨_, matrix_eq_lem_2122 H o hx hy h1 h2⟩) ?_ g hg
  rintro x hx ⟨n, ε, e, h1⟩
  refine ⟨-n, ε, e, fun σ s1 s2 witt_subspace_eq_lem_2272 => ?_⟩
  beta_reduce
  rw [(combinatorics_graph_eq_lem_3772 _ hx).1, (combinatorics_graph_eq_lem_3772 _ hx).1, h1 σ s1 s2 witt_subspace_eq_lem_2272]
  push_cast; ring

def convexMeasureDef_320 (g : F) : Γ := if hg : g = 0 then 0 else
  ((Multiplicative.ofAdd (toLex (matrixLinearDef_900 (H.v a ρ g), -(combinatorics_graph_exists_lem_210 H h o g hg).choose)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem combinatorics_graph_ne_zero_lem_176 {g : F} (hg : g ≠ 0) : convexMeasureDef_320 H h o g ≠ 0 ∧ matrixLinearDef_900 (convexMeasureDef_320 H h o g) = matrixLinearDef_900 (H.v a ρ g) ∧
    PolynomialRingsNs1906 H a ρ o g (IsPolynomialRingsIffPred48 (convexMeasureDef_320 H h o g)) ∧ ∀ n, PolynomialRingsNs1906 H a ρ o g n → IsPolynomialRingsIffPred48 (convexMeasureDef_320 H h o g) = n := by
  have s := (combinatorics_graph_exists_lem_210 H h o g hg).choose_spec
  rw [convexMeasureDef_320, dif_neg hg, combinatorics_graph_eq_lem_1266, combinatorics_graph_eq_lem_1500, neg_neg]
  refine ⟨WithZero.coe_ne_zero, rfl, s, fun n hn => ?_⟩
  obtain ⟨σ, -, t, e1, e2⟩ := (s.core_arithmetic_eq_lem_264 hn).core_arithmetic_exists_lem_24 h
  exact_mod_cast mul_right_cancel₀ t.ne' (sub_right_injective (e1.symm.trans e2))

theorem log_norm_abs_lt_lem {g k : F} (hlt : convexMeasureDef_320 H h o k < convexMeasureDef_320 H h o g) : PolynomialRingsNs1928 c a ρ o fun σ =>
    0 < |Real.log ‖σ‖ - Real.log ‖ρ‖| → H.v a σ k < H.v a σ g := by
  have hg : g ≠ 0 := fun e => by simp [e, convexMeasureDef_320] at hlt
  by_cases hk : k = 0
  · exact ⟨1, one_pos, fun σ _ _ _ _ => by rw [hk, map_zero]; exact zero_lt_iff.2 (combinatorics_graph_iff_lem_192 _ hg)⟩
  obtain ⟨matrixLinearDef_936, g1, g2, -⟩ := combinatorics_graph_ne_zero_lem_176 H h o hg
  obtain ⟨linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := combinatorics_graph_ne_zero_lem_176 H h o hk
  rw [← not_le, combinatorics_graph_iff_lem_286 matrixLinearDef_936 linear_recurrence_eq_lem_476, g1, linear_recurrence_eq_lem_486, not_or, not_lt, not_and, not_le] at hlt
  obtain ⟨ε, e, h3⟩ := g2.core_arithmetic_eq_lem_264 linear_recurrence_eq_lem_500
  set N : ℝ := (IsPolynomialRingsIffPred48 (convexMeasureDef_320 H h o g) : ℝ) - IsPolynomialRingsIffPred48 (convexMeasureDef_320 H h o k) with hN
  rcases hlt.1.lt_or_eq with t | t
  · refine ⟨min ε ((matrixLinearDef_900 (H.v a ρ g) - matrixLinearDef_900 (H.v a ρ k)) / (|N| + 1)), lt_min e (by
      have := sub_pos.2 t; positivity), fun σ s1 s2 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 => ?_⟩
    obtain ⟨e1, e2⟩ := h3 σ s1 s2 (witt_subspace_eq_lem_2272.trans_le (min_le_left _ _))
    have witt_subspace_le_lem_560 := (lt_div_iff₀ (by positivity)).1 (witt_subspace_eq_lem_2272.trans_le (min_le_right _ _))
    rw [abs_lt_lem_12 H hk hg, e1, e2]
    nlinarith [le_abs_self N]
  · refine ⟨ε, e, fun σ s1 s2 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 => ?_⟩
    obtain ⟨e1, e2⟩ := h3 σ s1 s2 witt_subspace_eq_lem_2272
    have : (IsPolynomialRingsIffPred48 (convexMeasureDef_320 H h o g) : ℝ) < IsPolynomialRingsIffPred48 (convexMeasureDef_320 H h o k) := by exact_mod_cast hlt.2 t.symm
    rw [abs_lt_lem_12 H hk hg, e1, e2, t]
    nlinarith

theorem combinatorics_graph_le_lem_2458 {x y k : F} (core_arithmetic_eq_lem_15176 : ∀ σ, ConvexMeasureNs1540 c a σ → H.v a σ k ≤ max (H.v a σ x) (H.v a σ y)) :
    convexMeasureDef_320 H h o k ≤ max (convexMeasureDef_320 H h o x) (convexMeasureDef_320 H h o y) := by
  by_contra hn
  rw [not_le, max_lt_iff] at hn
  obtain ⟨σ, s, t, e1, e2⟩ := ((log_norm_abs_lt_lem H h o hn.1).core_arithmetic_eq_lem_264 (log_norm_abs_lt_lem H h o hn.2)).core_arithmetic_exists_lem_24 h
  exact absurd (core_arithmetic_eq_lem_15176 σ s) (not_le.2 (max_lt (e1 t) (e2 t)))

def convexMeasureDef_860 : Valuation F Γ where
  toFun := convexMeasureDef_320 H h o
  map_zero' := dif_pos rfl
  map_one' := combinatorics_graph_lt_lem_360 (combinatorics_graph_ne_zero_lem_176 H h o one_ne_zero).1 (by rw [(combinatorics_graph_ne_zero_lem_176 H h o one_ne_zero).2.1, map_one, combinatorics_graph_eq_zero_lem_122.1])
    ((combinatorics_graph_ne_zero_lem_176 H h o one_ne_zero).2.2.2 0 (by simpa using combinatorics_graph_lt_lem_382 (a := a) (ρ := ρ) H o 1))
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx, convexMeasureDef_320]
    by_cases hy : y = 0
    · simp [hy, convexMeasureDef_320]
    obtain ⟨x0, x1, core_arithmetic_le_lem_5742, -⟩ := combinatorics_graph_ne_zero_lem_176 H h o hx
    obtain ⟨sumDef_200, core_arithmetic_le_lem_1694, y2, -⟩ := combinatorics_graph_ne_zero_lem_176 H h o hy
    obtain ⟨linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500⟩ := combinatorics_graph_ne_zero_lem_176 H h o (mul_ne_zero hx hy)
    rw [combinatorics_graph_eq_lem_3296 _ linear_recurrence_eq_lem_476, combinatorics_graph_eq_lem_3296 _ (mul_ne_zero x0 sumDef_200), (combinatorics_graph_eq_lem_5830 x0 sumDef_200).1, (combinatorics_graph_eq_lem_5830 x0 sumDef_200).2, linear_recurrence_eq_lem_486,
      linear_recurrence_eq_lem_500 _ (matrix_eq_lem_2122 H o hx hy core_arithmetic_le_lem_5742 y2), x1, core_arithmetic_le_lem_1694, map_mul, (combinatorics_graph_eq_lem_5830 (combinatorics_graph_iff_lem_192 _ hx) (combinatorics_graph_iff_lem_192 _ hy)).1]
  map_add_le_max' x y := combinatorics_graph_le_lem_2458 H h o fun σ _ => Valuation.map_add _ _ _

theorem combinatorics_graph_eq_lem_436 : ConvexMeasureNs14 p (convexMeasureDef_860 H h o) (H.δ a) := by
  refine ⟨fun x y => ?_, fun x y => ?_, ?_⟩
  · rw [mul_max, ← map_mul, ← map_mul]
    exact combinatorics_graph_le_lem_2458 H h o fun σ s => by rw [map_mul, map_mul, ← mul_max]; exact (H.ap a σ s).add x y
  · rw [← map_mul, ← map_mul, ← max_self (convexMeasureDef_860 H h o (_ * _))]
    exact combinatorics_graph_le_lem_2458 H h o fun σ s => by rw [max_self, map_mul, map_mul]; exact (H.ap a σ s).mul x y
  · rw [← map_mul, ← max_self (convexMeasureDef_860 H h o (_ * _))]
    exact combinatorics_graph_le_lem_2458 H h o fun σ s => by rw [max_self, map_mul]; exact (H.ap a σ s).prime
end Germ

end CombinatoricsGraphNs606

end Arithmetic2.ArtinGaloisNs304
