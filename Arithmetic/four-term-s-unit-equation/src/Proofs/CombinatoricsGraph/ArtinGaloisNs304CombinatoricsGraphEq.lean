import Proofs.CombinatoricsGraph.ArtinGaloisNs304GermCombinatoricsGraphEq

noncomputable section
namespace Arithmetic2.ArtinGaloisNs304
open Arithmetic2.CoreArithmeticNs2070 Classical
namespace CombinatoricsGraphNs606


theorem combinatorics_graph_eq_lem_6092 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  refine combinatorics_graph_lt_lem_360 ?_ (hu.1 _) (hu.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact hc


theorem combinatorics_graph_ne_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : CoreArithmeticNs228 D z c) {a : PadicAlgCl p} (ha : ArtinGaloisNs846 c a) (b : PadicAlgCl p) :
    H.u a (z - algebraMap (PadicAlgCl p) F b) ≠ 0 ∧
      IsPolynomialRingsIffPred48 (H.u a (z - algebraMap (PadicAlgCl p) F b)) = if b = a then 1 else 0 := by
  obtain ⟨matrix_linear_eq_lem_8968, h1⟩ := H.place a ha
  have coeff_ne_zero_of_val_lem : H.u a (z - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
    intro h0
    rw [h0, combinatorics_graph_iff_lem_156.2] at h1
    exact absurd h1 (by norm_num)
  by_cases hb : b = a
  · subst hb
    simp [coeff_ne_zero_of_val_lem, h1]
  · have hlt : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
      refine lt_of_le_of_ne ((combinatorics_graph_iff_lem_132 coeff_ne_zero_of_val_lem (matrix_linear_eq_lem_8968.1 _)).2 (by rw [h1]; norm_num)) ?_
      intro h
      rw [h, combinatorics_graph_eq_zero_lem_122.2] at h1
      exact absurd h1 (by norm_num)
    have hc : H.u a (algebraMap (PadicAlgCl p) F (a - b)) = 1 :=
      combinatorics_graph_eq_lem_6092 matrix_linear_eq_lem_8968 (sub_ne_zero.2 (Ne.symm hb))
    have e : z - algebraMap (PadicAlgCl p) F b =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - b) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact hlt), hc, if_neg hb]
    exact ⟨one_ne_zero, combinatorics_graph_eq_zero_lem_122.2⟩


section CoreArithmeticNs3722
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : MatrixLinearNs52 l D} {j : A.I}
  {a ρ : PadicAlgCl p} {o : Bool} {w : Valuation F Γ}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem CombinatoricsGraphNs12.val_eq_lem_8 {c σ : K} (h : CombinatoricsGraphNs12 c a ρ true) (h1 : ‖ρ‖ < ‖σ‖) (h2 : ‖σ‖ < 1) : ConvexMeasureNs1540 c a σ := by
  have s0 : 0 < ‖σ‖ := (norm_nonneg _).trans_lt h1
  refine ⟨h.1, norm_pos_iff.1 s0, h2, ?_⟩
  rcases h.1 with hi | rfl
  · exact hi.2.elim (fun e => lt_max_of_lt_right (by simpa [e] using s0)) lt_max_of_lt_left
  · have := h.2.2
    rw [if_pos rfl, norm_zero, max_eq_right (norm_nonneg _)] at this
    exact lt_max_of_lt_right (this.2.trans_lt h1)

theorem SchemesCurvesNs40.core_arithmetic_eq_lem_110 (hw : SchemesCurvesNs40 A j a ρ o w) (h0 : ρ ≠ 0) {g : F} (hg : g ≠ 0) {r x : ℝ} {n : ℤ} (abelianHeightsDef_526 : 0 < r)
    (hr : if o then ‖ρ‖ < r else r < ‖ρ‖)
    (core_arithmetic_eq_lem_15176 : ∀ τ : K, min r ‖ρ‖ < ‖τ‖ → ‖τ‖ < max r ‖ρ‖ → ConvexMeasureNs1540 (A.c j) a τ ∧ matrixLinearDef_900 ((A.H j).v a τ g) = x + n * Real.log ‖τ‖) :
    matrixLinearDef_900 (w g) = x + n * Real.log ‖ρ‖ ∧ IsPolynomialRingsIffPred48 (w g) = if o then -n else n := by
  obtain ⟨ε, e, hs⟩ := hw g hg
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h0
  have e1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 e
  cases o
  · have hr : r < ‖ρ‖ := by simpa using hr
    rw [min_eq_left hr.le, max_eq_right hr.le] at core_arithmetic_eq_lem_15176
    have q0 : 0 < ‖ρ‖ / Real.exp ε := by positivity
    have key : ∀ τ : K, max r (‖ρ‖ / Real.exp ε) < ‖τ‖ → ‖τ‖ < ‖ρ‖ →
        x + n * Real.log ‖τ‖ = matrixLinearDef_900 (w g) - IsPolynomialRingsIffPred48 (w g) * (Real.log ‖ρ‖ - Real.log ‖τ‖) := fun τ t1 t2 => by
      rw [max_lt_iff] at t1
      have l1 := Real.log_lt_log (abelianHeightsDef_526.trans t1.1) t2
      have sqrtNormIntegralDef := Real.log_lt_log q0 t1.2
      rw [Real.log_div p0.ne' (Real.exp_ne_zero _), Real.log_exp] at sqrtNormIntegralDef
      rw [← (core_arithmetic_eq_lem_15176 τ t1.1 t2).2, hs τ (core_arithmetic_eq_lem_15176 τ t1.1 t2).1 (by simpa using t2) (abs_lt.2 ⟨by linarith, by linarith⟩),
        abs_of_neg (by linarith), neg_sub]
    obtain ⟨τ, t1, t2⟩ := norm_lt_of_prime_lem_36 p _ _ (lt_max_of_lt_left abelianHeightsDef_526) (max_lt hr (div_lt_self p0 e1))
    have t0 := (lt_max_of_lt_left abelianHeightsDef_526).trans t1
    obtain ⟨τ', matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := norm_lt_of_prime_lem_36 p _ _ t0 t2
    have linear_recurrence_eq_lem_486 := key τ t1 t2
    have linear_recurrence_eq_lem_500 := key τ' (t1.trans matrix_linear_le_lem_2088) matrix_linear_lt_lem_352
    have core_arithmetic_le_lem_1308 := Real.log_lt_log t0 matrix_linear_le_lem_2088
    have : (IsPolynomialRingsIffPred48 (w g) : ℝ) = n := mul_right_cancel₀ (sub_pos.2 core_arithmetic_le_lem_1308).ne' (by linarith)
    exact ⟨by rw [this] at linear_recurrence_eq_lem_486; linarith, by simpa using this⟩
  · have hr : ‖ρ‖ < r := by simpa using hr
    rw [min_eq_right hr.le, max_eq_left hr.le] at core_arithmetic_eq_lem_15176
    have key : ∀ τ : K, ‖ρ‖ < ‖τ‖ → ‖τ‖ < min r (‖ρ‖ * Real.exp ε) →
        x + n * Real.log ‖τ‖ = matrixLinearDef_900 (w g) - IsPolynomialRingsIffPred48 (w g) * (Real.log ‖τ‖ - Real.log ‖ρ‖) := fun τ t1 t2 => by
      rw [lt_min_iff] at t2
      have l1 := Real.log_lt_log p0 t1
      have sqrtNormIntegralDef := Real.log_lt_log (p0.trans t1) t2.2
      rw [Real.log_mul p0.ne' (Real.exp_ne_zero _), Real.log_exp] at sqrtNormIntegralDef
      rw [← (core_arithmetic_eq_lem_15176 τ t1 t2.1).2, hs τ (core_arithmetic_eq_lem_15176 τ t1 t2.1).1 (by simpa using t1) (abs_lt.2 ⟨by linarith, by linarith⟩),
        abs_of_pos (by linarith)]
    obtain ⟨τ, t1, t2⟩ := norm_lt_of_prime_lem_36 p _ _ p0 (lt_min hr (lt_mul_of_one_lt_right p0 e1))
    obtain ⟨τ', matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := norm_lt_of_prime_lem_36 p _ _ p0 t1
    have linear_recurrence_eq_lem_486 := key τ t1 t2
    have linear_recurrence_eq_lem_500 := key τ' matrix_linear_le_lem_2088 (matrix_linear_lt_lem_352.trans t2)
    have core_arithmetic_le_lem_1308 := Real.log_lt_log (p0.trans matrix_linear_le_lem_2088) matrix_linear_lt_lem_352
    have : (IsPolynomialRingsIffPred48 (w g) : ℝ) = -n := mul_right_cancel₀ (sub_pos.2 core_arithmetic_le_lem_1308).ne' (by linarith)
    exact ⟨by rw [this] at linear_recurrence_eq_lem_486; linarith, by rw [if_pos rfl]; exact_mod_cast this⟩
end CoreArithmeticNs3722

theorem tensorLiouvilleDef_8 (n : ℤ) {x s t : ℝ} (hst : s < t) (h : n ≠ 0 → ∃ u, x + n * u = 0 ∧ (u ≤ s ∨ t ≤ u)) :
    (x + n * s < 0 ∨ (x + n * s = 0 ∧ 0 ≤ -n)) ↔ (x + n * t < 0 ∨ (x + n * t = 0 ∧ 0 ≤ n)) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨u, e, hu⟩ := h hn.ne
    have n0 : (n : ℝ) < 0 := by exact_mod_cast hn
    refine ⟨fun h' => Or.inl (by rcases h' with h' | ⟨h', -⟩ <;> nlinarith), fun h' => ?_⟩
    have h1 := h'.resolve_right fun h => absurd h.2 hn.not_ge
    have h2 : u ≤ s := hu.resolve_right fun h => by nlinarith
    exact (show x + n * s ≤ 0 by nlinarith).lt_or_eq.imp id fun e => ⟨e, by omega⟩
  · simp
  · obtain ⟨u, e, hu⟩ := h hn.ne'
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨fun h' => ?_, fun h' => Or.inl (by rcases h' with h' | ⟨h', -⟩ <;> nlinarith)⟩
    have h1 := h'.resolve_right fun h => absurd h.2 (by omega)
    have h2 : t ≤ u := hu.resolve_left fun h => by nlinarith
    exact (show x + n * t ≤ 0 by nlinarith).lt_or_eq.imp id fun e => ⟨e, hn.le⟩

section ConvexMeasureNs522
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem matrix_linear_exists_of_poly_lem (q : K × ℤ) : ∃ r : K, q.1 ≠ 0 → q.2 ≠ 0 → r ≠ 0 ∧ Real.log ‖q.1‖ + q.2 * Real.log ‖r‖ = 0 := by
  obtain ⟨k, n⟩ := q
  by_cases h : n = 0
  · exact ⟨0, fun _ h' => absurd h h'⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq k (Int.natAbs_pos.2 h)
  have e : Real.log ‖k‖ = (n.natAbs : ℤ) * Real.log ‖r‖ := by rw [← hr, norm_pow, Real.log_pow]; simp
  have abelianHeightsDef_526 : k ≠ 0 → r ≠ 0 := fun hk h0 => hk (by rw [← hr, h0, zero_pow (Int.natAbs_ne_zero.2 h)])
  rcases Int.natAbs_eq n with h' | h'
  · exact ⟨r⁻¹, fun hk _ => ⟨inv_ne_zero (abelianHeightsDef_526 hk), by rw [e, ← h', norm_inv, Real.log_inv]; ring⟩⟩
  · refine ⟨r, fun hk _ => ⟨abelianHeightsDef_526 hk, ?_⟩⟩
    rw [e, show (n.natAbs : ℤ) = -n by omega]; push_cast; ring

theorem IsPolynomialRingsLePred {R : Set K} (hR : R.Finite) {sumDef_200 : ℝ} (h : 0 < sumDef_200) : ∃ y > 0, y ≤ sumDef_200 ∧ ∀ r ∈ R, r ≠ 0 → y ≤ ‖r‖ := by
  induction R, hR using Set.Finite.induction_on with
  | empty => exact ⟨sumDef_200, h, le_rfl, by simp⟩
  | @insert r R _ _ ih =>
    obtain ⟨y, h1, h2, h3⟩ := ih
    by_cases abelianHeightsDef_526 : r = 0
    · exact ⟨y, h1, h2, fun s hs s0 => h3 s (hs.resolve_left (abelianHeightsDef_526 ▸ s0)) s0⟩
    · exact ⟨min y ‖r‖, lt_min h1 (norm_pos_iff.2 abelianHeightsDef_526), (min_le_left _ _).trans h2, fun s hs s0 =>
        hs.elim (fun e => e ▸ min_le_right _ _) fun hs => (min_le_left _ _).trans (h3 s hs s0)⟩

def PolynomialRingsNs922 {z : F} {c : K} (H : ComplexAnalyticNs64 l D z c) (a : K) (g : F) : Prop := ∃ (R : Set K) (S : Set (K × ℤ)), R.Finite ∧
  S.Finite ∧ ∀ x y : ℝ, (∀ r ∈ R, ¬ (x < ‖r‖ ∧ ‖r‖ < y)) → ∃ q ∈ S, q.1 ≠ 0 ∧
    (x = 0 → ArtinGaloisNs846 c a → IsPolynomialRingsIffPred48 (H.u a g) = q.2) ∧ ∀ τ, ConvexMeasureNs1540 c a τ → x < ‖τ‖ → ‖τ‖ < y →
      matrixLinearDef_900 (H.v a τ g) = Real.log ‖q.1‖ + q.2 * Real.log ‖τ‖

theorem tensorPower {z : F} {c : K} (H : ComplexAnalyticNs64 l D z c) {a ρ : K} (h : ConvexMeasureNs1540 c a ρ) (g : F) (hg : g ≠ 0) : PolynomialRingsNs922 H a g := by
  have m1 : ∀ t : K, t ≠ 0 → PolynomialRingsNs922 H a (ι t) := fun t ht => ⟨∅, {(t, 0)}, Set.finite_empty, Set.finite_singleton _,
    fun x y _ => ⟨_, rfl, ht, fun _ hi => (H.place a hi).1.2 t, fun τ _ _ _ => by simp [H.norm]⟩⟩
  have log_sum_prod_exists_lem : ∀ α : K, PolynomialRingsNs922 H a (z - ι α) := fun α => by
    refine ⟨{α - a}, {(1, 1), (α - a, 0)}, Set.finite_singleton _, Set.toFinite _, fun x y hr => ?_⟩
    by_cases hx : ‖α - a‖ ≤ max x 0
    · refine ⟨(1, 1), Or.inl rfl, one_ne_zero, fun e hi => ?_, fun τ s t _ => ?_⟩
      · obtain rfl : α = a := by simpa [e, sub_eq_zero] using hx
        exact (H.place α hi).2
      · rw [val_lt_lem_14 H s, if_pos (hx.trans (max_le t.le (norm_nonneg _))), H.norm]; simp
    · rw [not_le, max_lt_iff] at hx
      have h0 := norm_pos_iff.1 hx.2
      refine ⟨(α - a, 0), Or.inr rfl, h0, fun _ hi => ?_, fun τ s _ t => ?_⟩
      · rw [(combinatorics_graph_ne_zero_of_prime_lem_2 H.toCoreArithmeticNs228 hi α).2, if_neg (sub_ne_zero.1 h0)]
      · rw [val_lt_lem_14 H s, if_neg fun h' => hr _ rfl ⟨hx.1, h'.trans_lt t⟩, H.norm]; simp
  have val_fld_1812 : ∀ x y, x ≠ 0 → y ≠ 0 → PolynomialRingsNs922 H a x → PolynomialRingsNs922 H a y → PolynomialRingsNs922 H a (x * y) := by
    rintro f g linear_recurrence_eq_lem_96 matrixLinearDef_936 ⟨R, S, r1, s1, h1⟩ ⟨R', S', r2, s2, h2⟩
    refine ⟨R ∪ R', Set.image2 (fun q q' => (q.1 * q'.1, q.2 + q'.2)) S S', r1.union r2, s1.image2 _ s2,
      fun x y hr => ?_⟩
    obtain ⟨q, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := h1 x y fun r h => hr r (Or.inl h)
    obtain ⟨q', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := h2 x y fun r h => hr r (Or.inr h)
    refine ⟨_, Set.mem_image2_of_mem a1 mvpoly_poly_eq_lem_1986, mul_ne_zero a2 polynomial_rings_eq_lem_4406, fun e hi => ?_, fun τ s t t' => ?_⟩
    · rw [map_mul, (combinatorics_graph_eq_lem_5830 (combinatorics_graph_iff_lem_192 _ linear_recurrence_eq_lem_96) (combinatorics_graph_iff_lem_192 _ matrixLinearDef_936)).2, a3 e hi, polynomial_rings_eq_lem_3516 e hi]
    · rw [map_mul, (combinatorics_graph_eq_lem_5830 (combinatorics_graph_iff_lem_192 _ linear_recurrence_eq_lem_96) (combinatorics_graph_iff_lem_192 _ matrixLinearDef_936)).1, polynomial_rings_le_lem_1128 τ s t t', polynomial_rings_exists_lem_690 τ s t t', norm_mul,
        Real.log_mul (norm_ne_zero_iff.2 a2) (norm_ne_zero_iff.2 polynomial_rings_eq_lem_4406)]
      push_cast; ring
  have val_fld_5106 : ∀ x, x ≠ 0 → PolynomialRingsNs922 H a x → PolynomialRingsNs922 H a x⁻¹ := by
    rintro f linear_recurrence_eq_lem_96 ⟨R, S, r1, s1, h1⟩
    refine ⟨R, (fun q => (q.1⁻¹, -q.2)) '' S, r1, s1.image _, fun x y hr => ?_⟩
    obtain ⟨q, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := h1 x y hr
    refine ⟨_, Set.mem_image_of_mem _ a1, inv_ne_zero a2, fun e hi => ?_, fun τ s t t' => ?_⟩
    · rw [(combinatorics_graph_eq_lem_3772 _ linear_recurrence_eq_lem_96).2, a3 e hi]
    · rw [(combinatorics_graph_eq_lem_3772 _ linear_recurrence_eq_lem_96).1, polynomial_rings_le_lem_1128 τ s t t', norm_inv, Real.log_inv]
      push_cast; ring
  have ms : ∀ s : Multiset K, (s.map fun α => z - ι α).prod ≠ 0 ∧ PolynomialRingsNs922 H a (s.map fun α => z - ι α).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using m1 1 one_ne_zero
    | cons α s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact ⟨mul_ne_zero (mvpoly_poly_tot_deg_exists_lem_10 H h α) ih.1, val_fld_1812 _ _ (mvpoly_poly_tot_deg_exists_lem_10 H h α) ih.1 (log_sum_prod_exists_lem α) ih.2⟩
  have mp : ∀ P : Polynomial K, Polynomial.aeval z P ≠ 0 → PolynomialRingsNs922 H a (Polynomial.aeval z P) := fun P hP => by
    have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 fun e => hP (by simp [e])
    rw [poly_eq_lem_118]
    exact val_fld_1812 _ _ (by simpa using hl) (ms _).1 (m1 _ hl) (ms _).2
  obtain ⟨P, Q, h1, h2⟩ := H.split g hg
  have hx : g * Polynomial.aeval z Q / Polynomial.aeval z P ≠ 0 := fun e => by
    have := h1 a ρ h
    simp [e] at this
  have hP : Polynomial.aeval z P ≠ 0 := fun e => hx (by simp [e])
  have hQ : Polynomial.aeval z Q ≠ 0 := fun e => hx (by simp [e])
  have abelian_heights_eq_lem_2914 : PolynomialRingsNs922 H a (g * Polynomial.aeval z Q / Polynomial.aeval z P) := by
    refine ⟨∅, {(1, 0)}, Set.finite_empty, Set.finite_singleton _, fun x y _ =>
      ⟨_, rfl, one_ne_zero, fun _ hi => ?_, fun τ s _ _ => by rw [combinatorics_graph_eq_lem_3950 _ (h1 a τ s), combinatorics_graph_eq_zero_lem_122.1]; simp⟩⟩
    obtain ⟨t, ht, hu⟩ := h2 a hi
    have t0 : 1 + t ≠ 0 := fun e => by
      rw [eq_neg_of_add_eq_zero_right e] at ht; simp at ht
    have e1 := combinatorics_graph_eq_lem_6092 (H.place a hi).1 t0
    rw [sub_sub, ← map_one ι, ← map_add, ← e1] at hu
    rw [Valuation.map_eq_of_sub_lt _ hu, e1, combinatorics_graph_eq_zero_lem_122.2]
  have := val_fld_1812 _ _ (mul_ne_zero hx hP) (inv_ne_zero hQ) (val_fld_1812 _ _ hx hP abelian_heights_eq_lem_2914 (mp P hP)) (val_fld_5106 _ hQ (mp Q hQ))
  rwa [div_mul_cancel₀ _ hP, mul_inv_cancel_right₀ hQ] at this

theorem norm_ne_zero_lem_92 (A : MatrixLinearNs52 l D) (j : A.I) (a : K) (T : Set F) (hT : T.Finite) : ∃ R : Set K, R.Finite ∧
    ∀ σ w', CombinatoricsGraphNs12 (A.c j) a σ false → SchemesCurvesNs40 A j a σ false w' → (∀ ρ w, CombinatoricsGraphNs12 (A.c j) a ρ true → SchemesCurvesNs40 A j a ρ true w →
      ‖ρ‖ < ‖σ‖ → (∀ r ∈ R, ¬ (‖ρ‖ < ‖r‖ ∧ ‖r‖ < ‖σ‖)) → CoreArithmeticNs2200 T w w') ∧
    (ArtinGaloisNs846 (A.c j) a → (∀ r ∈ R, r ≠ 0 → ‖σ‖ ≤ ‖r‖) → A.IsCoreArithmeticExistsPred140 T (j, a) w') := by
  by_cases ha : ArtinGaloisNs846 (A.c j) a ∨ a = 0
  swap
  · exact ⟨∅, Set.finite_empty, fun σ w' d => absurd d.1 ha⟩
  obtain ⟨IsCoreArithmeticExistsPred468, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := norm_lt_of_prime_lem_36 p (max ‖A.c j‖ (1 / 2)) 1 (lt_max_of_lt_right one_half_pos)
    (max_lt (A.H j).thin one_half_lt_one)
  rw [max_lt_iff] at witt_subspace_eq_lem_336
  choose! R S hR hS hP using tensorPower (A.H j) (a := a)
    ⟨ha, norm_pos_iff.1 (one_half_pos.trans witt_subspace_eq_lem_336.2), core_arithmetic_exists_lem_182, lt_max_of_lt_right witt_subspace_eq_lem_336.1⟩
  choose IsMvpolyPolyCoeffNeZeroPred log_height_finrank_eq_zero_of_mvpoly_poly_lem using matrix_linear_exists_of_poly_lem (p := p)
  refine ⟨⋃ g ∈ T \ {0}, R g ∪ IsMvpolyPolyCoeffNeZeroPred '' S g, (hT.diff).biUnion fun g hg => (hR g hg.2).union ((hS g hg.2).image _),
    fun σ w' d s => ?_⟩
  have s0 : 0 < ‖σ‖ := norm_pos_iff.2 d.2.1
  have s1 : ‖σ‖ ≤ 1 := by have := d.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
  refine ⟨fun ρ w d' s' hlt hr => ?_, fun hi hr => ⟨hi, fun g hg => ?_⟩⟩
  · have abelianHeightsDef_526 : 0 < ‖ρ‖ := norm_pos_iff.2 d'.2.1
    have matrix_linear_eq_lem_6526 := Real.log_lt_log abelianHeightsDef_526 hlt
    refine ⟨Real.log ‖σ‖ - Real.log ‖ρ‖, sub_pos.2 matrix_linear_eq_lem_6526, fun g hg => ?_⟩
    by_cases matrixLinearDef_936 : g = 0
    · simp [matrixLinearDef_936, combinatorics_graph_iff_lem_156.1, combinatorics_graph_iff_lem_156.2]
    obtain ⟨q, a1, a2, -, polynomial_rings_le_lem_1128⟩ := hP g matrixLinearDef_936 ‖ρ‖ ‖σ‖ fun r h => hr r (Set.mem_biUnion (x := g) ⟨hg, matrixLinearDef_936⟩ (Or.inl h))
    have core_arithmetic_eq_lem_15176 : ∀ τ : K, ‖ρ‖ < ‖τ‖ → ‖τ‖ < ‖σ‖ → ConvexMeasureNs1540 (A.c j) a τ ∧ matrixLinearDef_900 ((A.H j).v a τ g) =
        Real.log ‖q.1‖ + q.2 * Real.log ‖τ‖ := fun τ t t' =>
      ⟨d'.val_eq_lem_8 t (t'.trans_le s1), polynomial_rings_le_lem_1128 τ (d'.val_eq_lem_8 t (t'.trans_le s1)) t t'⟩
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := s'.core_arithmetic_eq_lem_110 d'.2.1 matrixLinearDef_936 s0 hlt (by rwa [min_eq_right hlt.le, max_eq_left hlt.le])
    obtain ⟨c1, c2⟩ := s.core_arithmetic_eq_lem_110 d.2.1 matrixLinearDef_936 abelianHeightsDef_526 hlt (by rwa [min_eq_left hlt.le, max_eq_right hlt.le])
    rw [if_pos rfl] at polynomial_rings_eq_lem_4406
    rw [if_neg Bool.false_ne_true] at c2
    rw [combinatorics_graph_iff_lem_286 (combinatorics_graph_iff_lem_192 _ matrixLinearDef_936) one_ne_zero, combinatorics_graph_iff_lem_286 (combinatorics_graph_iff_lem_192 _ matrixLinearDef_936) one_ne_zero, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, c1, c2, combinatorics_graph_eq_zero_lem_122.1, combinatorics_graph_eq_zero_lem_122.2]
    refine ⟨(neg_neg _).symm, by push_cast; ring, tensorLiouvilleDef_8 _ matrix_linear_eq_lem_6526 fun n0 => ⟨_, (log_height_finrank_eq_zero_of_mvpoly_poly_lem q a2 n0).2, ?_⟩⟩
    have := hr _ (Set.mem_biUnion (x := g) ⟨hg, matrixLinearDef_936⟩ (Or.inr ⟨q, a1, rfl⟩))
    rw [not_and_or, not_lt, not_lt] at this
    exact this.imp (Real.log_le_log (norm_pos_iff.2 (log_height_finrank_eq_zero_of_mvpoly_poly_lem q a2 n0).1)) (Real.log_le_log s0)
  have pl := ((A.H j).place a hi).1
  by_cases matrixLinearDef_936 : g = 0
  · refine ⟨by simp [matrixLinearDef_936], by simp [matrixLinearDef_936], fun t t0 h => ?_⟩
    rw [matrixLinearDef_936, zero_sub, Valuation.map_neg, combinatorics_graph_eq_lem_6092 pl t0] at h
    exact absurd h (lt_irrefl _)
  have ad : ∀ τ : K, 0 < ‖τ‖ → ‖τ‖ < ‖σ‖ → ConvexMeasureNs1540 (A.c j) a τ := fun τ t t' => ⟨ha, norm_pos_iff.1 t, t'.trans_le s1,
    hi.2.elim (fun e => lt_max_of_lt_right (by simpa [e] using t)) lt_max_of_lt_left⟩
  have matrix_linear_exists_lem_470 : ∀ (f : F) (x : ℝ) (n : ℤ), f ≠ 0 → (∀ τ, ConvexMeasureNs1540 (A.c j) a τ → 0 < ‖τ‖ → ‖τ‖ < ‖σ‖ →
      matrixLinearDef_900 ((A.H j).v a τ f) = x + n * Real.log ‖τ‖) → matrixLinearDef_900 (w' f) = x + n * Real.log ‖σ‖ ∧ IsPolynomialRingsIffPred48 (w' f) = n :=
    fun f x n linear_recurrence_eq_lem_96 hf => s.core_arithmetic_eq_lem_110 d.2.1 linear_recurrence_eq_lem_96 (half_pos s0) (half_lt_self s0) fun τ t t' => by
      rw [max_eq_right (half_lt_self s0).le] at t'
      have t0 := (lt_min (half_pos s0) s0).trans t
      exact ⟨ad τ t0 t', hf τ (ad τ t0 t') t0 t'⟩
  obtain ⟨q, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := hP g matrixLinearDef_936 0 ‖σ‖ fun r h h' => absurd h'.2 (not_lt.2
    (hr r (Set.mem_biUnion (x := g) ⟨hg, matrixLinearDef_936⟩ (Or.inl h)) (norm_pos_iff.1 h'.1)))
  obtain ⟨c1, c2⟩ := matrix_linear_exists_lem_470 g _ _ matrixLinearDef_936 polynomial_rings_le_lem_1128
  refine ⟨c2.trans (a3 rfl hi).symm, fun h => ?_, fun t t0 h => ?_⟩
  · rw [combinatorics_graph_iff_lem_132 (combinatorics_graph_iff_lem_192 _ matrixLinearDef_936) (pl.1 g), a3 rfl hi]
    rw [combinatorics_graph_iff_lem_286 (combinatorics_graph_iff_lem_192 _ matrixLinearDef_936) one_ne_zero, c1, c2, combinatorics_graph_eq_zero_lem_122.1, combinatorics_graph_eq_zero_lem_122.2] at h
    refine h.elim (fun h => not_lt.1 fun n0 => ?_) (·.2)
    obtain ⟨e0, e⟩ := log_height_finrank_eq_zero_of_mvpoly_poly_lem q a2 n0.ne
    have := Real.log_le_log s0 (hr _ (Set.mem_biUnion (x := g) ⟨hg, matrixLinearDef_936⟩ (Or.inr ⟨q, a1, rfl⟩)) e0)
    have n1 : (q.2 : ℝ) < 0 := by exact_mod_cast n0
    nlinarith
  by_cases gt : g = ι t
  · rw [gt]
  have t1 : ι t ≠ 0 := (map_ne_zero _).2 t0
  have e1 := combinatorics_graph_eq_lem_6092 pl t0
  have n0 : q.2 = 0 := by
    rw [← a3 rfl hi, Valuation.map_eq_of_sub_lt _ (e1 ▸ h), e1, combinatorics_graph_eq_zero_lem_122.2]
  have linear_recurrence_eq_lem_96 : g / ι t - 1 ≠ 0 := sub_ne_zero.2 fun e => gt ((div_eq_one_iff_eq t1).1 e)
  obtain ⟨y, sumDef_200, core_arithmetic_le_lem_1694, y2⟩ := IsPolynomialRingsLePred ((hR _ linear_recurrence_eq_lem_96).union ((hS _ linear_recurrence_eq_lem_96).image IsMvpolyPolyCoeffNeZeroPred)) s0
  obtain ⟨q', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := hP _ linear_recurrence_eq_lem_96 0 y fun r h h' => absurd h'.2 (not_lt.2
    (y2 r (Or.inl h) (norm_pos_iff.1 h'.1)))
  have n1 : 0 < q'.2 := by
    have hu : (A.H j).u a (g / ι t - 1) < 1 := by rw [div_sub_one t1, map_div₀, e1, div_one]; exact h
    rw [← polynomial_rings_eq_lem_3516 rfl hi]
    exact lt_of_le_of_ne ((combinatorics_graph_iff_lem_132 (combinatorics_graph_iff_lem_192 _ linear_recurrence_eq_lem_96) (pl.1 _)).1 hu.le) fun e =>
      hu.ne (combinatorics_graph_lt_lem_360 (combinatorics_graph_iff_lem_192 _ linear_recurrence_eq_lem_96) (pl.1 _) e.symm)
  obtain ⟨τ, t2, matrix_linear_le_lem_2088⟩ := norm_lt_of_prime_lem_36 p _ _ (half_pos sumDef_200) (half_lt_self sumDef_200)
  have matrix_linear_lt_lem_352 := (half_pos sumDef_200).trans t2
  have matrix_linear_eq_lem_12402 := ad τ matrix_linear_lt_lem_352 (matrix_linear_le_lem_2088.trans_le core_arithmetic_le_lem_1694)
  obtain ⟨e0, e⟩ := log_height_finrank_eq_zero_of_mvpoly_poly_lem q' polynomial_rings_eq_lem_4406 n1.ne'
  have l1 := Real.log_lt_log matrix_linear_lt_lem_352 (matrix_linear_le_lem_2088.trans_le (y2 _ (Or.inr ⟨q', mvpoly_poly_eq_lem_1986, rfl⟩) e0))
  have polynomial_rings_not_lem_24 : (0 : ℝ) < q'.2 := by exact_mod_cast n1
  have v1 : (A.H j).v a τ (g / ι t) = 1 := combinatorics_graph_eq_lem_3950 _ (by
    rw [← map_one ((A.H j).v a τ), abs_lt_lem_12 _ linear_recurrence_eq_lem_96 one_ne_zero, map_one, combinatorics_graph_eq_zero_lem_122.1, polynomial_rings_exists_lem_690 τ matrix_linear_eq_lem_12402 matrix_linear_lt_lem_352 matrix_linear_le_lem_2088]; nlinarith)
  rw [map_div₀, div_eq_one_iff_eq (combinatorics_graph_iff_lem_192 _ t1)] at v1
  have x1 := polynomial_rings_le_lem_1128 τ matrix_linear_eq_lem_12402 matrix_linear_lt_lem_352 (matrix_linear_le_lem_2088.trans_le core_arithmetic_le_lem_1694)
  rw [v1, (A.H j).norm, n0] at x1
  obtain ⟨d1, d2⟩ := matrix_linear_exists_lem_470 (ι t) (Real.log ‖t‖) 0 t1 fun τ _ _ _ => by simp [(A.H j).norm]
  rw [combinatorics_graph_eq_lem_3296 _ (combinatorics_graph_iff_lem_192 w' matrixLinearDef_936), combinatorics_graph_eq_lem_3296 _ (combinatorics_graph_iff_lem_192 w' t1), c1, c2, d1, d2, n0, x1]
  simp
end ConvexMeasureNs522

end CombinatoricsGraphNs606

end Arithmetic2.ArtinGaloisNs304
