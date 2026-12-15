import Proofs.CoreArithmetic.ArtinGaloisNs304ConvexMeasureNs1206

noncomputable section
namespace Arithmetic2.ArtinGaloisNs304
open Arithmetic2.CoreArithmeticNs2070 Classical
namespace CombinatoricsGraphNs606

theorem norm_ne_zero_of_prime_lem (p : ℕ) [Fact p.Prime] (M : ℝ) (hM : M < 1) :
    ∃ x : PadicAlgCl p, x ≠ 0 ∧ M < ‖x‖ ∧ ‖x‖ < 1 := by
  obtain ⟨t, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hM' : max M 0 < 1 := max_lt hM one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one matrix_linear_exists_lem_1318 hM'
  have core_arithmetic_le_lem_1142 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [pow_zero] at hn
      linarith
    · exact h
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq t core_arithmetic_le_lem_1142
  have h_step_hyp_18182 : ‖y‖ ^ n = ‖t‖ := by rw [← norm_pow, hy]
  have h1 : max M 0 < ‖y‖ := lt_of_pow_lt_pow_left₀ n (norm_nonneg y) (h_step_hyp_18182 ▸ hn)
  have h2 : ‖y‖ < 1 := by
    by_contra h
    have := one_le_pow₀ (n := n) (not_lt.mp h)
    linarith
  exact ⟨y, norm_pos_iff.mp (lt_of_le_of_lt (le_max_right _ _) h1),
    lt_of_le_of_lt (le_max_left _ _) h1, h2⟩

theorem norm_ne_zero_of_prime_lem_8 (p : ℕ) [Fact p.Prime] (M : ℝ) (hM : M < 1) :
    ∃ x y : PadicAlgCl p, x ≠ 0 ∧ y ≠ 0 ∧ M < ‖x‖ ∧ ‖x‖ < ‖y‖ ∧ ‖y‖ < 1 := by
  obtain ⟨x, hx, h_step_hyp_480, hx1⟩ := norm_ne_zero_of_prime_lem p M hM
  obtain ⟨y, hy, hxy, hy1⟩ := norm_ne_zero_of_prime_lem p ‖x‖ hx1
  exact ⟨x, y, hx, hy, h_step_hyp_480, hxy, hy1⟩

theorem combinatorics_graph_prop_of_prime_norm_lem_8 {p : ℕ} [Fact p.Prime] {c x : PadicAlgCl p} (hx : x ≠ 0)
    (hcx : ‖c‖ < ‖x‖) (hx1 : ‖x‖ < 1) : ConvexMeasureNs1540 c 0 x :=
  ⟨Or.inr rfl, hx, hx1, by rw [norm_zero, max_eq_right (norm_nonneg _)]; exact hcx⟩

theorem combinatorics_graph_prop_of_prime_norm_lem_10 {p : ℕ} [Fact p.Prime] {c x : PadicAlgCl p} (hc : c ≠ 0) (hx : x ≠ 0)
    (hcx : ‖c‖ < ‖x‖) (hx1 : ‖x‖ < 1) : ConvexMeasureNs1540 c 0 (c / x) := by
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  refine ⟨Or.inr rfl, div_ne_zero hc hx, ?_, ?_⟩
  · rw [norm_div, div_lt_one hxp]
    exact hcx
  · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ hxp]
    exact mul_lt_of_lt_one_right hcp hx1

theorem combinatorics_graph_eq_lem_5716 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (matrixLinearDef_900 γ, -IsPolynomialRingsIffPred48 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem combinatorics_graph_iff_lem_522 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    γ ≤ δ ↔ matrixLinearDef_900 γ < matrixLinearDef_900 δ ∨ (matrixLinearDef_900 γ = matrixLinearDef_900 δ ∧ IsPolynomialRingsIffPred48 δ ≤ IsPolynomialRingsIffPred48 γ) := by
  rw [combinatorics_graph_eq_lem_5716 γ hγ, combinatorics_graph_eq_lem_5716 δ hδ, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [neg_le_neg_iff]
  rw [← combinatorics_graph_eq_lem_5716 γ hγ, ← combinatorics_graph_eq_lem_5716 δ hδ]

theorem combinatorics_graph_eq_of_prime_lem_106 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : ComplexAnalyticNs64 l D z c) (ρ : PadicAlgCl p) (h : ConvexMeasureNs1540 c 0 ρ) :
    H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have h1 := H.matrix_linear_dvd_of_ideal_prime_lem 0 ρ h Polynomial.X
  simp only [Polynomial.aeval_X, map_zero, sub_zero, Polynomial.support_X,
    Finset.sup_singleton, Polynomial.coeff_X_one, map_one, map_div₀] at h1
  have coeff_ne_zero_of_val_lem : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr h.2.1
  exact (div_eq_one_iff_eq coeff_ne_zero_of_val_lem).mp h1

theorem combinatorics_graph_ne_zero_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : ComplexAnalyticNs64 l D z c) (hs : H.IsArtinGaloisExistsPred454) :
    ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∀ ρ, ConvexMeasureNs1540 c 0 ρ →
      H.v 0 ρ (D z) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ (if c = 0 then 0 else 1))) := by
  obtain ⟨κ, hκ, hst⟩ := hs
  refine ⟨κ, hκ, fun ρ hρ => ?_⟩
  have h1 := hst 0 ρ hρ
  set q := algebraMap (PadicAlgCl p) F κ * (if c = 0 then 1 else z) with hq
  have h_le_hyp_120 : H.v 0 ρ q =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ (if c = 0 then 0 else 1))) := by
    rw [hq, map_mul (algebraMap (PadicAlgCl p) F), (H.v 0 ρ).map_mul, (H.v 0 ρ).map_mul]
    congr 1
    split_ifs
    · simp
    · rw [pow_one, combinatorics_graph_eq_of_prime_lem_106 H ρ hρ]
  have h2 : H.v 0 ρ (D z / q) = 1 := by
    have := Valuation.map_add_eq_of_lt_right (H.v 0 ρ) (x := D z / q - 1) (y := 1)
      (by rwa [map_one])
    rwa [sub_add_cancel, map_one] at this
  have polynomial_rings_eq_lem_1442 : H.v 0 ρ q ≠ 0 := by
    rw [h_le_hyp_120, Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr
      (mul_ne_zero hκ (pow_ne_zero _ hρ.2.1))
  rw [map_div₀, div_eq_one_iff_eq polynomial_rings_eq_lem_1442] at h2
  rw [h2, h_le_hyp_120]

theorem combinatorics_graph_eq_of_prime_lem_18 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : ComplexAnalyticNs64 l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g : F) (κ : PadicAlgCl p) (hκ : κ ≠ 0) (k : ℕ)
    (hg : ∀ ρ, ConvexMeasureNs1540 c 0 ρ → H.v 0 ρ g = H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ k))) :
    IsPolynomialRingsIffPred48 (w g) = if b then (k : ℤ) else -(k : ℤ) := by
  obtain ⟨hb, h_step_hyp_46676⟩ := hw
  have hlg : ∀ ρ, ConvexMeasureNs1540 c 0 ρ → matrixLinearDef_900 (H.v 0 ρ g) = Real.log ‖κ‖ + k * Real.log ‖ρ‖ := by
    intro ρ hρ
    rw [hg ρ hρ, H.norm, norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.mpr hκ)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ.2.1)), Real.log_pow]
  obtain ⟨x0, hx0, h_step_hyp_1800, h_ne_zero_hyp_1472⟩ := norm_ne_zero_of_prime_lem p ‖c‖ H.thin
  have hg0 : g ≠ 0 := by
    rintro rfl
    have := hg x0 (combinatorics_graph_prop_of_prime_norm_lem_8 hx0 h_step_hyp_1800 h_ne_zero_hyp_1472)
    rw [map_zero, eq_comm, Valuation.zero_iff] at this
    exact (mul_ne_zero hκ (pow_ne_zero _ hx0))
      ((map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mp this)
  obtain ⟨r, hr1, hr⟩ := h_step_hyp_46676 g hg0
  obtain ⟨x, y, hx, hy, h_step_hyp_480, hxy, hy1⟩ := norm_ne_zero_of_prime_lem_8 p (max r ‖c‖) (max_lt hr1 H.thin)
  have key : ∀ x : PadicAlgCl p, x ≠ 0 → max r ‖c‖ < ‖x‖ → ‖x‖ < 1 →
      matrixLinearDef_900 (w g) + (IsPolynomialRingsIffPred48 (w g) : ℝ) * Real.log ‖x‖ =
        Real.log ‖κ‖ + (if b then 0 else k * Real.log ‖c‖) +
          (((if b then (k : ℤ) else -(k : ℤ)) : ℤ) : ℝ) * Real.log ‖x‖ := by
    intro x hx h1 h2
    have hcx : ‖c‖ < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) h1
    have hrx : r < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) h1
    cases b
    · have hc := hb rfl
      have hadm := combinatorics_graph_prop_of_prime_norm_lem_10 hc hx hcx h2
      have e := hr (c / x) hadm
        (by simp only [Bool.false_eq_true, ite_false, div_div_cancel₀ hc]; exact hrx)
      simp only [Bool.false_eq_true, ite_false, div_div_cancel₀ hc] at e ⊢
      rw [← e, hlg _ hadm, norm_div,
        Real.log_div (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hx)]
      push_cast
      ring
    · have hadm := combinatorics_graph_prop_of_prime_norm_lem_8 hx hcx h2
      have e := hr x hadm (by simp only [ite_true]; exact hrx)
      simp only [ite_true] at e ⊢
      rw [← e, hlg _ hadm]
      simp
  have e1 := key x hx h_step_hyp_480 (hxy.trans hy1)
  have e2 := key y hy (h_step_hyp_480.trans hxy) hy1
  have diff_on_diff_exists_lem_8 : Real.log ‖x‖ < Real.log ‖y‖ := Real.log_lt_log (norm_pos_iff.mpr hx) hxy
  have h3 : ((IsPolynomialRingsIffPred48 (w g) : ℝ) - (((if b then (k : ℤ) else -(k : ℤ)) : ℤ) : ℝ)) *
      (Real.log ‖x‖ - Real.log ‖y‖) = 0 := by linear_combination e1 - e2
  rcases mul_eq_zero.mp h3 with h | h
  · exact_mod_cast sub_eq_zero.mp h
  · exact absurd (sub_eq_zero.mp h) diff_on_diff_exists_lem_8.ne

theorem combinatorics_graph_le_of_prime_lem_50 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : ComplexAnalyticNs64 l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g h : F) (hle : ∀ ρ, ConvexMeasureNs1540 c 0 ρ → H.v 0 ρ g ≤ H.v 0 ρ h) : w g ≤ w h := by
  obtain ⟨hb, h_step_hyp_46676⟩ := hw
  obtain ⟨x0, hx0, h_step_hyp_1800, h_ne_zero_hyp_1472⟩ := norm_ne_zero_of_prime_lem p ‖c‖ H.thin
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_le
  by_cases hh : h = 0
  · exfalso
    have := hle x0 (combinatorics_graph_prop_of_prime_norm_lem_8 hx0 h_step_hyp_1800 h_ne_zero_hyp_1472)
    rw [hh, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hg this
  obtain ⟨polynomial_rings_eq_lem_3886, h_step_hyp_47050, h_step_hyp_53530⟩ := h_step_hyp_46676 g hg
  obtain ⟨matrixLinearDef_284, h_step_hyp_13712, h_mvpoly_poly_hyp_12⟩ := h_step_hyp_46676 h hh
  have hM1 : max (max polynomial_rings_eq_lem_3886 matrixLinearDef_284) ‖c‖ < 1 := max_lt (max_lt h_step_hyp_47050 h_step_hyp_13712) H.thin
  have key : ∀ x : PadicAlgCl p, x ≠ 0 → max (max polynomial_rings_eq_lem_3886 matrixLinearDef_284) ‖c‖ < ‖x‖ → ‖x‖ < 1 →
      matrixLinearDef_900 (w g) + (IsPolynomialRingsIffPred48 (w g) : ℝ) * Real.log ‖x‖ ≤ matrixLinearDef_900 (w h) + (IsPolynomialRingsIffPred48 (w h) : ℝ) * Real.log ‖x‖ := by
    intro x hx h1 h2
    have hcx : ‖c‖ < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) h1
    have hgx : polynomial_rings_eq_lem_3886 < ‖x‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h1
    have hhx : matrixLinearDef_284 < ‖x‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h1
    obtain ⟨ρ, hρ, h_step_hyp_63056⟩ : ∃ ρ, ConvexMeasureNs1540 c 0 ρ ∧ (if b then ρ else c / ρ) = x := by
      cases b
      · refine ⟨c / x, combinatorics_graph_prop_of_prime_norm_lem_10 (hb rfl) hx hcx h2, ?_⟩
        simp only [Bool.false_eq_true, ite_false]
        exact div_div_cancel₀ (hb rfl)
      · exact ⟨x, combinatorics_graph_prop_of_prime_norm_lem_8 hx hcx h2, by simp⟩
    have eg := h_step_hyp_53530 ρ hρ (by rw [h_step_hyp_63056]; exact hgx)
    have artin_galois_eq_lem_8148 := h_mvpoly_poly_hyp_12 ρ hρ (by rw [h_step_hyp_63056]; exact hhx)
    rw [h_step_hyp_63056] at eg artin_galois_eq_lem_8148
    rw [← eg, ← artin_galois_eq_lem_8148]
    have h_step_hyp_11082 : H.v 0 ρ g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have h_step_hyp_46954 : H.v 0 ρ h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
    rcases (combinatorics_graph_iff_lem_522 _ _ h_step_hyp_11082 h_step_hyp_46954).mp (hle ρ hρ) with h3 | ⟨h3, _⟩
    · exact h3.le
    · exact h3.le
  have h_step_hyp_20044 : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h_step_hyp_18508 : w h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rw [combinatorics_graph_iff_lem_522 _ _ h_step_hyp_20044 h_step_hyp_18508]
  rcases lt_trichotomy (matrixLinearDef_900 (w g)) (matrixLinearDef_900 (w h)) with h3 | h3 | h3
  · exact Or.inl h3
  · refine Or.inr ⟨h3, ?_⟩
    by_contra h4
    obtain ⟨x, hx, h_step_hyp_480, hx1⟩ := norm_ne_zero_of_prime_lem p _ hM1
    have hs : Real.log ‖x‖ < 0 := Real.log_neg (norm_pos_iff.mpr hx) hx1
    have h5 := key x hx h_step_hyp_480 hx1
    have core_arithmetic_eq_lem_23628 : (0 : ℝ) < (IsPolynomialRingsIffPred48 (w h) : ℝ) - IsPolynomialRingsIffPred48 (w g) := by
      have : IsPolynomialRingsIffPred48 (w g) < IsPolynomialRingsIffPred48 (w h) := not_le.mp h4
      exact sub_pos.mpr (by exact_mod_cast this)
    have h7 := mul_neg_of_pos_of_neg core_arithmetic_eq_lem_23628 hs
    rw [sub_mul] at h7
    linarith
  · exfalso
    set d := matrixLinearDef_900 (w g) - matrixLinearDef_900 (w h) with hd
    set e := |(IsPolynomialRingsIffPred48 (w h) : ℝ) - IsPolynomialRingsIffPred48 (w g)| with he
    have core_arithmetic_exists_lem_828 : 0 < d := sub_pos.mpr h3
    have he0 : 0 ≤ e := abs_nonneg _
    have polynomial_rings_eq_lem_1442 : 0 < d / (e + 1) := div_pos core_arithmetic_exists_lem_828 (by linarith)
    have matrix_linear_eq_lem_5150 : Real.exp (-(d / (e + 1))) < 1 := 
      (Real.exp_lt_exp.mpr (show -(d / (e + 1)) < 0 by linarith)).trans_eq Real.exp_zero
    obtain ⟨x, hx, h_step_hyp_480, hx1⟩ := norm_ne_zero_of_prime_lem p _ (max_lt hM1 matrix_linear_eq_lem_5150)
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hs : Real.log ‖x‖ < 0 := Real.log_neg hxp hx1
    have hs1 : -(d / (e + 1)) < Real.log ‖x‖ :=
      (Real.lt_log_iff_exp_lt hxp).mpr (lt_of_le_of_lt (le_max_right _ _) h_step_hyp_480)
    have h5 := key x hx (lt_of_le_of_lt (le_max_left _ _) h_step_hyp_480) hx1
    have core_arithmetic_eq_lem_23628 : d ≤ ((IsPolynomialRingsIffPred48 (w h) : ℝ) - IsPolynomialRingsIffPred48 (w g)) * Real.log ‖x‖ := by
      rw [hd, sub_mul]
      linarith
    have h7 : ((IsPolynomialRingsIffPred48 (w h) : ℝ) - IsPolynomialRingsIffPred48 (w g)) * Real.log ‖x‖ ≤ e * -Real.log ‖x‖ := by
      rw [he, ← abs_of_neg hs, ← abs_mul]
      exact le_abs_self _
    have h_dvd_hyp_98 : e * -Real.log ‖x‖ ≤ e * (d / (e + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) he0
    have h_eq_hyp_32 : e * (d / (e + 1)) < d := by
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

theorem combinatorics_graph_eq_zero_of_prime_lem_16 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D)
    (i : A.I) (b : Bool) (w : Valuation F Γ) (hw : (A.H i).Germ b w) :
    A.ConvexMeasureNs108 (i, 0) w ∧ A.drop (i, 0) w ≤ if A.c i = 0 then 1 else 0 := by
  have hz := combinatorics_graph_eq_of_prime_lem_18 (A.H i) b w hw (A.z i) 1 one_ne_zero 1
    (fun ρ hρ => by rw [combinatorics_graph_eq_of_prime_lem_106 _ ρ hρ, one_mul, pow_one])
  obtain ⟨κ, hκ, h_le_hyp_5028⟩ := combinatorics_graph_ne_zero_of_prime_lem_4 (A.H i) (A.prop_fld_1790 i)
  have hDz := combinatorics_graph_eq_of_prime_lem_18 (A.H i) b w hw (D (A.z i)) κ hκ _ h_le_hyp_5028
  refine ⟨⟨Or.inr rfl, ?_, fun g h hle => combinatorics_graph_le_of_prime_lem_50 (A.H i) b w hw g h hle⟩, ?_⟩
  · simp only [map_zero, sub_zero]
    rw [hz]
    cases b
    · simp
    · simp
  · unfold MatrixLinearNs52.drop
    simp only [map_zero, sub_zero]
    rw [hz, hDz]
    by_cases hc : A.c i = 0
    · cases b
      · exact absurd hc (hw.1 rfl)
      · simp [hc]
    · cases b <;> simp [hc]

theorem combinatorics_graph_eq_lem_2430 (x : Γ) (hx : x ≠ 0) :
    x = ((Multiplicative.ofAdd (toLex (matrixLinearDef_900 x, -IsPolynomialRingsIffPred48 x)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  unfold matrixLinearDef_900 IsPolynomialRingsIffPred48
  rw [dif_neg hx, dif_neg hx, neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero hx]
  rfl

theorem combinatorics_graph_eq_lem_4822 (r : ℝ) (n : ℤ) :
    matrixLinearDef_900 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold matrixLinearDef_900
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem combinatorics_graph_eq_lem_784 (r : ℝ) (n : ℤ) :
    IsPolynomialRingsIffPred48 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem combinatorics_graph_eq_lem_6250 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  rw [combinatorics_graph_eq_lem_2430 x hx, combinatorics_graph_eq_lem_2430 y hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, combinatorics_graph_eq_lem_4822, combinatorics_graph_eq_lem_784]
  exact ⟨trivial, by ring⟩

theorem combinatorics_graph_iff_lem_134 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ matrixLinearDef_900 x < matrixLinearDef_900 y ∨ (matrixLinearDef_900 x = matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 y ≤ IsPolynomialRingsIffPred48 x) := by
  rw [combinatorics_graph_eq_lem_2430 x hx, combinatorics_graph_eq_lem_2430 y hy, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [combinatorics_graph_eq_lem_4822, combinatorics_graph_eq_lem_784, neg_le_neg_iff]

theorem combinatorics_graph_eq_zero_lem_412 : matrixLinearDef_900 1 = 0 ∧ IsPolynomialRingsIffPred48 1 = 0 := by
  have h : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, combinatorics_graph_eq_lem_4822, combinatorics_graph_eq_lem_784]
  simp

theorem combinatorics_graph_iff_lem_22 : matrixLinearDef_900 0 = 0 ∧ IsPolynomialRingsIffPred48 0 = 0 := by
  unfold matrixLinearDef_900 IsPolynomialRingsIffPred48
  simp

theorem combinatorics_graph_iff_lem_352 {x : Γ} (hx : x ≠ 0) (h0 : matrixLinearDef_900 x = 0) : x ≤ 1 ↔ 0 ≤ IsPolynomialRingsIffPred48 x := by
  rw [combinatorics_graph_iff_lem_134 hx one_ne_zero, combinatorics_graph_eq_zero_lem_412.1, combinatorics_graph_eq_zero_lem_412.2, h0]
  simp

theorem combinatorics_graph_ne_zero_lem_208 {x : Γ} (hx : x ≠ 0) (h0 : matrixLinearDef_900 x = 0) (h1 : IsPolynomialRingsIffPred48 x = 0) : x = 1 := by
  rw [combinatorics_graph_eq_lem_2430 x hx, h0, h1, neg_zero]
  rfl

theorem combinatorics_graph_eq_lem_1550 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  refine combinatorics_graph_ne_zero_lem_208 ?_ (hu.1 _) (hu.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact hc

theorem combinatorics_graph_eq_lem_4050 {F : Type} [Field F] (v : Valuation F Γ) {x : F} (h : v (x - 1) < 1) :
    v x = 1 := by
  have e : x = (x - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right v (by rw [map_one]; exact h), map_one]

theorem combinatorics_graph_ne_zero_lem_34 {F : Type} [Field F] (v : Valuation F Γ) (s : Multiset F)
    (hs : ∀ x ∈ s, v x ≠ 0) :
    v s.prod ≠ 0 ∧ matrixLinearDef_900 (v s.prod) = (s.map fun x => matrixLinearDef_900 (v x)).sum ∧
      IsPolynomialRingsIffPred48 (v s.prod) = (s.map fun x => IsPolynomialRingsIffPred48 (v x)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [combinatorics_graph_eq_zero_lem_412]
  | cons a s ih =>
    obtain ⟨h0, h1, h2⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    have ha := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.prod_cons, map_mul, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.sum_cons, (combinatorics_graph_eq_lem_6250 ha h0).1, (combinatorics_graph_eq_lem_6250 ha h0).2, h1, h2]
    exact ⟨mul_ne_zero ha h0, rfl, rfl⟩

theorem poly_eq_lem_74 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (z : F)
    (P : Polynomial K) : Polynomial.aeval z P =
      algebraMap K F P.leadingCoeff * (P.roots.map fun α => z - algebraMap K F α).prod := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun α _ => ?_
  simp

theorem combinatorics_graph_eq_lem_1898 {K : Type} [DecidableEq K] (s : Multiset K) (a : K) :
    (s.map fun α => if α = a then (1 : ℤ) else 0).sum = s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : b = a
    · subst h; simp; ring
    · simp [h, Ne.symm h]

theorem combinatorics_graph_ne_zero_of_prime_lem_12 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : CoreArithmeticNs228 D z c) {a : PadicAlgCl p} (ha : ArtinGaloisNs846 c a) (b : PadicAlgCl p) :
    H.u a (z - algebraMap (PadicAlgCl p) F b) ≠ 0 ∧
      IsPolynomialRingsIffPred48 (H.u a (z - algebraMap (PadicAlgCl p) F b)) = if b = a then 1 else 0 := by
  obtain ⟨matrix_linear_eq_lem_8968, h1⟩ := H.place a ha
  have coeff_ne_zero_of_val_lem : H.u a (z - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
    intro h0
    rw [h0, combinatorics_graph_iff_lem_22.2] at h1
    exact absurd h1 (by norm_num)
  by_cases hb : b = a
  · subst hb
    simp [coeff_ne_zero_of_val_lem, h1]
  · have hlt : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
      refine lt_of_le_of_ne ((combinatorics_graph_iff_lem_352 coeff_ne_zero_of_val_lem (matrix_linear_eq_lem_8968.1 _)).2 (by rw [h1]; norm_num)) ?_
      intro h
      rw [h, combinatorics_graph_eq_zero_lem_412.2] at h1
      exact absurd h1 (by norm_num)
    have hc : H.u a (algebraMap (PadicAlgCl p) F (a - b)) = 1 :=
      combinatorics_graph_eq_lem_1550 matrix_linear_eq_lem_8968 (sub_ne_zero.2 (Ne.symm hb))
    have e : z - algebraMap (PadicAlgCl p) F b =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - b) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact hlt), hc, if_neg hb]
    exact ⟨one_ne_zero, combinatorics_graph_eq_zero_lem_412.2⟩

theorem poly_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : CoreArithmeticNs228 D z c) {a : PadicAlgCl p} (ha : ArtinGaloisNs846 c a) (P : Polynomial (PadicAlgCl p))
    (hP : P ≠ 0) :
    H.u a (Polynomial.aeval z P) ≠ 0 ∧ IsPolynomialRingsIffPred48 (H.u a (Polynomial.aeval z P)) = P.roots.count a := by
  have matrix_linear_eq_lem_8968 := (H.place a ha).1
  have hl : H.u a (algebraMap (PadicAlgCl p) F P.leadingCoeff) = 1 :=
    combinatorics_graph_eq_lem_1550 matrix_linear_eq_lem_8968 (Polynomial.leadingCoeff_ne_zero.2 hP)
  obtain ⟨h0, -, h2⟩ := combinatorics_graph_ne_zero_lem_34 (H.u a)
    (P.roots.map fun α => z - algebraMap (PadicAlgCl p) F α) (by
      intro x hx
      obtain ⟨α, -, rfl⟩ := Multiset.mem_map.1 hx
      exact (combinatorics_graph_ne_zero_of_prime_lem_12 H ha α).1)
  rw [poly_eq_lem_74, map_mul, hl, one_mul]
  refine ⟨h0, ?_⟩
  rw [h2, Multiset.map_map, ← combinatorics_graph_eq_lem_1898]
  congr 1
  exact Multiset.map_congr rfl fun α _ => (combinatorics_graph_ne_zero_of_prime_lem_12 H ha α).2

theorem log_norm_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : CoreArithmeticNs228 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : t ≠ 0) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 ∧
      matrixLinearDef_900 (H.v a ρ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  refine ⟨?_, H.norm a ρ t⟩
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact ht

theorem combinatorics_graph_lt_of_prime_norm_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : CoreArithmeticNs228 D z c) (a ρ : PadicAlgCl p) {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact lt_of_le_of_ne zero_le' (log_norm_ne_zero_of_prime_lem H a ρ ht).1.symm
  rw [← not_le]
  intro hle
  rw [combinatorics_graph_iff_lem_134 (log_norm_ne_zero_of_prime_lem H a ρ ht).1 (log_norm_ne_zero_of_prime_lem H a ρ hs).1,
    (log_norm_ne_zero_of_prime_lem H a ρ ht).2, (log_norm_ne_zero_of_prime_lem H a ρ hs).2] at hle
  have := Real.log_lt_log (norm_pos_iff.2 hs) h
  rcases hle with hle | ⟨hle, -⟩ <;> linarith

theorem combinatorics_graph_eq_of_prime_lem_26 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : CoreArithmeticNs228 D z 0) {ρ : PadicAlgCl p} (hρ : ConvexMeasureNs1540 0 0 ρ) :
    H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have h := H.matrix_linear_dvd_of_ideal_prime_lem 0 ρ hρ Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_one, map_one, map_zero, sub_zero, map_div₀] at h
  have coeff_ne_zero_of_val_lem := (log_norm_ne_zero_of_prime_lem H 0 ρ hρ.2.1).1
  exact (div_eq_one_iff_eq coeff_ne_zero_of_val_lem).1 h

theorem norm_lt_of_prime_lem_28 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : CoreArithmeticNs228 D z 0) {ρ : PadicAlgCl p} (hρ : ConvexMeasureNs1540 0 0 ρ) (α : PadicAlgCl p) :
    (‖α‖ < ‖ρ‖ → H.v 0 ρ (z - algebraMap (PadicAlgCl p) F α) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ)) ∧
    (‖ρ‖ < ‖α‖ → H.v 0 ρ (z - algebraMap (PadicAlgCl p) F α) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F α)) := by
  have hz := combinatorics_graph_eq_of_prime_lem_26 H hρ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Valuation.map_sub_eq_of_lt_left _ (by rw [hz]; exact combinatorics_graph_lt_of_prime_norm_lem_4 H 0 ρ h), hz]
  · rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hz]; exact combinatorics_graph_lt_of_prime_norm_lem_4 H 0 ρ h)]

theorem log_card_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : CoreArithmeticNs228 D z 0) (s : Multiset (PadicAlgCl p)) :
    ∃ R : ℝ, R < 1 ∧ ∃ A : ℝ, ∀ ρ, ConvexMeasureNs1540 0 0 ρ → R < ‖ρ‖ →
      H.v 0 ρ (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod ≠ 0 ∧
      matrixLinearDef_900 (H.v 0 ρ (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod) =
        A + ((s.filter fun α => ‖α‖ < 1).card : ℝ) * Real.log ‖ρ‖ := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨0, by norm_num, 0, fun ρ _ _ => ?_⟩
    simp [combinatorics_graph_eq_zero_lem_412]
  | cons α s ih =>
    obtain ⟨R, hR, A, h⟩ := ih
    by_cases hα : ‖α‖ < 1
    · refine ⟨max R ‖α‖, max_lt hR hα, A, fun ρ hρ hr => ?_⟩
      obtain ⟨h0, h1⟩ := h ρ hρ (lt_of_le_of_lt (le_max_left _ _) hr)
      have hf := (norm_lt_of_prime_lem_28 H hρ α).1 (lt_of_le_of_lt (le_max_right _ _) hr)
      have hc := log_norm_ne_zero_of_prime_lem H 0 ρ hρ.2.1
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, hf,
        Multiset.filter_cons_of_pos (p := fun α : PadicAlgCl p => ‖α‖ < 1) s hα,
        Multiset.card_cons, (combinatorics_graph_eq_lem_6250 hc.1 h0).1, hc.2, h1]
      refine ⟨mul_ne_zero hc.1 h0, ?_⟩
      push_cast
      ring
    · refine ⟨R, hR, A + Real.log ‖α‖, fun ρ hρ hr => ?_⟩
      obtain ⟨h0, h1⟩ := h ρ hρ hr
      have hlt : ‖ρ‖ < ‖α‖ := lt_of_lt_of_le hρ.2.2.1 (not_lt.1 hα)
      have hα0 : α ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hlt; exact absurd hlt (not_lt.2 (norm_nonneg ρ))
      have hf := (norm_lt_of_prime_lem_28 H hρ α).2 hlt
      have hc := log_norm_ne_zero_of_prime_lem H 0 ρ hα0
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, hf,
        Multiset.filter_cons_of_neg (p := fun α : PadicAlgCl p => ‖α‖ < 1) s hα,
        (combinatorics_graph_eq_lem_6250 hc.1 h0).1, hc.2, h1]
      refine ⟨mul_ne_zero hc.1 h0, ?_⟩
      ring

theorem poly_log_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : CoreArithmeticNs228 D z 0) (P : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) :
    ∃ R : ℝ, R < 1 ∧ ∃ A : ℝ, ∀ ρ, ConvexMeasureNs1540 0 0 ρ → R < ‖ρ‖ →
      H.v 0 ρ (Polynomial.aeval z P) ≠ 0 ∧
      matrixLinearDef_900 (H.v 0 ρ (Polynomial.aeval z P)) =
        A + ((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) * Real.log ‖ρ‖ := by
  obtain ⟨R, hR, A, h⟩ := log_card_ne_zero_of_prime_lem H P.roots
  refine ⟨R, hR, Real.log ‖P.leadingCoeff‖ + A, fun ρ hρ hr => ?_⟩
  obtain ⟨h0, h1⟩ := h ρ hρ hr
  have hc := log_norm_ne_zero_of_prime_lem H 0 ρ (Polynomial.leadingCoeff_ne_zero.2 hP)
  rw [poly_eq_lem_74, map_mul, (combinatorics_graph_eq_lem_6250 hc.1 h0).1, hc.2, h1]
  exact ⟨mul_ne_zero hc.1 h0, by ring⟩

theorem norm_ne_zero_of_prime_lem_6 (p : ℕ) [Fact p.Prime] (R : ℝ) (hR : R < 1) :
    ∃ ρ σ : PadicAlgCl p, R < ‖ρ‖ ∧ ‖ρ‖ < ‖σ‖ ∧ ‖σ‖ < 1 ∧ ρ ≠ 0 := by
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hM : max R 0 < 1 := max_lt hR one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 hM
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos n)
  have h_mem_hyp_1690 : ‖ρ‖ ^ (n + 1) = ‖x‖ := by rw [← norm_pow, hρ]
  have h_lt_hyp_894 : ρ ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow (Nat.succ_ne_zero n)] at h_mem_hyp_1690; linarith
  have h_lt_hyp_184 : 0 < ‖ρ‖ := norm_pos_iff.2 h_lt_hyp_894
  have h_le_hyp_10326 : ‖ρ‖ < 1 := by
    by_contra h
    have : 1 ≤ ‖ρ‖ ^ (n + 1) := one_le_pow₀ (not_lt.1 h)
    linarith
  have h_le_hyp_13792 : max R 0 < ‖ρ‖ := by
    by_contra h
    have h1 : ‖ρ‖ ^ (n + 1) ≤ (max R 0) ^ (n + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 h) _
    have h2 : (max R 0) ^ (n + 1) ≤ (max R 0) ^ n :=
      pow_le_pow_of_le_one (le_max_right _ _) hM.le (Nat.le_succ n)
    linarith
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ρ (n := 2) (by norm_num)
  have h_le_hyp_528 : ‖σ‖ * ‖σ‖ = ‖ρ‖ := by rw [← norm_mul, ← pow_two, hσ]
  have h_lt_hyp_774 : 0 < ‖σ‖ := by
    rcases (norm_nonneg σ).lt_or_eq with h | h
    · exact h
    · rw [← h] at h_le_hyp_528; linarith
  have hσ1 : ‖σ‖ < 1 := by nlinarith
  refine ⟨ρ, σ, lt_of_le_of_lt (le_max_left _ _) h_le_hyp_13792, ?_, hσ1, h_lt_hyp_894⟩
  nlinarith

theorem combinatorics_graph_le_of_prime_lem_42 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : ComplexAnalyticNs64 l D z c)
    (hc : c = 0) (w : Valuation F Γ) (hw : H.Germ true w) (g : F)
    (hg : ∀ a, ArtinGaloisNs846 c a → H.u a g ≤ 1) : 0 ≤ IsPolynomialRingsIffPred48 (w g) := by
  subst hc
  by_cases matrixLinearDef_936 : g = 0
  · rw [matrixLinearDef_936, map_zero, combinatorics_graph_iff_lem_22.2]
  obtain ⟨P, Q, h1, h2⟩ := H.split g matrixLinearDef_936
  obtain ⟨r, hr1, hr⟩ := hw.2 g matrixLinearDef_936
  have hadm : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → ConvexMeasureNs1540 0 0 ρ := fun ρ h0 h1 =>
    ⟨Or.inr rfl, h0, h1, by rw [norm_zero, max_eq_right (norm_nonneg ρ)]; exact norm_pos_iff.2 h0⟩
  have core_arithmetic_eq_lem_15176 : ∀ ρ, ConvexMeasureNs1540 0 0 ρ → Polynomial.aeval z P ≠ 0 ∧ Polynomial.aeval z Q ≠ 0 ∧
      H.v 0 ρ g * H.v 0 ρ (Polynomial.aeval z Q) = H.v 0 ρ (Polynomial.aeval z P) := by
    intro ρ hρ
    have e1 := combinatorics_graph_eq_lem_4050 _ (h1 0 ρ hρ)
    have hP0 : Polynomial.aeval z P ≠ 0 := by
      intro h0; rw [h0, div_zero, map_zero] at e1; exact zero_ne_one e1
    have h_ne_zero_hyp_604 : Polynomial.aeval z Q ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_div, map_zero] at e1; exact zero_ne_one e1
    rw [map_div₀, map_mul, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hP0)] at e1
    exact ⟨hP0, h_ne_zero_hyp_604, e1⟩
  obtain ⟨IsCoreArithmeticExistsPred468, h_step_hyp_7516, -, h_step_hyp_6066, h_ne_hyp, h_ne_zero_hyp_2048⟩ := norm_ne_zero_of_prime_lem_6 p 0 one_pos
  obtain ⟨hPz, hQz, -⟩ := core_arithmetic_eq_lem_15176 IsCoreArithmeticExistsPred468 (hadm IsCoreArithmeticExistsPred468 h_ne_zero_hyp_2048 (h_step_hyp_6066.trans h_ne_hyp))
  have hP : P ≠ 0 := by rintro rfl; exact hPz (map_zero _)
  have hQ : Q ≠ 0 := by rintro rfl; exact hQz (map_zero _)
  have hu : ∀ a, ArtinGaloisNs846 0 a →
      IsPolynomialRingsIffPred48 (H.u a (Polynomial.aeval z Q)) ≤ IsPolynomialRingsIffPred48 (H.u a (Polynomial.aeval z P)) := by
    intro a ha
    obtain ⟨t, ht, ht'⟩ := h2 a ha
    have matrix_linear_eq_lem_8968 := (H.place a ha).1
    have h1t : (1 + t : PadicAlgCl p) ≠ 0 := by
      intro h0
      have : t = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one] at ht
      exact lt_irrefl _ ht
    have hc1 := combinatorics_graph_eq_lem_1550 matrix_linear_eq_lem_8968 h1t
    have e : g * Polynomial.aeval z Q / Polynomial.aeval z P =
        (g * Polynomial.aeval z Q / Polynomial.aeval z P - 1 - algebraMap (PadicAlgCl p) F t) +
          algebraMap (PadicAlgCl p) F (1 + t) := by
      rw [map_add, map_one]; ring
    have e1 : H.u a (g * Polynomial.aeval z Q / Polynomial.aeval z P) = 1 := by
      rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc1]; exact ht'), hc1]
    rw [map_div₀, map_mul, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hPz)] at e1
    have hg0 : H.u a g ≠ 0 := (Valuation.ne_zero_iff _).2 matrixLinearDef_936
    have h_ne_zero_hyp_604 := (poly_ne_zero_of_prime_lem H.toCoreArithmeticNs228 ha Q hQ).1
    have hs := (combinatorics_graph_eq_lem_6250 hg0 h_ne_zero_hyp_604).2
    rw [e1] at hs
    have h_eq_hyp_8004 := (combinatorics_graph_iff_lem_352 hg0 (matrix_linear_eq_lem_8968.1 g)).1 (hg a ha)
    linarith
  have hle : (Q.roots.filter fun α => ‖α‖ < 1) ≤ (P.roots.filter fun α => ‖α‖ < 1) := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with ha
    · have ha' : ArtinGaloisNs846 0 a := ⟨ha, Or.inl rfl⟩
      have := hu a ha'
      rw [(poly_ne_zero_of_prime_lem H.toCoreArithmeticNs228 ha' Q hQ).2, (poly_ne_zero_of_prime_lem H.toCoreArithmeticNs228 ha' P hP).2] at this
      exact_mod_cast this
    · exact le_rfl
  have hcard := Multiset.card_le_card hle
  obtain ⟨IsMatrixLinearExistsPred598, h_step_hyp_37434, AP, hP'⟩ := poly_log_ne_zero_of_prime_lem H.toCoreArithmeticNs228 P hP
  obtain ⟨SubmoduleMatrixStruct, val_fld_3994, mvpolyPolyDef_588, hQ'⟩ := poly_log_ne_zero_of_prime_lem H.toCoreArithmeticNs228 Q hQ
  have key : ∀ t : PadicAlgCl p, max r (max IsMatrixLinearExistsPred598 SubmoduleMatrixStruct) < ‖t‖ → ‖t‖ < 1 →
      t ≠ 0 → matrixLinearDef_900 (w g) + IsPolynomialRingsIffPred48 (w g) * Real.log ‖t‖ = AP - mvpolyPolyDef_588 +
        (((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) -
          ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ)) * Real.log ‖t‖ := by
    intro t ht core_arithmetic_eq_lem_1284 t0
    have hr' : r < ‖t‖ := lt_of_le_of_lt (le_max_left _ _) ht
    have h_norm_lt_hyp_40 : IsMatrixLinearExistsPred598 < ‖t‖ :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) ht
    have h_norm_lt_hyp_20 : SubmoduleMatrixStruct < ‖t‖ :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) ht
    have core_arithmetic_prop_lem_2528 := hadm t t0 core_arithmetic_eq_lem_1284
    obtain ⟨-, -, e⟩ := core_arithmetic_eq_lem_15176 t core_arithmetic_prop_lem_2528
    obtain ⟨hp0, hp1⟩ := hP' t core_arithmetic_prop_lem_2528 h_norm_lt_hyp_40
    obtain ⟨polynomial_rings_eq_lem_1442, polynomial_rings_eq_lem_774⟩ := hQ' t core_arithmetic_prop_lem_2528 h_norm_lt_hyp_20
    have hg0 : H.v 0 t g ≠ 0 := fun h0 => hp0 (by rw [← e, h0, zero_mul])
    have hm := (combinatorics_graph_eq_lem_6250 hg0 polynomial_rings_eq_lem_1442).1
    rw [e, hp1, polynomial_rings_eq_lem_774] at hm
    have h_step_hyp_46676 := hr t core_arithmetic_prop_lem_2528 (by rw [if_pos rfl]; exact hr')
    rw [if_pos rfl] at h_step_hyp_46676
    linarith
  obtain ⟨ρ, σ, hR, h_step_hyp_21528, hσ1, h_lt_hyp_894⟩ :=
    norm_ne_zero_of_prime_lem_6 p (max r (max IsMatrixLinearExistsPred598 SubmoduleMatrixStruct)) (max_lt hr1 (max_lt h_step_hyp_37434 val_fld_3994))
  have h_le_hyp_11494 : σ ≠ 0 := norm_pos_iff.1 ((norm_nonneg ρ).trans_lt h_step_hyp_21528)
  have h_eq_hyp_7390 := key ρ hR (h_step_hyp_21528.trans hσ1) h_lt_hyp_894
  have h_eq_hyp_8642 := key σ (hR.trans h_step_hyp_21528) hσ1 h_le_hyp_11494
  have diff_on_diff_exists_lem_8 : Real.log ‖ρ‖ < Real.log ‖σ‖ := Real.log_lt_log (norm_pos_iff.2 h_lt_hyp_894) h_step_hyp_21528
  have mvpoly_poly_tot_deg_le_lem_206 : ((IsPolynomialRingsIffPred48 (w g) : ℝ) - (((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) -
      ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ))) * (Real.log ‖σ‖ - Real.log ‖ρ‖) = 0 := by
    linear_combination h_eq_hyp_8642 - h_eq_hyp_7390
  rcases mul_eq_zero.1 mvpoly_poly_tot_deg_le_lem_206 with h | h
  · have hc' : ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ) ≤
        ((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) := by exact_mod_cast hcard
    have : (0 : ℝ) ≤ (IsPolynomialRingsIffPred48 (w g) : ℝ) := by linarith
    exact_mod_cast this
  · linarith

theorem combinatorics_graph_prop_of_prime_lem_16 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D)
    (base : Set F) (i : A.I) (hc : A.c i = 0)
    (hz : ∀ a, ArtinGaloisNs846 (A.c i) a → ∀ g ∈ base, IsPolynomialRingsIffPred48 ((A.H i).u a g) = 0) (w : Valuation F Γ)
    (hw : (A.H i).Germ true w) : A.IsFinrankNatDegLePred base (i, 0) w :=
  ⟨{a | ArtinGaloisNs846 (A.c i) a}, fun b hb => ⟨hb, fun g hg => hz b hb g hg⟩,
    fun g hg => combinatorics_graph_le_of_prime_lem_42 (A.H i) hc w hw g hg⟩

namespace CombinatoricsGraphNs222

open Polynomial

def IsPrimeCoeffNormNePred {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (k : ℕ) : Prop :=
  ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n < ‖P.coeff k‖ * r ^ k

def IsCoeffNormPrimeNeZeroPred {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (k : ℕ) : Prop :=
  P.coeff k ≠ 0 ∧ (∀ n, ‖P.coeff n‖ * r ^ n ≤ ‖P.coeff k‖ * r ^ k) ∧
    ∀ n, n < k → ‖P.coeff n‖ * r ^ n < ‖P.coeff k‖ * r ^ k

theorem combinatorics_graph_eq_lem_2768 {γ : Γ} (h : γ ≠ 0) (ho : IsPolynomialRingsIffPred48 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex (matrixLinearDef_900 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by
    simp only [IsPolynomialRingsIffPred48, dif_neg h, WithZero.unzero_coe] at ho
    omega
  simp only [matrixLinearDef_900, dif_neg h, WithZero.unzero_coe]
  congr 1
  rw [← h2]
  rfl

theorem combinatorics_graph_iff_lem_460 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : IsPolynomialRingsIffPred48 γ = 0) (h2 : IsPolynomialRingsIffPred48 δ = 0) :
    γ ≤ δ ↔ matrixLinearDef_900 γ ≤ matrixLinearDef_900 δ := by
  have e1 := combinatorics_graph_eq_lem_2768 hγ h1
  have e2 := combinatorics_graph_eq_lem_2768 hδ h2
  constructor
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff] at h
    simp only [ofLex_toLex] at h
    rcases h with h | h
    · exact h.le
    · exact h.1.le
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff]
    simp only [ofLex_toLex, le_refl, and_true]
    exact lt_or_eq_of_le h

theorem combinatorics_graph_iff_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} (S : CoreArithmeticNs212 p (PadicAlgCl p) F D) (d : S.Dir) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) : S.polynomial_rings_lt_lem_158 x ≤ S.polynomial_rings_lt_lem_158 y ↔ matrixLinearDef_900 (S.w d x) ≤ matrixLinearDef_900 (S.w d y) := by
  rw [combinatorics_graph_iff_lem_460 ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)
    (S.prop_fld_810 x) (S.prop_fld_810 y), ← S.size d x, ← S.size d y]

theorem deriv_coeff_eq_of_prime_lem {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (m : ℕ) :
    (X * derivative F - C e * F).coeff m = ((m : PadicAlgCl p) - e) * F.coeff m := by
  rcases m with _ | m
  · simp
  · rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
    push_cast
    ring

theorem deriv_eq_of_prime_lem_8 {p : ℕ} [Fact p.Prime] (F G : (PadicAlgCl p)[X])
    (e f : PadicAlgCl p) :
    X * derivative (F * G) - C (e + f) * (F * G) =
      (X * derivative F - C e * F) * G + F * (X * derivative G - C f * G) := by
  rw [derivative_mul, C_add]
  ring

theorem deriv_eq_of_prime_lem_16 {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (n : ℕ) :
    X * derivative (F ^ (n + 1)) - C (((n : PadicAlgCl p) + 1) * e) * F ^ (n + 1) =
      C ((n : PadicAlgCl p) + 1) * F ^ n * (X * derivative F - C e * F) := by
  rw [derivative_pow_succ, C_mul]
  ring

theorem deriv_eq_zero_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k j : ℕ) :
    X * derivative ((C c * X ^ k) ^ j) -
      C ((j : PadicAlgCl p) * k) * (C c * X ^ k) ^ j = 0 := by
  ext m
  rw [deriv_coeff_eq_of_prime_lem, mul_pow, ← C_pow, ← pow_mul, coeff_C_mul_X_pow, coeff_zero]
  split_ifs with h
  · subst h
    push_cast
    ring
  · ring

theorem combinatorics_graph_eq_of_prime_lem_70 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k M : ℕ) :
    (C c * X ^ k) ^ M = C (c ^ M) * X ^ (k * M) := by
  rw [mul_pow, ← C_pow, ← pow_mul]

theorem coeff_eq_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (T : (PadicAlgCl p)[X]) (a : PadicAlgCl p)
    (e m : ℕ) : (T * (C a * X ^ e)).coeff (m + e) = T.coeff m * a := by
  rw [← mul_assoc, coeff_mul_X_pow, coeff_mul_C]

theorem deriv_coeff_eq_zero_of_prime_lem {p : ℕ} [Fact p.Prime] (B : (PadicAlgCl p)[X]) (c : PadicAlgCl p)
    (k M j : ℕ) (hj : j < M) :
    (B ^ j * (X * derivative B - C (k : PadicAlgCl p) * B) *
      (C c * X ^ k) ^ (M - 1 - j)).coeff (k * M) = 0 := by
  have key := deriv_eq_of_prime_lem_8 (B ^ (j + 1)) ((C c * X ^ k) ^ (M - 1 - j))
    (((j : PadicAlgCl p) + 1) * k) (((M - 1 - j : ℕ) : PadicAlgCl p) * k)
  rw [deriv_eq_of_prime_lem_16, deriv_eq_zero_of_prime_lem_4, mul_zero, add_zero] at key
  have hsum : ((j : PadicAlgCl p) + 1) * k + ((M - 1 - j : ℕ) : PadicAlgCl p) * k =
      ((k * M : ℕ) : PadicAlgCl p) := by
    have h1 : (M - 1 - j : ℕ) + (j + 1) = M := by omega
    have h2 : ((M - 1 - j : ℕ) : PadicAlgCl p) + ((j : PadicAlgCl p) + 1) = (M : PadicAlgCl p) := by
      exact_mod_cast h1
    push_cast
    linear_combination (k : PadicAlgCl p) * h2
  rw [hsum] at key
  have h0 := congrArg (fun F => F.coeff (k * M)) key
  rw [deriv_coeff_eq_of_prime_lem, sub_self, zero_mul] at h0
  have e2 : C ((j : PadicAlgCl p) + 1) * B ^ j * (X * derivative B - C (k : PadicAlgCl p) * B) *
      (C c * X ^ k) ^ (M - 1 - j) = C ((j : PadicAlgCl p) + 1) * (B ^ j *
        (X * derivative B - C (k : PadicAlgCl p) * B) * (C c * X ^ k) ^ (M - 1 - j)) := by ring
  rw [e2, coeff_C_mul] at h0
  have coeff_ne_zero_of_val_lem : ((j : PadicAlgCl p) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  exact (mul_eq_zero.1 h0.symm).resolve_left coeff_ne_zero_of_val_lem

theorem coeff_eq_zero_of_deriv_prime_lem {p : ℕ} [Fact p.Prime] (B t G : (PadicAlgCl p)[X]) (c : PadicAlgCl p)
    (k M : ℕ) (ht : t = X * derivative B - C (k : PadicAlgCl p) * B)
    (hG : G = ∑ i ∈ Finset.range M, B ^ i * (C c * X ^ k) ^ (M - 1 - i)) :
    (-t * G).coeff (k * M) = 0 := by
  rw [hG, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h := deriv_coeff_eq_zero_of_prime_lem B c k M i (Finset.mem_range.1 hi)
  have e : -t * (B ^ i * (C c * X ^ k) ^ (M - 1 - i)) =
      -(B ^ i * (X * derivative B - C (k : PadicAlgCl p) * B) * (C c * X ^ k) ^ (M - 1 - i)) := by
    rw [ht]
    ring
  rw [e, coeff_neg, h, neg_zero]

theorem deriv_eq_of_prime_lem {p : ℕ} [Fact p.Prime] (P D B t G : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (M : ℕ) (hD : X * derivative D - C e * D = 0) (hB : B = D - P)
    (ht : t = X * derivative B - C e * B)
    (hG : G = ∑ i ∈ Finset.range M, B ^ i * D ^ (M - 1 - i)) :
    (X * derivative P - C e * P) * D ^ M = P * (-t * G) - t * B ^ M := by
  have hg := geom_sum₂_mul B D M
  rw [← hG] at hg
  have h_step_hyp_7972 : t = -(X * derivative P - C e * P) := by
    rw [ht, hB, derivative_sub]
    linear_combination hD
  rw [h_step_hyp_7972]
  linear_combination (X * derivative P - C e * P) * hg - ((X * derivative P - C e * P) * G) * hB

theorem norm_sum_le_of_prime_lem_18 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (m : ℝ) (hm : 0 ≤ m) (h : ∀ i ∈ s, ‖f i‖ ≤ m) :
    ‖∑ i ∈ s, f i‖ ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_sum_lt_of_prime_lem {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (m : ℝ) (hm : 0 < m) (h : ∀ i ∈ s, ‖f i‖ < m) :
    ‖∑ i ∈ s, f i‖ < m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem coeff_norm_le_of_prime_lem {p : ℕ} [Fact p.Prime] (F G : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ a)
    (hG : ∀ n, ‖G.coeff n‖ * r ^ n ≤ b) : ∀ n, ‖(F * G).coeff n‖ * r ^ n ≤ a * b := by
  intro n
  rw [coeff_mul, ← le_div_iff₀ (pow_pos hr n)]
  refine norm_sum_le_of_prime_lem_18 _ _ _ (div_nonneg (mul_nonneg ha hb) (pow_pos hr n).le) ?_
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [le_div_iff₀ (pow_pos hr n), norm_mul, ← hx, pow_add]
  calc ‖F.coeff x.1‖ * ‖G.coeff x.2‖ * (r ^ x.1 * r ^ x.2)
      = (‖F.coeff x.1‖ * r ^ x.1) * (‖G.coeff x.2‖ * r ^ x.2) := by ring
    _ ≤ a * b := mul_le_mul (hF _) (hG _) (by positivity) ha

theorem coeff_norm_le_of_prime_lem_12 {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (a : ℝ) (ha : 0 ≤ a) (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ a) (m : ℕ) :
    ∀ n, ‖(F ^ m).coeff n‖ * r ^ n ≤ a ^ m := by
  induction m with
  | zero =>
    intro n
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs with h
    · subst h
      simp
    · simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact coeff_norm_le_of_prime_lem _ _ r hr _ _ (pow_nonneg ha m) ha ih hF

theorem coeff_norm_le_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k : ℕ) (r : ℝ)
    (hr : 0 < r) : ∀ n, ‖(C c * X ^ k).coeff n‖ * r ^ n ≤ ‖c‖ * r ^ k := by
  intro n
  rw [coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    exact le_rfl
  · rw [norm_zero, zero_mul]
    positivity

theorem coeff_norm_exists_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r) :
    ∃ j, ∀ n, ‖F.coeff n‖ * r ^ n ≤ ‖F.coeff j‖ * r ^ j := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.range (F.natDegree + 1))
    (fun n => ‖F.coeff n‖ * r ^ n) ⟨0, by simp⟩
  refine ⟨j, fun n => ?_⟩
  by_cases hn : n < F.natDegree + 1
  · exact hj n (Finset.mem_range.2 hn)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
    positivity

theorem coeff_norm_le_of_prime_lem_10 {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : IsPrimeCoeffNormNePred P r k) :
    0 < ‖P.coeff k‖ * r ^ k ∧ ∀ n, ‖P.coeff n‖ * r ^ n ≤ ‖P.coeff k‖ * r ^ k := by
  refine ⟨lt_of_le_of_lt (by positivity) (hP (k + 1) (by omega)), fun n => ?_⟩
  rcases eq_or_ne n k with rfl | h
  · exact le_rfl
  · exact (hP n h).le

theorem coeff_norm_le_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (P F : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (k j : ℕ) (hP : IsPrimeCoeffNormNePred P r k)
    (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ ‖F.coeff j‖ * r ^ j) :
    (∀ n, ‖(P * F).coeff n‖ * r ^ n ≤ ‖(P * F).coeff (k + j)‖ * r ^ (k + j)) ∧
      ‖(P * F).coeff (k + j)‖ * r ^ (k + j) = (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
  obtain ⟨hπ, hle⟩ := coeff_norm_le_of_prime_lem_10 P r hr k hP
  have combinatoricsGraphDef_132 := coeff_norm_le_of_prime_lem P F r hr _ _ hπ.le (by positivity) hle hF
  have heq : ‖(P * F).coeff (k + j)‖ * r ^ (k + j) =
      (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
    rcases (show (0 : ℝ) ≤ ‖F.coeff j‖ * r ^ j by positivity).eq_or_lt with h0 | hμ
    · rw [← h0, mul_zero]
      exact le_antisymm (by simpa [← h0] using combinatoricsGraphDef_132 (k + j)) (by positivity)
    have hrk : 0 < r ^ (k + j) := pow_pos hr _
    have hmem : (k, j) ∈ Finset.HasAntidiagonal.antidiagonal (k + j) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have h_eq_hyp_1326 : ‖P.coeff k * F.coeff j‖ * r ^ (k + j) =
        (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
      rw [norm_mul, pow_add]
      ring
    have h_prod_mem_hyp_4 : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (k + j)).erase (k, j),
        P.coeff x.1 * F.coeff x.2‖ < ‖P.coeff k * F.coeff j‖ := by
      have hpos : 0 < ‖P.coeff k * F.coeff j‖ := by
        rw [← mul_lt_mul_iff_of_pos_right hrk, zero_mul, h_eq_hyp_1326]
        positivity
      refine norm_sum_lt_of_prime_lem _ _ _ hpos fun x hx => ?_
      obtain ⟨h_step_hyp_18298, hx⟩ := Finset.mem_erase.1 hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h1 : x.1 ≠ k := by
        intro h
        apply h_step_hyp_18298
        ext
        · exact h
        · simp only
          omega
      rw [← mul_lt_mul_iff_of_pos_right hrk, h_eq_hyp_1326, norm_mul, ← hx, pow_add]
      calc ‖P.coeff x.1‖ * ‖F.coeff x.2‖ * (r ^ x.1 * r ^ x.2)
          = (‖P.coeff x.1‖ * r ^ x.1) * (‖F.coeff x.2‖ * r ^ x.2) := by ring
        _ ≤ (‖P.coeff x.1‖ * r ^ x.1) * (‖F.coeff j‖ * r ^ j) :=
          mul_le_mul_of_nonneg_left (hF _) (by positivity)
        _ < (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) :=
          mul_lt_mul_of_pos_right (hP _ h1) hμ
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h_prod_mem_hyp_4.ne', max_eq_left h_prod_mem_hyp_4.le, h_eq_hyp_1326]
  exact ⟨fun n => heq ▸ combinatoricsGraphDef_132 n, heq⟩

theorem coeff_norm_ne_of_prime_lem {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : IsPrimeCoeffNormNePred P r k) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧
      ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k) := by
  have hπ := (coeff_norm_le_of_prime_lem_10 P r hr k hP).1
  by_cases hs : ((Finset.range (P.natDegree + 1)).erase k).Nonempty
  · obtain ⟨n0, core_arithmetic_le_lem_1142, hmax⟩ := Finset.exists_max_image _ (fun n => ‖P.coeff n‖ * r ^ n) hs
    have h_ne_hyp_252 : n0 ≠ k := Finset.ne_of_mem_erase core_arithmetic_le_lem_1142
    refine ⟨(‖P.coeff n0‖ * r ^ n0) / (‖P.coeff k‖ * r ^ k), by positivity,
      (div_lt_one hπ).2 (hP n0 h_ne_hyp_252), fun n hn => ?_⟩
    rw [div_mul_cancel₀ _ hπ.ne']
    by_cases hn' : n < P.natDegree + 1
    · exact hmax n (Finset.mem_erase.2 ⟨hn, Finset.mem_range.2 hn'⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
      positivity
  · refine ⟨0, le_refl _, one_pos, fun n hn => ?_⟩
    rw [zero_mul]
    by_cases hn' : n < P.natDegree + 1
    · exact absurd ⟨n, Finset.mem_erase.2 ⟨hn, Finset.mem_range.2 hn'⟩⟩ hs
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]

theorem deriv_coeff_le_of_prime_lem {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k)) :
    (∀ n, ‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k)) ∧
      ∀ n, ‖(X * derivative (C (P.coeff k) * X ^ k - P) -
        C (k : PadicAlgCl p) * (C (P.coeff k) * X ^ k - P)).coeff n‖ * r ^ n ≤
          δ * (‖P.coeff k‖ * r ^ k) := by
  have h1 : ∀ n, ‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n ≤
      δ * (‖P.coeff k‖ * r ^ k) := by
    intro n
    rw [coeff_sub, coeff_C_mul_X_pow]
    split_ifs with hn
    · subst hn
      rw [sub_self, norm_zero, zero_mul]
      positivity
    · rw [zero_sub, norm_neg]
      exact h n hn
  refine ⟨h1, fun n => ?_⟩
  rw [deriv_coeff_eq_of_prime_lem, norm_mul]
  have hn1 : ‖(n : PadicAlgCl p) - (k : PadicAlgCl p)‖ ≤ 1 := by
    have e : (n : PadicAlgCl p) - (k : PadicAlgCl p) = (((n : ℤ) - k : ℤ) : PadicAlgCl p) := by
      push_cast
      ring
    rw [e]
    exact IsUltrametricDist.norm_intCast_le_one _ _
  calc _ = ‖(n : PadicAlgCl p) - (k : PadicAlgCl p)‖ *
        (‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n) := by ring
    _ ≤ 1 * (‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n) := by gcongr
    _ ≤ _ := by
      rw [one_mul]
      exact h1 n

theorem deriv_coeff_exists_of_prime_lem {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k k' : ℕ) (hP : IsPrimeCoeffNormNePred P r k) (hQ : IsPrimeCoeffNormNePred Q r k') (τ : PadicAlgCl p) :
    ∃ n, ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ * (‖P.coeff k‖ * r ^ k) *
        (‖Q.coeff k'‖ * r ^ k') ≤
      ‖(X * derivative P * Q - X * derivative Q * P - C τ * P * Q).coeff n‖ * r ^ n := by
  obtain ⟨σ, hσ⟩ : ∃ σ : PadicAlgCl p, σ = (k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ :=
    ⟨_, rfl⟩
  rw [← hσ]
  rcases eq_or_ne σ 0 with h_le_hyp_11494 | h_le_hyp_11494
  · refine ⟨0, ?_⟩
    rw [h_le_hyp_11494, norm_zero, zero_mul, zero_mul]
    positivity
  have h_lt_hyp_774 : 0 < ‖σ‖ := norm_pos_iff.2 h_le_hyp_11494
  obtain ⟨h_ideal_norm_ideal_eq_hyp_4, h_step_hyp_46430⟩ := coeff_norm_le_of_prime_lem_10 P r hr k hP
  obtain ⟨h_mem_hyp_3928, h_le_hyp_14056⟩ := coeff_norm_le_of_prime_lem_10 Q r hr k' hQ
  obtain ⟨h_step_hyp_59176, hδ1, h_le_hyp_13390, hdP⟩ := coeff_norm_ne_of_prime_lem P r hr k hP
  obtain ⟨abelianHeightsDef_210, hδ2, h_step_hyp_32822, h_step_hyp_3190⟩ := coeff_norm_ne_of_prime_lem Q r hr k' hQ
  have h_lt_hyp_2064 : max h_step_hyp_59176 abelianHeightsDef_210 < 1 := max_lt h_le_hyp_13390 h_step_hyp_32822
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one h_lt_hyp_774 h_lt_hyp_2064
  have prop_fld_1244 : 0 ≤ max h_step_hyp_59176 abelianHeightsDef_210 := le_max_of_le_left hδ1
  obtain ⟨h_le_hyp_8214, htP⟩ := deriv_coeff_le_of_prime_lem P r hr k _ prop_fld_1244 fun n hn =>
    (hdP n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_ideal_norm_ideal_eq_hyp_4.le)
  obtain ⟨h_eq_hyp_9456, h_step_hyp_22374⟩ := deriv_coeff_le_of_prime_lem Q r hr k' _ prop_fld_1244 fun n hn =>
    (h_step_hyp_3190 n hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h_mem_hyp_3928.le)
  obtain ⟨δ, h_step_hyp_18116⟩ : ∃ x : ℝ, x = max h_step_hyp_59176 abelianHeightsDef_210 := ⟨_, rfl⟩
  rw [← h_step_hyp_18116] at hM prop_fld_1244 h_lt_hyp_2064 h_le_hyp_8214 htP h_eq_hyp_9456 h_step_hyp_22374
  obtain ⟨h_mem_hyp_1070, h_step_hyp_6736⟩ : ∃ x : ℝ, x = ‖P.coeff k‖ * r ^ k := ⟨_, rfl⟩
  rw [← h_step_hyp_6736] at h_ideal_norm_ideal_eq_hyp_4 h_step_hyp_46430 h_le_hyp_8214 htP ⊢
  obtain ⟨πQ, h_step_hyp_30422⟩ : ∃ x : ℝ, x = ‖Q.coeff k'‖ * r ^ k' := ⟨_, rfl⟩
  rw [← h_step_hyp_30422] at h_mem_hyp_3928 h_le_hyp_14056 h_eq_hyp_9456 h_step_hyp_22374 ⊢
  obtain ⟨MvpolyPolyStruct142, h_eq_hyp_7458⟩ : ∃ D, D = C (P.coeff k) * X ^ k := ⟨_, rfl⟩
  obtain ⟨PolynomialRingsStruct336, h_submodule_eq_hyp_14⟩ : ∃ D, D = C (Q.coeff k') * X ^ k' := ⟨_, rfl⟩
  rw [← h_eq_hyp_7458] at h_le_hyp_8214 htP
  rw [← h_submodule_eq_hyp_14] at h_eq_hyp_9456 h_step_hyp_22374
  obtain ⟨MatrixLinearNs1156, h_step_hyp_40716⟩ : ∃ B, B = MvpolyPolyStruct142 - P := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_41918, h_step_hyp_57196⟩ : ∃ B, B = PolynomialRingsStruct336 - Q := ⟨_, rfl⟩
  rw [← h_step_hyp_40716] at h_le_hyp_8214 htP
  rw [← h_step_hyp_57196] at h_eq_hyp_9456 h_step_hyp_22374
  obtain ⟨polynomial_rings_iff_lem_474, h_step_hyp_13518⟩ : ∃ t, t = X * derivative MatrixLinearNs1156 - C (k : PadicAlgCl p) * MatrixLinearNs1156 := ⟨_, rfl⟩
  obtain ⟨matrix_linear_mem_lem_514, h_step_hyp_24240⟩ : ∃ t, t = X * derivative h_step_hyp_41918 - C (k' : PadicAlgCl p) * h_step_hyp_41918 := ⟨_, rfl⟩
  rw [← h_step_hyp_13518] at htP
  rw [← h_step_hyp_24240] at h_step_hyp_22374
  obtain ⟨GP, h_eq_hyp_2758⟩ : ∃ G, G = ∑ i ∈ Finset.range M, MatrixLinearNs1156 ^ i * MvpolyPolyStruct142 ^ (M - 1 - i) := ⟨_, rfl⟩
  obtain ⟨PolynomialRingsNs2040, h_le_hyp_3070⟩ : ∃ G, G = ∑ i ∈ Finset.range M, h_step_hyp_41918 ^ i * PolynomialRingsStruct336 ^ (M - 1 - i) := ⟨_, rfl⟩
  have primeZmodDef_58 : X * derivative MvpolyPolyStruct142 - C (k : PadicAlgCl p) * MvpolyPolyStruct142 = 0 := by
    have h := deriv_eq_zero_of_prime_lem_4 (P.coeff k) k 1
    simp only [pow_one, Nat.cast_one, one_mul] at h
    rw [h_eq_hyp_7458]
    exact h
  have h_log_le_hyp_818 : X * derivative PolynomialRingsStruct336 - C (k' : PadicAlgCl p) * PolynomialRingsStruct336 = 0 := by
    have h := deriv_eq_zero_of_prime_lem_4 (Q.coeff k') k' 1
    simp only [pow_one, Nat.cast_one, one_mul] at h
    rw [h_submodule_eq_hyp_14]
    exact h
  have h_eq_hyp_8140 := deriv_eq_of_prime_lem P MvpolyPolyStruct142 MatrixLinearNs1156 polynomial_rings_iff_lem_474 GP (k : PadicAlgCl p) M primeZmodDef_58 h_step_hyp_40716 h_step_hyp_13518 h_eq_hyp_2758
  have h_eq_hyp_3368 := deriv_eq_of_prime_lem Q PolynomialRingsStruct336 h_step_hyp_41918 matrix_linear_mem_lem_514 PolynomialRingsNs2040 (k' : PadicAlgCl p) M h_log_le_hyp_818 h_step_hyp_57196 h_step_hyp_24240 h_le_hyp_3070
  have h_coeff_eq_zero_hyp_6 : (-polynomial_rings_iff_lem_474 * GP).coeff (k * M) = 0 :=
    coeff_eq_zero_of_deriv_prime_lem MatrixLinearNs1156 polynomial_rings_iff_lem_474 GP (P.coeff k) k M h_step_hyp_13518 (by rw [h_eq_hyp_2758, h_eq_hyp_7458])
  have h_coeff_eq_zero_hyp_2 : (-matrix_linear_mem_lem_514 * PolynomialRingsNs2040).coeff (k' * M) = 0 :=
    coeff_eq_zero_of_deriv_prime_lem h_step_hyp_41918 matrix_linear_mem_lem_514 PolynomialRingsNs2040 (Q.coeff k') k' M h_step_hyp_24240 (by rw [h_le_hyp_3070, h_submodule_eq_hyp_14])
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z, Z = (-polynomial_rings_iff_lem_474 * GP) * PolynomialRingsStruct336 ^ M - (-matrix_linear_mem_lem_514 * PolynomialRingsNs2040) * MvpolyPolyStruct142 ^ M +
      C σ * (MvpolyPolyStruct142 ^ M * PolynomialRingsStruct336 ^ M) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = -(Q * PolynomialRingsStruct336 ^ M * (polynomial_rings_iff_lem_474 * MatrixLinearNs1156 ^ M)) + P * MvpolyPolyStruct142 ^ M * (matrix_linear_mem_lem_514 * h_step_hyp_41918 ^ M) :=
    ⟨_, rfl⟩
  have hN : (X * derivative P * Q - X * derivative Q * P - C τ * P * Q) * (MvpolyPolyStruct142 ^ M * PolynomialRingsStruct336 ^ M) =
      P * (Q * Z) + E := by
    have h_step_hyp_63108 : C τ = C (k : PadicAlgCl p) - C (k' : PadicAlgCl p) - C σ := by
      rw [hσ, C_sub, C_sub]
      ring
    rw [IsConvexMeasureExistsPred82, hE, h_step_hyp_63108]
    linear_combination (Q * PolynomialRingsStruct336 ^ M) * h_eq_hyp_8140 - (P * MvpolyPolyStruct142 ^ M) * h_eq_hyp_3368
  have h_step_hyp_57554 : MvpolyPolyStruct142 ^ M = C (P.coeff k ^ M) * X ^ (k * M) := by
    rw [h_eq_hyp_7458, combinatorics_graph_eq_of_prime_lem_70]
  have h_step_hyp_47358 : PolynomialRingsStruct336 ^ M = C (Q.coeff k' ^ M) * X ^ (k' * M) := by
    rw [h_submodule_eq_hyp_14, combinatorics_graph_eq_of_prime_lem_70]
  have h_le_hyp_12500 : Z.coeff (k * M + k' * M) = σ * (P.coeff k ^ M * Q.coeff k' ^ M) := by
    have matrix_linear_eq_lem_9940 : C σ * (MvpolyPolyStruct142 ^ M * PolynomialRingsStruct336 ^ M) =
        C (σ * (P.coeff k ^ M * Q.coeff k' ^ M)) * X ^ (k * M + k' * M) := by
      rw [h_step_hyp_57554, h_step_hyp_47358, pow_add, C_mul, C_mul]
      ring
    rw [IsConvexMeasureExistsPred82, coeff_add, coeff_sub, matrix_linear_eq_lem_9940, coeff_C_mul_X_pow, if_pos rfl, h_step_hyp_47358,
      coeff_eq_of_prime_lem_6, h_coeff_eq_zero_hyp_6, zero_mul, h_step_hyp_57554, add_comm (k * M) (k' * M),
      coeff_eq_of_prime_lem_6, h_coeff_eq_zero_hyp_2, zero_mul, sub_zero, zero_add]
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := coeff_norm_exists_of_prime_lem_6 Z r hr
  have hμ : ‖σ‖ * (h_mem_hyp_1070 ^ M * πQ ^ M) ≤ ‖Z.coeff ideal_zmod_eventually_lem‖ * r ^ ideal_zmod_eventually_lem := by
    refine le_trans (le_of_eq ?_) (hj0 (k * M + k' * M))
    rw [h_le_hyp_12500, h_step_hyp_6736, h_step_hyp_30422, norm_mul, norm_mul, norm_pow, norm_pow, pow_add, pow_mul, pow_mul]
    ring
  have h_lt_hyp_2154 : 0 < h_mem_hyp_1070 ^ M * πQ ^ M := mul_pos (pow_pos h_ideal_norm_ideal_eq_hyp_4 M) (pow_pos h_mem_hyp_3928 M)
  have h_lt_hyp_1674 : 0 < ‖Z.coeff ideal_zmod_eventually_lem‖ * r ^ ideal_zmod_eventually_lem := lt_of_lt_of_le (mul_pos h_lt_hyp_774 h_lt_hyp_2154) hμ
  have h_eq_hyp_6798 := coeff_norm_le_of_prime_lem_2 Q Z r hr k' ideal_zmod_eventually_lem hQ hj0
  have h_eq_hyp_504 := coeff_norm_le_of_prime_lem_2 P (Q * Z) r hr k (k' + ideal_zmod_eventually_lem) hP h_eq_hyp_6798.1
  have h_eq_hyp_6070 : ‖(P * (Q * Z)).coeff (k + (k' + ideal_zmod_eventually_lem))‖ * r ^ (k + (k' + ideal_zmod_eventually_lem)) =
      h_mem_hyp_1070 * (πQ * (‖Z.coeff ideal_zmod_eventually_lem‖ * r ^ ideal_zmod_eventually_lem)) := by
    rw [h_eq_hyp_504.2, h_eq_hyp_6798.2, h_step_hyp_6736, h_step_hyp_30422]
  have h_norm_hyp_128 : ∀ n, ‖(MvpolyPolyStruct142 ^ M).coeff n‖ * r ^ n ≤ h_mem_hyp_1070 ^ M :=
    coeff_norm_le_of_prime_lem_12 MvpolyPolyStruct142 r hr _ h_ideal_norm_ideal_eq_hyp_4.le (by rw [h_eq_hyp_7458, h_step_hyp_6736]; exact coeff_norm_le_of_prime_lem_4 _ _ r hr) M
  have h_norm_hyp_108 : ∀ n, ‖(PolynomialRingsStruct336 ^ M).coeff n‖ * r ^ n ≤ πQ ^ M :=
    coeff_norm_le_of_prime_lem_12 PolynomialRingsStruct336 r hr _ h_mem_hyp_3928.le (by rw [h_submodule_eq_hyp_14, h_step_hyp_30422]; exact coeff_norm_le_of_prime_lem_4 _ _ r hr) M
  have hsP : 0 ≤ δ * h_mem_hyp_1070 := mul_nonneg prop_fld_1244 h_ideal_norm_ideal_eq_hyp_4.le
  have h_le_hyp_532 : 0 ≤ δ * πQ := mul_nonneg prop_fld_1244 h_mem_hyp_3928.le
  have h_eq_hyp_9396 := coeff_norm_le_of_prime_lem_12 MatrixLinearNs1156 r hr _ hsP h_le_hyp_8214 M
  have h_eq_hyp_644 := coeff_norm_le_of_prime_lem_12 h_step_hyp_41918 r hr _ h_le_hyp_532 h_eq_hyp_9456 M
  have h1 := coeff_norm_le_of_prime_lem _ _ r hr _ _ (mul_nonneg h_mem_hyp_3928.le (pow_nonneg h_mem_hyp_3928.le M))
    (mul_nonneg hsP (pow_nonneg hsP M))
    (coeff_norm_le_of_prime_lem Q (PolynomialRingsStruct336 ^ M) r hr _ _ h_mem_hyp_3928.le (pow_nonneg h_mem_hyp_3928.le M) h_le_hyp_14056 h_norm_hyp_108)
    (coeff_norm_le_of_prime_lem polynomial_rings_iff_lem_474 (MatrixLinearNs1156 ^ M) r hr _ _ hsP (pow_nonneg hsP M) htP h_eq_hyp_9396)
  have h2 := coeff_norm_le_of_prime_lem _ _ r hr _ _ (mul_nonneg h_ideal_norm_ideal_eq_hyp_4.le (pow_nonneg h_ideal_norm_ideal_eq_hyp_4.le M))
    (mul_nonneg h_le_hyp_532 (pow_nonneg h_le_hyp_532 M))
    (coeff_norm_le_of_prime_lem P (MvpolyPolyStruct142 ^ M) r hr _ _ h_ideal_norm_ideal_eq_hyp_4.le (pow_nonneg h_ideal_norm_ideal_eq_hyp_4.le M) h_step_hyp_46430 h_norm_hyp_128)
    (coeff_norm_le_of_prime_lem matrix_linear_mem_lem_514 (h_step_hyp_41918 ^ M) r hr _ _ h_le_hyp_532 (pow_nonneg h_le_hyp_532 M) h_step_hyp_22374 h_eq_hyp_644)
  have h_mem_hyp_680 : ∀ n, ‖E.coeff n‖ * r ^ n ≤ δ ^ (M + 1) * (h_mem_hyp_1070 * πQ) ^ (M + 1) := by
    intro n
    have e1 : πQ * πQ ^ M * (δ * h_mem_hyp_1070 * (δ * h_mem_hyp_1070) ^ M) = δ ^ (M + 1) * (h_mem_hyp_1070 * πQ) ^ (M + 1) := by
      ring
    have e2 : h_mem_hyp_1070 * h_mem_hyp_1070 ^ M * (δ * πQ * (δ * πQ) ^ M) = δ ^ (M + 1) * (h_mem_hyp_1070 * πQ) ^ (M + 1) := by
      ring
    have hr' := pow_pos hr n
    rw [hE, coeff_add, coeff_neg, ← le_div_iff₀ hr']
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
    · rw [norm_neg, le_div_iff₀ hr', ← e1]
      exact h1 n
    · rw [le_div_iff₀ hr', ← e2]
      exact h2 n
  have hpq : 0 < h_mem_hyp_1070 * πQ := mul_pos h_ideal_norm_ideal_eq_hyp_4 h_mem_hyp_3928
  have hgt : ‖E.coeff (k + (k' + ideal_zmod_eventually_lem))‖ * r ^ (k + (k' + ideal_zmod_eventually_lem)) <
      ‖(P * (Q * Z)).coeff (k + (k' + ideal_zmod_eventually_lem))‖ * r ^ (k + (k' + ideal_zmod_eventually_lem)) := by
    rw [h_eq_hyp_6070]
    calc ‖E.coeff (k + (k' + ideal_zmod_eventually_lem))‖ * r ^ (k + (k' + ideal_zmod_eventually_lem))
        ≤ δ ^ (M + 1) * (h_mem_hyp_1070 * πQ) ^ (M + 1) := h_mem_hyp_680 _
      _ ≤ δ ^ M * (h_mem_hyp_1070 * πQ) ^ (M + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one prop_fld_1244 h_lt_hyp_2064.le (Nat.le_succ M))
            (pow_pos hpq _).le
      _ < ‖σ‖ * (h_mem_hyp_1070 * πQ) ^ (M + 1) := mul_lt_mul_of_pos_right hM (pow_pos hpq _)
      _ = h_mem_hyp_1070 * (πQ * (‖σ‖ * (h_mem_hyp_1070 ^ M * πQ ^ M))) := by ring
      _ ≤ h_mem_hyp_1070 * (πQ * (‖Z.coeff ideal_zmod_eventually_lem‖ * r ^ ideal_zmod_eventually_lem)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ h_mem_hyp_3928.le) h_ideal_norm_ideal_eq_hyp_4.le
  have hlt : ‖E.coeff (k + (k' + ideal_zmod_eventually_lem))‖ < ‖(P * (Q * Z)).coeff (k + (k' + ideal_zmod_eventually_lem))‖ :=
    lt_of_mul_lt_mul_right hgt (pow_pos hr _).le
  have h_norm_hyp_160 : ‖((X * derivative P * Q - X * derivative Q * P - C τ * P * Q) *
      (MvpolyPolyStruct142 ^ M * PolynomialRingsStruct336 ^ M)).coeff (k + (k' + ideal_zmod_eventually_lem))‖ = ‖(P * (Q * Z)).coeff (k + (k' + ideal_zmod_eventually_lem))‖ := by
    rw [hN, coeff_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
      max_eq_left hlt.le]
  have h_eq_hyp_594 : MvpolyPolyStruct142 ^ M * PolynomialRingsStruct336 ^ M =
      C (P.coeff k ^ M * Q.coeff k' ^ M) * X ^ (k * M + k' * M) := by
    rw [h_step_hyp_57554, h_step_hyp_47358, pow_add, C_mul]
    ring
  rw [h_eq_hyp_594, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C] at h_norm_hyp_160
  split_ifs at h_norm_hyp_160 with hle
  · refine ⟨k + (k' + ideal_zmod_eventually_lem) - (k * M + k' * M), ?_⟩
    have ha : ‖P.coeff k ^ M * Q.coeff k' ^ M‖ * r ^ (k * M + k' * M) = h_mem_hyp_1070 ^ M * πQ ^ M := by
      rw [h_step_hyp_6736, h_step_hyp_30422, norm_mul, norm_pow, norm_pow, pow_add, pow_mul, pow_mul]
      ring
    have hsplit : r ^ (k + (k' + ideal_zmod_eventually_lem)) =
        r ^ (k + (k' + ideal_zmod_eventually_lem) - (k * M + k' * M)) * r ^ (k * M + k' * M) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    refine le_of_mul_le_mul_right ?_ h_lt_hyp_2154
    calc ‖σ‖ * h_mem_hyp_1070 * πQ * (h_mem_hyp_1070 ^ M * πQ ^ M) = h_mem_hyp_1070 * (πQ * (‖σ‖ * (h_mem_hyp_1070 ^ M * πQ ^ M))) := by ring
      _ ≤ h_mem_hyp_1070 * (πQ * (‖Z.coeff ideal_zmod_eventually_lem‖ * r ^ ideal_zmod_eventually_lem)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ h_mem_hyp_3928.le) h_ideal_norm_ideal_eq_hyp_4.le
      _ = ‖(P * (Q * Z)).coeff (k + (k' + ideal_zmod_eventually_lem))‖ * r ^ (k + (k' + ideal_zmod_eventually_lem)) := h_eq_hyp_6070.symm
      _ = _ := by
          rw [← h_norm_hyp_160, norm_mul, hsplit, ← ha]
          ring
  · exfalso
    rw [norm_zero] at h_norm_hyp_160
    have hpos : 0 < ‖(P * (Q * Z)).coeff (k + (k' + ideal_zmod_eventually_lem))‖ * r ^ (k + (k' + ideal_zmod_eventually_lem)) := by
      rw [h_eq_hyp_6070]
      exact mul_pos h_ideal_norm_ideal_eq_hyp_4 (mul_pos h_mem_hyp_3928 h_lt_hyp_1674)
    rw [← h_norm_hyp_160, zero_mul] at hpos
    exact lt_irrefl _ hpos

theorem combinatorics_graph_eventually_of_prime_lem {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : IsCoeffNormPrimeNeZeroPred P r k) : ∀ᶠ r' in nhdsWithin r (Set.Iio r),
      IsPrimeCoeffNormNePred P r' k := by
  obtain ⟨hk, hmax, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := hP
  have h_lt_hyp_660 : 0 < ‖P.coeff k‖ := norm_pos_iff.2 hk
  have h_step_hyp_62540 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' :=
    nhdsWithin_le_nhds (eventually_gt_nhds hr)
  have h1 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' ∧ r' < r :=
    h_step_hyp_62540.and self_mem_nhdsWithin
  have h2 : ∀ᶠ r' in nhdsWithin r (Set.Iio r),
      ∀ n ∈ Finset.range k, ‖P.coeff n‖ * r' ^ n < ‖P.coeff k‖ * r' ^ k := by
    rw [Filter.eventually_all_finset]
    intro n hn
    apply nhdsWithin_le_nhds
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
      (polynomial_rings_le_of_mvpoly_poly_lem_152 n (Finset.mem_range.1 hn))
  filter_upwards [h1, h2] with r' h1 h2 n hn
  obtain ⟨h0, hlt⟩ := h1
  rcases lt_trichotomy n k with h | h | h
  · exact h2 n (Finset.mem_range.2 h)
  · exact absurd h hn
  · have polynomial_rings_eq_lem_1442 : 0 < r' / r := div_pos h0 hr
    have polynomial_rings_eq_lem_774 : r' / r < 1 := (div_lt_one hr).2 hlt
    have e : ∀ m : ℕ, r' ^ m = r ^ m * (r' / r) ^ m := fun m => by
      rw [← mul_pow]
      congr 1
      field_simp
    have h_step_hyp_62604 : (r' / r) ^ n < (r' / r) ^ k := pow_lt_pow_right_of_lt_one₀ polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_774 h
    rw [e n, e k, ← mul_assoc, ← mul_assoc]
    calc ‖P.coeff n‖ * r ^ n * (r' / r) ^ n ≤ ‖P.coeff k‖ * r ^ k * (r' / r) ^ n :=
          mul_le_mul_of_nonneg_right (hmax n) (by positivity)
      _ < ‖P.coeff k‖ * r ^ k * (r' / r) ^ k := mul_lt_mul_of_pos_left h_step_hyp_62604 (by positivity)

theorem deriv_coeff_exists_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k k' : ℕ) (hP : IsCoeffNormPrimeNeZeroPred P r k) (hQ : IsCoeffNormPrimeNeZeroPred Q r k') (τ : PadicAlgCl p) :
    ∃ n, ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ * (‖P.coeff k‖ * r ^ k) *
        (‖Q.coeff k'‖ * r ^ k') ≤
      ‖(X * derivative P * Q - X * derivative Q * P - C τ * P * Q).coeff n‖ * r ^ n := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  generalize hN : X * derivative P * Q - X * derivative Q * P - C τ * P * Q = N at hcon
  have primeZmodDef_58 : 0 < ‖P.coeff k‖ := norm_pos_iff.2 hP.1
  have h_log_le_hyp_818 : 0 < ‖Q.coeff k'‖ := norm_pos_iff.2 hQ.1
  have hpos := lt_of_le_of_lt (by positivity) (hcon 0)
  have hc : 0 < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ := by
    rcases (norm_nonneg ((k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ)).lt_or_eq with h | h
    · exact h
    · rw [← h] at hpos
      simp at hpos
  have h1 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' :=
    nhdsWithin_le_nhds (eventually_gt_nhds hr)
  have h2 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), ∀ n ∈ Finset.range (N.natDegree + 1),
      ‖N.coeff n‖ * r' ^ n < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ *
        (‖P.coeff k‖ * r' ^ k) * (‖Q.coeff k'‖ * r' ^ k') := by
    rw [Filter.eventually_all_finset]
    intro n _
    apply nhdsWithin_le_nhds
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (hcon n)
  obtain ⟨r', h0, h2, core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩ :=
    (h1.and (h2.and ((combinatorics_graph_eventually_of_prime_lem P r hr k hP).and
      (combinatorics_graph_eventually_of_prime_lem Q r hr k' hQ)))).exists
  obtain ⟨n, hn⟩ := deriv_coeff_exists_of_prime_lem P Q r' h0 k k' core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62 τ
  rw [hN] at hn
  by_cases hnd : n ≤ N.natDegree
  · exact absurd hn (not_le.2 (h2 n (Finset.mem_range.2 (by omega))))
  · rw [coeff_eq_zero_of_natDegree_lt (p := N) (by omega), norm_zero, zero_mul] at hn
    have : 0 < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ *
        (‖P.coeff k‖ * r' ^ k) * (‖Q.coeff k'‖ * r' ^ k') := by positivity
    linarith

theorem combinatorics_graph_exists_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (hP : P ≠ 0)
    {r : ℝ} (hr : 0 < r) : ∃ k, IsCoeffNormPrimeNeZeroPred P r k := by
  obtain ⟨n0, core_arithmetic_le_lem_1142, hmax⟩ := P.support.exists_max_image (fun n => ‖P.coeff n‖ * r ^ n)
    (Polynomial.nonempty_support_iff.2 hP)
  have hpos : 0 < ‖P.coeff n0‖ * r ^ n0 :=
    mul_pos (norm_pos_iff.2 (Polynomial.mem_support_iff.1 core_arithmetic_le_lem_1142)) (pow_pos hr _)
  have core_arithmetic_eq_lem_7230 : ∀ m, ‖P.coeff m‖ * r ^ m ≤ ‖P.coeff n0‖ * r ^ n0 := by
    intro m
    by_cases hm : P.coeff m = 0
    · rw [hm, norm_zero, zero_mul]
      exact hpos.le
    · exact hmax m (Polynomial.mem_support_iff.2 hm)
  have hex : ∃ n, ∀ m, ‖P.coeff m‖ * r ^ m ≤ ‖P.coeff n‖ * r ^ n := ⟨n0, core_arithmetic_eq_lem_7230⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun n hn => ?_⟩
  · intro h0
    have h1 := Nat.find_spec hex n0
    rw [h0, norm_zero, zero_mul] at h1
    exact absurd h1 (not_le.2 hpos)
  · by_contra hlt
    push_neg at hlt
    exact absurd (Nat.find_min' hex fun m => (Nat.find_spec hex m).trans hlt) (not_le.2 hn)

theorem combinatorics_graph_eq_of_prime_lem_96 {p : ℕ} [Fact p.Prime] {P : (PadicAlgCl p)[X]} {r : ℝ} {a b : ℕ}
    (ha : IsCoeffNormPrimeNeZeroPred P r a) (hb : IsCoeffNormPrimeNeZeroPred P r b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (hb.2.2 a h) (not_lt.2 (ha.2.1 b))
  · exact h
  · exact absurd (ha.2.2 b h) (not_lt.2 (hb.2.1 a))

theorem combinatorics_graph_prop_of_prime_lem_26 {p : ℕ} [Fact p.Prime] {P : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {k : ℕ} (h : IsPrimeCoeffNormNePred P r k) : IsCoeffNormPrimeNeZeroPred P r k := by
  have hpos : 0 < ‖P.coeff k‖ * r ^ k :=
    lt_of_le_of_lt (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)) (h (k + 1) (by omega))
  refine ⟨fun h0 => ?_, fun n => ?_, fun n hn => h n (by omega)⟩
  · rw [h0, norm_zero, zero_mul] at hpos
    exact lt_irrefl _ hpos
  · rcases eq_or_ne n k with rfl | hn
    · exact le_rfl
    · exact (h n hn).le

theorem norm_sum_lt_of_prime_lem_16 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) (h : ∀ x ∈ s, ‖f x‖ * t < c) :
    ‖∑ x ∈ s, f x‖ * t < c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  · obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle ht) (h x hx)

theorem norm_sum_le_of_prime_lem_10 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (h : ∀ x ∈ s, ‖f x‖ * t ≤ c) :
    ‖∑ x ∈ s, f x‖ * t ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  · obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact le_trans (mul_le_mul_of_nonneg_right hle ht) (h x hx)

theorem coeff_norm_eq_of_prime_lem {p : ℕ} [Fact p.Prime] (A B : (PadicAlgCl p)[X]) (r : ℝ) (n : ℕ)
    (x : ℕ × ℕ) (hx : x ∈ Finset.HasAntidiagonal.antidiagonal n) :
    ‖A.coeff x.1 * B.coeff x.2‖ * r ^ n =
      (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2) := by
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, norm_mul, pow_add]
  ring

theorem coeff_norm_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {A B : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {a b : ℕ} (hA : IsCoeffNormPrimeNeZeroPred A r a) (hB : IsCoeffNormPrimeNeZeroPred B r b) :
    IsCoeffNormPrimeNeZeroPred (A * B) r (a + b) ∧
      ‖(A * B).coeff (a + b)‖ * r ^ (a + b) = (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
  classical
  have h_mem_hyp_444 : 0 < ‖A.coeff a‖ * r ^ a := mul_pos (norm_pos_iff.2 hA.1) (pow_pos hr _)
  have val_fld_5832 : 0 < ‖B.coeff b‖ * r ^ b := mul_pos (norm_pos_iff.2 hB.1) (pow_pos hr _)
  have hnA : ∀ i, 0 ≤ ‖A.coeff i‖ * r ^ i := fun i =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hnB : ∀ i, 0 ≤ ‖B.coeff i‖ * r ^ i := fun i =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hlt : ∀ x : ℕ × ℕ, (x.1 < a ∨ x.2 < b) →
      (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2) <
        (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
    rintro x (h | h)
    · calc (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2)
          ≤ (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff b‖ * r ^ b) :=
            mul_le_mul_of_nonneg_left (hB.2.1 _) (hnA _)
        _ < _ := mul_lt_mul_of_pos_right (hA.2.2 _ h) val_fld_5832
    · calc (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2)
          ≤ (‖A.coeff a‖ * r ^ a) * (‖B.coeff x.2‖ * r ^ x.2) :=
            mul_le_mul_of_nonneg_right (hA.2.1 _) (hnB _)
        _ < _ := mul_lt_mul_of_pos_left (hB.2.2 _ h) h_mem_hyp_444
  have htop : ‖(A * B).coeff (a + b)‖ * r ^ (a + b) =
      (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
    have hmem : ((a, b) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal (a + b) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have h_prod_mem_hyp_4 : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (a + b)).erase (a, b),
        A.coeff x.1 * B.coeff x.2‖ *
        r ^ (a + b) < (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
      refine norm_sum_lt_of_prime_lem_16 _ _ (pow_nonneg hr.le _) (mul_pos h_mem_hyp_444 val_fld_5832) fun x hx => ?_
      obtain ⟨coeff_ne_zero_of_val_lem, hx⟩ := Finset.mem_erase.1 hx
      rw [coeff_norm_eq_of_prime_lem A B r _ x hx]
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      refine hlt x ?_
      by_contra hc
      push_neg at hc
      exact coeff_ne_zero_of_val_lem (Prod.ext (by omega) (by omega))
    have h_eq_hyp_1326 : ‖A.coeff a * B.coeff b‖ * r ^ (a + b) =
        (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := coeff_norm_eq_of_prime_lem A B r _ (a, b) hmem
    have deriv_coeff_nat_deg_le_lem_6 : 0 < r ^ (a + b) := pow_pos hr _
    have coeff_ne_zero_of_val_lem : ‖A.coeff a * B.coeff b‖ ≠
        ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (a + b)).erase (a, b),
          A.coeff x.1 * B.coeff x.2‖ := by
      intro he
      rw [he] at h_eq_hyp_1326
      rw [h_eq_hyp_1326] at h_prod_mem_hyp_4
      exact lt_irrefl _ h_prod_mem_hyp_4
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm coeff_ne_zero_of_val_lem, max_eq_left]
    · exact h_eq_hyp_1326
    · rw [← h_eq_hyp_1326] at h_prod_mem_hyp_4
      exact (lt_of_mul_lt_mul_right h_prod_mem_hyp_4 deriv_coeff_nat_deg_le_lem_6.le).le
  refine ⟨⟨fun h0 => ?_, fun n => ?_, fun n hn => ?_⟩, htop⟩
  · rw [h0, norm_zero, zero_mul] at htop
    exact absurd htop (ne_of_lt (mul_pos h_mem_hyp_444 val_fld_5832))
  · rw [htop, Polynomial.coeff_mul]
    refine norm_sum_le_of_prime_lem_10 _ _ (pow_nonneg hr.le _) (mul_pos h_mem_hyp_444 val_fld_5832).le fun x hx => ?_
    rw [coeff_norm_eq_of_prime_lem A B r _ x hx]
    exact mul_le_mul (hA.2.1 _) (hB.2.1 _) (hnB _) h_mem_hyp_444.le
  · rw [htop, Polynomial.coeff_mul]
    refine norm_sum_lt_of_prime_lem_16 _ _ (pow_nonneg hr.le _) (mul_pos h_mem_hyp_444 val_fld_5832) fun x hx => ?_
    rw [coeff_norm_eq_of_prime_lem A B r _ x hx]
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    refine hlt x ?_
    by_contra hc
    push_neg at hc
    omega

theorem combinatorics_graph_prop_of_prime_coeff_lem {p : ℕ} [Fact p.Prime] {A E : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {m : ℕ} (hA : IsCoeffNormPrimeNeZeroPred A r m) (hE : ∀ n, ‖E.coeff n‖ * r ^ n < ‖A.coeff m‖ * r ^ m) :
    IsCoeffNormPrimeNeZeroPred (A + E) r m := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n, 0 ≤ r ^ n := fun n => pow_nonneg hr.le n
  have hM : 0 < ‖A.coeff m‖ * r ^ m := mul_pos (norm_pos_iff.2 hA.1) (pow_pos hr _)
  have hbound : ∀ n, ‖(A + E).coeff n‖ * r ^ n ≤
      max (‖A.coeff n‖ * r ^ n) (‖E.coeff n‖ * r ^ n) := by
    intro n
    rw [Polynomial.coeff_add, ← max_mul_of_nonneg _ _ (deriv_coeff_nat_deg_le_lem_6 n)]
    exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (deriv_coeff_nat_deg_le_lem_6 n)
  have h_le_hyp_2016 : ‖E.coeff m‖ < ‖A.coeff m‖ := lt_of_mul_lt_mul_right (hE m) (deriv_coeff_nat_deg_le_lem_6 m)
  have htop : ‖(A + E).coeff m‖ = ‖A.coeff m‖ := by
    rw [Polynomial.coeff_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h_le_hyp_2016),
      max_eq_left h_le_hyp_2016.le]
  refine ⟨fun h0 => ?_, fun n => ?_, fun n hn => ?_⟩
  · rw [h0, norm_zero] at htop
    exact hA.1 (norm_eq_zero.1 htop.symm)
  · rw [htop]
    exact (hbound n).trans (max_le (hA.2.1 n) (hE n).le)
  · rw [htop]
    exact (hbound n).trans_lt (max_lt (hA.2.2 n hn) (hE n))

theorem combinatorics_graph_exists_of_prime_coeff_lem {p : ℕ} [Fact p.Prime] (P0 CoreArithmeticNs3418 P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (linear_recurrence_eq_lem_476 h_step_hyp_51258 : ℕ) (hP0 : IsPrimeCoeffNormNePred P0 r linear_recurrence_eq_lem_476) (h_ne_zero_hyp_604 : IsPrimeCoeffNormNePred CoreArithmeticNs3418 r h_step_hyp_51258)
    (h_eq_hyp_3334 : ∃ j, ∀ n, ‖(P * CoreArithmeticNs3418 - P0 * Q).coeff n‖ * r ^ n < ‖(P0 * Q).coeff j‖ * r ^ j) :
    ∃ k k', IsCoeffNormPrimeNeZeroPred P r k ∧ IsCoeffNormPrimeNeZeroPred Q r k' ∧ (k : ℤ) - k' = (linear_recurrence_eq_lem_476 : ℤ) - h_step_hyp_51258 := by
  obtain ⟨j, hj⟩ := h_eq_hyp_3334
  have hQ : Q ≠ 0 := by
    rintro rfl
    have h0 := hj 0
    rw [mul_zero, Polynomial.coeff_zero, norm_zero, zero_mul] at h0
    exact absurd h0 (not_lt.2 (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)))
  have h_ne_hyp_196 : P ≠ 0 := by
    rintro rfl
    have h0 := hj j
    rw [zero_mul, zero_sub, Polynomial.coeff_neg, norm_neg] at h0
    exact lt_irrefl _ h0
  obtain ⟨k', hk'⟩ := combinatorics_graph_exists_of_prime_lem_2 Q hQ hr
  obtain ⟨k, hk⟩ := combinatorics_graph_exists_of_prime_lem_2 P h_ne_hyp_196 hr
  have h1 := (coeff_norm_eq_of_prime_lem_2 hr (combinatorics_graph_prop_of_prime_lem_26 hr hP0) hk').1
  have h2 := combinatorics_graph_prop_of_prime_coeff_lem hr h1 fun n => (hj n).trans_le (h1.2.1 j)
  rw [show P0 * Q + (P * CoreArithmeticNs3418 - P0 * Q) = P * CoreArithmeticNs3418 by ring] at h2
  have h3 := (coeff_norm_eq_of_prime_lem_2 hr hk (combinatorics_graph_prop_of_prime_lem_26 hr h_ne_zero_hyp_604)).1
  have he := combinatorics_graph_eq_of_prime_lem_96 h2 h3
  exact ⟨k, k', hk, hk', by omega⟩

theorem coeff_exists_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : CoreArithmeticNs228 D z c)
    (ρ : PadicAlgCl p) (hρ : ConvexMeasureNs1540 c 0 ρ) (P : (PadicAlgCl p)[X]) :
    (∀ n, H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) ≤ H.v 0 ρ (aeval z P)) ∧
      ∃ n, H.v 0 ρ (aeval z P) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) := by
  have h_lt_hyp_894 : ρ ≠ 0 := hρ.2.1
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]; exact h_lt_hyp_894
  have h_step_hyp_40776 : ∀ n, (P.comp (C ρ * X)).coeff n = P.coeff n * ρ ^ n := fun n =>
    comp_C_mul_X_coeff
  have heval : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
      (P.comp (C ρ * X)) = aeval z P := by
    rw [aeval_comp]
    congr 1
    simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    field_simp
  have hg := H.matrix_linear_dvd_of_ideal_prime_lem 0 ρ hρ (P.comp (C ρ * X))
  rw [heval] at hg
  refine ⟨fun n => ?_, ?_⟩
  · rw [hg, ← h_step_hyp_40776 n]
    by_cases hn : n ∈ (P.comp (C ρ * X)).support
    · exact Finset.le_sup (f := fun n => H.v 0 ρ
        (algebraMap (PadicAlgCl p) F ((P.comp (C ρ * X)).coeff n))) hn
    · rw [notMem_support_iff.mp hn]
      simp
  · rcases (P.comp (C ρ * X)).support.eq_empty_or_nonempty with he | coeff_ne_zero_of_val_lem
    · refine ⟨0, ?_⟩
      have h0 : P.comp (C ρ * X) = 0 := support_eq_empty.mp he
      rw [hg, he, Finset.sup_empty, ← h_step_hyp_40776 0, h0]
      simp
    · obtain ⟨n, -, he⟩ := Finset.exists_mem_eq_sup _ coeff_ne_zero_of_val_lem (fun n => H.v 0 ρ
        (algebraMap (PadicAlgCl p) F ((P.comp (C ρ * X)).coeff n)))
      exact ⟨n, by rw [hg, he, h_step_hyp_40776]⟩

theorem norm_iff_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : CoreArithmeticNs228 D z c)
    (ρ s t : PadicAlgCl p) :
    H.v 0 ρ (algebraMap (PadicAlgCl p) F s) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ↔
      ‖s‖ ≤ ‖t‖ := by
  by_cases hs : s = 0
  · simp [hs]
  by_cases ht : t = 0
  · simp [ht, hs]
  have hs' : algebraMap (PadicAlgCl p) F s ≠ 0 := by simpa using hs
  have ht' : algebraMap (PadicAlgCl p) F t ≠ 0 := by simpa using ht
  rw [combinatorics_graph_iff_lem_460 ((Valuation.ne_zero_iff _).2 hs') ((Valuation.ne_zero_iff _).2 ht')
    (H.real _ _ _) (H.real _ _ _), H.norm, H.norm]
  exact Real.log_le_log_iff (norm_pos_iff.2 hs) (norm_pos_iff.2 ht)

theorem combinatorics_graph_prop_of_prime_norm_lem_12 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : CoreArithmeticNs228 D z c)
    (ρ : PadicAlgCl p) (hρ : ConvexMeasureNs1540 c 0 ρ) (P0 CoreArithmeticNs3418 P Q : (PadicAlgCl p)[X]) (k k' : ℕ)
    (hP0 : IsPrimeCoeffNormNePred P0 ‖ρ‖ k) (h_ne_zero_hyp_604 : IsPrimeCoeffNormNePred CoreArithmeticNs3418 ‖ρ‖ k') (hP : aeval z P ≠ 0)
    (hQ : aeval z Q ≠ 0)
    (h_eq_hyp_3334 : H.v 0 ρ (aeval z P * aeval z CoreArithmeticNs3418 / (aeval z Q * aeval z P0) - 1) < 1)
    (τ : PadicAlgCl p) (hτ : (((k : ℤ) - k' : ℤ) : PadicAlgCl p) ≠ τ) :
    aeval z (X * derivative P * Q - X * derivative Q * P) / (aeval z P * aeval z Q) -
        algebraMap (PadicAlgCl p) F τ ≠ 0 ∧
      Real.log ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ‖ ≤
        matrixLinearDef_900 (H.v 0 ρ (aeval z (X * derivative P * Q - X * derivative Q * P) /
          (aeval z P * aeval z Q) - algebraMap (PadicAlgCl p) F τ)) := by
  have hr : 0 < ‖ρ‖ := norm_pos_iff.2 hρ.2.1
  have h_ne_zero_hyp_270 : aeval z CoreArithmeticNs3418 ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_div, zero_sub, Valuation.map_neg, Valuation.map_one] at h_eq_hyp_3334
    exact lt_irrefl _ h_eq_hyp_3334
  have h_ne_zero_hyp_1226 : aeval z P0 ≠ 0 := by
    intro h
    rw [h, mul_zero, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at h_eq_hyp_3334
    exact lt_irrefl _ h_eq_hyp_3334
  have hlt : H.v 0 ρ (aeval z (P * CoreArithmeticNs3418 - P0 * Q)) < H.v 0 ρ (aeval z (P0 * Q)) := by
    have e : aeval z P * aeval z CoreArithmeticNs3418 / (aeval z Q * aeval z P0) - 1 =
        aeval z (P * CoreArithmeticNs3418 - P0 * Q) / aeval z (P0 * Q) := by
      simp only [map_sub, map_mul]
      field_simp
    rw [e, Valuation.map_div] at h_eq_hyp_3334
    have hpos : 0 < H.v 0 ρ (aeval z (P0 * Q)) := by
      rw [Valuation.pos_iff, map_mul]
      exact mul_ne_zero h_ne_zero_hyp_1226 hQ
    exact (div_lt_one₀ hpos).1 h_eq_hyp_3334
  have h_step_hyp_31332 : ∃ j, ∀ n, ‖(P * CoreArithmeticNs3418 - P0 * Q).coeff n‖ * ‖ρ‖ ^ n <
      ‖(P0 * Q).coeff j‖ * ‖ρ‖ ^ j := by
    obtain ⟨j, hj⟩ := (coeff_exists_of_prime_lem H ρ hρ (P0 * Q)).2
    refine ⟨j, fun n => ?_⟩
    have h2 := lt_of_le_of_lt ((coeff_exists_of_prime_lem H ρ hρ (P * CoreArithmeticNs3418 - P0 * Q)).1 n) (hj ▸ hlt)
    have h3 := not_le.2 h2
    rw [norm_iff_of_prime_lem_4] at h3
    have h4 := not_le.1 h3
    simpa only [norm_mul, norm_pow] using h4
  obtain ⟨kl, h_eq_hyp_8298, hLP, h_finrank_hyp_62, h_le_hyp_916⟩ := combinatorics_graph_exists_of_prime_coeff_lem P0 CoreArithmeticNs3418 P Q ‖ρ‖ hr k k' hP0 h_ne_zero_hyp_604 h_step_hyp_31332
  obtain ⟨n, hn⟩ := deriv_coeff_exists_of_prime_lem_2 P Q ‖ρ‖ hr kl h_eq_hyp_8298 hLP h_finrank_hyp_62 τ
  have abs_exists_of_submodule_lem_2 : (kl : PadicAlgCl p) - (h_eq_hyp_8298 : PadicAlgCl p) - τ =
      (((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ := by
    rw [← h_le_hyp_916]
    push_cast
    ring
  rw [abs_exists_of_submodule_lem_2] at hn
  obtain ⟨t, ht⟩ : ∃ t, t = (((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ := ⟨_, rfl⟩
  rw [← ht] at hn ⊢
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by rw [ht]; exact sub_ne_zero.2 hτ
  obtain ⟨N, hN⟩ : ∃ N : (PadicAlgCl p)[X],
      N = X * derivative P * Q - X * derivative Q * P - C τ * P * Q := ⟨_, rfl⟩
  rw [← hN] at hn
  have hE : aeval z (X * derivative P * Q - X * derivative Q * P) / (aeval z P * aeval z Q) -
      algebraMap (PadicAlgCl p) F τ = aeval z N / (aeval z P * aeval z Q) := by
    rw [hN]
    simp only [map_sub, map_mul, aeval_C]
    field_simp
  rw [hE]
  have mvpolyPolyMatrixDef_154 : H.v 0 ρ (aeval z P) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff kl * ρ ^ kl)) := by
    obtain ⟨m, hm⟩ := (coeff_exists_of_prime_lem H ρ hρ P).2
    rw [hm, norm_iff_of_prime_lem_4, norm_mul, norm_mul, norm_pow, norm_pow]
    exact hLP.2.1 m
  have h_step_hyp_46874 : H.v 0 ρ (aeval z Q) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (Q.coeff h_eq_hyp_8298 * ρ ^ h_eq_hyp_8298)) := by
    obtain ⟨m, hm⟩ := (coeff_exists_of_prime_lem H ρ hρ Q).2
    rw [hm, norm_iff_of_prime_lem_4, norm_mul, norm_mul, norm_pow, norm_pow]
    exact h_finrank_hyp_62.2.1 m
  have h_card_hyp_180 : H.v 0 ρ (algebraMap (PadicAlgCl p) F
      (t * (P.coeff kl * ρ ^ kl) * (Q.coeff h_eq_hyp_8298 * ρ ^ h_eq_hyp_8298))) ≤ H.v 0 ρ (aeval z N) := by
    refine le_trans ?_ ((coeff_exists_of_prime_lem H ρ hρ N).1 n)
    rw [norm_iff_of_prime_lem_4]
    simp only [norm_mul, norm_pow]
    exact hn
  have hpq : 0 < H.v 0 ρ (aeval z P * aeval z Q) := (Valuation.pos_iff _).2 (mul_ne_zero hP hQ)
  have hle : H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≤
      H.v 0 ρ (aeval z N / (aeval z P * aeval z Q)) := by
    rw [Valuation.map_div, le_div_iff₀ hpq]
    calc H.v 0 ρ (algebraMap (PadicAlgCl p) F t) * H.v 0 ρ (aeval z P * aeval z Q)
        = H.v 0 ρ (algebraMap (PadicAlgCl p) F t) *
          (H.v 0 ρ (aeval z P) * H.v 0 ρ (aeval z Q)) := by rw [Valuation.map_mul]
      _ ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F t) *
          (H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff kl * ρ ^ kl)) *
            H.v 0 ρ (algebraMap (PadicAlgCl p) F (Q.coeff h_eq_hyp_8298 * ρ ^ h_eq_hyp_8298))) :=
        mul_le_mul' le_rfl (mul_le_mul' mvpolyPolyMatrixDef_154 h_step_hyp_46874)
      _ = H.v 0 ρ (algebraMap (PadicAlgCl p) F
          (t * (P.coeff kl * ρ ^ kl) * (Q.coeff h_eq_hyp_8298 * ρ ^ h_eq_hyp_8298))) := by
        rw [map_mul (algebraMap (PadicAlgCl p) F) (t * _), map_mul (algebraMap (PadicAlgCl p) F) t,
          Valuation.map_mul, Valuation.map_mul, mul_assoc]
      _ ≤ H.v 0 ρ (aeval z N) := h_card_hyp_180
  have coeff_ne_zero_of_val_lem : H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (by simpa using matrix_linear_exists_lem_1318)
  have h_nat_deg_ne_zero_hyp_8 : aeval z N / (aeval z P * aeval z Q) ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hle
    exact coeff_ne_zero_of_val_lem (le_antisymm hle zero_le)
  refine ⟨h_nat_deg_ne_zero_hyp_8, ?_⟩
  rw [← H.norm 0 ρ t]
  exact (combinatorics_graph_iff_lem_460 coeff_ne_zero_of_val_lem ((Valuation.ne_zero_iff _).2 h_nat_deg_ne_zero_hyp_8) (H.real _ _ _)
    (H.real _ _ _)).1 hle

theorem combinatorics_graph_le_of_prime_norm_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : CoreArithmeticNs228 D z c)
    (a ρ s t : PadicAlgCl p) (h : ‖s‖ ≤ ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) ≤ H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact zero_le'
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact hs (norm_le_zero_iff.mp h)
  rw [combinatorics_graph_iff_lem_460 ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hs))
    ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ht)) (H.real _ _ _) (H.real _ _ _),
    H.norm, H.norm]
  exact Real.log_le_log (norm_pos_iff.2 hs) h

theorem combinatorics_graph_lt_of_prime_norm_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : CoreArithmeticNs228 D z c)
    (a ρ s t : PadicAlgCl p) (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact absurd h (not_lt.2 (norm_nonneg _))
  have hvt := (Valuation.ne_zero_iff (H.v a ρ)).2 ((_root_.map_ne_zero (algebraMap _ F)).2 ht)
  refine lt_of_not_ge fun h' => ?_
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero] at h'
    exact hvt (le_antisymm h' zero_le')
  rw [combinatorics_graph_iff_lem_460 hvt ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hs)) (H.real _ _ _)
    (H.real _ _ _), H.norm, H.norm] at h'
  exact absurd ((Real.log_le_log_iff (norm_pos_iff.2 ht) (norm_pos_iff.2 hs)).1 h') (not_le.2 h)


theorem combinatorics_graph_prop_of_prime_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : CoreArithmeticNs228 D z c)
    (h_ne_zero_hyp_520 : PadicAlgCl p) (h_le_hyp_5262 : h_ne_zero_hyp_520 ≠ 0)
    (hst : ∀ a ρ, ConvexMeasureNs1540 c a ρ → H.v a ρ (D z / (algebraMap (PadicAlgCl p) F h_ne_zero_hyp_520 * z) - 1) < 1)
    (ρ : PadicAlgCl p) (hρ : ConvexMeasureNs1540 c 0 ρ) (g : F) (hg : g ≠ 0) (P0 CoreArithmeticNs3418 : (PadicAlgCl p)[X])
    (hs : H.v 0 ρ (g * aeval z CoreArithmeticNs3418 / aeval z P0 - 1) < 1) (k k' : ℕ)
    (hP : IsPrimeCoeffNormNePred P0 ‖ρ‖ k) (hQ : IsPrimeCoeffNormNePred CoreArithmeticNs3418 ‖ρ‖ k') (τ : PadicAlgCl p)
    (hτ : ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p)‖ ≠ ‖τ‖) :
    D g / g - algebraMap (PadicAlgCl p) F (h_ne_zero_hyp_520 * τ) ≠ 0 ∧
      Real.log (‖h_ne_zero_hyp_520‖ * max ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p)‖ ‖τ‖) ≤
        matrixLinearDef_900 (H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (h_ne_zero_hyp_520 * τ))) := by
  classical
  have hι : ∀ x : PadicAlgCl p, x ≠ 0 → algebraMap (PadicAlgCl p) F x ≠ 0 :=
    fun x hx => (_root_.map_ne_zero _).2 hx
  have abs_sum_le_lem_246 : ∀ x : F, x ≠ 0 → H.v 0 ρ x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
  have hv1 : ∀ x : F, H.v 0 ρ x < 1 → H.v 0 ρ (1 + x) = 1 := fun x hx => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  obtain ⟨m, hm⟩ : ∃ m : PadicAlgCl p, m = (((k : ℤ) - k' : ℤ) : PadicAlgCl p) := ⟨_, rfl⟩
  rw [← hm] at hτ ⊢
  have hmt : ‖m - τ‖ = max ‖m‖ ‖τ‖ := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rwa [norm_neg]),
      norm_neg]
  have hμ : 0 < ‖m - τ‖ := by
    rw [hmt]
    rcases lt_or_gt_of_ne hτ with h | h
    · exact lt_max_of_lt_right ((norm_nonneg _).trans_lt h)
    · exact lt_max_of_lt_left ((norm_nonneg _).trans_lt h)
  have h_step_hyp_4570 : m - τ ≠ 0 := norm_pos_iff.1 hμ
  have h_lt_hyp_894 : ρ ≠ 0 := hρ.2.1
  have hzρ : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    have h1 := H.matrix_linear_dvd_of_ideal_prime_lem 0 ρ hρ X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_one, map_zero,
      sub_zero, map_div₀, div_eq_one_iff_eq (abs_sum_le_lem_246 _ (hι _ h_lt_hyp_894))] at h1
    exact h1
  have h_step_hyp_21172 : z ≠ 0 := fun h0 =>
    abs_sum_le_lem_246 _ (hι _ h_lt_hyp_894) (hzρ.symm.trans ((congrArg (H.v 0 ρ) h0).trans (map_zero _)))
  have h_card_le_hyp_96 := hι h_ne_zero_hyp_520 h_le_hyp_5262
  obtain ⟨ε, hε⟩ : ∃ ε : F, ε = D z / (algebraMap (PadicAlgCl p) F h_ne_zero_hyp_520 * z) - 1 := ⟨_, rfl⟩
  have prop_fld_734 : H.v 0 ρ ε < 1 := hε ▸ hst 0 ρ hρ
  have hDz : D z = algebraMap (PadicAlgCl p) F h_ne_zero_hyp_520 * z * (1 + ε) := by
    rw [hε]
    field_simp
    ring
  have h_step_hyp_1244 : H.v 0 ρ (D z) = H.v 0 ρ (algebraMap (PadicAlgCl p) F h_ne_zero_hyp_520) *
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    rw [hDz, map_mul, map_mul, hv1 ε prop_fld_734, mul_one, hzρ]
  have infPlaceFinPlaceDiscrDef : H.v 0 ρ (g * aeval z CoreArithmeticNs3418 / aeval z P0) = 1 := by
    have e : g * aeval z CoreArithmeticNs3418 / aeval z P0 = 1 + (g * aeval z CoreArithmeticNs3418 / aeval z P0 - 1) := by ring
    rw [e]
    exact hv1 _ hs
  have h_ne_zero_hyp_780 : aeval z P0 ≠ 0 := fun h0 => by
    rw [h0, div_zero, map_zero] at infPlaceFinPlaceDiscrDef
    exact zero_ne_one infPlaceFinPlaceDiscrDef
  have h_le_hyp_11096 : aeval z CoreArithmeticNs3418 ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_div, map_zero] at infPlaceFinPlaceDiscrDef
    exact zero_ne_one infPlaceFinPlaceDiscrDef
  obtain ⟨n, hn⟩ := (coeff_exists_of_prime_lem H ρ hρ P0).2
  obtain ⟨n', hn'⟩ := (coeff_exists_of_prime_lem H ρ hρ CoreArithmeticNs3418).2
  obtain ⟨cg, hcg⟩ : ∃ cg : PadicAlgCl p, cg = (P0.coeff n * ρ ^ n) / (CoreArithmeticNs3418.coeff n' * ρ ^ n') :=
    ⟨_, rfl⟩
  have matrix_linear_mem_lem_2216 : H.v 0 ρ g = H.v 0 ρ (algebraMap (PadicAlgCl p) F cg) := by
    rw [hcg, map_div₀, map_div₀ (H.v 0 ρ), ← hn, ← hn']
    rw [map_div₀, map_mul, div_eq_one_iff_eq (abs_sum_le_lem_246 _ h_ne_zero_hyp_780)] at infPlaceFinPlaceDiscrDef
    rw [eq_div_iff (abs_sum_le_lem_246 _ h_le_hyp_11096), infPlaceFinPlaceDiscrDef]
  have hg0 : H.v 0 ρ g ≠ 0 := abs_sum_le_lem_246 g hg
  have h_le_hyp_3618 : cg ≠ 0 := fun h0 => hg0 (by rw [matrix_linear_mem_lem_2216, h0, map_zero, map_zero])
  obtain ⟨t0, h_lt_hyp_1248, h_step_hyp_14660⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (lt_min one_pos hμ)
  have matrix_linear_exists_lem_1318 : t0 ≠ 0 := norm_pos_iff.1 h_lt_hyp_1248
  have h_step_hyp_62940 : H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) < 1 := by
    have := combinatorics_graph_lt_of_prime_norm_lem H 0 ρ t0 1 (by rw [norm_one]; exact h_step_hyp_14660.trans_le (min_le_left _ _))
    rwa [map_one, map_one] at this
  have h_step_hyp_13482 : H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) :=
    combinatorics_graph_lt_of_prime_norm_lem H 0 ρ _ _ (h_step_hyp_14660.trans_le (min_le_right _ _))
  obtain ⟨P, Q, hPQ⟩ := H.dense 0 ρ hρ g (cg * t0) (mul_ne_zero h_le_hyp_3618 matrix_linear_exists_lem_1318)
  rw [map_mul, map_mul, ← matrix_linear_mem_lem_2216] at hPQ
  obtain ⟨r, hr⟩ : ∃ r : F, r = aeval z P / aeval z Q := ⟨_, rfl⟩
  rw [← hr] at hPQ
  have hlt : H.v 0 ρ (g - r) < H.v 0 ρ g :=
    hPQ.trans (by simpa using mul_lt_mul_of_pos_left h_step_hyp_62940 (zero_lt_iff.2 hg0))
  have h_step_hyp_53530 : H.v 0 ρ r = H.v 0 ρ g := by
    have e : r = g - (g - r) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ hlt]
  have hr0 : r ≠ 0 := fun h0 => hg0 (by rw [← h_step_hyp_53530, h0, map_zero])
  have hPz : aeval z P ≠ 0 := fun h0 => hr0 (by rw [hr, h0, zero_div])
  have hQz : aeval z Q ≠ 0 := fun h0 => hr0 (by rw [hr, h0, div_zero])
  obtain ⟨β, hβ⟩ : ∃ β : F, β = g / r - 1 := ⟨_, rfl⟩
  have h_step_hyp_50636 : β * r = g - r := by
    rw [hβ]
    field_simp
  have h_eq_hyp_298 : H.v 0 ρ β < H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) := by
    rw [← h_step_hyp_50636, map_mul, ← h_step_hyp_53530, mul_comm (H.v 0 ρ r)] at hPQ
    exact lt_of_mul_lt_mul_right' hPQ
  have h_le_hyp_2972 : H.v 0 ρ β < 1 := h_eq_hyp_298.trans h_step_hyp_62940
  have h_step_hyp_7330 : H.v 0 ρ β < H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) := h_eq_hyp_298.trans h_step_hyp_13482
  have h_step_hyp_2342 : H.v 0 ρ (1 + β) = 1 := hv1 β h_le_hyp_2972
  have h1b : 1 + β = g / r := by
    rw [hβ]
    ring
  have h_eq_hyp_3334 : H.v 0 ρ (aeval z P * aeval z CoreArithmeticNs3418 / (aeval z Q * aeval z P0) - 1) < 1 := by
    have e : aeval z P * aeval z CoreArithmeticNs3418 / (aeval z Q * aeval z P0) - 1 =
        ((g * aeval z CoreArithmeticNs3418 / aeval z P0 - 1) - β) / (1 + β) := by
      rw [h1b, hβ, hr]
      field_simp
      ring
    rw [e, map_div₀, h_step_hyp_2342, div_one]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs h_le_hyp_2972)
  have hτ' : m ≠ τ := fun h0 => hτ (by rw [h0])
  obtain ⟨h_step_hyp_61424, h_le_hyp_11880⟩ := combinatorics_graph_prop_of_prime_norm_lem_12 H ρ hρ P0 CoreArithmeticNs3418 P Q k k' hP hQ hPz hQz h_eq_hyp_3334 τ (hm ▸ hτ')
  rw [← hm] at h_le_hyp_11880
  obtain ⟨h_cont_hyp_182, h_card_eq_hyp_30⟩ : ∃ h_cont_hyp_182 : F, h_cont_hyp_182 = aeval z (X * derivative P * Q - X * derivative Q * P) /
      (aeval z P * aeval z Q) := ⟨_, rfl⟩
  rw [← h_card_eq_hyp_30] at h_step_hyp_61424 h_le_hyp_11880
  have hXm : H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) ≤
      H.v 0 ρ (h_cont_hyp_182 - algebraMap (PadicAlgCl p) F τ) := by
    rw [combinatorics_graph_iff_lem_460 (abs_sum_le_lem_246 _ (hι _ h_step_hyp_4570)) (abs_sum_le_lem_246 _ h_step_hyp_61424) (H.real _ _ _) (H.real _ _ _), H.norm]
    exact h_le_hyp_11880
  have h_step_hyp_49116 : H.v 0 ρ (algebraMap (PadicAlgCl p) F τ) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) :=
    combinatorics_graph_le_of_prime_norm_lem H 0 ρ _ _ (by rw [hmt]; exact le_max_right _ _)
  have h_step_hyp_30444 : H.v 0 ρ h_cont_hyp_182 ≤ H.v 0 ρ (h_cont_hyp_182 - algebraMap (PadicAlgCl p) F τ) := by
    calc H.v 0 ρ h_cont_hyp_182 = H.v 0 ρ ((h_cont_hyp_182 - algebraMap (PadicAlgCl p) F τ) +
          algebraMap (PadicAlgCl p) F τ) := by rw [sub_add_cancel]
      _ ≤ max (H.v 0 ρ (h_cont_hyp_182 - algebraMap (PadicAlgCl p) F τ))
          (H.v 0 ρ (algebraMap (PadicAlgCl p) F τ)) := Valuation.map_add _ _ _
      _ ≤ _ := max_le le_rfl (h_step_hyp_49116.trans hXm)
  have h_le_hyp_5952 : D r / r = algebraMap (PadicAlgCl p) F h_ne_zero_hyp_520 * (1 + ε) * h_cont_hyp_182 := by
    rw [hr, h_card_eq_hyp_30, Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval, hDz]
    simp only [smul_eq_mul, map_sub, map_mul, aeval_X]
    field_simp
  have hg' : g = r * (1 + β) := by
    rw [h1b]
    field_simp
  have h_ne_zero_hyp_1900 : (1 : F) + β ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h_step_hyp_2342
    exact zero_ne_one h_step_hyp_2342
  have h_eq_hyp_986 : D g / g = D r / r + D β / (1 + β) := by
    rw [hg', Derivation.leibniz, map_add, Derivation.map_one_eq_zero, zero_add, smul_eq_mul,
      smul_eq_mul]
    field_simp
    ring
  have hE : D g / g - algebraMap (PadicAlgCl p) F (h_ne_zero_hyp_520 * τ) =
      algebraMap (PadicAlgCl p) F h_ne_zero_hyp_520 * (h_cont_hyp_182 - algebraMap (PadicAlgCl p) F τ) +
        (algebraMap (PadicAlgCl p) F h_ne_zero_hyp_520 * ε * h_cont_hyp_182 + D β / (1 + β)) := by
    rw [h_eq_hyp_986, h_le_hyp_5952, map_mul]
    ring
  have h_step_hyp_9156 : H.v 0 ρ (h_cont_hyp_182 - algebraMap (PadicAlgCl p) F τ) ≠ 0 := abs_sum_le_lem_246 _ h_step_hyp_61424
  have h_step_hyp_39124 : 0 < H.v 0 ρ (algebraMap (PadicAlgCl p) F h_ne_zero_hyp_520) := zero_lt_iff.2 (abs_sum_le_lem_246 _ h_card_le_hyp_96)
  have hR1 : H.v 0 ρ (algebraMap (PadicAlgCl p) F h_ne_zero_hyp_520 * ε * h_cont_hyp_182) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F h_ne_zero_hyp_520 * (h_cont_hyp_182 - algebraMap (PadicAlgCl p) F τ)) := by
    rw [map_mul, map_mul, map_mul, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ h_step_hyp_39124
    calc H.v 0 ρ ε * H.v 0 ρ h_cont_hyp_182 ≤ H.v 0 ρ ε * H.v 0 ρ (h_cont_hyp_182 - algebraMap (PadicAlgCl p) F τ) :=
          mul_le_mul_of_nonneg_left h_step_hyp_30444 zero_le'
      _ < 1 * H.v 0 ρ (h_cont_hyp_182 - algebraMap (PadicAlgCl p) F τ) :=
          mul_lt_mul_of_pos_right prop_fld_734 (zero_lt_iff.2 h_step_hyp_9156)
      _ = _ := one_mul _
  have h_le_hyp_668 : H.v 0 ρ (D β / (1 + β)) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F h_ne_zero_hyp_520 * (h_cont_hyp_182 - algebraMap (PadicAlgCl p) F τ)) := by
    rw [map_div₀, h_step_hyp_2342, div_one, map_mul]
    have hlip := H.IsSumZmodLePred8 0 ρ hρ β
    rw [map_mul, h_step_hyp_1244] at hlip
    have h_eq_hyp_736 : 0 < H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := zero_lt_iff.2 (abs_sum_le_lem_246 _ (hι _ h_lt_hyp_894))
    refine lt_of_mul_lt_mul_right' (a := H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ)) ?_
    refine lt_of_le_of_lt hlip ?_
    rw [← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ h_eq_hyp_736
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (h_step_hyp_7330.trans_le hXm) h_step_hyp_39124
  have hR : H.v 0 ρ (algebraMap (PadicAlgCl p) F h_ne_zero_hyp_520 * ε * h_cont_hyp_182 + D β / (1 + β)) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F h_ne_zero_hyp_520 * (h_cont_hyp_182 - algebraMap (PadicAlgCl p) F τ)) :=
    lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hR1 h_le_hyp_668)
  have h_le_hyp_5604 : H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (h_ne_zero_hyp_520 * τ)) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F h_ne_zero_hyp_520 * (h_cont_hyp_182 - algebraMap (PadicAlgCl p) F τ)) := by
    rw [hE, Valuation.map_add_eq_of_lt_left _ hR]
  have h_step_hyp_4904 : D g / g - algebraMap (PadicAlgCl p) F (h_ne_zero_hyp_520 * τ) ≠ 0 := fun h0 => by
    rw [h0, map_zero, map_mul] at h_le_hyp_5604
    exact mul_ne_zero (abs_sum_le_lem_246 _ h_card_le_hyp_96) h_step_hyp_9156 h_le_hyp_5604.symm
  refine ⟨h_step_hyp_4904, ?_⟩
  have hfin : H.v 0 ρ (algebraMap (PadicAlgCl p) F (h_ne_zero_hyp_520 * (m - τ))) ≤
      H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (h_ne_zero_hyp_520 * τ)) := by
    rw [h_le_hyp_5604, map_mul, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_left hXm zero_le'
  rw [combinatorics_graph_iff_lem_460 (abs_sum_le_lem_246 _ (hι _ (mul_ne_zero h_le_hyp_5262 h_step_hyp_4570))) (abs_sum_le_lem_246 _ h_step_hyp_4904) (H.real _ _ _)
    (H.real _ _ _), H.norm, norm_mul, hmt] at hfin
  exact hfin

theorem log_prime_val_iff_lem_2 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  simp

theorem log_iff_of_prime_lem_4 (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    t ^ q.den < (p : ℝ) ^ q.num ↔ Real.log t < q * Real.log p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (pow_pos ht _) (zpow_pos hp _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem log_iff_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    (p : ℝ) ^ q.num < t ^ q.den ↔ q * Real.log p < Real.log t := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (zpow_pos hp _) (pow_pos ht _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, div_lt_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem norm_lt_of_prime_lem_30 (p : ℕ) [Fact p.Prime] (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    ∃ ρ : PadicAlgCl p, x < ‖ρ‖ ∧ ‖ρ‖ < y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have combinatorics_graph_ne_zero_lem_98 : 0 < Real.log p := Real.log_pos hp1
  have hy : 0 < y := hx.trans hxy
  obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right combinatorics_graph_ne_zero_lem_98).2 (Real.log_lt_log hx hxy))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (((p : PadicAlgCl p)⁻¹) ^ q.num) q.den_pos
  have hnorm : ‖ρ‖ ^ q.den = (p : ℝ) ^ q.num := by
    rw [← norm_pow, hρ, norm_zpow, norm_inv, log_prime_val_iff_lem_2, inv_inv]
  refine ⟨ρ, lt_of_pow_lt_pow_left₀ q.den (norm_nonneg _) ?_,
    lt_of_pow_lt_pow_left₀ q.den hy.le ?_⟩
  · rw [hnorm, log_iff_of_prime_lem_4 p q x hx]
    exact (div_lt_iff₀ combinatorics_graph_ne_zero_lem_98).1 polynomial_rings_eq_lem_774
  · rw [hnorm, log_iff_of_prime_lem_2 p q y hy]
    exact (lt_div_iff₀ combinatorics_graph_ne_zero_lem_98).1 norm_le_lem_540

theorem combinatorics_graph_eq_lem_2386 (x r s : ℝ) (hs : s ≠ 0) (n : ℕ) :
    x * r ^ n = x * s ^ n * (r / s) ^ n := by
  rw [div_pow]
  field_simp

theorem combinatorics_graph_lt_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) (s : ℝ)
    (hs : 0 < s) : ∃ ε : ℝ, 0 < ε ∧ ε < s ∧ ∃ k k₂ : ℕ,
      (∀ r, s < r → r < s + ε → IsPrimeCoeffNormNePred P r k) ∧
      (∀ r, s - ε < r → r < s → IsPrimeCoeffNormNePred P r k₂) := by
  classical
  set f : ℕ → ℝ → ℝ := fun n r => ‖P.coeff n‖ * r ^ n with hf
  have coeff_ne_zero_of_val_lem : P.support.Nonempty := Polynomial.nonempty_support_iff.mpr hP
  set M := P.support.sup' coeff_ne_zero_of_val_lem (fun n => f n s) with hM
  set CombinatoricsGraphNs978 := P.support.filter (fun n => f n s = M) with h_step_hyp_480
  have h_nonempty_hyp_20 : CombinatoricsGraphNs978.Nonempty := by
    obtain ⟨n, hn, h_le_hyp_11278⟩ := Finset.exists_mem_eq_sup' coeff_ne_zero_of_val_lem (fun n => f n s)
    exact ⟨n, Finset.mem_filter.mpr ⟨hn, h_le_hyp_11278.symm⟩⟩
  set k := CombinatoricsGraphNs978.max' h_nonempty_hyp_20 with h_step_hyp_5224
  set k₂ := CombinatoricsGraphNs978.min' h_nonempty_hyp_20 with h_step_hyp_15814
  have h_mem_hyp_1146 : k ∈ CombinatoricsGraphNs978 := Finset.max'_mem _ _
  have h_mem_hyp_2392 : k₂ ∈ CombinatoricsGraphNs978 := Finset.min'_mem _ _
  have h_step_hyp_19120 : k ∈ P.support := (Finset.mem_filter.mp h_mem_hyp_1146).1
  have h_supp_mem_hyp_8 : k₂ ∈ P.support := (Finset.mem_filter.mp h_mem_hyp_2392).1
  have h_abs_le_hyp_130 : f k s = M := (Finset.mem_filter.mp h_mem_hyp_1146).2
  have h_step_hyp_40074 : f k₂ s = M := (Finset.mem_filter.mp h_mem_hyp_2392).2
  have hle : ∀ n ∈ P.support, f n s ≤ M := fun n hn => Finset.le_sup' (fun n => f n s) hn
  have hpos : ∀ n ∈ P.support, ∀ r : ℝ, 0 < r → 0 < f n r := by
    intro n hn r hr
    have hc : P.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
    exact mul_pos (norm_pos_iff.mpr hc) (pow_pos hr n)
  have witt_subspace_eq_zero_lem_174 : ∀ n, n ∉ P.support → ∀ r, f n r = 0 := by
    intro n hn r
    simp [hf, Polynomial.notMem_support_iff.mp hn]
  have h_lt_hyp_2154 : 0 < M := h_abs_le_hyp_130 ▸ hpos k h_step_hyp_19120 s hs
  have hcont : ∀ n, Continuous (f n) := fun n => continuous_const.mul (continuous_pow n)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ r in nhds s, ∀ n ∈ P.support.filter (fun n => f n s < M),
      f n r < f k r ∧ f n r < f k₂ r := by
    rw [Filter.eventually_all_finset]
    intro n hn
    have hlt : f n s < M := (Finset.mem_filter.mp hn).2
    exact ((hcont n).continuousAt.eventually_lt (hcont k).continuousAt (by rw [h_abs_le_hyp_130]; exact hlt)).and
      ((hcont n).continuousAt.eventually_lt (hcont k₂).continuousAt (by rw [h_step_hyp_40074]; exact hlt))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp matrix_linear_eq_of_mvpoly_poly_lem_12
  have hs0 : s ≠ 0 := hs.ne'
  refine ⟨min δ (s / 2), lt_min hδ (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith),
    k, k₂, ?_, ?_⟩
  · intro r hr1 norm_le_lem_480 n hnk
    show f n r < f k r
    have hr0 : 0 < r := by linarith
    have hdist : dist r s < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left δ (s / 2)]
    by_cases hn : n ∈ P.support
    · by_cases h_le_hyp_11278 : f n s = M
      · have h_le_hyp_2898 : n < k := lt_of_le_of_ne
          (Finset.le_max' CombinatoricsGraphNs978 n (Finset.mem_filter.mpr ⟨hn, h_le_hyp_11278⟩)) hnk
        have h1 : 1 < r / s := (one_lt_div hs).mpr hr1
        have e1 := combinatorics_graph_eq_lem_2386 ‖P.coeff n‖ r s hs0 n
        have e2 := combinatorics_graph_eq_lem_2386 ‖P.coeff k‖ r s hs0 k
        change f n r = f n s * (r / s) ^ n at e1
        change f k r = f k s * (r / s) ^ k at e2
        rw [e1, e2, h_le_hyp_11278, h_abs_le_hyp_130]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ h1 h_le_hyp_2898) h_lt_hyp_2154
      · have hlt : f n s < M := lt_of_le_of_ne (hle n hn) h_le_hyp_11278
        exact (hball hdist n (Finset.mem_filter.mpr ⟨hn, hlt⟩)).1
    · rw [witt_subspace_eq_zero_lem_174 n hn r]
      exact hpos k h_step_hyp_19120 r hr0
  · intro r hr1 norm_le_lem_480 n hnk
    show f n r < f k₂ r
    have hr0 : 0 < r := by linarith [min_le_right δ (s / 2)]
    have hdist : dist r s < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left δ (s / 2)]
    by_cases hn : n ∈ P.support
    · by_cases h_le_hyp_11278 : f n s = M
      · have h_le_hyp_2898 : k₂ < n := lt_of_le_of_ne
          (Finset.min'_le CombinatoricsGraphNs978 n (Finset.mem_filter.mpr ⟨hn, h_le_hyp_11278⟩)) (Ne.symm hnk)
        have h0 : 0 < r / s := div_pos hr0 hs
        have h1 : r / s < 1 := (div_lt_one hs).mpr norm_le_lem_480
        have e1 := combinatorics_graph_eq_lem_2386 ‖P.coeff n‖ r s hs0 n
        have e2 := combinatorics_graph_eq_lem_2386 ‖P.coeff k₂‖ r s hs0 k₂
        change f n r = f n s * (r / s) ^ n at e1
        change f k₂ r = f k₂ s * (r / s) ^ k₂ at e2
        rw [e1, e2, h_le_hyp_11278, h_step_hyp_40074]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ h0 h1 h_le_hyp_2898) h_lt_hyp_2154
      · have hlt : f n s < M := lt_of_le_of_ne (hle n hn) h_le_hyp_11278
        exact (hball hdist n (Finset.mem_filter.mpr ⟨hn, hlt⟩)).2
    · rw [witt_subspace_eq_zero_lem_174 n hn r]
      exact hpos k₂ h_supp_mem_hyp_8 r hr0

theorem combinatorics_graph_eq_lem_4056 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : matrixLinearDef_900 (γ * δ) = matrixLinearDef_900 γ + matrixLinearDef_900 δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem combinatorics_graph_ne_zero_of_prime_lem_14 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (z g : F) (P0 CoreArithmeticNs3418 : (PadicAlgCl p)[X])
    (hs : v (g * aeval z CoreArithmeticNs3418 / aeval z P0 - 1) < 1) : aeval z P0 ≠ 0 ∧ aeval z CoreArithmeticNs3418 ≠ 0 := by
  constructor
  · intro h
    rw [h, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at hs
    exact lt_irrefl _ hs
  · intro h
    rw [h, mul_zero, zero_div, zero_sub, Valuation.map_neg, Valuation.map_one] at hs
    exact lt_irrefl _ hs

theorem log_coeff_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : CoreArithmeticNs228 D z c)
    (ρ : PadicAlgCl p) (hρ : ConvexMeasureNs1540 c 0 ρ) (P : (PadicAlgCl p)[X]) (k : ℕ)
    (hP : IsPrimeCoeffNormNePred P ‖ρ‖ k) :
    aeval z P ≠ 0 ∧ matrixLinearDef_900 (H.v 0 ρ (aeval z P)) = Real.log ‖P.coeff k‖ + k * Real.log ‖ρ‖ := by
  have h_lt_hyp_894 : ρ ≠ 0 := hρ.2.1
  have hk : P.coeff k ≠ 0 := by
    intro h0
    have h1 := hP (k + 1) (by omega)
    rw [h0, norm_zero, zero_mul] at h1
    exact (not_lt.2 (by positivity)) h1
  have hak : P.coeff k * ρ ^ k ≠ 0 := mul_ne_zero hk (pow_ne_zero _ h_lt_hyp_894)
  obtain ⟨hle, n, hn⟩ := coeff_exists_of_prime_lem H ρ hρ P
  have h_step_hyp_11634 : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff k * ρ ^ k)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hak)
  have hnk : n = k := by
    by_contra coeff_ne_zero_of_val_lem
    have h1 := hle k
    rw [hn] at h1
    have han : P.coeff n * ρ ^ n ≠ 0 := by
      intro h0
      rw [h0, map_zero, Valuation.map_zero] at h1
      exact h_step_hyp_11634 (le_antisymm h1 zero_le')
    have h_eq_hyp_8526 : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 han)
    rw [combinatorics_graph_iff_lem_460 h_step_hyp_11634 h_eq_hyp_8526 (H.real _ _ _) (H.real _ _ _), H.norm, H.norm,
      Real.log_le_log_iff (norm_pos_iff.2 hak) (norm_pos_iff.2 han), norm_mul, norm_mul,
      norm_pow, norm_pow] at h1
    exact absurd (hP n coeff_ne_zero_of_val_lem) (not_lt.2 h1)
  subst hnk
  refine ⟨fun h0 => h_step_hyp_11634 (by rw [← hn, h0, Valuation.map_zero]), ?_⟩
  rw [hn, H.norm, norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 hk)
    (pow_ne_zero _ (norm_ne_zero_iff.2 h_lt_hyp_894)), Real.log_pow]

theorem log_coeff_eq_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : CoreArithmeticNs228 D z c)
    (ρ : PadicAlgCl p) (hρ : ConvexMeasureNs1540 c 0 ρ) (g : F) (P0 CoreArithmeticNs3418 : (PadicAlgCl p)[X])
    (hs : H.v 0 ρ (g * aeval z CoreArithmeticNs3418 / aeval z P0 - 1) < 1) (k k' : ℕ)
    (hP : IsPrimeCoeffNormNePred P0 ‖ρ‖ k) (hQ : IsPrimeCoeffNormNePred CoreArithmeticNs3418 ‖ρ‖ k') :
    matrixLinearDef_900 (H.v 0 ρ g) = Real.log ‖P0.coeff k‖ - Real.log ‖CoreArithmeticNs3418.coeff k'‖ +
      ((k : ℝ) - k') * Real.log ‖ρ‖ := by
  obtain ⟨hP0, hPl⟩ := log_coeff_ne_zero_of_prime_lem H ρ hρ P0 k hP
  obtain ⟨h_ne_zero_hyp_604, hQl⟩ := log_coeff_ne_zero_of_prime_lem H ρ hρ CoreArithmeticNs3418 k' hQ
  have h1 : H.v 0 ρ (g * aeval z CoreArithmeticNs3418 / aeval z P0) = 1 := by
    have h2 := Valuation.map_eq_of_sub_lt (H.v 0 ρ) (x := 1)
      (y := g * aeval z CoreArithmeticNs3418 / aeval z P0) (by rw [Valuation.map_one]; exact hs)
    rwa [Valuation.map_one] at h2
  have mvpolyPolyMatrixDef_154 : H.v 0 ρ (aeval z P0) ≠ 0 := (Valuation.ne_zero_iff _).2 hP0
  have h_step_hyp_46874 : H.v 0 ρ (aeval z CoreArithmeticNs3418) ≠ 0 := (Valuation.ne_zero_iff _).2 h_ne_zero_hyp_604
  rw [map_div₀, map_mul, div_eq_one_iff_eq mvpolyPolyMatrixDef_154] at h1
  have h_step_hyp_11082 : H.v 0 ρ g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact mvpolyPolyMatrixDef_154 h1.symm
  have h3 := congrArg matrixLinearDef_900 h1
  rw [combinatorics_graph_eq_lem_4056 h_step_hyp_11082 h_step_hyp_46874] at h3
  rw [hPl] at h3
  rw [hQl] at h3
  linarith

theorem norm_lt_of_prime_lem_10 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (hc1 : ‖c‖ < 1) (b : Bool)
    (hb : b = false → c ≠ 0) (P0 CoreArithmeticNs3418 : (PadicAlgCl p)[X]) (hP : P0 ≠ 0) (hQ : CoreArithmeticNs3418 ≠ 0) :
    ∃ k k' : ℕ, ∀ θ : ℝ, θ < 1 → ∃ ρ : PadicAlgCl p, ConvexMeasureNs1540 c 0 ρ ∧
      θ < ‖if b then ρ else c / ρ‖ ∧ ‖if b then ρ else c / ρ‖ < 1 ∧
      IsPrimeCoeffNormNePred P0 ‖ρ‖ k ∧ IsPrimeCoeffNormNePred CoreArithmeticNs3418 ‖ρ‖ k' := by
  cases b
  · have hc : c ≠ 0 := hb rfl
    have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
    obtain ⟨h_eq_hyp_8616, he1, -, linear_recurrence_eq_lem_486, -, schemes_curves_mem_lem_272, -⟩ := combinatorics_graph_lt_of_prime_lem_6 P0 hP ‖c‖ hc0
    obtain ⟨h_eq_hyp_6226, matrix_linear_eq_lem_6442, -, linear_recurrence_eq_lem_500, -, core_arithmetic_eq_lem_1694, -⟩ := combinatorics_graph_lt_of_prime_lem_6 CoreArithmeticNs3418 hQ ‖c‖ hc0
    refine ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, fun θ hθ => ?_⟩
    have h_coeff_hyp_14 : (0 : ℝ) < max θ (1 / 2) := lt_max_of_lt_right (by norm_num)
    have h_step_hyp_56266 : max θ (1 / 2) < 1 := max_lt hθ (by norm_num)
    have h_cont_hyp_188 : ‖c‖ < ‖c‖ / max θ (1 / 2) := by
      rw [lt_div_iff₀ h_coeff_hyp_14]
      nlinarith
    have hy : ‖c‖ < min (min (‖c‖ + h_eq_hyp_8616) (‖c‖ + h_eq_hyp_6226)) (min 1 (‖c‖ / max θ (1 / 2))) :=
      lt_min (lt_min (by linarith) (by linarith)) (lt_min hc1 h_cont_hyp_188)
    obtain ⟨ρ, h1, h2⟩ := norm_lt_of_prime_lem_30 p ‖c‖ _ hc0 hy
    simp only [lt_min_iff] at h2
    obtain ⟨⟨ha, hb'⟩, h_eq_hyp_8490, h_norm_le_hyp_98⟩ := h2
    have h_lt_hyp_894 : 0 < ‖ρ‖ := hc0.trans h1
    refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 h_lt_hyp_894, h_eq_hyp_8490, ?_⟩, ?_, ?_, schemes_curves_mem_lem_272 _ h1 ha, core_arithmetic_eq_lem_1694 _ h1 hb'⟩
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      exact h1
    · simp only [Bool.false_eq_true, if_false, norm_div]
      rw [lt_div_iff₀ h_lt_hyp_894]
      rw [lt_div_iff₀ h_coeff_hyp_14] at h_norm_le_hyp_98
      nlinarith [le_max_left θ (1 / 2)]
    · simp only [Bool.false_eq_true, if_false, norm_div]
      rw [div_lt_one h_lt_hyp_894]
      exact h1
  · obtain ⟨h_eq_hyp_8616, he1, h_lt_hyp_1600, -, linear_recurrence_eq_lem_486, -, schemes_curves_mem_lem_272⟩ := combinatorics_graph_lt_of_prime_lem_6 P0 hP 1 one_pos
    obtain ⟨h_eq_hyp_6226, matrix_linear_eq_lem_6442, h_step_hyp_54484, -, linear_recurrence_eq_lem_500, -, core_arithmetic_eq_lem_1694⟩ := combinatorics_graph_lt_of_prime_lem_6 CoreArithmeticNs3418 hQ 1 one_pos
    refine ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, fun θ hθ => ?_⟩
    have hx0 : (0 : ℝ) < max (max θ ‖c‖) (max (1 - h_eq_hyp_8616) (1 - h_eq_hyp_6226)) :=
      lt_max_of_lt_right (lt_max_of_lt_left (by linarith))
    have hx1 : max (max θ ‖c‖) (max (1 - h_eq_hyp_8616) (1 - h_eq_hyp_6226)) < 1 :=
      max_lt (max_lt hθ hc1) (max_lt (by linarith) (by linarith))
    obtain ⟨ρ, h1, h2⟩ := norm_lt_of_prime_lem_30 p _ 1 hx0 hx1
    rw [max_lt_iff, max_lt_iff, max_lt_iff] at h1
    obtain ⟨⟨h_lt_hyp_2, h_norm_le_hyp_98⟩, ha, hb'⟩ := h1
    have h_lt_hyp_894 : 0 < ‖ρ‖ := (norm_nonneg c).trans_lt h_norm_le_hyp_98
    refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 h_lt_hyp_894, h2, ?_⟩, ?_, ?_,
      schemes_curves_mem_lem_272 _ (by linarith) h2, core_arithmetic_eq_lem_1694 _ (by linarith) h2⟩
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      exact h_norm_le_hyp_98
    · simpa using h_lt_hyp_2
    · simpa using h2

theorem combinatorics_graph_prop_of_prime_norm_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : ComplexAnalyticNs64 l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g : F) (hg : g ≠ 0) (P0 CoreArithmeticNs3418 : (PadicAlgCl p)[X])
    (hs : ∀ ρ, ConvexMeasureNs1540 c 0 ρ → H.v 0 ρ (g * aeval z CoreArithmeticNs3418 / aeval z P0 - 1) < 1) (x : F)
    (q : ℤ → Prop) (L : ℤ → ℝ)
    (hL : ∀ ρ, ConvexMeasureNs1540 c 0 ρ → ∀ k k' : ℕ, IsPrimeCoeffNormNePred P0 ‖ρ‖ k → IsPrimeCoeffNormNePred CoreArithmeticNs3418 ‖ρ‖ k' →
      q ((k : ℤ) - k') → x ≠ 0 ∧ L ((k : ℤ) - k') ≤ matrixLinearDef_900 (H.v 0 ρ x))
    (hq : q (if b then IsPolynomialRingsIffPred48 (w g) else -IsPolynomialRingsIffPred48 (w g))) :
    x ≠ 0 ∧ L (if b then IsPolynomialRingsIffPred48 (w g) else -IsPolynomialRingsIffPred48 (w g)) ≤ matrixLinearDef_900 (w x) := by
  classical
  have hc1 : ‖c‖ < 1 := H.thin
  obtain ⟨IsCoreArithmeticExistsPred468, h_lt_hyp_894⟩ : ∃ ρ : PadicAlgCl p, ConvexMeasureNs1540 c 0 ρ := by
    obtain ⟨ρ, h1, h2⟩ := norm_lt_of_prime_lem_30 p (max ‖c‖ (1 / 2)) 1 (lt_max_of_lt_right (by norm_num))
      (max_lt hc1 (by norm_num))
    rw [max_lt_iff] at h1
    refine ⟨ρ, Or.inr rfl, norm_pos_iff.1 (by linarith [h1.2]), h2, ?_⟩
    rw [norm_zero, max_eq_right (norm_nonneg _)]
    exact h1.1
  obtain ⟨h_ne_zero_hyp_1122, h_ne_zero_hyp_1968⟩ := combinatorics_graph_ne_zero_of_prime_lem_14 (H.v 0 IsCoreArithmeticExistsPred468) z g P0 CoreArithmeticNs3418 (hs IsCoreArithmeticExistsPred468 h_lt_hyp_894)
  have hP0 : P0 ≠ 0 := fun h => h_ne_zero_hyp_1122 (by rw [h, map_zero])
  have h_ne_zero_hyp_604 : CoreArithmeticNs3418 ≠ 0 := fun h => h_ne_zero_hyp_1968 (by rw [h, map_zero])
  obtain ⟨k, k', h_integral_hyp_2⟩ := norm_lt_of_prime_lem_10 c hc1 b hw.1 P0 CoreArithmeticNs3418 hP0 h_ne_zero_hyp_604
  obtain ⟨r, hr1, h_step_hyp_53530⟩ := hw.2 g hg
  obtain ⟨h_step_hyp_18308, hA1, he1, h_lt_hyp_1600, hP1, h_step_hyp_9322⟩ := h_integral_hyp_2 r hr1
  obtain ⟨matrix_linear_eq_zero_lem_828, hA2, matrix_linear_eq_lem_6442, h_step_hyp_54484, hP2, h_le_hyp_5894⟩ := h_integral_hyp_2 _ h_lt_hyp_1600
  have CoreArithmeticNs3954 := h_step_hyp_53530 h_step_hyp_18308 hA1 he1
  have G2 := h_step_hyp_53530 matrix_linear_eq_zero_lem_828 hA2 (he1.trans matrix_linear_eq_lem_6442)
  have L1 := log_coeff_eq_of_prime_lem H.toCoreArithmeticNs228 h_step_hyp_18308 hA1 g P0 CoreArithmeticNs3418 (hs h_step_hyp_18308 hA1) k k' hP1 h_step_hyp_9322
  have L2 := log_coeff_eq_of_prime_lem H.toCoreArithmeticNs228 matrix_linear_eq_zero_lem_828 hA2 g P0 CoreArithmeticNs3418 (hs matrix_linear_eq_zero_lem_828 hA2) k k' hP2 h_le_hyp_5894
  have h_step_hyp_49996 : ((k : ℤ) - k') = (if b then IsPolynomialRingsIffPred48 (w g) else -IsPolynomialRingsIffPred48 (w g)) := by
    have hp1 : 0 < ‖h_step_hyp_18308‖ := norm_pos_iff.2 hA1.2.1
    have hp2 : 0 < ‖matrix_linear_eq_zero_lem_828‖ := norm_pos_iff.2 hA2.2.1
    cases b
    · have hc : c ≠ 0 := hw.1 rfl
      simp only [Bool.false_eq_true, if_false, norm_div] at CoreArithmeticNs3954 G2 matrix_linear_eq_lem_6442 ⊢
      rw [Real.log_div (norm_ne_zero_iff.2 hc) hp1.ne'] at CoreArithmeticNs3954
      rw [Real.log_div (norm_ne_zero_iff.2 hc) hp2.ne'] at G2
      have hlt : ‖matrix_linear_eq_zero_lem_828‖ < ‖h_step_hyp_18308‖ := by
        rwa [div_lt_div_iff_of_pos_left (norm_pos_iff.2 hc) hp1 hp2] at matrix_linear_eq_lem_6442
      have hl : Real.log ‖matrix_linear_eq_zero_lem_828‖ < Real.log ‖h_step_hyp_18308‖ := Real.log_lt_log hp2 hlt
      have h0 : ((k : ℝ) - k' + IsPolynomialRingsIffPred48 (w g)) * (Real.log ‖h_step_hyp_18308‖ - Real.log ‖matrix_linear_eq_zero_lem_828‖) = 0 := by
        linear_combination (CoreArithmeticNs3954 - L1) - (G2 - L2)
      rcases mul_eq_zero.1 h0 with h | h
      · exact_mod_cast (by linarith : ((k : ℝ) - k') = -(IsPolynomialRingsIffPred48 (w g) : ℝ))
      · linarith
    · simp only [if_true] at CoreArithmeticNs3954 G2 matrix_linear_eq_lem_6442 ⊢
      have hl : Real.log ‖h_step_hyp_18308‖ < Real.log ‖matrix_linear_eq_zero_lem_828‖ := Real.log_lt_log hp1 matrix_linear_eq_lem_6442
      have h0 : ((k : ℝ) - k' - IsPolynomialRingsIffPred48 (w g)) * (Real.log ‖h_step_hyp_18308‖ - Real.log ‖matrix_linear_eq_zero_lem_828‖) = 0 := by
        linear_combination (CoreArithmeticNs3954 - L1) - (G2 - L2)
      rcases mul_eq_zero.1 h0 with h | h
      · exact_mod_cast (by linarith : ((k : ℝ) - k') = (IsPolynomialRingsIffPred48 (w g) : ℝ))
      · linarith
  have hq' : q ((k : ℤ) - k') := by rw [h_step_hyp_49996]; exact hq
  have hx0 : x ≠ 0 := (hL h_step_hyp_18308 hA1 k k' hP1 h_step_hyp_9322 hq').1
  refine ⟨hx0, ?_⟩
  rw [← h_step_hyp_49996]
  obtain ⟨convexMeasureDef_866, h_step_hyp_58294, h_step_hyp_40786⟩ := hw.2 x hx0
  by_contra hlt
  push_neg at hlt
  set B : ℝ := (IsPolynomialRingsIffPred48 (w x) : ℝ) with hB
  set δ : ℝ := L ((k : ℤ) - k') - matrixLinearDef_900 (w x) with hδ
  have prop_fld_1244 : 0 < δ := by rw [hδ]; linarith
  have hB1 : 0 < |B| + 1 := by positivity
  have matrix_linear_eq_lem_5150 : Real.exp (-(δ / (|B| + 1))) < 1 :=
    Real.exp_lt_one_iff.2 (by rw [neg_lt_zero]; positivity)
  obtain ⟨ρ, hA, he, matrix_linear_eq_zero_lem_1192, hP, hQ⟩ := h_integral_hyp_2 (max convexMeasureDef_866 (Real.exp (-(δ / (|B| + 1)))))
    (max_lt h_step_hyp_58294 matrix_linear_eq_lem_5150)
  rw [max_lt_iff] at he
  have h_lt_hyp_36 : 0 < ‖if b then ρ else c / ρ‖ := (Real.exp_pos _).trans he.2
  have h_log_le_hyp_998 : Real.log ‖if b then ρ else c / ρ‖ < 0 := Real.log_neg h_lt_hyp_36 matrix_linear_eq_zero_lem_1192
  have h_log_hyp_282 : -(δ / (|B| + 1)) < Real.log ‖if b then ρ else c / ρ‖ :=
    (Real.lt_log_iff_exp_lt h_lt_hyp_36).2 he.2
  have h_ne_zero_hyp_1812 := h_step_hyp_40786 ρ hA he.1
  have h_le_hyp_5122 := (hL ρ hA k k' hP hQ hq').2
  rw [h_ne_zero_hyp_1812] at h_le_hyp_5122
  have h1 : B * Real.log ‖if b then ρ else c / ρ‖ ≤
      |B| * (-Real.log ‖if b then ρ else c / ρ‖) := by
    rw [← abs_of_neg h_log_le_hyp_998, ← abs_mul]
    exact le_abs_self _
  have h2 : |B| * (-Real.log ‖if b then ρ else c / ρ‖) ≤ |B| * (δ / (|B| + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h3 : |B| * (δ / (|B| + 1)) < δ := by
    rw [mul_div_assoc', div_lt_iff₀ hB1]
    nlinarith [abs_nonneg B]
  have h4 : L ((k : ℤ) - k') ≤ matrixLinearDef_900 (w x) + B * Real.log ‖if b then ρ else c / ρ‖ := by
    rw [hB]; exact h_le_hyp_5122
  linarith

theorem log_norm_eq_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : ComplexAnalyticNs64 l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (hc : ∀ t : PadicAlgCl p, IsPolynomialRingsIffPred48 (w (algebraMap (PadicAlgCl p) F t)) = 0) (t : PadicAlgCl p)
    (ht : t ≠ 0) : matrixLinearDef_900 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  have coeff_ne_zero_of_val_lem : algebraMap (PadicAlgCl p) F t ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).2 ht
  obtain ⟨r, hr1, hρ⟩ := hw.2 _ coeff_ne_zero_of_val_lem
  have h_step_hyp_14172 : ‖c‖ < 1 := H.thin
  have key : ∃ ρ : PadicAlgCl p, ConvexMeasureNs1540 c 0 ρ ∧ r < ‖if b then ρ else c / ρ‖ := by
    cases b with
    | true =>
      obtain ⟨ρ, h1, h2⟩ := norm_lt_of_prime_lem_30 p (max (max r ‖c‖) (1 / 2)) 1
        (lt_max_of_lt_right (by norm_num)) (max_lt (max_lt hr1 h_step_hyp_14172) (by norm_num))
      have hh : (1 / 2 : ℝ) < ‖ρ‖ := lt_of_le_of_lt (le_max_right _ _) h1
      refine ⟨ρ, ⟨Or.inr rfl, ?_, h2, ?_⟩, ?_⟩
      · intro h0
        rw [h0, norm_zero] at hh
        linarith
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h1
      · rw [if_pos rfl]
        exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h1
    | false =>
      have hc0 : c ≠ 0 := hw.1 rfl
      have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
      have h_lt_hyp_344 : 0 < max r ‖c‖ := lt_of_lt_of_le hcpos (le_max_right _ _)
      have hm1 : max r ‖c‖ < 1 := max_lt hr1 h_step_hyp_14172
      have hy : ‖c‖ < min 1 (‖c‖ / max r ‖c‖) :=
        lt_min h_step_hyp_14172 (by rw [lt_div_iff₀ h_lt_hyp_344]; nlinarith)
      obtain ⟨ρ, h1, h2⟩ := norm_lt_of_prime_lem_30 p ‖c‖ (min 1 (‖c‖ / max r ‖c‖)) hcpos hy
      have h_lt_hyp_184 : 0 < ‖ρ‖ := hcpos.trans h1
      refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 h_lt_hyp_184, lt_of_lt_of_le h2 (min_le_left _ _), ?_⟩, ?_⟩
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact h1
      · have h3 : ‖ρ‖ < ‖c‖ / max r ‖c‖ := lt_of_lt_of_le h2 (min_le_right _ _)
        rw [lt_div_iff₀ h_lt_hyp_344] at h3
        rw [if_neg (by decide), norm_div, lt_div_iff₀ h_lt_hyp_184]
        nlinarith [le_max_left r ‖c‖]
  obtain ⟨ρ, hA, hgt⟩ := key
  have h := hρ ρ hA hgt
  rw [H.norm, hc t] at h
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  linarith

end CombinatoricsGraphNs222
theorem CombinatoricsGraphNs222 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D)
    (e : Σ x, (A.S x).Dir) (hc : A.c (A.core_arithmetic_eq_lem_4396 e).1 ≠ 0) : TensorRestricts (A.S e.1) e.2 := by
  classical
  obtain ⟨i, b, hib⟩ : ∃ i b, A.core_arithmetic_eq_lem_4396 e = (i, b) := ⟨_, _, rfl⟩
  have hci : A.c i ≠ 0 := by rw [hib] at hc; exact hc
  have hW : (A.H i).Germ b ((A.S e.1).w e.2) := by
    have h := (A.germ e).1
    rw [hib] at h
    exact h
  obtain ⟨h_ne_zero_hyp_520, h_le_hyp_5262, hst⟩ := A.prop_fld_1790 i
  have hst' : ∀ a ρ, ConvexMeasureNs1540 (A.c i) a ρ → (A.H i).v a ρ
      (D (A.z i) / (algebraMap (PadicAlgCl p) F h_ne_zero_hyp_520 * A.z i) - 1) < 1 := by
    intro a ρ h
    have h1 := hst a ρ h
    rwa [if_neg hci] at h1
  have hconst : ∀ t : PadicAlgCl p, t ≠ 0 →
      matrixLinearDef_900 ((A.S e.1).w e.2 (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ :=
    fun t ht => CombinatoricsGraphNs222.log_norm_eq_of_prime_lem_8 (A.H i) b _ hW (fun t => (A.S e.1).const e.2 t) t ht
  have hbound : ∀ g : F, g ≠ 0 → ∀ τ : PadicAlgCl p,
      ‖((IsPolynomialRingsIffPred48 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ≠ ‖τ‖ →
      D g / g - algebraMap (PadicAlgCl p) F (h_ne_zero_hyp_520 * τ) ≠ 0 ∧
      Real.log (‖h_ne_zero_hyp_520‖ * max ‖((IsPolynomialRingsIffPred48 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ‖τ‖) ≤
        matrixLinearDef_900 ((A.S e.1).w e.2 (D g / g - algebraMap (PadicAlgCl p) F (h_ne_zero_hyp_520 * τ))) := by
    intro g hg τ hτ
    obtain ⟨P0, CoreArithmeticNs3418, hs, -⟩ := (A.H i).split g hg
    have hn : ‖(((if b then IsPolynomialRingsIffPred48 ((A.S e.1).w e.2 g) else -IsPolynomialRingsIffPred48 ((A.S e.1).w e.2 g)) : ℤ) :
        PadicAlgCl p)‖ = ‖((IsPolynomialRingsIffPred48 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ := by
      split_ifs <;> simp
    have key := CombinatoricsGraphNs222.combinatorics_graph_prop_of_prime_norm_lem (A.H i) b _ hW g hg P0 CoreArithmeticNs3418 (fun ρ hρ => hs 0 ρ hρ)
      (D g / g - algebraMap (PadicAlgCl p) F (h_ne_zero_hyp_520 * τ))
      (fun n : ℤ => ‖(n : PadicAlgCl p)‖ ≠ ‖τ‖)
      (fun n : ℤ => Real.log (‖h_ne_zero_hyp_520‖ * max ‖(n : PadicAlgCl p)‖ ‖τ‖))
      (fun ρ hρ k k' hP hQ hq => CombinatoricsGraphNs222.combinatorics_graph_prop_of_prime_lem_6 (A.H i).toCoreArithmeticNs228 h_ne_zero_hyp_520 h_le_hyp_5262 hst' ρ hρ g hg
        P0 CoreArithmeticNs3418 (hs 0 ρ hρ) k k' hP hQ τ hq)
      (by rw [hn]; exact hτ)
    beta_reduce at key
    rw [hn] at key
    exact key
  refine ⟨h_ne_zero_hyp_520, h_le_hyp_5262, fun g hg => ⟨?_, ?_⟩⟩
  · by_cases hm : IsPolynomialRingsIffPred48 ((A.S e.1).w e.2 g) = 0
    · rw [hm]
      simp
    have h_nat_deg_hyp_70 : ((IsPolynomialRingsIffPred48 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) ≠ 0 := Int.cast_ne_zero.2 hm
    have h0 : ‖((IsPolynomialRingsIffPred48 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ≠ ‖(0 : PadicAlgCl p)‖ := by
      rw [norm_zero]
      exact norm_ne_zero_iff.2 h_nat_deg_hyp_70
    obtain ⟨coeff_ne_zero_of_val_lem, hle⟩ := hbound g hg 0 h0
    simp only [mul_zero, map_zero, sub_zero, norm_zero] at coeff_ne_zero_of_val_lem hle
    have e1 : ((IsPolynomialRingsIffPred48 ((A.S e.1).w e.2 g) : ℤ) : F) * algebraMap (PadicAlgCl p) F h_ne_zero_hyp_520 =
        algebraMap (PadicAlgCl p) F (((IsPolynomialRingsIffPred48 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * h_ne_zero_hyp_520) := by
      rw [map_mul, map_intCast]
    have artin_galois_eq_lem_782 : ((IsPolynomialRingsIffPred48 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * h_ne_zero_hyp_520 ≠ 0 := mul_ne_zero h_nat_deg_hyp_70 h_le_hyp_5262
    rw [e1, CombinatoricsGraphNs222.combinatorics_graph_iff_of_prime_lem_2 (A.S e.1) e.2
      ((_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).2 artin_galois_eq_lem_782) coeff_ne_zero_of_val_lem, hconst _ artin_galois_eq_lem_782, norm_mul]
    rw [max_eq_left (norm_nonneg _)] at hle
    rwa [mul_comm]
  · intro κ hκ
    have hκ' : κ ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.map_zero] at hκ
      exact absurd hκ (not_lt.2 zero_le)
    have h_step_hyp_19388 : algebraMap (PadicAlgCl p) F κ ≠ 0 := (_root_.map_ne_zero _).2 hκ'
    have h_step_hyp_25076 : ‖((IsPolynomialRingsIffPred48 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ = ‖κ / h_ne_zero_hyp_520‖ := by
      by_contra coeff_ne_zero_of_val_lem
      obtain ⟨hx, hle⟩ := hbound g hg (κ / h_ne_zero_hyp_520) coeff_ne_zero_of_val_lem
      rw [mul_div_cancel₀ _ h_le_hyp_5262] at hx hle
      have hle' : (A.S e.1).polynomial_rings_lt_lem_158 (algebraMap (PadicAlgCl p) F κ) ≤
          (A.S e.1).polynomial_rings_lt_lem_158 (D g / g - algebraMap (PadicAlgCl p) F κ) := by
        rw [CombinatoricsGraphNs222.combinatorics_graph_iff_of_prime_lem_2 (A.S e.1) e.2 h_step_hyp_19388 hx, hconst κ hκ']
        refine le_trans ?_ hle
        apply Real.log_le_log (norm_pos_iff.2 hκ')
        have h2 : ‖κ‖ = ‖h_ne_zero_hyp_520‖ * ‖κ / h_ne_zero_hyp_520‖ := by
          rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 h_le_hyp_5262)]
        rw [h2]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      exact absurd hκ (not_lt.2 hle')
    have h_nat_deg_hyp_70 : ((IsPolynomialRingsIffPred48 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) ≠ 0 := by
      intro h
      rw [h, norm_zero, eq_comm, norm_eq_zero] at h_step_hyp_25076
      exact div_ne_zero hκ' h_le_hyp_5262 h_step_hyp_25076
    have artin_galois_eq_lem_782 : ((IsPolynomialRingsIffPred48 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * h_ne_zero_hyp_520 ≠ 0 := mul_ne_zero h_nat_deg_hyp_70 h_le_hyp_5262
    have hnorm : ‖((IsPolynomialRingsIffPred48 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * h_ne_zero_hyp_520‖ = ‖κ‖ := by
      rw [norm_mul, h_step_hyp_25076, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 h_le_hyp_5262)]
    have e1 : ((IsPolynomialRingsIffPred48 ((A.S e.1).w e.2 g) : ℤ) : F) * algebraMap (PadicAlgCl p) F h_ne_zero_hyp_520 =
        algebraMap (PadicAlgCl p) F (((IsPolynomialRingsIffPred48 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * h_ne_zero_hyp_520) := by
      rw [map_mul, map_intCast]
    have hm0 : algebraMap (PadicAlgCl p) F (((IsPolynomialRingsIffPred48 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * h_ne_zero_hyp_520)
        ≠ 0 := (_root_.map_ne_zero _).2 artin_galois_eq_lem_782
    rw [e1]
    apply le_antisymm
    · rw [CombinatoricsGraphNs222.combinatorics_graph_iff_of_prime_lem_2 (A.S e.1) e.2 hm0 h_step_hyp_19388, hconst _ artin_galois_eq_lem_782, hconst _ hκ', hnorm]
    · rw [CombinatoricsGraphNs222.combinatorics_graph_iff_of_prime_lem_2 (A.S e.1) e.2 h_step_hyp_19388 hm0, hconst _ artin_galois_eq_lem_782, hconst _ hκ', hnorm]

theorem combinatorics_graph_eq_lem_3810 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) : IsPolynomialRingsIffPred48 (x / y) = IsPolynomialRingsIffPred48 x - IsPolynomialRingsIffPred48 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_div]
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [toAdd_div]
  change -((Multiplicative.toAdd a).2 - (Multiplicative.toAdd b).2) =
    -(Multiplicative.toAdd a).2 - -(Multiplicative.toAdd b).2
  ring

theorem combinatorics_graph_ne_zero_lem_128 (x : Γ) (h0 : matrixLinearDef_900 x = 0) (h1 : 1 < x) : IsPolynomialRingsIffPred48 x < 0 := by
  have hx : x ≠ 0 := by rintro rfl; exact absurd h1 (by simp)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one] at h1
  have h2 := Prod.Lex.lt_iff.mp h1
  change (Multiplicative.toAdd a).1 = 0 at h0
  change -(Multiplicative.toAdd a).2 < 0
  rcases h2 with h2 | ⟨_, h2⟩
  · exact absurd h2 (by change ¬ (0:ℝ) < (Multiplicative.toAdd a).1; rw [h0]; exact lt_irrefl 0)
  · change (0:ℤ) < (Multiplicative.toAdd a).2 at h2
    omega

theorem combinatorics_graph_exists_of_prime_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D)
    (hF : IsDerivNormExistsPred D) (g h : F) (hD : D (g / h) ≠ 0) :
    ∃ i a, ArtinGaloisNs846 (A.c i) a ∧ 0 < IsPolynomialRingsIffPred48 ((A.H i).u a (g / h)) ∧
      (IsPolynomialRingsIffPred48 ((A.H i).u a g) ≠ 0 ∨ IsPolynomialRingsIffPred48 ((A.H i).u a h) ≠ 0) := by
  have hg : g ≠ 0 := by rintro rfl; simp at hD
  have hh : h ≠ 0 := by rintro rfl; simp at hD
  have hex : ∃ u, Place (PadicAlgCl p) u ∧ ¬ u (h / g) ≤ 1 := by
    by_contra hn
    push Not at hn
    obtain ⟨c, hc⟩ := hF.const (h / g) hn
    apply hD
    have hq : g / h = algebraMap (PadicAlgCl p) F c⁻¹ := by
      rw [map_inv₀, ← hc, inv_div]
    rw [hq, Derivation.map_algebraMap]
  obtain ⟨u, hu, hu1⟩ := hex
  have matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 (u (h / g)) ≠ 0 := (combinatorics_graph_ne_zero_lem_128 _ (hu.1 _) (not_le.mp hu1)).ne
  obtain ⟨i, a, ha, hiff⟩ := A.all u hu ⟨_, matrix_linear_eq_lem_1488⟩
  refine ⟨i, a, ha, ?_⟩
  have core_arithmetic_eq_lem_15176 := ((A.H i).place a ha).1
  have hv1 : 1 < (A.H i).u a (h / g) := not_le.mp (fun hle => hu1 ((hiff _).mpr hle))
  have hneg := combinatorics_graph_ne_zero_lem_128 _ (core_arithmetic_eq_lem_15176.1 _) hv1
  have hg0 : (A.H i).u a g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have infPlaceFinPlaceDiscrDef : (A.H i).u a h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rw [map_div₀, combinatorics_graph_eq_lem_3810 _ _ infPlaceFinPlaceDiscrDef hg0] at hneg
  rw [map_div₀, combinatorics_graph_eq_lem_3810 _ _ hg0 infPlaceFinPlaceDiscrDef]
  refine ⟨by omega, ?_⟩
  by_contra hc
  push Not at hc
  omega

theorem abs_exists_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D)
    (base : Set F) (hb : base.Finite) :
    {j | A.c j ≠ 0 ∨ ∃ a, ArtinGaloisNs846 (A.c j) a ∧ ∃ g ∈ base, IsPolynomialRingsIffPred48 ((A.H j).u a g) ≠ 0}.Finite := by
  classical
  have := A.finite
  have h1 : {j | A.c j ≠ 0}.Finite := by
    refine (Set.finite_range fun coreArithmeticDef_2134 : A.V × Bool =>
      (A.core_arithmetic_eq_lem_4396 ⟨coreArithmeticDef_2134.1, (A.two coreArithmeticDef_2134.1).choose coreArithmeticDef_2134.2⟩).1).subset ?_
    intro j hj
    obtain ⟨e, he⟩ := A.combinatorics_graph_eq_lem_462 j true (fun h => absurd h (by simp))
    obtain ⟨b, hb'⟩ := (A.two e.1).choose_spec e.2 (by
      rw [show (⟨e.1, e.2⟩ : Σ x, (A.S x).Dir) = e from rfl, he]; exact hj)
    refine ⟨(e.1, b), ?_⟩
    show (A.core_arithmetic_eq_lem_4396 ⟨e.1, (A.two e.1).choose b⟩).1 = j
    rw [← hb']
    rw [show (⟨e.1, e.2⟩ : Σ x, (A.S x).Dir) = e from rfl, he]
  have h2 : (⋃ g ∈ base, {i | ∃ a, ArtinGaloisNs846 (A.c i) a ∧ IsPolynomialRingsIffPred48 ((A.H i).u a g) ≠ 0}).Finite :=
    hb.biUnion fun g _ => A.abs_sum_le_of_matrix_det_lem g
  refine (h1.union h2).subset ?_
  rintro j (hj | ⟨a, ha, g, hg, hga⟩)
  · exact Or.inl hj
  · exact Or.inr (Set.mem_biUnion hg ⟨a, ha, hga⟩)


end CombinatoricsGraphNs606

end Arithmetic2.ArtinGaloisNs304
