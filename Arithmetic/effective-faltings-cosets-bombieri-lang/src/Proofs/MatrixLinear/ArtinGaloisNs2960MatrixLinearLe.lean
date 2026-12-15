module
public import Proofs.ArtinGalois.ArtinGaloisNs2960GaloisCardStruct
public import Proofs.WittSubspace.LocEqCoprime4

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2.WittSubspaceWeightNs10.Core NumberField IsDedekindDomain WithZero

theorem matrix_linear_le_lem_1500 {x : ℤᵐ⁰} (hx : x ≠ 0) : ∃ a : ℤ, x = exp a := ⟨log x, (exp_log hx).symm⟩

theorem mvpoly_poly_prime_spectrum_le_lem {x : ℤᵐ⁰} (h : x < 1) : x ≤ exp (-1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le'
  obtain ⟨a, rfl⟩ := matrix_linear_le_lem_1500 hx
  have ha : a < 0 := exp_lt_exp.1 (h : exp a < exp 0)
  exact exp_le_exp.2 (by omega)

theorem matrix_linear_lt_lem_140 : (exp (-1 : ℤ) : ℤᵐ⁰) < 1 :=
  (exp_lt_exp.2 (by norm_num : (-1 : ℤ) < 0) : exp (-1 : ℤ) < exp 0)

theorem matrix_linear_eq_lem_5940 {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) {x y : K} (h : v y < v x) :
    v (x + y) = v x := by
  have h1 : v (x + y) ≤ v x := (v.map_add x y).trans (max_le le_rfl h.le)
  have h2 : v x ≤ max (v (x + y)) (v y) := by simpa using v.map_sub (x + y) y
  rcases le_max_iff.1 h2 with h3 | h3
  · exact le_antisymm h1 h3
  · exact absurd h3 (not_le.2 h)

theorem val_le_lem_250 {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) {x p : K} (hp : v p = exp (-1))
    (hx : v x < 1) : v (x / p) ≤ 1 := by
  rcases eq_or_ne (v x) 0 with h0 | h0
  · rw [map_div₀, h0, zero_div]; exact zero_le'
  obtain ⟨a, ha⟩ := matrix_linear_le_lem_1500 h0
  have h1 : a < 0 := exp_lt_exp.1 (show exp a < exp 0 by rw [← ha]; exact hx)
  rw [map_div₀, ha, hp, ← exp_sub]
  exact (exp_le_exp.2 (by omega) : exp (a - -1) ≤ exp 0)

section
variable {L : Type} [Field L] [NumberField L] {w : CoreArithmeticInjNs2 L}

private theorem val_le_lem_66 {g : L ≃ₐ[ℚ] L} (hg : IsCoreArithmeticLePred428 w g) {y : L}
    (hy : w.valuation L y ≤ 1) : w.valuation L (g y) ≤ 1 := by
  have e : g y = (g y - y) + y := by ring
  rw [e]
  exact ((w.valuation L).map_add _ _).trans (max_le (hg y hy).le hy)

private theorem val_lt_lem_168 {g : L ≃ₐ[ℚ] L} (hg : IsCoreArithmeticLePred428 w g) {y : L}
    (hy : w.valuation L y < 1) : w.valuation L (g y) < 1 := by
  have e : g y = (g y - y) + y := by ring
  rw [e]
  exact lt_of_le_of_lt ((w.valuation L).map_add _ _) (max_lt (hg y hy.le) hy)

theorem val_eq_lem_128 {g : L ≃ₐ[ℚ] L} (hg : IsCoreArithmeticLePred428 w g) {y : L}
    (hy : w.valuation L y = 1) : w.valuation L (g y) = 1 := by
  have e : g y = y + (g y - y) := by ring
  rw [e, matrix_linear_eq_lem_5940 _ (by rw [hy]; exact hg y hy.le), hy]

theorem matrix_linear_eq_lem_10274 : IsCoreArithmeticLePred428 w (1 : L ≃ₐ[ℚ] L) := by
  unfold IsCoreArithmeticLePred428
  intro y _
  simp

theorem matrix_linear_eq_lem_13074 {g h : L ≃ₐ[ℚ] L} (hg : IsCoreArithmeticLePred428 w g) (hh : IsCoreArithmeticLePred428 w h) : IsCoreArithmeticLePred428 w (g * h) := by
  unfold IsCoreArithmeticLePred428
  intro y hy
  have e : (g * h) y - y = (g (h y) - h y) + (h y - y) := by rw [AlgEquiv.mul_apply]; ring
  rw [e]
  exact lt_of_le_of_lt ((w.valuation L).map_add _ _)
    (max_lt (hg (h y) (val_le_lem_66 hh hy)) (hh y hy))

theorem abs_eq_lem_850 {g : L ≃ₐ[ℚ] L} (hg : IsCoreArithmeticLePred428 w g) (n : ℕ) : IsCoreArithmeticLePred428 w (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact matrix_linear_eq_lem_10274
  | succ n ih => rw [pow_succ]; exact matrix_linear_eq_lem_13074 ih hg

theorem matrix_linear_eq_lem_1540 {g : L ≃ₐ[ℚ] L} (hg : IsCoreArithmeticLePred428 w g) : IsCoreArithmeticLePred428 w g⁻¹ := by
  have h1 : g ^ (orderOf g - 1) * g = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
  rw [← eq_inv_of_mul_eq_one_left h1]
  exact abs_eq_lem_850 hg _

variable (w) in
def matrixLinearDef_1318 : Subgroup (L ≃ₐ[ℚ] L) where
  carrier := {g | IsCoreArithmeticLePred428 w g}
  one_mem' := matrix_linear_eq_lem_10274
  mul_mem' ha hb := matrix_linear_eq_lem_13074 ha hb
  inv_mem' ha := matrix_linear_eq_lem_1540 ha

theorem val_iff_lem_330 {g : L ≃ₐ[ℚ] L} : g ∈ matrixLinearDef_1318 w ↔ IsCoreArithmeticLePred428 w g := Iff.rfl

theorem val_eq_lem_242 {g : L ≃ₐ[ℚ] L} (hg : IsCoreArithmeticLePred428 w g) {π : L}
    (hπ : w.valuation L π = exp (-1)) : w.valuation L (g π) = exp (-1) := by
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  have key : ∀ f : L ≃ₐ[ℚ] L, IsCoreArithmeticLePred428 w f → w.valuation L (f π) ≤ exp (-1) := fun f hf =>
    mvpoly_poly_prime_spectrum_le_lem (val_lt_lem_168 hf (by rw [hπ]; exact matrix_linear_lt_lem_140))
  obtain ⟨a, ha⟩ := matrix_linear_le_lem_1500 ((Valuation.ne_zero_iff _).2 ((map_ne_zero g).2 nat_deg_lt_fld_2))
  obtain ⟨b, hb⟩ := matrix_linear_le_lem_1500 ((Valuation.ne_zero_iff _).2 ((map_ne_zero g⁻¹).2 nat_deg_lt_fld_2))
  have h1 : a ≤ -1 := exp_le_exp.1 (ha ▸ key g hg)
  have h2 : b ≤ -1 := exp_le_exp.1 (hb ▸ key g⁻¹ (matrix_linear_eq_lem_1540 hg))
  have hs : g (g⁻¹ π / π) = π / g π := by
    rw [map_div₀, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have h3 := val_le_lem_66 hg (y := g⁻¹ π / π) (by
    rw [map_div₀, hb, hπ, ← exp_sub]
    exact (exp_le_exp.2 (by omega) : exp (b - -1) ≤ exp 0))
  rw [hs, map_div₀, hπ, ha, ← exp_sub] at h3
  have h4 : -1 - a ≤ 0 := exp_le_exp.1 (h3 : exp (-1 - a) ≤ exp 0)
  rw [ha, show a = -1 by omega]

theorem val_eq_lem_422 {g : L ≃ₐ[ℚ] L} (hg : IsCoreArithmeticLePred428 w g) (y : L) :
    w.valuation L (g y) = w.valuation L y := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have h_step_hyp_47140 := val_eq_lem_242 hg hπ
  obtain ⟨j, hj⟩ := matrix_linear_le_lem_1500 ((Valuation.ne_zero_iff _).2 hy)
  obtain ⟨c, hc⟩ := matrix_linear_le_lem_1500 ((Valuation.ne_zero_iff _).2 ((map_ne_zero g).2 hy))
  have deriv_coeff_nat_deg_le_lem_6 : (exp (-1 : ℤ) : ℤᵐ⁰) ^ j = exp (-j) := by
    have coeff_ne_zero_of_val_lem : (exp (-1 : ℤ) : ℤᵐ⁰) ^ j ≠ 0 := zpow_ne_zero j exp_ne_zero
    rw [← exp_log coeff_ne_zero_of_val_lem, log_zpow, log_exp, smul_eq_mul, mul_neg_one]
  have hu : w.valuation L (y * π ^ j) = 1 := by
    rw [map_mul, map_zpow₀, hj, hπ, deriv_coeff_nat_deg_le_lem_6, ← exp_add]
    exact (congrArg exp (by ring : j + -j = 0) : exp (j + -j) = exp 0)
  have hgu := val_eq_lem_128 hg hu
  rw [map_mul, map_zpow₀, map_mul, map_zpow₀, hc, h_step_hyp_47140, deriv_coeff_nat_deg_le_lem_6, ← exp_add] at hgu
  have h5 : c + -j = 0 := exp_injective (hgu : exp (c + -j) = exp 0)
  rw [hc, hj, show c = j by omega]

variable (w) in
def idealValDef_2 : Ideal (w.valuation L).integer where
  carrier := {a | w.valuation L a < 1}
  add_mem' {a b} ha hb := by
    show w.valuation L ((a + b : (w.valuation L).integer) : L) < 1
    rw [AddMemClass.coe_add]
    exact lt_of_le_of_lt ((w.valuation L).map_add _ _) (max_lt ha hb)
  zero_mem' := by
    show w.valuation L ((0 : (w.valuation L).integer) : L) < 1
    simp
  smul_mem' c a ha := by
    show w.valuation L ((c • a : (w.valuation L).integer) : L) < 1
    rw [smul_eq_mul, MulMemClass.coe_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (((w.valuation L).mem_integer_iff _).1 c.2)) ha

theorem prime_val_iff_lem {a : (w.valuation L).integer} : a ∈ idealValDef_2 w ↔ w.valuation L a < 1 := Iff.rfl

instance h_step_hyp_39272 : (idealValDef_2 w).IsPrime where
  ne_top' h := by
    have h1 : (1 : (w.valuation L).integer) ∈ idealValDef_2 w := by rw [h]; exact Submodule.mem_top
    rw [prime_val_iff_lem] at h1
    simp at h1
  mem_or_mem' {a b} hab := by
    rw [prime_val_iff_lem, MulMemClass.coe_mul, map_mul] at hab
    rw [prime_val_iff_lem, prime_val_iff_lem]
    have ha := ((w.valuation L).mem_integer_iff _).1 a.2
    have hb := ((w.valuation L).mem_integer_iff _).1 b.2
    by_contra hc
    push_neg at hc
    rw [le_antisymm ha hc.1, le_antisymm hb hc.2, one_mul] at hab
    exact lt_irrefl _ hab

def valDef_26 (π : L) (hπ : π ≠ 0) (g : matrixLinearDef_1318 w) : (w.valuation L).integer :=
  ⟨(g : L ≃ₐ[ℚ] L) π / π, ((w.valuation L).mem_integer_iff _).2 (le_of_eq (by
    rw [map_div₀, val_eq_lem_422 (val_iff_lem_330.1 g.2),
      div_self ((Valuation.ne_zero_iff _).2 hπ)]))⟩

theorem matrix_linear_eq_lem_4976 (π : L) (hπ : π ≠ 0) (g : matrixLinearDef_1318 w) :
    (valDef_26 π hπ g : L) = (g : L ≃ₐ[ℚ] L) π / π := rfl

theorem val_eq_lem_166 (π : L) (hπ : π ≠ 0) (g : matrixLinearDef_1318 w) :
    w.valuation L ((g : L ≃ₐ[ℚ] L) π / π) = 1 := by
  rw [map_div₀, val_eq_lem_422 (val_iff_lem_330.1 g.2), div_self ((Valuation.ne_zero_iff _).2 hπ)]

variable (w) in
def valDef_22 (π : L) (hπ : π ≠ 0) : matrixLinearDef_1318 w →* (w.valuation L).integer ⧸ idealValDef_2 w where
  toFun g := Ideal.Quotient.mk _ (valDef_26 π hπ g)
  map_one' := by
    rw [show valDef_26 π hπ 1 = 1 from Subtype.ext (by simp [matrix_linear_eq_lem_4976, hπ]), map_one]
  map_mul' g h := by
    rw [← map_mul, Ideal.Quotient.eq, prime_val_iff_lem, AddSubgroupClass.coe_sub, MulMemClass.coe_mul,
      matrix_linear_eq_lem_4976, matrix_linear_eq_lem_4976, matrix_linear_eq_lem_4976, Subgroup.coe_mul, AlgEquiv.mul_apply]
    have hg := val_iff_lem_330.1 g.2
    have hh : (h : L ≃ₐ[ℚ] L) π = ((h : L ≃ₐ[ℚ] L) π / π) * π := (div_mul_cancel₀ _ hπ).symm
    have ha := val_eq_lem_166 π hπ h
    generalize (h : L ≃ₐ[ℚ] L) π / π = a at hh ha
    rw [hh, map_mul, show (g : L ≃ₐ[ℚ] L) a * (g : L ≃ₐ[ℚ] L) π / π - (g : L ≃ₐ[ℚ] L) π / π * a =
      ((g : L ≃ₐ[ℚ] L) π / π) * ((g : L ≃ₐ[ℚ] L) a - a) by ring, map_mul, val_eq_lem_166 π hπ g, one_mul]
    exact hg a ha.le

theorem val_lt_lem_192 (π : L) (hπ : π ≠ 0) {g : matrixLinearDef_1318 w}
    (hg : valDef_22 w π hπ g = 1) : w.valuation L ((g : L ≃ₐ[ℚ] L) π / π - 1) < 1 := by
  change Ideal.Quotient.mk _ (valDef_26 π hπ g) = 1 at hg
  rw [← map_one (Ideal.Quotient.mk (idealValDef_2 w)), Ideal.Quotient.eq, prime_val_iff_lem,
    AddSubgroupClass.coe_sub, matrix_linear_eq_lem_4976, OneMemClass.coe_one] at hg
  exact hg

def sumDef_442 (h : L ≃ₐ[ℚ] L) (m : ℕ) (y : L) : L := (m : L)⁻¹ * ∑ j ∈ Finset.range m, (h ^ j) y

theorem matrix_linear_eq_lem_7282 {h : L ≃ₐ[ℚ] L} {m : ℕ} (hm : h ^ m = 1) (y : L) :
    h (sumDef_442 h m y) = sumDef_442 h m y := by
  unfold sumDef_442
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  have e1 := Finset.sum_range_succ (fun j => (h ^ j) y) m
  have e2 := Finset.sum_range_succ' (fun j => (h ^ j) y) m
  simp only [hm, pow_zero, AlgEquiv.one_apply] at e1 e2
  have matrix_linear_eq_lem_9940 : ∀ j : ℕ, h ((h ^ j) y) = (h ^ (j + 1)) y := fun j => by rw [pow_succ', AlgEquiv.mul_apply]
  simp only [matrix_linear_eq_lem_9940]
  linear_combination e1 - e2

theorem sum_mem_lem_198 {h : L ≃ₐ[ℚ] L} {m : ℕ} (hm : (m : L) ≠ 0) (y : L) :
    y - sumDef_442 h m y = (m : L)⁻¹ * ∑ j ∈ Finset.range m, (y - (h ^ j) y) := by
  unfold sumDef_442
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ hm, one_mul]

theorem inj_prop_of_card_val_lem {q : ℕ} (hw : Over w q) (hcard : Nat.card (L ≃ₐ[ℚ] L) < q) {π : L}
    (hπ : w.valuation L π = exp (-1)) (nat_deg_lt_fld_2 : π ≠ 0) : Function.Injective (valDef_22 w π nat_deg_lt_fld_2) := by
  rw [injective_iff_map_eq_one]
  intro h hχ
  have h_prod_mem_hyp_26 : IsCoreArithmeticLePred428 w (h : L ≃ₐ[ℚ] L) := val_iff_lem_330.1 h.2
  have hm0 : 0 < orderOf (h : L ≃ₐ[ℚ] L) := orderOf_pos _
  have matrix_linear_iff_lem_194 : orderOf (h : L ≃ₐ[ℚ] L) < q :=
    lt_of_le_of_lt (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard _)) hcard
  have h_cont_hyp_126 : w.valuation L ((orderOf (h : L ≃ₐ[ℚ] L) : L)⁻¹) = 1 := by
    rw [map_inv₀, Arithmetic2.WittSubspaceWeightNs10.Loc.val_eq_of_coprime_lem_4 hw
      (Nat.coprime_of_lt_prime hm0.ne' matrix_linear_iff_lem_194 hw.1), inv_one]
  have h_log_supp_eq_hyp_4 : (orderOf (h : L ≃ₐ[ℚ] L) : L) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have deriv_coeff_nat_deg_le_lem_6 : (h : L ≃ₐ[ℚ] L) ^ orderOf (h : L ≃ₐ[ℚ] L) = 1 := pow_orderOf_eq_one _
  have h_eq_hyp_3334 : ∀ y, w.valuation L y ≤ 1 →
      w.valuation L (y - sumDef_442 (h : L ≃ₐ[ℚ] L) (orderOf (h : L ≃ₐ[ℚ] L)) y) < 1 := by
    intro y hy
    rw [sum_mem_lem_198 h_log_supp_eq_hyp_4, map_mul, h_cont_hyp_126, one_mul]
    refine (w.valuation L).map_sum_lt one_ne_zero fun j _ => ?_
    rw [Valuation.map_sub_swap]
    exact abs_eq_lem_850 h_prod_mem_hyp_26 j y hy
  have h_eq_hyp_4880 : ∀ j : ℕ, w.valuation L (((h : L ≃ₐ[ℚ] L) ^ j) π / π - 1) < 1 := by
    intro j
    have := val_lt_lem_192 π nat_deg_lt_fld_2 (g := h ^ j) (by rw [map_pow, hχ, one_pow])
    simpa using this
  set p := sumDef_442 (h : L ≃ₐ[ℚ] L) (orderOf (h : L ≃ₐ[ℚ] L)) π with hp
  have h_val_hyp_94 : w.valuation L (π - p) ≤ exp (-1) * exp (-1) := by
    rw [hp, sum_mem_lem_198 h_log_supp_eq_hyp_4, map_mul, h_cont_hyp_126, one_mul]
    refine (w.valuation L).map_sum_le fun j _ => ?_
    have e : π - ((h : L ≃ₐ[ℚ] L) ^ j) π = π * -(((h : L ≃ₐ[ℚ] L) ^ j) π / π - 1) := by
      field_simp
      ring
    rw [e, map_mul, Valuation.map_neg, hπ]
    exact mul_le_mul' le_rfl (mvpoly_poly_prime_spectrum_le_lem (h_eq_hyp_4880 j))
  have hlt : w.valuation L (p - π) < w.valuation L π := by
    rw [Valuation.map_sub_swap, hπ]
    exact lt_of_le_of_lt h_val_hyp_94 (show exp (-1) * exp (-1) < exp (-1) from
      (exp_lt_exp.2 (by norm_num) : exp (-1 + -1 : ℤ) < exp (-1)))
  have h_step_hyp_45388 : w.valuation L p = exp (-1) := by
    have e : p = π + (p - π) := by ring
    rw [e, matrix_linear_eq_lem_5940 _ hlt, hπ]
  have hp0 : p ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h_step_hyp_45388
    exact exp_ne_zero h_step_hyp_45388.symm
  have h_eq_hyp_4194 : (h : L ≃ₐ[ℚ] L) p = p := matrix_linear_eq_lem_7282 deriv_coeff_nat_deg_le_lem_6 π
  have core_arithmetic_exists_lem_630 : ∀ n : ℕ, ∀ y, w.valuation L y ≤ 1 →
      w.valuation L ((h : L ≃ₐ[ℚ] L) y - y) ≤ exp (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => intro y hy; simpa using (h_prod_mem_hyp_26 y hy).le
    | succ n ih =>
      intro y hy
      set a := sumDef_442 (h : L ≃ₐ[ℚ] L) (orderOf (h : L ≃ₐ[ℚ] L)) y with ha
      have h_eq_hyp_8892 : (h : L ≃ₐ[ℚ] L) a = a := matrix_linear_eq_lem_7282 deriv_coeff_nat_deg_le_lem_6 y
      have hy1 := val_le_lem_250 (w.valuation L) h_step_hyp_45388 (h_eq_hyp_3334 y hy)
      have e : p * ((y - a) / p) = y - a := by field_simp
      calc w.valuation L ((h : L ≃ₐ[ℚ] L) y - y)
          = w.valuation L (p * ((h : L ≃ₐ[ℚ] L) ((y - a) / p) - (y - a) / p)) := by
            congr 1
            conv_lhs => rw [show y = a + p * ((y - a) / p) by rw [e]; ring]
            rw [map_add, map_mul, h_eq_hyp_8892, h_eq_hyp_4194]
            ring
        _ = exp (-1) * w.valuation L ((h : L ≃ₐ[ℚ] L) ((y - a) / p) - (y - a) / p) := by
            rw [map_mul, h_step_hyp_45388]
        _ ≤ exp (-1) * exp (-(n : ℤ)) := mul_le_mul' le_rfl (ih _ hy1)
        _ = exp (-((n + 1 : ℕ) : ℤ)) := by
            rw [← exp_add]
            congr 1
            push_cast
            ring
  have h_val_le_hyp : ∀ y, w.valuation L y ≤ 1 → (h : L ≃ₐ[ℚ] L) y = y := by
    intro y hy
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨c, hc⟩ := matrix_linear_le_lem_1500 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 coeff_ne_zero_of_val_lem))
    have h1 := core_arithmetic_exists_lem_630 ((-c).toNat + 1) y hy
    rw [hc] at h1
    have h2 := exp_le_exp.1 h1
    push_cast at h2
    omega
  have hfix : ∀ y, (h : L ≃ₐ[ℚ] L) y = y := by
    intro y
    by_cases hy : w.valuation L y ≤ 1
    · exact h_val_le_hyp y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    obtain ⟨c, hc⟩ := matrix_linear_le_lem_1500 ((Valuation.ne_zero_iff _).2 hy0)
    have hc0 : 0 < c := by
      rw [hc] at hy
      push_neg at hy
      exact exp_lt_exp.1 (hy : exp 0 < exp c)
    have hinv : w.valuation L y⁻¹ ≤ 1 := by
      rw [map_inv₀, hc, inv_exp]
      exact (exp_le_exp.2 (by omega) : exp (-c) ≤ exp 0)
    have h1 := h_val_le_hyp y⁻¹ hinv
    rw [map_inv₀] at h1
    exact inv_injective h1
  exact Subtype.ext (AlgEquiv.ext fun y => by simpa using hfix y)

end

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

open Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 WithZero in
theorem Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.matrix_linear_eq_lem_2718 : Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.GaloisCardStruct := by
  unfold Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.GaloisCardStruct
  intro L _ _ _ w q hw hcard
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  haveI : IsCyclic (matrixLinearDef_1318 w) :=
    isCyclic_of_injective_ringHom (valDef_22 w π nat_deg_lt_fld_2) (inj_prop_of_card_val_lem hw hcard hπ nat_deg_lt_fld_2)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := matrixLinearDef_1318 w)
  refine ⟨g, ?_⟩
  unfold IsLinearRecurrenceMemPred
  refine ⟨val_iff_lem_330.1 g.2, fun h hh => ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨h, val_iff_lem_330.2 hh⟩)
  exact Subgroup.mem_zpowers_iff.2 ⟨k, by simpa using congrArg Subtype.val hk⟩
