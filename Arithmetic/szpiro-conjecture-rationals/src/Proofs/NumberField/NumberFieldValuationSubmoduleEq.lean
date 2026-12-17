module
public import Proofs.Galois.GaloisNumberFieldMatrix
public import Proofs.NumberField.NumberFieldValuationIdealEq5

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open aux_sym_5167.aux_sym_10678.Core NumberField IsDedekindDomain WithZero

theorem exp_eq_lem_67 {x : ℤᵐ⁰} (hx : x ≠ 0) : ∃ a : ℤ, x = exp a := ⟨log x, (exp_log hx).symm⟩

theorem aux_sym_7880 {x : ℤᵐ⁰} (h : x < 1) : x ≤ exp (-1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le'
  obtain ⟨a, rfl⟩ := exp_eq_lem_67 hx
  have ha : a < 0 := exp_lt_exp.1 (h : exp a < exp 0)
  exact exp_le_exp.2 (by omega)

theorem exp_lt_lem_9 : (exp (-1 : ℤ) : ℤᵐ⁰) < 1 :=
  (exp_lt_exp.2 (by norm_num : (-1 : ℤ) < 0) : exp (-1 : ℤ) < exp 0)

theorem eq_of_valuation_lem_192 {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) {x y : K} (h : v y < v x) :
    v (x + y) = v x := by
  have h1 : v (x + y) ≤ v x := (v.map_add x y).trans (max_le le_rfl h.le)
  have h2 : v x ≤ max (v (x + y)) (v y) := by simpa using v.map_sub (x + y) y
  rcases le_max_iff.1 h2 with h3 | h3
  · exact le_antisymm h1 h3
  · exact absurd h3 (not_le.2 h)

theorem aux_le_lem_8695 {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) {x p : K} (hp : v p = exp (-1))
    (hx : v x < 1) : v (x / p) ≤ 1 := by
  rcases eq_or_ne (v x) 0 with h0 | h0
  · rw [map_div₀, h0, zero_div]; exact zero_le'
  obtain ⟨a, ha⟩ := exp_eq_lem_67 h0
  have h1 : a < 0 := exp_lt_exp.1 (show exp a < exp 0 by rw [← ha]; exact hx)
  rw [map_div₀, ha, hp, ← exp_sub]
  exact (exp_le_exp.2 (by omega) : exp (a - -1) ≤ exp 0)

section
variable {L : Type} [Field L] [NumberField L] {w : aux_sym_7730 L}

private theorem le_of_alg_hom_lem_31 {g : L ≃ₐ[ℚ] L} (hg : auxDef_11916 w g) {y : L}
    (hy : w.valuation L y ≤ 1) : w.valuation L (g y) ≤ 1 := by
  have e : g y = (g y - y) + y := by ring
  rw [e]
  exact ((w.valuation L).map_add _ _).trans (max_le (hg y hy).le hy)

private theorem lt_of_alg_hom_lem_21 {g : L ≃ₐ[ℚ] L} (hg : auxDef_11916 w g) {y : L}
    (hy : w.valuation L y < 1) : w.valuation L (g y) < 1 := by
  have e : g y = (g y - y) + y := by ring
  rw [e]
  exact lt_of_le_of_lt ((w.valuation L).map_add _ _) (max_lt (hg y hy.le) hy)

theorem eq_of_alg_hom_lem_61 {g : L ≃ₐ[ℚ] L} (hg : auxDef_11916 w g) {y : L}
    (hy : w.valuation L y = 1) : w.valuation L (g y) = 1 := by
  have e : g y = y + (g y - y) := by ring
  rw [e, eq_of_valuation_lem_192 _ (by rw [hy]; exact hg y hy.le), hy]

theorem alg_hom_lem_159 : auxDef_11916 w (1 : L ≃ₐ[ℚ] L) := by
  unfold auxDef_11916
  intro y _
  simp

theorem of_alg_hom_lem_208 {g h : L ≃ₐ[ℚ] L} (hg : auxDef_11916 w g) (hh : auxDef_11916 w h) : auxDef_11916 w (g * h) := by
  unfold auxDef_11916
  intro y hy
  have e : (g * h) y - y = (g (h y) - h y) + (h y - y) := by rw [AlgEquiv.mul_apply]; ring
  rw [e]
  exact lt_of_le_of_lt ((w.valuation L).map_add _ _)
    (max_lt (hg (h y) (le_of_alg_hom_lem_31 hh hy)) (hh y hy))

theorem of_alg_hom_lem_129 {g : L ≃ₐ[ℚ] L} (hg : auxDef_11916 w g) (n : ℕ) : auxDef_11916 w (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact alg_hom_lem_159
  | succ n ih => rw [pow_succ]; exact of_alg_hom_lem_208 ih hg

theorem of_alg_hom_lem_29 {g : L ≃ₐ[ℚ] L} (hg : auxDef_11916 w g) : auxDef_11916 w g⁻¹ := by
  have h1 : g ^ (orderOf g - 1) * g = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
  rw [← eq_inv_of_mul_eq_one_left h1]
  exact of_alg_hom_lem_129 hg _

variable (w) in
def algHomSubgroupDef_6 : Subgroup (L ≃ₐ[ℚ] L) where
  carrier := {g | auxDef_11916 w g}
  one_mem' := alg_hom_lem_159
  mul_mem' ha hb := of_alg_hom_lem_208 ha hb
  inv_mem' ha := of_alg_hom_lem_29 ha

theorem iff_of_alg_hom_lem_27 {g : L ≃ₐ[ℚ] L} : g ∈ algHomSubgroupDef_6 w ↔ auxDef_11916 w g := Iff.rfl

theorem exp_eq_of_alg_hom_lem {g : L ≃ₐ[ℚ] L} (hg : auxDef_11916 w g) {π : L}
    (hπ : w.valuation L π = exp (-1)) : w.valuation L (g π) = exp (-1) := by
  have aux_sym_5293 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  have key : ∀ f : L ≃ₐ[ℚ] L, auxDef_11916 w f → w.valuation L (f π) ≤ exp (-1) := fun f hf =>
    aux_sym_7880 (lt_of_alg_hom_lem_21 hf (by rw [hπ]; exact exp_lt_lem_9))
  obtain ⟨a, ha⟩ := exp_eq_lem_67 ((Valuation.ne_zero_iff _).2 ((map_ne_zero g).2 aux_sym_5293))
  obtain ⟨b, hb⟩ := exp_eq_lem_67 ((Valuation.ne_zero_iff _).2 ((map_ne_zero g⁻¹).2 aux_sym_5293))
  have h1 : a ≤ -1 := exp_le_exp.1 (ha ▸ key g hg)
  have h2 : b ≤ -1 := exp_le_exp.1 (hb ▸ key g⁻¹ (of_alg_hom_lem_29 hg))
  have hs : g (g⁻¹ π / π) = π / g π := by
    rw [map_div₀, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have h3 := le_of_alg_hom_lem_31 hg (y := g⁻¹ π / π) (by
    rw [map_div₀, hb, hπ, ← exp_sub]
    exact (exp_le_exp.2 (by omega) : exp (b - -1) ≤ exp 0))
  rw [hs, map_div₀, hπ, ha, ← exp_sub] at h3
  have h4 : -1 - a ≤ 0 := exp_le_exp.1 (h3 : exp (-1 - a) ≤ exp 0)
  rw [ha, show a = -1 by omega]

theorem eq_of_alg_hom_lem_276 {g : L ≃ₐ[ℚ] L} (hg : auxDef_11916 w g) (y : L) :
    w.valuation L (g y) = w.valuation L y := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have aux_sym_5293 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have h_step_41663 := exp_eq_of_alg_hom_lem hg hπ
  obtain ⟨j, hj⟩ := exp_eq_lem_67 ((Valuation.ne_zero_iff _).2 hy)
  obtain ⟨c, hc⟩ := exp_eq_lem_67 ((Valuation.ne_zero_iff _).2 ((map_ne_zero g).2 hy))
  have aux_sym_5406 : (exp (-1 : ℤ) : ℤᵐ⁰) ^ j = exp (-j) := by
    have aux_sym_8036 : (exp (-1 : ℤ) : ℤᵐ⁰) ^ j ≠ 0 := zpow_ne_zero j exp_ne_zero
    rw [← exp_log aux_sym_8036, log_zpow, log_exp, smul_eq_mul, mul_neg_one]
  have hu : w.valuation L (y * π ^ j) = 1 := by
    rw [map_mul, map_zpow₀, hj, hπ, aux_sym_5406, ← exp_add]
    exact (congrArg exp (by ring : j + -j = 0) : exp (j + -j) = exp 0)
  have hgu := eq_of_alg_hom_lem_61 hg hu
  rw [map_mul, map_zpow₀, map_mul, map_zpow₀, hc, h_step_41663, aux_sym_5406, ← exp_add] at hgu
  have h5 : c + -j = 0 := exp_injective (hgu : exp (c + -j) = exp 0)
  rw [hc, hj, show c = j by omega]

variable (w) in
def idealDef_44 : Ideal (w.valuation L).integer where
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

theorem aux_iff_lem_1251 {a : (w.valuation L).integer} : a ∈ idealDef_44 w ↔ w.valuation L a < 1 := Iff.rfl

instance h_step_34708 : (idealDef_44 w).IsPrime where
  ne_top' h := by
    have h1 : (1 : (w.valuation L).integer) ∈ idealDef_44 w := by rw [h]; exact Submodule.mem_top
    rw [aux_iff_lem_1251] at h1
    simp at h1
  mem_or_mem' {a b} hab := by
    rw [aux_iff_lem_1251, MulMemClass.coe_mul, map_mul] at hab
    rw [aux_iff_lem_1251, aux_iff_lem_1251]
    have ha := ((w.valuation L).mem_integer_iff _).1 a.2
    have hb := ((w.valuation L).mem_integer_iff _).1 b.2
    by_contra hc
    push_neg at hc
    rw [le_antisymm ha hc.1, le_antisymm hb hc.2, one_mul] at hab
    exact lt_irrefl _ hab

def valuationAlgHomDef_3 (π : L) (hπ : π ≠ 0) (g : algHomSubgroupDef_6 w) : (w.valuation L).integer :=
  ⟨(g : L ≃ₐ[ℚ] L) π / π, ((w.valuation L).mem_integer_iff _).2 (le_of_eq (by
    rw [map_div₀, eq_of_alg_hom_lem_276 (iff_of_alg_hom_lem_27.1 g.2),
      div_self ((Valuation.ne_zero_iff _).2 hπ)]))⟩

theorem alg_hom_eq_lem_138 (π : L) (hπ : π ≠ 0) (g : algHomSubgroupDef_6 w) :
    (valuationAlgHomDef_3 π hπ g : L) = (g : L ≃ₐ[ℚ] L) π / π := rfl

theorem alg_hom_eq_lem_118 (π : L) (hπ : π ≠ 0) (g : algHomSubgroupDef_6 w) :
    w.valuation L ((g : L ≃ₐ[ℚ] L) π / π) = 1 := by
  rw [map_div₀, eq_of_alg_hom_lem_276 (iff_of_alg_hom_lem_27.1 g.2), div_self ((Valuation.ne_zero_iff _).2 hπ)]

variable (w) in
def idealAlgHomSubgroupDef_2 (π : L) (hπ : π ≠ 0) : algHomSubgroupDef_6 w →* (w.valuation L).integer ⧸ idealDef_44 w where
  toFun g := Ideal.Quotient.mk _ (valuationAlgHomDef_3 π hπ g)
  map_one' := by
    rw [show valuationAlgHomDef_3 π hπ 1 = 1 from Subtype.ext (by simp [alg_hom_eq_lem_138, hπ]), map_one]
  map_mul' g h := by
    rw [← map_mul, Ideal.Quotient.eq, aux_iff_lem_1251, AddSubgroupClass.coe_sub, MulMemClass.coe_mul,
      alg_hom_eq_lem_138, alg_hom_eq_lem_138, alg_hom_eq_lem_138, Subgroup.coe_mul, AlgEquiv.mul_apply]
    have hg := iff_of_alg_hom_lem_27.1 g.2
    have hh : (h : L ≃ₐ[ℚ] L) π = ((h : L ≃ₐ[ℚ] L) π / π) * π := (div_mul_cancel₀ _ hπ).symm
    have ha := alg_hom_eq_lem_118 π hπ h
    generalize (h : L ≃ₐ[ℚ] L) π / π = a at hh ha
    rw [hh, map_mul, show (g : L ≃ₐ[ℚ] L) a * (g : L ≃ₐ[ℚ] L) π / π - (g : L ≃ₐ[ℚ] L) π / π * a =
      ((g : L ≃ₐ[ℚ] L) π / π) * ((g : L ≃ₐ[ℚ] L) a - a) by ring, map_mul, alg_hom_eq_lem_118 π hπ g, one_mul]
    exact hg a ha.le

theorem alg_hom_lt_lem_12 (π : L) (hπ : π ≠ 0) {g : algHomSubgroupDef_6 w}
    (hg : idealAlgHomSubgroupDef_2 w π hπ g = 1) : w.valuation L ((g : L ≃ₐ[ℚ] L) π / π - 1) < 1 := by
  change Ideal.Quotient.mk _ (valuationAlgHomDef_3 π hπ g) = 1 at hg
  rw [← map_one (Ideal.Quotient.mk (idealDef_44 w)), Ideal.Quotient.eq, aux_iff_lem_1251,
    AddSubgroupClass.coe_sub, alg_hom_eq_lem_138, OneMemClass.coe_one] at hg
  exact hg

def algHomFinsetSumDef_7 (h : L ≃ₐ[ℚ] L) (m : ℕ) (y : L) : L := (m : L)⁻¹ * ∑ j ∈ Finset.range m, (h ^ j) y

theorem eq_of_alg_hom_lem_162 {h : L ≃ₐ[ℚ] L} {m : ℕ} (hm : h ^ m = 1) (y : L) :
    h (algHomFinsetSumDef_7 h m y) = algHomFinsetSumDef_7 h m y := by
  unfold algHomFinsetSumDef_7
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  have e1 := Finset.sum_range_succ (fun j => (h ^ j) y) m
  have e2 := Finset.sum_range_succ' (fun j => (h ^ j) y) m
  simp only [hm, pow_zero, AlgEquiv.one_apply] at e1 e2
  have aux_sym_7858 : ∀ j : ℕ, h ((h ^ j) y) = (h ^ (j + 1)) y := fun j => by rw [pow_succ', AlgEquiv.mul_apply]
  simp only [aux_sym_7858]
  linear_combination e1 - e2

theorem finset_sum_eq_of_alg_hom_lem_2 {h : L ≃ₐ[ℚ] L} {m : ℕ} (hm : (m : L) ≠ 0) (y : L) :
    y - algHomFinsetSumDef_7 h m y = (m : L)⁻¹ * ∑ j ∈ Finset.range m, (y - (h ^ j) y) := by
  unfold algHomFinsetSumDef_7
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ hm, one_mul]

theorem injective_of_alg_hom_exp_lem {q : ℕ} (hw : Over w q) (hcard : Nat.card (L ≃ₐ[ℚ] L) < q) {π : L}
    (hπ : w.valuation L π = exp (-1)) (aux_sym_5293 : π ≠ 0) : Function.Injective (idealAlgHomSubgroupDef_2 w π aux_sym_5293) := by
  rw [injective_iff_map_eq_one]
  intro h hχ
  have h_step_29385 : auxDef_11916 w (h : L ≃ₐ[ℚ] L) := iff_of_alg_hom_lem_27.1 h.2
  have hm0 : 0 < orderOf (h : L ≃ₐ[ℚ] L) := orderOf_pos _
  have aux_sym_1714 : orderOf (h : L ≃ₐ[ℚ] L) < q :=
    lt_of_le_of_lt (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard _)) hcard
  have h_step_27897 : w.valuation L ((orderOf (h : L ≃ₐ[ℚ] L) : L)⁻¹) = 1 := by
    rw [map_inv₀, aux_sym_5167.aux_sym_10678.Loc.eq_of_coprime_lem_13 hw
      (Nat.coprime_of_lt_prime hm0.ne' aux_sym_1714 hw.1), inv_one]
  have h_step_49257 : (orderOf (h : L ≃ₐ[ℚ] L) : L) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have aux_sym_5406 : (h : L ≃ₐ[ℚ] L) ^ orderOf (h : L ≃ₐ[ℚ] L) = 1 := pow_orderOf_eq_one _
  have h_step_18966 : ∀ y, w.valuation L y ≤ 1 →
      w.valuation L (y - algHomFinsetSumDef_7 (h : L ≃ₐ[ℚ] L) (orderOf (h : L ≃ₐ[ℚ] L)) y) < 1 := by
    intro y hy
    rw [finset_sum_eq_of_alg_hom_lem_2 h_step_49257, map_mul, h_step_27897, one_mul]
    refine (w.valuation L).map_sum_lt one_ne_zero fun j _ => ?_
    rw [Valuation.map_sub_swap]
    exact of_alg_hom_lem_129 h_step_29385 j y hy
  have h_step_28292 : ∀ j : ℕ, w.valuation L (((h : L ≃ₐ[ℚ] L) ^ j) π / π - 1) < 1 := by
    intro j
    have := alg_hom_lt_lem_12 π aux_sym_5293 (g := h ^ j) (by rw [map_pow, hχ, one_pow])
    simpa using this
  set p := algHomFinsetSumDef_7 (h : L ≃ₐ[ℚ] L) (orderOf (h : L ≃ₐ[ℚ] L)) π with hp
  have h_step_15545 : w.valuation L (π - p) ≤ exp (-1) * exp (-1) := by
    rw [hp, finset_sum_eq_of_alg_hom_lem_2 h_step_49257, map_mul, h_step_27897, one_mul]
    refine (w.valuation L).map_sum_le fun j _ => ?_
    have e : π - ((h : L ≃ₐ[ℚ] L) ^ j) π = π * -(((h : L ≃ₐ[ℚ] L) ^ j) π / π - 1) := by
      field_simp
      ring
    rw [e, map_mul, Valuation.map_neg, hπ]
    exact mul_le_mul' le_rfl (aux_sym_7880 (h_step_28292 j))
  have hlt : w.valuation L (p - π) < w.valuation L π := by
    rw [Valuation.map_sub_swap, hπ]
    exact lt_of_le_of_lt h_step_15545 (show exp (-1) * exp (-1) < exp (-1) from
      (exp_lt_exp.2 (by norm_num) : exp (-1 + -1 : ℤ) < exp (-1)))
  have h_step_40064 : w.valuation L p = exp (-1) := by
    have e : p = π + (p - π) := by ring
    rw [e, eq_of_valuation_lem_192 _ hlt, hπ]
  have hp0 : p ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h_step_40064
    exact exp_ne_zero h_step_40064.symm
  have h_step_23805 : (h : L ≃ₐ[ℚ] L) p = p := eq_of_alg_hom_lem_162 aux_sym_5406 π
  have aux_sym_5024 : ∀ n : ℕ, ∀ y, w.valuation L y ≤ 1 →
      w.valuation L ((h : L ≃ₐ[ℚ] L) y - y) ≤ exp (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => intro y hy; simpa using (h_step_29385 y hy).le
    | succ n ih =>
      intro y hy
      set a := algHomFinsetSumDef_7 (h : L ≃ₐ[ℚ] L) (orderOf (h : L ≃ₐ[ℚ] L)) y with ha
      have h_step_50917 : (h : L ≃ₐ[ℚ] L) a = a := eq_of_alg_hom_lem_162 aux_sym_5406 y
      have hy1 := aux_le_lem_8695 (w.valuation L) h_step_40064 (h_step_18966 y hy)
      have e : p * ((y - a) / p) = y - a := by field_simp
      calc w.valuation L ((h : L ≃ₐ[ℚ] L) y - y)
          = w.valuation L (p * ((h : L ≃ₐ[ℚ] L) ((y - a) / p) - (y - a) / p)) := by
            congr 1
            conv_lhs => rw [show y = a + p * ((y - a) / p) by rw [e]; ring]
            rw [map_add, map_mul, h_step_50917, h_step_23805]
            ring
        _ = exp (-1) * w.valuation L ((h : L ≃ₐ[ℚ] L) ((y - a) / p) - (y - a) / p) := by
            rw [map_mul, h_step_40064]
        _ ≤ exp (-1) * exp (-(n : ℤ)) := mul_le_mul' le_rfl (ih _ hy1)
        _ = exp (-((n + 1 : ℕ) : ℤ)) := by
            rw [← exp_add]
            congr 1
            push_cast
            ring
  have h_step_7380 : ∀ y, w.valuation L y ≤ 1 → (h : L ≃ₐ[ℚ] L) y = y := by
    intro y hy
    by_contra aux_sym_8036
    obtain ⟨c, hc⟩ := exp_eq_lem_67 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 aux_sym_8036))
    have h1 := aux_sym_5024 ((-c).toNat + 1) y hy
    rw [hc] at h1
    have h2 := exp_le_exp.1 h1
    push_cast at h2
    omega
  have hfix : ∀ y, (h : L ≃ₐ[ℚ] L) y = y := by
    intro y
    by_cases hy : w.valuation L y ≤ 1
    · exact h_step_7380 y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    obtain ⟨c, hc⟩ := exp_eq_lem_67 ((Valuation.ne_zero_iff _).2 hy0)
    have hc0 : 0 < c := by
      rw [hc] at hy
      push_neg at hy
      exact exp_lt_exp.1 (hy : exp 0 < exp c)
    have hinv : w.valuation L y⁻¹ ≤ 1 := by
      rw [map_inv₀, hc, inv_exp]
      exact (exp_le_exp.2 (by omega) : exp (-c) ≤ exp 0)
    have h1 := h_step_7380 y⁻¹ hinv
    rw [map_inv₀] at h1
    exact inv_injective h1
  exact Subtype.ext (AlgEquiv.ext fun y => by simpa using hfix y)

end

end aux_sym_5167.aux_sym_10678.AuxNs6472

open aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs6472 WithZero in
theorem aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_6534 : aux_sym_5167.aux_sym_10678.AuxNs6472.galoisNumberFieldAlgHomDef_5 := by
  unfold aux_sym_5167.aux_sym_10678.AuxNs6472.galoisNumberFieldAlgHomDef_5
  intro L _ _ _ w q hw hcard
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have aux_sym_5293 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  haveI : IsCyclic (algHomSubgroupDef_6 w) :=
    isCyclic_of_injective_ringHom (idealAlgHomSubgroupDef_2 w π aux_sym_5293) (injective_of_alg_hom_exp_lem hw hcard hπ aux_sym_5293)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := algHomSubgroupDef_6 w)
  refine ⟨g, ?_⟩
  unfold algHomSubgroupDef
  refine ⟨iff_of_alg_hom_lem_27.1 g.2, fun h hh => ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨h, iff_of_alg_hom_lem_27.2 hh⟩)
  exact Subgroup.mem_zpowers_iff.2 ⟨k, by simpa using congrArg Subtype.val hk⟩
