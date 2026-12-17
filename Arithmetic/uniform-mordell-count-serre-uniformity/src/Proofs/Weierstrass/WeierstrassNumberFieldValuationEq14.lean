module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly14

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve Polynomial
open scoped Classical

section h_step_38747

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma aux_eq_lem_7287 {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] {a b : Γ}
    (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma aux_le_lem_3568 (n : ℤ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private lemma aux_le_lem_8091 (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using aux_le_lem_3568 w n

private def AuxNs5183 (a b : L) : Prop :=
  w.valuation L a ≤ 1 ∧ w.valuation L b ≤ 1 ∧ w.valuation L (a - b) < 1

private lemma aux_lem_11674 {a : L} (ha : w.valuation L a ≤ 1) : AuxNs5183 w a a :=
  ⟨ha, ha, by simp⟩

private lemma aux_lem_2391 (n : ℤ) : AuxNs5183 w (n : L) (n : L) :=
  aux_lem_11674 w (aux_le_lem_3568 w n)

private lemma aux_lem_18708 (n : ℕ) [n.AtLeastTwo] : AuxNs5183 w (OfNat.ofNat n : L) (OfNat.ofNat n) :=
  aux_lem_11674 w (aux_le_lem_8091 w n)

private lemma AuxNs5183.add {a b c d : L} (h : AuxNs5183 w a b) (h' : AuxNs5183 w c d) :
    AuxNs5183 w (a + c) (b + d) := by
  refine ⟨(w.valuation L).map_add_le h.1 h'.1, (w.valuation L).map_add_le h.2.1 h'.2.1, ?_⟩
  rw [show a + c - (b + d) = (a - b) + (c - d) by ring]
  exact (w.valuation L).map_add_lt h.2.2 h'.2.2

private lemma AuxNs5183.aux_sym_191 {a b : L} (h : AuxNs5183 w a b) : AuxNs5183 w (-a) (-b) := by
  refine ⟨by simpa using h.1, by simpa using h.2.1, ?_⟩
  rw [show -a - -b = -(a - b) by ring, Valuation.map_neg]
  exact h.2.2

private lemma AuxNs5183.aux_sym_60 {a b c d : L} (h : AuxNs5183 w a b) (h' : AuxNs5183 w c d) :
    AuxNs5183 w (a - c) (b - d) := by
  simpa [sub_eq_add_neg] using h.add w h'.aux_sym_191

private lemma AuxNs5183.mul {a b c d : L} (h : AuxNs5183 w a b) (h' : AuxNs5183 w c d) :
    AuxNs5183 w (a * c) (b * d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_le_one' h.1 h'.1
  · rw [map_mul]; exact mul_le_one' h.2.1 h'.2.1
  rw [show a * c - b * d = a * (c - d) + (a - b) * d by ring]
  refine (w.valuation L).map_add_lt ?_ ?_
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' h.1) h'.2.2
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' h'.2.1) h.2.2

private lemma AuxNs5183.pow {a b : L} (h : AuxNs5183 w a b) (n : ℕ) : AuxNs5183 w (a ^ n) (b ^ n) := by
  induction n with
  | zero => simpa using aux_lem_2391 w 1
  | succ n ih => simpa [pow_succ] using ih.mul w h

private lemma AuxNs5183.aux_eq_lem_15137 {a b : L} (h : AuxNs5183 w a b) (hb : w.valuation L b = 1) :
    w.valuation L a = 1 := by
  rw [show a = b + (a - b) by ring, (w.valuation L).map_add_eq_of_lt_left (hb ▸ h.2.2), hb]

private lemma AuxNs5183.aux_decl_448 {a b c d : L} (h : AuxNs5183 w a b) (h' : AuxNs5183 w c d)
    (hd : w.valuation L d = 1) : AuxNs5183 w (a / c) (b / d) := by
  have hc : w.valuation L c = 1 := h'.aux_eq_lem_15137 w hd
  have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc
  have aux_sym_6653 : d ≠ 0 := fun h0 => by simp [h0] at hd
  refine ⟨by rw [map_div₀, hc, div_one]; exact h.1, by rw [map_div₀, hd, div_one]; exact h.2.1, ?_⟩
  rw [show a / c - b / d = ((a - b) * d - b * (c - d)) / (c * d) by field_simp; ring,
    map_div₀, map_mul, hc, hd, mul_one, div_one]
  refine lt_of_le_of_lt ((w.valuation L).map_sub _ _) (max_lt ?_ ?_)
  · rw [map_mul, hd, mul_one]; exact h.2.2
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' h.2.1) h'.2.2

private lemma AuxNs5183.aux_eq_lem_9571 {a b c d : L} (h : AuxNs5183 w a b) (h' : AuxNs5183 w c d)
    (aux_sym_7917 : w.valuation L (b - d) = 1) : w.valuation L (a - c) = 1 :=
  (h.aux_sym_60 w h').aux_eq_lem_15137 w aux_sym_7917

private lemma lt_of_multiset_prod_lem (m : Multiset L) (f : L → L)
    (hm : ∀ r ∈ m, w.valuation L (f r) ≤ 1) (h : w.valuation L (m.map f).prod < 1) :
    ∃ r ∈ m, w.valuation L (f r) < 1 := by
  by_contra hc
  push Not at hc
  have : w.valuation L (m.map f).prod = 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    exact Multiset.prod_eq_one fun x hx => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact le_antisymm (hm r hr) (hc r hr)
  exact (lt_irrefl _ (this ▸ h))


private def valuationIdealDef : Ideal (w.valuation L).integer where
  carrier := {a | w.valuation L (a : L) < 1}
  add_mem' {a b} ha hb := by
    change w.valuation L ((a : L) + b) < 1
    exact (w.valuation L).map_add_lt ha hb
  zero_mem' := by change w.valuation L (0 : L) < 1; simp
  smul_mem' c a ha := by
    change w.valuation L ((c : L) * a) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((Valuation.mem_integer_iff _ _).mp c.2)) ha

private lemma le_of_poly_eval_lem_3 (q : (w.valuation L).integer[X])
    (hq : IsUnit q.leadingCoeff) {x : L} (hx : (q.map (w.valuation L).integer.subtype).eval x = 0) :
    w.valuation L x ≤ 1 := by
  obtain ⟨u, hu⟩ := hq
  have h_step_16576 : (C (↑u⁻¹ : (w.valuation L).integer) * q).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; simp)
  have hint : IsIntegral (w.valuation L).integer x := by
    refine ⟨_, h_step_16576, ?_⟩
    rw [eval₂_eq_eval_map, Polynomial.map_mul, eval_mul]
    have : (q.map (algebraMap (w.valuation L).integer L)).eval x = 0 := hx
    rw [this, mul_zero]
  exact (Valuation.integer.integers (w.valuation L)).mem_of_integral hint

end h_step_38747

section AuxNs6255

private lemma eq_of_ring_hom_lem_251 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (j₀ : ℤ)
    (t : R) : (aux_sym_4300 j₀ t).map φ = aux_sym_4300 j₀ (φ t) := by
  unfold aux_sym_4300
  split_ifs <;> ext <;> simp [map_ofNat]

private lemma aux_eq_zero_lem_1976 {K : Type} [CommRing K] (j₀ : ℤ) (t : K) :
    (aux_sym_4300 j₀ t).a₁ = 0 ∧ (aux_sym_4300 j₀ t).a₂ = 0 ∧ (aux_sym_4300 j₀ t).a₃ = 0 := by
  unfold aux_sym_4300
  split_ifs <;> simp

private lemma aux_ne_zero_lem_632 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (t : K)
    (ht : ∀ n : ℕ, 0 < n → t ^ n ≠ 1) : (aux_sym_4300 j₀ t).Δ ≠ 0 := by
  unfold aux_sym_4300
  split_ifs
  · have e : WeierstrassCurve.Δ { a₁ := (0 : K), a₂ := 0, a₃ := 0, a₄ := -27, a₆ := -54 * t } =
        1259712 * (1 - t ^ 2) := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [e]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ht 2 (by norm_num)).symm)
  · have e : WeierstrassCurve.Δ { a₁ := (0 : K), a₂ := 0, a₃ := 0, a₄ := -27 * t, a₆ := -54 } =
        -1259712 * (1 - t ^ 3) := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [e]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ht 3 (by norm_num)).symm)

private lemma eq_of_weierstrass_lem_18 {K : Type} [Field K] {W : WeierstrassCurve K}
    {Q : W.toAffine.Point} (hQ : Q ≠ 0) : Q.xRep = ![Q.xRep 0, 1] := by
  cases Q with
  | zero => exact absurd rfl hQ
  | some x y h => simp [Affine.Point.xRep_some]

private lemma ne_zero_of_weierstrass_lem_6 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (R : W.toAffine.Point) (hR : R ≠ 0)
    (h_step_7402 : R + R ≠ 0) :
    4 * (R.xRep 0 ^ 3 + W.a₄ * R.xRep 0 + W.a₆) ≠ 0 ∧
      (R + R).xRep 0 = (R.xRep 0 ^ 4 - 2 * W.a₄ * R.xRep 0 ^ 2 - 8 * W.a₆ * R.xRep 0 + W.a₄ ^ 2) /
        (4 * (R.xRep 0 ^ 3 + W.a₄ * R.xRep 0 + W.a₆)) := by
  cases R with
  | zero => exact absurd rfl hR
  | some x y h =>
    have hy : y ≠ W.toAffine.negY x y := fun hy => h_step_7402 (Affine.Point.add_self_of_Y_eq hy)
    have hy0 : y ≠ 0 := by
      intro h0
      apply hy
      simp [Affine.negY, h0, h1, h3]
    have he := (Affine.equation_iff x y).mp h.1
    simp only [h1, h2, h3, zero_mul, add_zero] at he
    refine ⟨?_, ?_⟩
    · simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
      rw [← he]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0)
    · rw [congrFun (Affine.Point.xRep_add_self_of_Y_ne h hy) 0]
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, h1, h2, h3]
      congr 1 <;> ring

private lemma eq_of_weierstrass_lem_78 {K : Type} [Field K] (W : WeierstrassCurve K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (R S : W.toAffine.Point) (hR : R ≠ 0)
    (hS : S ≠ 0) (hx : R.xRep 0 ≠ S.xRep 0) :
    (R + S).xRep 0 = (2 * (R.xRep 0 + S.xRep 0) * (R.xRep 0 * S.xRep 0 + W.a₄) + 4 * W.a₆) /
      (R.xRep 0 - S.xRep 0) ^ 2 - (R - S).xRep 0 := by
  cases R with
  | zero => exact absurd rfl hR
  | some x₁ y₁ h₁ =>
  cases S with
  | zero => exact absurd rfl hS
  | some x₂ y₂ h₂ =>
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
    rw [congrFun (Affine.Point.xRep_add_of_X_ne h₁ h₂ hx) 0,
      congrFun (Affine.Point.xRep_sub_of_X_ne h₁ h₂ hx) 0]
    have e₁ := (Affine.equation_iff x₁ y₁).mp h₁.1
    have e₂ := (Affine.equation_iff x₂ y₂).mp h₂.1
    simp only [h1, h2, h3, zero_mul, add_zero, zero_add, Matrix.cons_val_zero] at e₁ e₂ ⊢
    have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    field_simp
    linear_combination 2 * e₁ + 2 * e₂

end AuxNs6255

section Reduction

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma eval_lt_lem (j₀ : ℤ) {t₀ : L} (ht : w.valuation L t₀ < 1) (n : ℤ)
    {a : L} (ha : w.valuation L a ≤ 1) :
    w.valuation L (((aux_sym_4300 j₀ t₀).preΨ n).eval a -
      ((aux_sym_4300 j₀ (0 : L)).preΨ n).eval a) < 1 := by
  have ht' : t₀ ∈ (w.valuation L).integer := (Valuation.mem_integer_iff _ _).mpr ht.le
  have ha' : a ∈ (w.valuation L).integer := (Valuation.mem_integer_iff _ _).mpr ha
  have hlift : ∀ u : (w.valuation L).integer, ((aux_sym_4300 j₀ (u : L)).preΨ n).eval a =
      ((((aux_sym_4300 j₀ u).preΨ n).eval ⟨a, ha'⟩ : (w.valuation L).integer) : L) := by
    intro u
    rw [show aux_sym_4300 j₀ (u : L) = (aux_sym_4300 j₀ u).map (w.valuation L).integer.subtype from
      (eq_of_ring_hom_lem_251 (w.valuation L).integer.subtype j₀ u).symm, map_preΨ, eval_map]
    exact eval₂_at_apply (w.valuation L).integer.subtype ⟨a, ha'⟩
  have hq : ∀ u : (w.valuation L).integer,
      Ideal.Quotient.mk (valuationIdealDef w) (((aux_sym_4300 j₀ u).preΨ n).eval ⟨a, ha'⟩) =
        ((aux_sym_4300 j₀ (Ideal.Quotient.mk (valuationIdealDef w) u)).preΨ n).eval
          (Ideal.Quotient.mk (valuationIdealDef w) ⟨a, ha'⟩) := by
    intro u
    rw [← eq_of_ring_hom_lem_251, map_preΨ, eval_map, eval₂_at_apply]
  have h0 : Ideal.Quotient.mk (valuationIdealDef w) (⟨t₀, ht'⟩ : (w.valuation L).integer) =
      Ideal.Quotient.mk (valuationIdealDef w) 0 := by
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
  have key := Ideal.Quotient.eq.mp ((hq ⟨t₀, ht'⟩).trans ((congrArg
    (fun u => ((aux_sym_4300 j₀ u).preΨ n).eval (Ideal.Quotient.mk (valuationIdealDef w) ⟨a, ha'⟩)) h0).trans
      (hq 0).symm))
  rw [hlift ⟨t₀, ht'⟩, show (0 : L) = ((0 : (w.valuation L).integer) : L) from rfl, hlift 0]
  exact key

private lemma aux_le_lem_1050 (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) {a : L}
    (ha : w.valuation L a ≤ 1) :
    ∃ c d : L, w.valuation L c ≤ 1 ∧ w.valuation L d ≤ 1 ∧
      c * (a ^ 4 - 2 * (aux_sym_4300 j₀ (0 : L)).a₄ * a ^ 2 - 8 * (aux_sym_4300 j₀ (0 : L)).a₆ * a +
        (aux_sym_4300 j₀ (0 : L)).a₄ ^ 2) +
      d * (4 * (a ^ 3 + (aux_sym_4300 j₀ (0 : L)).a₄ * a + (aux_sym_4300 j₀ (0 : L)).a₆)) = 104976 := by
  have hc := aux_lem_11674 w ha
  rcases hj with rfl | rfl
  · refine ⟨4 * a ^ 2, -(a ^ 3 + 486), ((aux_lem_18708 w 4).mul w (hc.pow w 2)).1,
      (((hc.pow w 3).add w (aux_lem_18708 w 486)).aux_sym_191 w).1, ?_⟩
    rw [show aux_sym_4300 (0 : ℤ) (0 : L) =
        { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27 * 0, a₆ := -54 } from
      ite_eq_right (by norm_num)]
    dsimp only
    ring
  · refine ⟨4 * (36 - a ^ 2), a ^ 3 + 45 * a,
      ((aux_lem_18708 w 4).mul w ((aux_lem_18708 w 36).aux_sym_60 w (hc.pow w 2))).1,
      ((hc.pow w 3).add w ((aux_lem_18708 w 45).mul w hc)).1, ?_⟩
    rw [show aux_sym_4300 (1728 : ℤ) (0 : L) =
        { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27, a₆ := -54 * 0 } from
      ite_eq_left rfl]
    dsimp only
    ring

end Reduction

theorem aux_lem_17269 : auxDef_10003 := by
  intro h_step_8714 h_step_7988 L _ _ w j₀ t₀ p s P hj hp aux_sym_8215 hw ht hs aux_sym_2720 hP
  have : Fact p.Prime := ⟨hp⟩
  have h_step_14477 : w.valuation L 6 * w.valuation L (p : L) = 1 := by rw [← map_mul]; exact hw
  have aux_sym_10106 : w.valuation L 6 ≤ 1 := aux_le_lem_8091 w 6
  have hp1 : w.valuation L (p : L) = 1 :=
    aux_eq_lem_7287 (aux_le_lem_8091 w p) aux_sym_10106 (by rw [mul_comm]; exact h_step_14477)
  have h_step_19826 : w.valuation L 6 = 1 :=
    aux_eq_lem_7287 aux_sym_10106 (aux_le_lem_8091 w p) h_step_14477
  have h23 : w.valuation L 2 * w.valuation L 3 = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num]; exact h_step_19826
  have h2 : w.valuation L 2 = 1 := aux_eq_lem_7287 (aux_le_lem_8091 w 2)
    (aux_le_lem_8091 w 3) h23
  have h3 : w.valuation L 3 = 1 := aux_eq_lem_7287 (aux_le_lem_8091 w 3)
    (aux_le_lem_8091 w 2) (by rw [mul_comm]; exact h23)
  have h_step_34892 : w.valuation L (104976 : L) = 1 := by
    rw [show (104976 : L) = 2 ^ 4 * 3 ^ 8 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  obtain ⟨aux_sym_4153, aux_sym_2090, aux_sym_8664⟩ := aux_eq_zero_lem_1976 j₀ t₀
  obtain ⟨hb1, hb2, h_step_52102⟩ := aux_eq_zero_lem_1976 j₀ (0 : L)
  have aux_sym_799 : ∀ n : ℕ, 0 < n → t₀ ^ n ≠ 1 := fun n hn h => by
    have h' := congrArg (w.valuation L) h
    rw [map_pow, map_one] at h'
    exact (pow_lt_one₀ zero_le ht hn.ne').ne h'
  have hΔ := aux_ne_zero_lem_632 j₀ t₀ aux_sym_799
  have h_step_36501 := aux_ne_zero_lem_632 j₀ (0 : L) (fun n hn => by simp [zero_pow hn.ne'])
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have htc : AuxNs5183 w t₀ 0 := ⟨ht.le, by simp, by simpa using ht⟩
  have hA : AuxNs5183 w (aux_sym_4300 j₀ t₀).a₄ (aux_sym_4300 j₀ (0 : L)).a₄ := by
    unfold aux_sym_4300
    split_ifs
    · exact (aux_lem_18708 w 27).aux_sym_191 w
    · simpa using ((aux_lem_18708 w 27).mul w htc).aux_sym_191 w
  have hB : AuxNs5183 w (aux_sym_4300 j₀ t₀).a₆ (aux_sym_4300 j₀ (0 : L)).a₆ := by
    unfold aux_sym_4300
    split_ifs
    · simpa using ((aux_lem_18708 w 54).mul w htc).aux_sym_191 w
    · exact (aux_lem_18708 w 54).aux_sym_191 w
  have h_step_17582 : ∀ R : (aux_sym_4300 j₀ t₀).toAffine.Point, R ≠ 0 → p • R = 0 →
      w.valuation L (R.xRep 0) ≤ 1 := by
    intro R hR h_step_40546
    have aux_sym_5102 := (h_step_8714 L (aux_sym_4300 j₀ t₀) R p hΔ hodd hpL hR).mp h_step_40546
    have ht' : t₀ ∈ (w.valuation L).integer := (Valuation.mem_integer_iff _ _).mpr ht.le
    refine le_of_poly_eval_lem_3 w
      ((aux_sym_4300 j₀ (⟨t₀, ht'⟩ : (w.valuation L).integer)).preΨ p) ?_ ?_
    · have h_step_9840 : (((p : ℤ) : (w.valuation L).integer)) ≠ 0 := by
        intro h
        apply hpL
        simpa using congrArg (fun u : (w.valuation L).integer => (u : L)) h
      rw [leadingCoeff_preΨ _ h_step_9840,
        ite_eq_right (by simpa [Int.even_coe_nat] using Nat.not_even_iff_odd.mpr hodd)]
      refine (Valuation.integer.integers (w.valuation L)).isUnit_of_one' ?_
      simpa using hp1
    · have e : (aux_sym_4300 j₀ (⟨t₀, ht'⟩ : (w.valuation L).integer)).map
          (w.valuation L).integer.subtype = aux_sym_4300 j₀ t₀ := by
        rw [eq_of_ring_hom_lem_251]; rfl
      rw [← map_preΨ, e]
      exact aux_sym_5102
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hP
    exact hp.one_lt.ne hP
  have hpP : p • P = 0 := hP ▸ addOrderOf_nsmul_eq_zero P
  have h_step_54229 : ∀ Q ∈ s, Q ≠ 0 → ((aux_sym_4300 j₀ (0 : L)).preΨ p).eval (Q.xRep 0) = 0 :=
    fun Q hQ h_step_17208 => (h_step_8714 L _ Q p h_step_36501 hodd hpL h_step_17208).mp (aux_sym_2720 Q hQ)
  have h_step_43690 : (aux_sym_4300 j₀ (0 : L)).preΨ p ≠ 0 := preΨ_ne_zero _ (by exact_mod_cast hpL)
  have h_step_32030 : ¬ Even (p : ℤ) := by
    simpa [Int.even_coe_nat] using Nat.not_even_iff_odd.mpr hodd
  have aux_sym_8921 : ((aux_sym_4300 j₀ (0 : L)).preΨ p).natDegree = (p ^ 2 - 1) / 2 := by
    rw [natDegree_preΨ _ (by exact_mod_cast hpL), ite_eq_right h_step_32030]
    simp
  have hlc : ((aux_sym_4300 j₀ (0 : L)).preΨ p).leadingCoeff = p := by
    rw [leadingCoeff_preΨ _ (by exact_mod_cast hpL), ite_eq_right h_step_32030]
    simp
  have h_step_50408 : (s.filter (· ≠ 0)).image (fun Q => Q.xRep 0) ⊆
      ((aux_sym_4300 j₀ (0 : L)).preΨ p).roots.toFinset := by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter] at hQ
    rw [Multiset.mem_toFinset, mem_roots h_step_43690]
    exact h_step_54229 Q hQ.1 hQ.2
  have h_step_23817 : (s.filter (· ≠ 0)).card ≤
      2 * ((s.filter (· ≠ 0)).image (fun Q => Q.xRep 0)).card := by
    apply Finset.card_le_mul_card_image _ 2
    intro x hx
    obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp hx
    have h_step_35393 := (Finset.mem_filter.mp hQ₁).2
    calc _ ≤ ({Q₁, -Q₁} : Finset _).card := Finset.card_le_card (by
          intro Q hQ
          simp only [Finset.mem_filter] at hQ
          obtain ⟨⟨_, h_step_17208⟩, hx⟩ := hQ
          have hxr : Q.xRep = Q₁.xRep := by rw [eq_of_weierstrass_lem_18 h_step_17208, eq_of_weierstrass_lem_18 h_step_35393, hx]
          rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxr with h | h <;> simp [h])
      _ ≤ 2 := Finset.card_le_two
  have hcard : p ^ 2 - 1 ≤ (s.filter (· ≠ 0)).card := by
    have e1 := Finset.card_filter_add_card_filter_not (s := s) (fun Q => Q ≠ 0)
    have e2 : (s.filter (fun Q => ¬ Q ≠ 0)).card ≤ 1 := Finset.card_le_one.mpr (by
      intro a ha b hb
      simp only [Finset.mem_filter, not_not] at ha hb
      rw [ha.2, hb.2])
    omega
  have hr1 := Multiset.toFinset_card_le ((aux_sym_4300 j₀ (0 : L)).preΨ p).roots
  have aux_sym_4352 := card_roots' ((aux_sym_4300 j₀ (0 : L)).preΨ p)
  have h_step_19514 := Finset.card_le_card h_step_50408
  have hroots : Multiset.card ((aux_sym_4300 j₀ (0 : L)).preΨ p).roots =
      ((aux_sym_4300 j₀ (0 : L)).preΨ p).natDegree := by
    rw [aux_sym_8921] at aux_sym_4352 ⊢
    omega
  have h_step_54640 : ((aux_sym_4300 j₀ (0 : L)).preΨ p).roots.toFinset =
      (s.filter (· ≠ 0)).image (fun Q => Q.xRep 0) :=
    (Finset.eq_of_subset_of_card_le h_step_50408 (by rw [aux_sym_8921] at aux_sym_4352; omega)).symm
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
  have hxP := h_step_17582 P hP0 hpP
  obtain ⟨P₀, h_step_27846, h_step_35718, aux_sym_446⟩ : ∃ Q ∈ s, Q ≠ 0 ∧ w.valuation L (P.xRep 0 - Q.xRep 0) < 1 := by
    have hd := eval_lt_lem w j₀ ht (p : ℤ) hxP
    rw [(h_step_8714 L (aux_sym_4300 j₀ t₀) P p hΔ hodd hpL hP0).mp hpP, zero_sub, Valuation.map_neg,
      ← hsplit, eval_mul, eval_C, hlc, map_mul, hp1, one_mul, eval_multiset_prod] at hd
    have hmem : ∀ x ∈ ((aux_sym_4300 j₀ (0 : L)).preΨ p).roots,
        ∃ Q ∈ s, Q ≠ 0 ∧ Q.xRep 0 = x := by
      intro x hx
      have hx' : x ∈ ((aux_sym_4300 j₀ (0 : L)).preΨ p).roots.toFinset := Multiset.mem_toFinset.mpr hx
      rw [h_step_54640] at hx'
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hx'
      rw [Finset.mem_filter] at hQ
      exact ⟨Q, hQ.1, hQ.2, rfl⟩
    have hint : ∀ x ∈ ((aux_sym_4300 j₀ (0 : L)).preΨ p).roots, w.valuation L (P.xRep 0 - x) ≤ 1 := by
      intro x hx
      obtain ⟨Q, hQ, h_step_17208, rfl⟩ := hmem x hx
      have hQi := (h_step_7988 L w j₀ p s hj hp aux_sym_8215 hw hs aux_sym_2720 Q Q (aux_sym_2720 Q hQ) (aux_sym_2720 Q hQ) h_step_17208).1
      exact ((aux_lem_11674 w hxP).aux_sym_60 w (aux_lem_11674 w hQi)).1
    obtain ⟨x, hx, hxv⟩ := lt_of_multiset_prod_lem w _ (fun x => P.xRep 0 - x) hint
      (by simpa [Multiset.map_map, Function.comp_def] using hd)
    obtain ⟨Q, hQ, h_step_17208, rfl⟩ := hmem x hx
    exact ⟨Q, hQ, h_step_17208, hxv⟩
  have h_step_27502 := aux_sym_2720 P₀ h_step_27846
  have h_step_54518 : addOrderOf P₀ = p := addOrderOf_eq_prime h_step_27502 h_step_35718
  refine ⟨P₀, h_step_54518, ?_⟩
  have aux_sym_6142 : ∀ k, 0 < k → k < p → k • P ≠ 0 :=
    fun k h0 hk => nsmul_ne_zero_of_lt_addOrderOf h0.ne' (hP ▸ hk)
  have h_step_50018 : ∀ k, 0 < k → k < p → k • P₀ ≠ 0 :=
    fun k h0 hk => nsmul_ne_zero_of_lt_addOrderOf h0.ne' (h_step_54518 ▸ hk)
  have hkp : ∀ k : ℕ, p • (k • P) = 0 := fun k => by rw [smul_comm, hpP, smul_zero]
  have h_step_29598 : ∀ k : ℕ, p • (k • P₀) = 0 := fun k => by rw [smul_comm, h_step_27502, smul_zero]
  have hsep := h_step_7988 L w j₀ p s hj hp aux_sym_8215 hw hs aux_sym_2720
  have hxi : ∀ k, 0 < k → k < p → w.valuation L ((k • P).xRep 0) ≤ 1 :=
    fun k h0 hk => h_step_17582 _ (aux_sym_6142 k h0 hk) (hkp k)
  have hyi : ∀ k, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 :=
    fun k h0 hk => (hsep _ _ (h_step_29598 k) h_step_27502 (h_step_50018 k h0 hk)).1
  have hc1 : AuxNs5183 w (P.xRep 0) (P₀.xRep 0) :=
    ⟨hxP, (hsep _ _ h_step_27502 h_step_27502 h_step_35718).1, aux_sym_446⟩
  have h_step_18055 : P + P ≠ 0 := by rw [← two_nsmul]; exact aux_sym_6142 2 (by norm_num) (by omega)
  have h_step_35898 : P₀ + P₀ ≠ 0 := by rw [← two_nsmul]; exact h_step_50018 2 (by norm_num) (by omega)
  have hx2 := ne_zero_of_weierstrass_lem_6 (aux_sym_4300 j₀ t₀) aux_sym_4153 aux_sym_2090 aux_sym_8664 P hP0 h_step_18055
  have hy2 := ne_zero_of_weierstrass_lem_6 (aux_sym_4300 j₀ (0 : L)) hb1 hb2 h_step_52102 P₀ h_step_35718 h_step_35898
  have hD0 : w.valuation L (4 * (P₀.xRep 0 ^ 3 + (aux_sym_4300 j₀ (0 : L)).a₄ * P₀.xRep 0 +
      (aux_sym_4300 j₀ (0 : L)).a₆)) = 1 := by
    have h_step_44711 := ((aux_lem_18708 w 4).mul w (((hc1.pow w 3).add w (hA.mul w hc1)).add w hB)).2.1
    refine le_antisymm h_step_44711 (not_lt.mp fun hlt => ?_)
    have h_step_45984 : w.valuation L ((P₀ + P₀).xRep 0) ≤ 1 := by
      rw [← two_nsmul]; exact hyi 2 (by norm_num) (by omega)
    have hN : w.valuation L (P₀.xRep 0 ^ 4 - 2 * (aux_sym_4300 j₀ (0 : L)).a₄ * P₀.xRep 0 ^ 2 -
        8 * (aux_sym_4300 j₀ (0 : L)).a₆ * P₀.xRep 0 + (aux_sym_4300 j₀ (0 : L)).a₄ ^ 2) < 1 := by
      rw [eq_div_iff hy2.1] at hy2
      rw [← hy2.2, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' h_step_45984) hlt
    obtain ⟨c, d, hc, hd, hcd⟩ := aux_le_lem_1050 w j₀ hj hc1.2.1
    have : w.valuation L (104976 : L) < 1 := by
      rw [← hcd]
      refine (w.valuation L).map_add_lt ?_ ?_
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) hN
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hd) hlt
    rw [h_step_34892] at this
    exact lt_irrefl _ this
  have aux_sym_514 : AuxNs5183 w ((2 • P).xRep 0) ((2 • P₀).xRep 0) := by
    rw [two_nsmul, two_nsmul, hx2.2, hy2.2]
    refine AuxNs5183.aux_decl_448 w ?_ ?_ hD0
    · exact ((((hc1.pow w 4).aux_sym_60 w (((aux_lem_18708 w 2).mul w hA).mul w (hc1.pow w 2))).aux_sym_60 w
        (((aux_lem_18708 w 8).mul w hB).mul w hc1)).add w (hA.pow w 2))
    · exact (aux_lem_18708 w 4).mul w (((hc1.pow w 3).add w (hA.mul w hc1)).add w hB)
  have aux_sym_5024 : ∀ m, 1 ≤ m → m + 2 < p → AuxNs5183 w ((m • P).xRep 0) ((m • P₀).xRep 0) →
      AuxNs5183 w (((m + 1) • P).xRep 0) (((m + 1) • P₀).xRep 0) →
      AuxNs5183 w (((m + 2) • P).xRep 0) (((m + 2) • P₀).xRep 0) := by
    intro m hm hmp aux_sym_7610 h_step_18051
    have hne1 : P₀ ≠ (m + 1) • P₀ := by
      intro h
      have h' : 1 • P₀ = (m + 1) • P₀ := by rw [one_nsmul]; exact h
      rw [nsmul_eq_nsmul_iff_modEq, h_step_54518] at h'
      unfold Nat.ModEq at h'
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
      omega
    have hne2 : P₀ ≠ -((m + 1) • P₀) := by
      intro h
      have h' : (m + 2) • P₀ = 0 := by
        rw [show m + 2 = (m + 1) + 1 from rfl, succ_nsmul', eq_neg_iff_add_eq_zero.mp h]
      have := Nat.le_of_dvd (by omega) (h_step_54518 ▸ addOrderOf_dvd_of_nsmul_eq_zero h')
      omega
    have hu : w.valuation L (((m + 1) • P₀).xRep 0 - P₀.xRep 0) = 1 :=
      (hsep _ _ (h_step_29598 (m + 1)) h_step_27502 (h_step_50018 (m + 1) (by omega) (by omega))).2.2 h_step_35718 hne1 hne2
    have hu' : w.valuation L (((m + 1) • P).xRep 0 - P.xRep 0) = 1 :=
      h_step_18051.aux_eq_lem_9571 w hc1 hu
    have aux_sym_8036 : ((m + 1) • P).xRep 0 ≠ P.xRep 0 := fun h => by
      rw [h, sub_self, map_zero] at hu'; exact zero_ne_one hu'
    have h_step_10306 : ((m + 1) • P₀).xRep 0 ≠ P₀.xRep 0 := fun h => by
      rw [h, sub_self, map_zero] at hu; exact zero_ne_one hu
    have e1 : (m + 1) • P + P = (m + 2) • P := (succ_nsmul P (m + 1)).symm
    have e2 : (m + 1) • P - P = m • P := by rw [succ_nsmul, add_sub_cancel_right]
    have h_step_44587 : (m + 1) • P₀ + P₀ = (m + 2) • P₀ := (succ_nsmul P₀ (m + 1)).symm
    have h_step_21217 : (m + 1) • P₀ - P₀ = m • P₀ := by rw [succ_nsmul, add_sub_cancel_right]
    have hs1 := eq_of_weierstrass_lem_78 (aux_sym_4300 j₀ t₀) aux_sym_4153 aux_sym_2090 aux_sym_8664 ((m + 1) • P) P
      (aux_sym_6142 (m + 1) (by omega) (by omega)) hP0 aux_sym_8036
    have hs0 := eq_of_weierstrass_lem_78 (aux_sym_4300 j₀ (0 : L)) hb1 hb2 h_step_52102 ((m + 1) • P₀) P₀
      (h_step_50018 (m + 1) (by omega) (by omega)) h_step_35718 h_step_10306
    rw [e1, e2] at hs1
    rw [h_step_44587, h_step_21217] at hs0
    rw [hs1, hs0]
    refine AuxNs5183.aux_sym_60 w (AuxNs5183.aux_decl_448 w ?_ ((h_step_18051.aux_sym_60 w hc1).pow w 2) (by rw [map_pow, hu, one_pow]))
      aux_sym_7610
    exact (((aux_lem_18708 w 2).mul w (h_step_18051.add w hc1)).mul w ((h_step_18051.mul w hc1).add w hA)).add w
      ((aux_lem_18708 w 4).mul w hB)
  have hind : ∀ n, n + 2 < p → AuxNs5183 w (((n + 1) • P).xRep 0) (((n + 1) • P₀).xRep 0) ∧
      AuxNs5183 w (((n + 2) • P).xRep 0) (((n + 2) • P₀).xRep 0) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨by simpa using hc1, by simpa using aux_sym_514⟩
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨h2, ?_⟩
      have := aux_sym_5024 (n + 1) (by omega) (by omega) h1 h2
      rwa [show n + 1 + 2 = n + 1 + 1 + 1 by rfl] at this ⊢
  intro k h_step_2061 h_step_54904
  rcases Nat.lt_or_ge k 2 with hk | hk
  · obtain rfl : k = 1 := by omega
    simpa using hc1.2.2
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    exact (hind n h_step_54904).2.2.2

end AuxNs3019
