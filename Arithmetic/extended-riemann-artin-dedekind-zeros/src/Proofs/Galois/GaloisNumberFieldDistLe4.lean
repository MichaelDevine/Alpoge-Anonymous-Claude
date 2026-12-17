module

public import Proofs.Galois.GaloisNumberFieldDistLe28
public import Proofs.Galois.GaloisNumberFieldDistLe10
import Proofs.Measure.MeasureIntegrableGaloisEq
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureFilterDistLe15
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureZmodPrimeLe66

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisNumberFieldNs

variable {h : AuxStruct6 L} {c : FinsetStruct h.toExt}

theorem aux_le_lem_7761 (h : AuxStruct6 L) (p : aux_sym_360 L) : 0 ≤ h.logCardDef_9 p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

theorem aux_le_lem_103 (S : ∀ p : aux_sym_360 L, AuxNs2966 h c p) (s : Finset (aux_sym_360 L)) : 0 ≤ aux_sym_153 S s :=
  Finset.sum_nonneg fun p _ => mul_nonneg (aux_le_lem_7761 h p) (S p).aux_sym_596

theorem aux_eq_lem_10045 {S : ∀ p : aux_sym_360 L, AuxNs2966 h c p} (ν : AuxNs880 S) (y : h.W.M.F) : ν.aux_sym_9779 y.aux_sym_2728 = ν.aux_sym_9779 y := by
  have h_step_43670 : h.aux_decl_136 y.aux_sym_2728 = h.aux_decl_136 y := MeasureIntegrableNs25.aux_eq_lem_14499 h.toExt (-y.aux_sym_181) y
  have hs : ∑ p ∈ ν.supp, h.logCardDef_9 p * ((S p).off y.aux_sym_2728 + (S p).b y.aux_sym_2728 (ν.n p)) =
      ∑ p ∈ ν.supp, h.logCardDef_9 p * ((S p).off y + (S p).b y (ν.n p)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have e := (S p).aux_sym_195.aux_sym_1544 1 (-y.aux_sym_181) y (ν.n p)
    rw [one_smul, NNReal.coe_one, one_mul] at e
    have e' : (S p).b y.aux_sym_2728 (ν.n p) = (S p).b y (ν.n p) := e
    rw [← (S p).aux_sym_6076 y, e']
  simp only [AuxNs880.aux_sym_9779]
  rw [h_step_43670, hs]

theorem sum_eq_lem_711 {S : ∀ p : aux_sym_360 L, AuxNs2966 h c p} (ν : AuxNs880 S) (y : h.W.M.F) :
    ν.aux_sym_9779 y = aux_sym_4240 S ν.supp y - ∑ p ∈ ν.supp, h.logCardDef_9 p * (S p).b y (ν.n p) := by
  simp only [AuxNs880.aux_sym_9779, aux_sym_4240, mul_add, Finset.sum_add_distrib]
  ring

open Classical in
theorem sum_eq_of_finset_lem_111 {S : ∀ p : aux_sym_360 L, AuxNs2966 h c p} (ν h_step_11950 : AuxNs880 S) {cn aux_sym_8218 : Finset (aux_sym_360 L)} (hd : Disjoint cn aux_sym_8218)
    (hQ : h_step_11950.supp = cn ∪ aux_sym_8218) (h_step_9736 : ∀ p ∈ aux_sym_8218, h_step_11950.n p = ν.n p) (aux_sym_7077 : ∀ p ∈ cn, h_step_11950.n p = AuxNs423.o)
    (y : h.W.M.F) : h_step_11950.aux_sym_9779 y = aux_sym_4240 S (cn ∪ aux_sym_8218) y - ∑ p ∈ aux_sym_8218, h.logCardDef_9 p * (S p).b y (ν.n p) := by
  rw [sum_eq_lem_711 h_step_11950 y, hQ, Finset.sum_union hd]
  have e1 : ∑ p ∈ cn, h.logCardDef_9 p * (S p).b y (h_step_11950.n p) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [aux_sym_7077 p hp, show (S p).b y AuxNs423.o = 0 from (S p).aux_sym_195.aux_eq_zero_lem_492 y, mul_zero]
  have e2 : ∑ p ∈ aux_sym_8218, h.logCardDef_9 p * (S p).b y (h_step_11950.n p) = ∑ p ∈ aux_sym_8218, h.logCardDef_9 p * (S p).b y (ν.n p) :=
    Finset.sum_congr rfl fun p hp => by rw [h_step_9736 p hp]
  rw [e1, e2, zero_add]

theorem le_of_finset_lem_136 (S : ∀ p : aux_sym_360 L, AuxNs2966 h c p) (s : Finset (aux_sym_360 L)) {y : h.W.M.F} {R B δ₀ : ℝ}
    (hy : h.IsRat y R B) (hp : aux_sym_2804 (aux_sym_10645 y) ≤ δ₀) : aux_sym_4240 S s y ≤ B + δ₀ * aux_sym_153 S s := by
  have key : ∀ p ∈ s, -(h.logCardDef_9 p * (S p).off y) ≤ h.logCardDef_9 p * (δ₀ * (S p).len) := by
    intro p _
    have e := (S p).aux_sym_9573 y hy.mean
    have e2 : aux_sym_2804 (aux_sym_10645 y) * (S p).len ≤ δ₀ * (S p).len := mul_le_mul_of_nonneg_right hp (S p).aux_sym_596
    have aux_sym_7858 : -(S p).off y ≤ δ₀ * (S p).len := by linarith
    calc -(h.logCardDef_9 p * (S p).off y) = h.logCardDef_9 p * (-(S p).off y) := by ring
      _ ≤ h.logCardDef_9 p * (δ₀ * (S p).len) := mul_le_mul_of_nonneg_left aux_sym_7858 (aux_le_lem_7761 h p)
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_neg_distrib] at hsum
  have ht : δ₀ * aux_sym_153 S s = ∑ p ∈ s, h.logCardDef_9 p * (δ₀ * (S p).len) := by
    unfold aux_sym_153
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  unfold aux_sym_4240
  linarith [hy.ht]

theorem log_le_lem_95 {R R' δ₀ A : ℝ} (hR : 1 ≤ R) (hδ₀ : 0 < δ₀) (h_step_41701 : 20 * δ₀ ≤ 1) (hA : 1 ≤ A) (hR1 : 1 ≤ R')
    (hR' : R' ≤ 3 * R) :
    R' * Real.log (2 * R' / (δ₀ / A)) ≤ 6 * (R * Real.log (R * A / δ₀) ^ 2) := by
  have hRA : 1 ≤ R * A := by nlinarith
  have hX : 20 ≤ R * A / δ₀ := by
    rw [le_div_iff₀ hδ₀]
    nlinarith
  have h_step_24650 : 0 < R * A / δ₀ := by linarith
  have e : 2 * R' / (δ₀ / A) = 2 * R' * A / δ₀ := by
    field_simp
  have h1 : 2 * R' / (δ₀ / A) ≤ 6 * (R * A / δ₀) := by
    rw [e, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith) hδ₀.le
  have aux_sym_1561 : 1 ≤ 2 * R' / (δ₀ / A) := by
    rw [e, le_div_iff₀ hδ₀]
    nlinarith
  have hpos : 0 < 2 * R' / (δ₀ / A) := by linarith
  have h_step_28299 : Real.log (2 * R' / (δ₀ / A)) ≤ Real.log 6 + Real.log (R * A / δ₀) := by
    rw [← Real.log_mul (by norm_num) h_step_24650.ne']
    exact Real.log_le_log hpos h1
  have h_step_7659 : Real.log 6 ≤ Real.log (R * A / δ₀) := Real.log_le_log (by norm_num) (by linarith)
  have h_step_19400 : 1 ≤ Real.log (R * A / δ₀) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (R * A / δ₀) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h_step_46413 : 0 ≤ Real.log (2 * R' / (δ₀ / A)) := Real.log_nonneg aux_sym_1561
  calc R' * Real.log (2 * R' / (δ₀ / A)) ≤ (3 * R) * (2 * Real.log (R * A / δ₀)) :=
        mul_le_mul hR' (by linarith) h_step_46413 (by linarith)
    _ = 6 * (R * Real.log (R * A / δ₀)) := by ring
    _ ≤ 6 * (R * Real.log (R * A / δ₀) ^ 2) := by
        have hq : Real.log (R * A / δ₀) ≤ Real.log (R * A / δ₀) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ R)
        linarith

theorem log_le_lem_135 {R R₂ δ₀ Θ W : ℝ} (hR : 1 ≤ R) (hδ₀ : 0 < δ₀) (h_step_41701 : 20 * δ₀ ≤ 1) (hΘ : 0 ≤ Θ)
    (hW : 0 ≤ W) (hR1 : 1 ≤ R₂) (hR₂ : R₂ ≤ 6 * R) :
    R₂ * Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ 6 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by
  have hpos : 0 < 2 * R₂ * (1 + Θ) := by positivity
  have hle : 2 * R₂ * (1 + Θ) ≤ R * (1 + Θ + W) / δ₀ := by
    rw [le_div_iff₀ hδ₀]
    calc 2 * R₂ * (1 + Θ) * δ₀ = R₂ * ((1 + Θ) * (2 * δ₀)) := by ring
      _ ≤ (6 * R) * ((1 + Θ) * (2 * δ₀)) := mul_le_mul_of_nonneg_right hR₂ (by positivity)
      _ = R * (1 + Θ) * (12 * δ₀) := by ring
      _ ≤ R * (1 + Θ) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ R * (1 + Θ + W) := by nlinarith
  have h_step_46413 : 0 ≤ Real.log (2 * R₂ * (1 + Θ)) := Real.log_nonneg (by nlinarith)
  have h_step_39531 : Real.log (2 * R₂ * (1 + Θ)) ≤ Real.log (R * (1 + Θ + W) / δ₀) := Real.log_le_log hpos hle
  have hsq : Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ Real.log (R * (1 + Θ + W) / δ₀) ^ 2 := by nlinarith
  calc R₂ * Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ (6 * R) * Real.log (R * (1 + Θ + W) / δ₀) ^ 2 :=
        mul_le_mul hR₂ hsq (sq_nonneg _) (by linarith)
    _ = 6 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by ring

end GaloisNumberFieldNs

open Classical in
theorem AuxNs2966.dist_log_eq_zero_lem : ∃ C : ℝ, 0 < C ∧ ∀ (h : AuxStruct6 L) (aux_sym_9065 : ℝ) (m0 : ℕ), AuxNs263 h aux_sym_9065 m0 →
    ∀ (c : FinsetStruct h.toExt) (S : ∀ p : aux_sym_360 L, AuxNs2966 h c p) (ν h_step_11950 : AuxNs880 S) (cn aux_sym_8218 : Finset (aux_sym_360 L)),
    Disjoint cn aux_sym_8218 → ν.supp = cn ∪ aux_sym_8218 → h_step_11950.supp = cn ∪ aux_sym_8218 → (∀ p ∈ aux_sym_8218, h_step_11950.n p = ν.n p) →
    (∀ p ∈ cn, h_step_11950.n p = AuxNs423.o) →
    ∀ (yp aux_sym_10926 y₂ : h.W.M.F) (R B₁ B₂ B₃ δ₀ W : ℝ), 1 ≤ R → h.IsRat yp R B₁ → h.IsRat aux_sym_10926 R B₂ →
    h.IsRat y₂ R B₃ → aux_sym_2804 (aux_sym_10645 yp) ≤ δ₀ → aux_sym_2804 (aux_sym_10645 aux_sym_10926) ≤ δ₀ → aux_sym_2804 (aux_sym_10645 y₂) ≤ δ₀ → 0 < δ₀ →
    20 * δ₀ * (1 + aux_sym_153 S (cn ∪ aux_sym_8218)) ≤ 1 → 0 ≤ W →
    ∑ p ∈ cn ∪ aux_sym_8218, h.logCardDef_9 p * dist (ν.n p) AuxNs423.o ≤ W →
    ∃ p₁ p₂ : h.W.M.F, p₁.aux_sym_181 = 0 ∧ p₂.aux_sym_181 = 0 ∧
      dist p₁ (yp ⊞₂ aux_sym_10926) ≤ 8 * (δ₀ / (1 + aux_sym_153 S (cn ∪ aux_sym_8218) + W)) ∧
      dist p₂ (p₁ ⊞₂ y₂) ≤ 8 * (δ₀ / (1 + aux_sym_153 S (cn ∪ aux_sym_8218) + W)) ∧
      ν.aux_sym_9779 p₁ ≤ B₁ + B₂ - ∑ p ∈ cn ∪ aux_sym_8218, h.logCardDef_9 p * ((S p).b yp (ν.n p) + (S p).b aux_sym_10926 (ν.n p)) +
          (C * aux_sym_9065 * R * Real.log (R * (1 + aux_sym_153 S (cn ∪ aux_sym_8218) + W) / δ₀) ^ 2 + 10) ∧
      h_step_11950.aux_sym_9779 p₁ = ν.aux_sym_9779 p₁ + ∑ p ∈ cn, h.logCardDef_9 p * (S p).b p₁ (ν.n p) ∧
      -(C * aux_sym_9065 * R * Real.log (R * (1 + aux_sym_153 S (cn ∪ aux_sym_8218) + W) / δ₀) ^ 2 + 10) ≤
        h_step_11950.aux_sym_9779 p₁ + B₃ - ∑ p ∈ aux_sym_8218, h.logCardDef_9 p * (S p).b y₂ (ν.n p) +
          ∑ p ∈ aux_sym_8218, h.logCardDef_9 p * (S p).b p₂ (ν.n p) := by
  obtain ⟨aux_sym_10302, hCF, h_step_972⟩ := AuxNs2966.aux_lem_63 (L := L)
  refine ⟨6 * aux_sym_10302 + 12, by positivity, ?_⟩
  intro h aux_sym_9065 m0 hL c S ν h_step_11950 cn aux_sym_8218 hdisj h_step_6090 h_step_1917 h_step_9736 aux_sym_7077 yp aux_sym_10926 y₂ R B₁ B₂ B₃ δ₀ W hR hyp hyA hy₂ hpp h_step_47421 hp2
    hδ₀ h_step_41736 hW h_step_29356
  have hm := MeasureIntegrableNs25.aux_sym_1852 h.toExt
  have aux_sym_10160 : 0 ≤ aux_sym_9065 := by linarith [hL.hundred]
  have hΘ : 0 ≤ aux_sym_153 S (cn ∪ aux_sym_8218) := GaloisNumberFieldNs.aux_le_lem_103 S _
  obtain ⟨Θ, h_step_3570⟩ : ∃ Θ, Θ = aux_sym_153 S (cn ∪ aux_sym_8218) := ⟨_, rfl⟩
  rw [← h_step_3570] at h_step_41736 hΘ ⊢
  have hA : 1 ≤ 1 + Θ + W := by linarith
  obtain ⟨δ, h_step_52427⟩ : ∃ δ, δ = δ₀ / (1 + Θ + W) := ⟨_, rfl⟩
  rw [← h_step_52427]
  have h_step_4630 : 0 < δ := by rw [h_step_52427]; exact div_pos hδ₀ (by linarith)
  have h_step_5784 : δ * (1 + Θ + W) = δ₀ := by rw [h_step_52427]; exact div_mul_cancel₀ δ₀ (by linarith)
  have h_step_36597 : δ ≤ δ₀ := by rw [h_step_52427]; exact div_le_self hδ₀.le hA
  have h_step_41701 : 20 * δ₀ ≤ 1 := by nlinarith
  have h_step_42215 : δ₀ * Θ ≤ 1 / 20 := by nlinarith
  have h4 : ∀ x : ℝ, x ≤ W → 4 * δ * (Θ + x) ≤ 4 * δ₀ := by
    intro x hx
    nlinarith [mul_le_mul_of_nonneg_left hx h_step_4630.le]
  have hℓ : 0 ≤ aux_sym_9065 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by positivity
  have h_step_30142 : 0 ≤ aux_sym_10302 * (aux_sym_9065 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2)) := by positivity
  obtain ⟨aux_sym_7712, aux_sym_624, aux_sym_2996, -, ad, am, ap, aux_sym_4000⟩ := AuxNs2966.dist_sum_le_lem_33 S hyp h_step_4630
  obtain ⟨yb, aux_sym_6110, bM, -, aux_sym_2926, aux_sym_2756, bp, aux_sym_879⟩ := AuxNs2966.dist_sum_le_lem_33 S hyA h_step_4630
  have h_step_21903 := AuxNs2966.log_le_lem_733 ν hL.box h_step_4630 (by linarith only [hR, h_step_4630] : δ ≤ R + 2 * δ) aux_sym_624 aux_sym_6110 aux_sym_2996 bM
  have aux_sym_920 : |(aux_sym_7712 ⊞₂ yb).aux_sym_181| ≤ 4 * δ := by
    have am' := abs_le.1 am
    have h_step_30594 := abs_le.1 aux_sym_2756
    rw [aux_sym_6440.aux_eq_lem_2289]
    exact abs_le.2 ⟨by linarith only [am'.1, h_step_30594.1], by linarith only [am'.2, h_step_30594.2]⟩
  have aux_sym_5732 : dist (aux_sym_7712 ⊞₂ yb).aux_sym_2728 (aux_sym_7712 ⊞₂ yb) = |(aux_sym_7712 ⊞₂ yb).aux_sym_181| := AuxNs284.dist_eq_lem_154 hm _
  have d1 : dist (aux_sym_7712 ⊞₂ yb).aux_sym_2728 (yp ⊞₂ aux_sym_10926) ≤ 8 * δ := by
    have t1 := dist_triangle (aux_sym_7712 ⊞₂ yb).aux_sym_2728 (aux_sym_7712 ⊞₂ yb) (yp ⊞₂ aux_sym_10926)
    have t2 := dist_lem_19 aux_sym_7712 yb yp aux_sym_10926
    linarith only [t1, t2, aux_sym_5732, aux_sym_920, ad, aux_sym_2926]
  have h_step_42890 := GaloisNumberFieldNs.aux_eq_lem_10045 ν (aux_sym_7712 ⊞₂ yb)
  have h_step_46894 := aux_sym_4000 ν
  have h_step_5001 := aux_sym_879 ν
  rw [h_step_6090, ← h_step_3570] at h_step_46894 h_step_5001
  have h_step_42284 := GaloisNumberFieldNs.sum_eq_lem_711 ν yp
  have h_step_30333 := GaloisNumberFieldNs.sum_eq_lem_711 ν aux_sym_10926
  rw [h_step_6090] at h_step_42284 h_step_30333
  have Hyp := GaloisNumberFieldNs.le_of_finset_lem_136 S (cn ∪ aux_sym_8218) hyp hpp
  have h_step_25851 := GaloisNumberFieldNs.le_of_finset_lem_136 S (cn ∪ aux_sym_8218) hyA h_step_47421
  rw [← h_step_3570] at Hyp h_step_25851
  have hsplit : ∑ p ∈ cn ∪ aux_sym_8218, h.logCardDef_9 p * ((S p).b yp (ν.n p) + (S p).b aux_sym_10926 (ν.n p)) =
      ∑ p ∈ cn ∪ aux_sym_8218, h.logCardDef_9 p * (S p).b yp (ν.n p) + ∑ p ∈ cn ∪ aux_sym_8218, h.logCardDef_9 p * (S p).b aux_sym_10926 (ν.n p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => mul_add _ _ _
  have aux_sym_4735 := GaloisNumberFieldNs.log_le_lem_95 (R' := R + 2 * δ) hR hδ₀ h_step_41701 hA (by linarith only [hR, h_step_4630])
    (by linarith only [hR, h_step_36597, h_step_41701])
  rw [← h_step_52427] at aux_sym_4735
  have h_step_8508 := mul_le_mul_of_nonneg_left aux_sym_4735 aux_sym_10160
  have aux_sym_7741 : ν.aux_sym_9779 (aux_sym_7712 ⊞₂ yb).aux_sym_2728 ≤ B₁ + B₂ -
      ∑ p ∈ cn ∪ aux_sym_8218, h.logCardDef_9 p * ((S p).b yp (ν.n p) + (S p).b aux_sym_10926 (ν.n p)) +
        ((6 * aux_sym_10302 + 12) * aux_sym_9065 * R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2 + 10) := by
    have t := h4 _ h_step_29356
    linarith only [h_step_42890, h_step_21903, h_step_46894, h_step_5001, t, h_step_42284, h_step_30333, Hyp, h_step_25851, hsplit, h_step_8508, h_step_42215, h_step_41701, hℓ, h_step_30142]
  have r1 : h.IsRat (aux_sym_7712 ⊞₂ yb).aux_sym_2728 (2 * R + 8 * δ) (h.aux_decl_136 (aux_sym_7712 ⊞₂ yb)) :=
    MeasureIntegrableNs25.mono (MeasureIntegrableNs25.aux_sym_2728 (MeasureIntegrableNs25.aux_lem_31526 h.toExt aux_sym_624 aux_sym_6110) (aux_sym_740.box ⟨aux_sym_2996.2.1, aux_sym_2996.2.2⟩ ⟨bM.2.1, bM.2.2⟩))
      (by linarith only [aux_sym_920]) le_rfl
  have r2 : h.IsRat y₂ (2 * R + 8 * δ) B₃ := MeasureIntegrableNs25.mono hy₂ (by linarith only [hR, h_step_4630]) le_rfl
  obtain ⟨q, h_step_18979, aux_sym_7410, -, aux_sym_10135, aux_sym_7848, qp, h_step_55642⟩ := AuxNs2966.dist_sum_le_lem_33 S r1 h_step_4630
  obtain ⟨z, aux_sym_10777, aux_sym_10683, -, aux_sym_1289, aux_sym_7081, zp, aux_sym_6809⟩ := AuxNs2966.dist_sum_le_lem_33 S r2 h_step_4630
  have h_step_22053 := AuxNs2966.log_le_lem_733 h_step_11950 hL.box h_step_4630 (by linarith only [hR, h_step_4630] : δ ≤ 2 * R + 8 * δ + 2 * δ) h_step_18979 aux_sym_10777 aux_sym_7410 aux_sym_10683
  have h_step_3942 : |(q ⊞₂ z).aux_sym_181| ≤ 4 * δ := by
    have aux_sym_3727 := abs_le.1 aux_sym_7848
    have aux_sym_4374 := abs_le.1 aux_sym_7081
    rw [aux_sym_6440.aux_eq_lem_2289]
    exact abs_le.2 ⟨by linarith only [aux_sym_3727.1, aux_sym_4374.1], by linarith only [aux_sym_3727.2, aux_sym_4374.2]⟩
  have aux_sym_1656 : dist (q ⊞₂ z).aux_sym_2728 (q ⊞₂ z) = |(q ⊞₂ z).aux_sym_181| := AuxNs284.dist_eq_lem_154 hm _
  have d2 : dist (q ⊞₂ z).aux_sym_2728 ((aux_sym_7712 ⊞₂ yb).aux_sym_2728 ⊞₂ y₂) ≤ 8 * δ := by
    have t1 := dist_triangle (q ⊞₂ z).aux_sym_2728 (q ⊞₂ z) ((aux_sym_7712 ⊞₂ yb).aux_sym_2728 ⊞₂ y₂)
    have t2 := dist_lem_19 q z (aux_sym_7712 ⊞₂ yb).aux_sym_2728 y₂
    linarith only [t1, t2, aux_sym_1656, h_step_3942, aux_sym_10135, aux_sym_1289]
  have aux_sym_1252 : h.IsRat (q ⊞₂ z).aux_sym_2728 (4 * R + 24 * δ) (h.aux_decl_136 (q ⊞₂ z)) :=
    MeasureIntegrableNs25.mono (MeasureIntegrableNs25.aux_sym_2728 (MeasureIntegrableNs25.aux_lem_31526 h.toExt h_step_18979 aux_sym_10777) (aux_sym_740.box ⟨aux_sym_7410.2.1, aux_sym_7410.2.2⟩ ⟨aux_sym_10683.2.1, aux_sym_10683.2.2⟩))
      (by linarith only [h_step_3942]) le_rfl
  have hpr : aux_sym_2804 (aux_sym_10645 (q ⊞₂ z).aux_sym_2728) ≤ 19 * δ₀ := by
    have e1 := AuxNs5947.aux_le_lem_2125 (q ⊞₂ z).aux_sym_2728 (q ⊞₂ z)
    have e2 := AuxStruct6.aux_le_lem_355 h q z
    have aux_sym_7858 := AuxNs5947.aux_le_lem_2125 (aux_sym_7712 ⊞₂ yb).aux_sym_2728 (aux_sym_7712 ⊞₂ yb)
    have aux_sym_755 := AuxStruct6.aux_le_lem_355 h aux_sym_7712 yb
    linarith only [e1, e2, aux_sym_7858, aux_sym_755, aux_sym_5732, aux_sym_1656, aux_sym_920, h_step_3942, qp, zp, ap, bp, hpp, h_step_47421, hp2, h_step_36597]
  have hfl : aux_sym_2804 (aux_sym_10645 (q ⊞₂ z).aux_sym_2728) * (1 + aux_sym_153 S (cn ∪ aux_sym_8218)) ≤ 1 := by
    rw [← h_step_3570]
    have t := mul_le_mul_of_nonneg_right hpr (by linarith only [hΘ] : (0 : ℝ) ≤ 1 + Θ)
    linarith only [t, h_step_41736]
  have fl := (h_step_972 h aux_sym_9065 m0 hL c S (cn ∪ aux_sym_8218) (q ⊞₂ z).aux_sym_2728 (4 * R + 24 * δ) _ aux_sym_1252 (by linarith only [hR, h_step_4630]) hfl).1
  rw [← h_step_3570] at fl
  have hF := GaloisNumberFieldNs.log_le_lem_135 (R₂ := 4 * R + 24 * δ) (W := W) hR hδ₀ h_step_41701 hΘ hW
    (by linarith only [hR, h_step_4630]) (by linarith only [hR, h_step_36597, h_step_41701])
  have hF' := mul_le_mul_of_nonneg_left hF (by positivity : (0 : ℝ) ≤ aux_sym_10302 * aux_sym_9065)
  have aux_sym_2947 := GaloisNumberFieldNs.log_le_lem_95 (R' := 2 * R + 8 * δ + 2 * δ) hR hδ₀ h_step_41701 hA
    (by linarith only [hR, h_step_4630]) (by linarith only [hR, h_step_36597, h_step_41701])
  rw [← h_step_52427] at aux_sym_2947
  have h_step_37692 := mul_le_mul_of_nonneg_left aux_sym_2947 aux_sym_10160
  have h_step_25255 : ∑ p ∈ cn ∪ aux_sym_8218, h.logCardDef_9 p * dist (h_step_11950.n p) AuxNs423.o ≤ W := by
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) h_step_29356
    rcases Finset.mem_union.1 hp with hp | hp
    · rw [aux_sym_7077 p hp, dist_self, mul_zero]
      exact mul_nonneg (GaloisNumberFieldNs.aux_le_lem_7761 h p) dist_nonneg
    · rw [h_step_9736 p hp]
  have h_step_19732 := h_step_55642 h_step_11950
  have h_step_15144 := aux_sym_6809 h_step_11950
  rw [h_step_1917, ← h_step_3570] at h_step_19732 h_step_15144
  have h_step_42193 := GaloisNumberFieldNs.aux_eq_lem_10045 h_step_11950 (q ⊞₂ z)
  have aux_sym_7264 := GaloisNumberFieldNs.sum_eq_of_finset_lem_111 ν h_step_11950 hdisj h_step_1917 h_step_9736 aux_sym_7077 (q ⊞₂ z).aux_sym_2728
  have h_step_54254 := GaloisNumberFieldNs.sum_eq_of_finset_lem_111 ν h_step_11950 hdisj h_step_1917 h_step_9736 aux_sym_7077 y₂
  have h_step_27842 := GaloisNumberFieldNs.le_of_finset_lem_136 S (cn ∪ aux_sym_8218) hy₂ hp2
  rw [← h_step_3570] at h_step_27842
  have aux_sym_2883 := GaloisNumberFieldNs.sum_eq_of_finset_lem_111 ν h_step_11950 hdisj h_step_1917 h_step_9736 aux_sym_7077 (aux_sym_7712 ⊞₂ yb).aux_sym_2728
  have h_step_37332 := GaloisNumberFieldNs.sum_eq_lem_711 ν (aux_sym_7712 ⊞₂ yb).aux_sym_2728
  rw [h_step_6090, Finset.sum_union hdisj] at h_step_37332
  refine ⟨(aux_sym_7712 ⊞₂ yb).aux_sym_2728, (q ⊞₂ z).aux_sym_2728, aux_sym_6440.aux_eq_zero_lem_991 hm _, aux_sym_6440.aux_eq_zero_lem_991 hm _, d1, d2, aux_sym_7741, ?_, ?_⟩
  · rw [aux_sym_2883, h_step_37332]
    ring
  · have t := h4 _ h_step_25255
    linarith only [fl, hF', aux_sym_7264, h_step_42193, h_step_22053, h_step_19732, h_step_15144, t, h_step_54254, h_step_27842, h_step_37692, hℓ, h_step_30142, h_step_42215, h_step_41701]

end aux_sym_10207
