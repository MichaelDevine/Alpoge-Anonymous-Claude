import Proofs.AbelianHeights.CorollariesCoreArithmeticNs1998
import Proofs.CoreArithmetic.CoreArithmeticNs1574CardSumEq

open Finset Real

namespace Corollaries

open CoreArithmeticNs1574
private lemma core_arithmetic_eq_lem_7438 {R : Type*} [CommRing R] (Q : QuadraticForm R (Fin 2 → R)) (x y : R) :
    Q ![x, y] = Q ![1, 0] * x ^ 2 + QuadraticMap.polar Q ![1, 0] ![0, 1] * x * y +
      Q ![0, 1] * y ^ 2 := by
  have core_arithmetic_eq_lem_15176 : (![x, y] : Fin 2 → R) = x • ![1, 0] + y • ![0, 1] := by
    ext i; fin_cases i <;> simp
  have hp : Q (x • ![1, 0] + y • ![0, 1]) = QuadraticMap.polar Q (x • ![1, 0]) (y • ![0, 1]) +
      Q (x • ![1, 0]) + Q (y • ![0, 1]) := by
    simp only [QuadraticMap.polar]; ring
  rw [core_arithmetic_eq_lem_15176, hp, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.map_smul,
    QuadraticMap.map_smul]
  simp only [smul_eq_mul]
  ring

private lemma core_arithmetic_ne_zero_lem_666 {K : Type*} [Field K] (Q : QuadraticForm K (Fin 2 → K))
    (hQ : Q.Anisotropic) (h2 : (2 : K) ≠ 0) :
    Q ![1, 0] ≠ 0 ∧ Q ![0, 1] ≠ 0 ∧
      4 * Q ![1, 0] * Q ![0, 1] - QuadraticMap.polar Q ![1, 0] ![0, 1] ^ 2 ≠ 0 := by
  have h_step_hyp_48100 : Q ![1, 0] ≠ 0 := fun h => by
    have := congrFun (hQ _ h) 0; simp at this
  refine ⟨h_step_hyp_48100, fun h => by have := congrFun (hQ _ h) 1; simp at this, fun h => ?_⟩
  set β := QuadraticMap.polar Q ![1, 0] ![0, 1]
  have hz : Q ![β, -2 * Q ![1, 0]] = 0 := by
    rw [core_arithmetic_eq_lem_7438]; linear_combination (Q ![1, 0]) * h
  have := congrFun (hQ _ hz) 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, neg_mul, neg_eq_zero,
    mul_eq_zero] at this
  tauto

private def IsCoreArithmeticIffPred16 (a b : ℕ) : Finset (ℤ × ℤ) := Icc (-(a : ℤ)) a ×ˢ Icc (-(b : ℤ)) b

private lemma core_arithmetic_iff_lem_116 {a b : ℕ} {z : ℤ × ℤ} :
    z ∈ IsCoreArithmeticIffPred16 a b ↔ (-(a : ℤ) ≤ z.1 ∧ z.1 ≤ a) ∧ (-(b : ℤ) ≤ z.2 ∧ z.2 ≤ b) := by
  simp [IsCoreArithmeticIffPred16, mem_product, mem_Icc]

private lemma card_zmod_eq_lem_10 (a b : ℕ) : (IsCoreArithmeticIffPred16 a b).card = (2 * a + 1) * (2 * b + 1) := by
  simp only [IsCoreArithmeticIffPred16, card_product, Int.card_Icc]
  rw [show ((a : ℤ) + 1 - -(a : ℤ)).toNat = 2 * a + 1 by omega,
    show ((b : ℤ) + 1 - -(b : ℤ)).toNat = 2 * b + 1 by omega]

private def IsAbsZmodZmodNeZeroPred (p : ℕ) (α β γ : ZMod p) (s t : ℤ × ℤ) : ZMod p :=
  2 * α * s.1 * t.1 + β * (s.1 * t.2 + s.2 * t.1) + 2 * γ * s.2 * t.2

private lemma zmod_ne_zero_of_abs_lem {p : ℕ} {n : ℤ} (hn : n ≠ 0) (h : |n| < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact fun hd => hn (Int.eq_zero_of_abs_lt_dvd hd h)

private lemma combinatorics_graph_eq_of_abs_zmod_lem {p : ℕ} {m n : ℤ} (h : |m - n| < p) (he : (m : ZMod p) = n) : m = n := by
  by_contra coeff_ne_zero_of_val_lem
  exact zmod_ne_zero_of_abs_lem (sub_ne_zero.2 coeff_ne_zero_of_val_lem) h (by push_cast; rw [he, sub_self])

private lemma core_arithmetic_eq_of_prime_abs_lem {p : ℕ} [Fact p.Prime] {α β γ : ZMod p} {b : ℕ} (hγ : 2 * γ ≠ 0)
    (hp : 2 * b < p) {s t t' : ℤ × ℤ} (hs : s.1 = 0) (det_eq_lem_132 : s.2 ≠ 0) (finrank_le_lem_260 : |s.2| < p)
    (ht : -(b : ℤ) ≤ t.2 ∧ t.2 ≤ b) (ht' : -(b : ℤ) ≤ t'.2 ∧ t'.2 ≤ b) (h1 : t.1 = t'.1)
    (hP : IsAbsZmodZmodNeZeroPred p α β γ s t = 0) (hP' : IsAbsZmodZmodNeZeroPred p α β γ s t' = 0) : t.2 = t'.2 := by
  have hc := zmod_ne_zero_of_abs_lem (p := p) det_eq_lem_132 finrank_le_lem_260
  simp only [IsAbsZmodZmodNeZeroPred, hs, Int.cast_zero, h1] at hP hP'
  have e : (s.2 : ZMod p) * (2 * γ * (t.2 - t'.2)) = 0 := by linear_combination hP - hP'
  rcases mul_eq_zero.1 e with h | h
  · exact absurd h hc
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h hγ
  refine combinatorics_graph_eq_of_abs_zmod_lem ?_ (sub_eq_zero.1 h)
  have : (2 * b : ℤ) < p := by exact_mod_cast hp
  rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]

private lemma core_arithmetic_eq_of_zmod_lem_190 {p : ℕ} (α β γ : ZMod p) (s t : ℤ × ℤ) :
    IsAbsZmodZmodNeZeroPred p α β γ s t = IsAbsZmodZmodNeZeroPred p α β γ t s := by
  simp only [IsAbsZmodZmodNeZeroPred]; ring

private lemma det_card_eq_zero_of_zmod_lem {p : ℕ} [Fact p.Prime] (α β γ : ZMod p) (a b : ℕ) (hγ : 2 * γ ≠ 0)
    (hdisc : 4 * α * γ - β ^ 2 ≠ 0) (hab : a ≤ b) (hp : 2 * b < p) :
    ((IsCoreArithmeticIffPred16 a b ×ˢ IsCoreArithmeticIffPred16 a b).filter fun z => IsAbsZmodZmodNeZeroPred p α β γ z.1 z.2 = 0).card ≤
      4 * (IsCoreArithmeticIffPred16 a b).card + ((((IsCoreArithmeticIffPred16 a b).filter fun s => s.1 ≠ 0) ×ˢ
        ((IsCoreArithmeticIffPred16 a b).filter fun s => s.1 ≠ 0)).filter fun z =>
          ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card := by
  set MatrixLinearNs2108 := IsCoreArithmeticIffPred16 a b
  set X := (MatrixLinearNs2108 ×ˢ MatrixLinearNs2108).filter fun z => IsAbsZmodZmodNeZeroPred p α β γ z.1 z.2 = 0
  have hpb : (2 * b : ℤ) < p := by exact_mod_cast hp
  have hab' : (a : ℤ) ≤ b := by exact_mod_cast hab
  have norm_le_lem_302 : ∀ z ∈ MatrixLinearNs2108, |z.1| < p := fun z hz => by
    rw [core_arithmetic_iff_lem_116] at hz; rw [abs_lt]; constructor <;> linarith [hz.1.1, hz.1.2]
  have norm_ne_zero_lem_56 : ∀ z ∈ MatrixLinearNs2108, |z.2| < p := fun z hz => by
    rw [core_arithmetic_iff_lem_116] at hz; rw [abs_lt]; constructor <;> linarith [hz.2.1, hz.2.2]
  have h_mem_hyp_4174 : ∀ z, z ∈ X ↔ (z.1 ∈ MatrixLinearNs2108 ∧ z.2 ∈ MatrixLinearNs2108) ∧ IsAbsZmodZmodNeZeroPred p α β γ z.1 z.2 = 0 := fun z => by
    simp only [X, mem_filter, mem_product]
  set MatrixLinearNs766 := X.filter fun z => z.1 = 0
  set PolynomialRingsNs1846 := X.filter fun z => z.2 = 0
  set PolynomialRingsNs1210 := X.filter fun z => z.1 ≠ 0 ∧ z.1.1 = 0
  set PolynomialRingsNs1130 := X.filter fun z => z.2 ≠ 0 ∧ z.2.1 = 0
  set PolynomialRingsNs1896 := X.filter fun z => z.1.1 ≠ 0 ∧ z.2.1 ≠ 0
  have hcover : X ⊆ MatrixLinearNs766 ∪ PolynomialRingsNs1846 ∪ PolynomialRingsNs1210 ∪ PolynomialRingsNs1130 ∪ PolynomialRingsNs1896 := by
    intro z hz
    simp only [MatrixLinearNs766, PolynomialRingsNs1846, PolynomialRingsNs1210, PolynomialRingsNs1130, PolynomialRingsNs1896, mem_union, mem_filter]
    by_cases h0 : z.1 = 0
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hz, h0⟩)))
    by_cases h1 : z.2 = 0
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hz, h1⟩)))
    by_cases h2 : z.1.1 = 0
    · exact Or.inl (Or.inl (Or.inr ⟨hz, h0, h2⟩))
    by_cases h3 : z.2.1 = 0
    · exact Or.inl (Or.inr ⟨hz, h1, h3⟩)
    exact Or.inr ⟨hz, h2, h3⟩
  have c0 : MatrixLinearNs766.card ≤ MatrixLinearNs2108.card := by
    refine card_le_card_of_injOn (fun z => z.2) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := mem_filter.1 (mem_coe.1 hz); exact mem_coe.2 ((h_mem_hyp_4174 z).1 hz.1).1.2
    · have hz := mem_filter.1 (mem_coe.1 hz); have hz' := mem_filter.1 (mem_coe.1 hz')
      exact Prod.ext (hz.2.trans hz'.2.symm) h
  have c1 : PolynomialRingsNs1846.card ≤ MatrixLinearNs2108.card := by
    refine card_le_card_of_injOn (fun z => z.1) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := mem_filter.1 (mem_coe.1 hz); exact mem_coe.2 ((h_mem_hyp_4174 z).1 hz.1).1.1
    · have hz := mem_filter.1 (mem_coe.1 hz); have hz' := mem_filter.1 (mem_coe.1 hz')
      exact Prod.ext h (hz.2.trans hz'.2.symm)
  have c2 : PolynomialRingsNs1210.card ≤ MatrixLinearNs2108.card := by
    refine card_le_card_of_injOn (fun z => (z.2.1, z.1.2)) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := (h_mem_hyp_4174 z).1 (mem_filter.1 (mem_coe.1 hz)).1
      have h1 := core_arithmetic_iff_lem_116.1 hz.1.1
      have h2 := core_arithmetic_iff_lem_116.1 hz.1.2
      exact mem_coe.2 (core_arithmetic_iff_lem_116.2 ⟨⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩,
        ⟨h1.2.1, h1.2.2⟩⟩)
    · have hz := mem_filter.1 (mem_coe.1 hz)
      have hz' := mem_filter.1 (mem_coe.1 hz')
      have h_eq_hyp_6500 := (h_mem_hyp_4174 z).1 hz.1
      have h_eq_hyp_9330 := (h_mem_hyp_4174 z').1 hz'.1
      simp only [Prod.mk.injEq] at h
      have hs : z.1 = z'.1 := Prod.ext (hz.2.2.trans hz'.2.2.symm) h.2
      have det_eq_lem_132 : z.1.2 ≠ 0 := fun h0 => hz.2.1 (Prod.ext hz.2.2 h0)
      have ht := core_arithmetic_eq_of_prime_abs_lem hγ hp hz.2.2 det_eq_lem_132 (norm_ne_zero_lem_56 _ h_eq_hyp_6500.1.1)
        (core_arithmetic_iff_lem_116.1 h_eq_hyp_6500.1.2).2 (core_arithmetic_iff_lem_116.1 h_eq_hyp_9330.1.2).2 h.1 h_eq_hyp_6500.2 (hs ▸ h_eq_hyp_9330.2)
      exact Prod.ext hs (Prod.ext h.1 ht)
  have matrix_linear_eq_lem_12938 : PolynomialRingsNs1130.card ≤ MatrixLinearNs2108.card := by
    refine card_le_card_of_injOn (fun z => (z.1.1, z.2.2)) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := (h_mem_hyp_4174 z).1 (mem_filter.1 (mem_coe.1 hz)).1
      have h1 := core_arithmetic_iff_lem_116.1 hz.1.1
      have h2 := core_arithmetic_iff_lem_116.1 hz.1.2
      exact mem_coe.2 (core_arithmetic_iff_lem_116.2 ⟨h1.1, h2.2⟩)
    · have hz := mem_filter.1 (mem_coe.1 hz)
      have hz' := mem_filter.1 (mem_coe.1 hz')
      have h_eq_hyp_6500 := (h_mem_hyp_4174 z).1 hz.1
      have h_eq_hyp_9330 := (h_mem_hyp_4174 z').1 hz'.1
      simp only [Prod.mk.injEq] at h
      have ht : z.2 = z'.2 := Prod.ext (hz.2.2.trans hz'.2.2.symm) h.2
      have polynomial_rings_eq_lem_2624 : z.2.2 ≠ 0 := fun h0 => hz.2.1 (Prod.ext hz.2.2 h0)
      have hP := h_eq_hyp_6500.2
      have hP' := h_eq_hyp_9330.2
      rw [core_arithmetic_eq_of_zmod_lem_190] at hP hP'
      have hs := core_arithmetic_eq_of_prime_abs_lem hγ hp hz.2.2 polynomial_rings_eq_lem_2624 (norm_ne_zero_lem_56 _ h_eq_hyp_6500.1.2)
        (core_arithmetic_iff_lem_116.1 h_eq_hyp_6500.1.1).2 (core_arithmetic_iff_lem_116.1 h_eq_hyp_9330.1.1).2 h.1 hP (ht ▸ hP')
      exact Prod.ext (Prod.ext h.1 hs) ht
  have combinatoricsGraphDef_634 : PolynomialRingsNs1896.card ≤ ((((IsCoreArithmeticIffPred16 a b).filter fun s => s.1 ≠ 0) ×ˢ
      ((IsCoreArithmeticIffPred16 a b).filter fun s => s.1 ≠ 0)).filter fun z =>
        ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card := by
    set S := MatrixLinearNs2108.filter fun s => s.1 ≠ 0
    let first : ℤ × ℤ → ZMod p := fun t => 2 * α * t.1 + β * t.2
    let second : ℤ × ℤ → ZMod p := fun t => β * t.1 + 2 * γ * t.2
    set T := MatrixLinearNs2108.filter fun t => t.1 ≠ 0 ∧ second t ≠ 0
    let slope : ℤ × ℤ → ZMod p := fun s => (s.2 : ZMod p) / s.1
    let core_arithmetic_eq_of_tendsto_lem : ℤ × ℤ → ZMod p := fun t => -first t / second t
    have hS : ∀ s ∈ S, (s.1 : ZMod p) ≠ 0 := fun s hs => by
      have hs := mem_filter.1 hs; exact zmod_ne_zero_of_abs_lem hs.2 (norm_le_lem_302 _ hs.1)
    have hsub : PolynomialRingsNs1896 ⊆ (S ×ˢ T).filter fun z => slope z.1 = core_arithmetic_eq_of_tendsto_lem z.2 := by
      intro z hz
      have hz := mem_filter.1 hz
      have h_eq_hyp_6500 := (h_mem_hyp_4174 z).1 hz.1
      have hs1 : (z.1.1 : ZMod p) ≠ 0 := zmod_ne_zero_of_abs_lem hz.2.1 (norm_le_lem_302 _ h_eq_hyp_6500.1.1)
      have core_arithmetic_eq_lem_1284 : (z.2.1 : ZMod p) ≠ 0 := zmod_ne_zero_of_abs_lem hz.2.2 (norm_le_lem_302 _ h_eq_hyp_6500.1.2)
      have hP : first z.2 * z.1.1 + second z.2 * z.1.2 = 0 := by
        have := h_eq_hyp_6500.2; simp only [IsAbsZmodZmodNeZeroPred] at this; simp only [first, second]
        linear_combination this
      have h_step_hyp_7254 : second z.2 ≠ 0 := by
        intro h0
        rw [h0, zero_mul, add_zero] at hP
        have hf : first z.2 = 0 := (mul_eq_zero.1 hP).resolve_right hs1
        have : (4 * α * γ - β ^ 2) * z.2.1 = 0 := by
          simp only [first, second] at hf h0; linear_combination 2 * γ * hf - β * h0
        exact (mul_eq_zero.1 this).elim hdisc core_arithmetic_eq_lem_1284
      simp only [mem_filter, mem_product, S, T]
      refine ⟨⟨⟨h_eq_hyp_6500.1.1, hz.2.1⟩, h_eq_hyp_6500.1.2, hz.2.2, h_step_hyp_7254⟩, ?_⟩
      simp only [slope, core_arithmetic_eq_of_tendsto_lem]
      rw [div_eq_div_iff hs1 h_step_hyp_7254]
      linear_combination hP
    have hT : ((T ×ˢ T).filter fun z => core_arithmetic_eq_of_tendsto_lem z.1 = core_arithmetic_eq_of_tendsto_lem z.2) ⊆
        (S ×ˢ S).filter fun z => slope z.1 = slope z.2 := by
      intro z hz
      simp only [mem_filter, mem_product, S, T] at hz ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5, core_arithmetic_eq_lem_23628⟩, h⟩ := hz
      refine ⟨⟨⟨h1, h2⟩, h4, h5⟩, ?_⟩
      have h_eq_hyp_2988 := zmod_ne_zero_of_abs_lem (p := p) h2 (norm_le_lem_302 _ h1)
      have h_le_hyp_13938 := zmod_ne_zero_of_abs_lem (p := p) h5 (norm_le_lem_302 _ h4)
      simp only [core_arithmetic_eq_of_tendsto_lem, slope] at h ⊢
      rw [div_eq_div_iff h3 core_arithmetic_eq_lem_23628] at h
      rw [div_eq_div_iff h_eq_hyp_2988 h_le_hyp_13938]
      have : (4 * α * γ - β ^ 2) * ((z.1.2 : ZMod p) * z.2.1 - z.2.2 * z.1.1) = 0 := by
        simp only [first, second] at h; linear_combination h
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdisc)
    have hD : ((S ×ˢ S).filter fun z => slope z.1 = slope z.2) =
        (S ×ˢ S).filter fun z => ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1 := by
      refine filter_congr fun z hz => ?_
      have hz := mem_product.1 hz
      simp only [slope]
      exact div_eq_div_iff (hS _ hz.1) (hS _ hz.2)
    have key := card_le_lem_920 S T slope core_arithmetic_eq_of_tendsto_lem
    have hc1 := card_le_card hsub
    have norm_le_lem_26 := card_le_card hT
    rw [hD] at key norm_le_lem_26
    omega
  calc X.card ≤ (MatrixLinearNs766 ∪ PolynomialRingsNs1846 ∪ PolynomialRingsNs1210 ∪ PolynomialRingsNs1130 ∪ PolynomialRingsNs1896).card := card_le_card hcover
    _ ≤ MatrixLinearNs766.card + PolynomialRingsNs1846.card + PolynomialRingsNs1210.card + PolynomialRingsNs1130.card + PolynomialRingsNs1896.card := by
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        exact card_union_le _ _
    _ ≤ 4 * MatrixLinearNs2108.card + PolynomialRingsNs1896.card := by omega
    _ ≤ _ := Nat.add_le_add_left combinatoricsGraphDef_634 _
private lemma card_sum_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] (a b : ℕ) :
    (((((IsCoreArithmeticIffPred16 a b).filter fun s => s.1 ≠ 0) ×ˢ ((IsCoreArithmeticIffPred16 a b).filter fun s => s.1 ≠ 0)).filter
      fun z => ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card : ℝ) ≤
      (2 * (((2 * a * b : ℕ) : ℤ) / p : ℤ) + 1) *
        (2 * b * (4 * (a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2)) + (2 * a + 1) ^ 2) := by
  set K : ℤ := ((2 * a * b : ℕ) : ℤ) / p
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hK : 0 ≤ K := Int.ediv_nonneg (by positivity) hp0.le
  set MatrixLinearNs2294 := (Icc (-(a : ℤ)) a).filter (· ≠ 0)
  set h_eq_hyp_2410 := Icc (-(b : ℤ)) b
  set T := (((MatrixLinearNs2294 ×ˢ MatrixLinearNs2294) ×ˢ Icc (-K) K) ×ˢ (h_eq_hyp_2410 ×ˢ h_eq_hyp_2410)).filter
    fun q : ((ℤ × ℤ) × ℤ) × (ℤ × ℤ) => q.1.1.1 * q.2.2 - q.1.1.2 * q.2.1 = q.1.2 * (p : ℤ)
  have h1 : ((((IsCoreArithmeticIffPred16 a b).filter fun s => s.1 ≠ 0) ×ˢ ((IsCoreArithmeticIffPred16 a b).filter fun s => s.1 ≠ 0)).filter
      fun z => ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card ≤ T.card := by
    refine card_le_card_of_injOn (fun z => (((z.1.1, z.2.1), (z.1.1 * z.2.2 - z.2.1 * z.1.2) / p),
      (z.1.2, z.2.2))) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := mem_filter.1 (mem_coe.1 hz)
      obtain ⟨⟨hs, hs1⟩, ht, core_arithmetic_eq_lem_1284⟩ := And.intro (mem_filter.1 (mem_product.1 hz.1).1)
        (mem_filter.1 (mem_product.1 hz.1).2)
      rw [core_arithmetic_iff_lem_116] at hs ht
      have hdvd : (p : ℤ) ∣ z.1.1 * z.2.2 - z.2.1 * z.1.2 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; linear_combination -hz.2
      have hk := Int.ediv_mul_cancel hdvd
      set k := (z.1.1 * z.2.2 - z.2.1 * z.1.2) / p
      have hxv : |z.1.1 * z.2.2| ≤ a * b := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 hs.1) (abs_le.2 ht.2) (abs_nonneg _) (by positivity)
      have h_step_hyp_306 : |z.2.1 * z.1.2| ≤ a * b := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ht.1) (abs_le.2 hs.2) (abs_nonneg _) (by positivity)
      have h_norm_hyp_114 := abs_le.1 hxv
      have h_eq_hyp_5396 := abs_le.1 h_step_hyp_306
      have h_eq_hyp_3872 : (((2 * a * b : ℕ) : ℤ)) = 2 * a * b := by push_cast; ring
      have schemes_curves_mem_lem_272 : k ≤ K := Int.le_ediv_of_mul_le hp0 (by rw [hk, h_eq_hyp_3872]; linarith)
      have core_arithmetic_eq_lem_1694 : -k ≤ K := Int.le_ediv_of_mul_le hp0 (by rw [neg_mul, hk, h_eq_hyp_3872]; linarith)
      refine mem_coe.2 (mem_filter.2 ⟨?_, ?_⟩)
      · simp only [mem_product, mem_filter, mem_Icc, MatrixLinearNs2294, h_eq_hyp_2410]
        exact ⟨⟨⟨⟨hs.1, hs1⟩, ht.1, core_arithmetic_eq_lem_1284⟩, by linarith, schemes_curves_mem_lem_272⟩, hs.2, ht.2⟩
      · simp only
        rw [hk]
    · simp only [Prod.mk.injEq] at h
      obtain ⟨⟨⟨h1, h2⟩, -⟩, h3, h4⟩ := h
      exact Prod.ext (Prod.ext h1 h3) (Prod.ext h2 h4)
  have h2 : T.card = ∑ q ∈ (MatrixLinearNs2294 ×ˢ MatrixLinearNs2294) ×ˢ Icc (-K) K,
      ((h_eq_hyp_2410 ×ˢ h_eq_hyp_2410).filter fun w => q.1.1 * w.2 - q.1.2 * w.1 = q.2 * (p : ℤ)).card :=
    sum_mem_lem_1898 _ _ (fun (q : (ℤ × ℤ) × ℤ) (w : ℤ × ℤ) => q.1.1 * w.2 - q.1.2 * w.1 = q.2 * (p : ℤ))
  have hb : (0 : ℤ) ≤ b := by positivity
  have h3 : (T.card : ℝ) ≤ ∑ q ∈ (MatrixLinearNs2294 ×ˢ MatrixLinearNs2294) ×ˢ Icc (-K) K,
      (2 * (b : ℤ) * Int.gcd q.1.1 q.1.2 / |((q.1.1 : ℤ) : ℝ)| + 1 : ℝ) := by
    rw [h2, Nat.cast_sum]
    refine sum_le_sum fun q hq => ?_
    have hx : q.1.1 ≠ 0 := (mem_filter.1 (mem_product.1 (mem_product.1 hq).1).1).2
    have := card_abs_le_lem_134 q.1.1 q.1.2 (q.2 * (p : ℤ)) b hx hb
    push_cast at this ⊢
    exact this
  have h_eq_hyp_5888 : (((Icc (-K) K).card : ℕ) : ℝ) = 2 * K + 1 := by
    rw [Int.card_Icc]
    have : (((K + 1 - -K).toNat : ℕ) : ℤ) = 2 * K + 1 := by omega
    exact_mod_cast this
  have h_step_hyp_5936 : ((MatrixLinearNs2294.card : ℕ) : ℝ) ≤ 2 * a + 1 := by
    have : MatrixLinearNs2294.card ≤ (Icc (-(a : ℤ)) a).card := card_filter_le _ _
    rw [Int.card_Icc] at this
    have h' : MatrixLinearNs2294.card ≤ 2 * a + 1 := by omega
    exact_mod_cast h'
  have hsum : ∑ x ∈ MatrixLinearNs2294, ∑ y ∈ MatrixLinearNs2294, (Int.gcd x y : ℝ) / |(x : ℝ)| ≤
      4 * (a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2) := abs_sum_ne_zero_lem_20 a
  rw [sum_product, sum_product] at h3
  simp only [sum_const, h_eq_hyp_5888, nsmul_eq_mul] at h3
  simp only [← mul_sum] at h3
  push_cast at h3
  have h4 : ∑ x ∈ MatrixLinearNs2294, ∑ y ∈ MatrixLinearNs2294, (2 * (b : ℝ) * Int.gcd x y / |(x : ℝ)| + 1) ≤
      2 * b * (4 * (a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2)) + (2 * a + 1) ^ 2 := by
    have e : ∑ x ∈ MatrixLinearNs2294, ∑ y ∈ MatrixLinearNs2294, (2 * (b : ℝ) * Int.gcd x y / |(x : ℝ)| + 1) =
        2 * b * ∑ x ∈ MatrixLinearNs2294, ∑ y ∈ MatrixLinearNs2294, (Int.gcd x y : ℝ) / |(x : ℝ)| + (MatrixLinearNs2294.card : ℝ) * MatrixLinearNs2294.card := by
      rw [mul_sum]
      simp only [mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      congr 1
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      ring
    rw [e]
    have h_card_le_hyp_72 : (0 : ℝ) ≤ MatrixLinearNs2294.card := by positivity
    have : (MatrixLinearNs2294.card : ℝ) * MatrixLinearNs2294.card ≤ (2 * a + 1) ^ 2 := by nlinarith
    have hb' : (0 : ℝ) ≤ 2 * b := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsum hb']
  have hK' : (0 : ℝ) ≤ 2 * K + 1 := by
    have : (0 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  calc _ ≤ (T.card : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hK'

private lemma card_zmod_eq_zero_of_prime_lem {p : ℕ} [Fact p.Prime] (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (A B : ℕ) :
    ((IsCoreArithmeticIffPred16 A B ×ˢ IsCoreArithmeticIffPred16 A B).filter fun z =>
        Q ![(z.1.1 : ZMod p), z.1.2] = Q ![(z.2.1 : ZMod p), z.2.2]).card ≤
      ((IsCoreArithmeticIffPred16 (2 * A) (2 * B) ×ˢ IsCoreArithmeticIffPred16 (2 * A) (2 * B)).filter fun z =>
        IsAbsZmodZmodNeZeroPred p (Q ![1, 0]) (QuadraticMap.polar Q ![1, 0] ![0, 1]) (Q ![0, 1]) z.1 z.2 = 0).card := by
  refine card_le_card_of_injOn
    (fun z => ((z.1.1 - z.2.1, z.1.2 - z.2.2), (z.1.1 + z.2.1, z.1.2 + z.2.2)))
    (fun z hz => ?_) (fun z hz z' hz' h => ?_)
  · obtain ⟨hm, hq⟩ := mem_filter.1 (mem_coe.1 hz)
    obtain ⟨hu, core_arithmetic_eq_lem_15176⟩ := mem_product.1 hm
    rw [core_arithmetic_iff_lem_116] at hu core_arithmetic_eq_lem_15176
    refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨core_arithmetic_iff_lem_116.2 ?_, core_arithmetic_iff_lem_116.2 ?_⟩, ?_⟩)
    · push_cast; omega
    · push_cast; omega
    · rw [core_arithmetic_eq_lem_7438 Q (z.1.1 : ZMod p) (z.1.2 : ZMod p),
        core_arithmetic_eq_lem_7438 Q (z.2.1 : ZMod p) (z.2.2 : ZMod p)] at hq
      simp only [IsAbsZmodZmodNeZeroPred]
      push_cast
      linear_combination 2 * hq
  · simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext (by omega) (by omega))

theorem zmod_ne_zero_lem_88 : IsPrimeCardZmodLePred2 := by
  intro p _ Q A B s hQ hA1 hAB hp
  have hp2 : (2 : ZMod p) ≠ 0 := by
    have := zmod_ne_zero_of_abs_lem (p := p) (n := 2) (by norm_num)
      (by rw [abs_of_pos (by norm_num)]; exact_mod_cast (by omega : 2 < p))
    exact_mod_cast this
  obtain ⟨-, hγ, hdisc⟩ := core_arithmetic_ne_zero_lem_666 Q hQ hp2
  set α := Q ![1, 0]
  set β := QuadraticMap.polar Q ![1, 0] ![0, 1]
  set γ := Q ![0, 1]
  set f : ℤ × ℤ → ZMod p := fun w => Q ![(w.1 : ZMod p), (w.2 : ZMod p)]
  have hs : ((s : ℤ) : ZMod p) ≠ 0 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have hE : ((IsCoreArithmeticIffPred16 A B ×ˢ IsCoreArithmeticIffPred16 A B).filter fun z => f z.1 = ((s : ℤ) : ZMod p) * f z.2).card ≤
      ((IsCoreArithmeticIffPred16 A B ×ˢ IsCoreArithmeticIffPred16 A B).filter fun z => f z.1 = f z.2).card := by
    have key := card_le_lem_920 (IsCoreArithmeticIffPred16 A B) (IsCoreArithmeticIffPred16 A B) f (fun w => ((s : ℤ) : ZMod p) * f w)
    have hG : ((IsCoreArithmeticIffPred16 A B ×ˢ IsCoreArithmeticIffPred16 A B).filter fun z =>
        ((s : ℤ) : ZMod p) * f z.1 = ((s : ℤ) : ZMod p) * f z.2) =
        (IsCoreArithmeticIffPred16 A B ×ˢ IsCoreArithmeticIffPred16 A B).filter fun z => f z.1 = f z.2 :=
      filter_congr fun z _ => mul_right_inj' hs
    rw [hG] at key
    omega
  have hO := det_card_eq_zero_of_zmod_lem α β γ (2 * A) (2 * B) (mul_ne_zero hp2 hγ) hdisc (by omega) (by omega)
  have hC := card_sum_ne_zero_of_prime_lem (p := p) (2 * A) (2 * B)
  have hV := card_zmod_eq_zero_of_prime_lem Q A B
  set D := ((((IsCoreArithmeticIffPred16 (2 * A) (2 * B)).filter fun s => s.1 ≠ 0) ×ˢ
    ((IsCoreArithmeticIffPred16 (2 * A) (2 * B)).filter fun s => s.1 ≠ 0)).filter fun z =>
      ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card
  set K : ℤ := (((2 * (2 * A) * (2 * B) : ℕ) : ℤ) / p)
  set H := ∑ d ∈ Icc 1 (2 * A), (1 / (d : ℝ))
  have prod_prop_lem : ((IsCoreArithmeticIffPred16 (2 * A) (2 * B)).card : ℝ) = (4 * A + 1) * (4 * B + 1) := by
    rw [card_zmod_eq_lem_10]; push_cast; ring
  have h_le_hyp_8172 : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have h_le_hyp_10564 : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_log_le_hyp_1004 : 0 ≤ log (A : ℝ) := log_nonneg h_le_hyp_8172
  set L := 1 + log (A : ℝ)
  have hL : 1 ≤ L := by linarith
  have h_ne_zero_hyp_280 : 0 ≤ H := sum_nonneg fun _ _ => by positivity
  have hH : H ≤ 2 * L := by
    have h1 := sum_le_lem_1086 (2 * A)
    have h2 : log ((2 * A : ℕ) : ℝ) = log 2 + log A := by
      push_cast; exact log_mul (by norm_num) (by positivity)
    have h3 := log_two_lt_d9
    rw [h2] at h1
    simp only [L]
    linarith
  have hK0 : (0 : ℝ) ≤ K := by
    have : (0 : ℤ) ≤ K := Int.ediv_nonneg (by positivity) (by positivity)
    exact_mod_cast this
  have hK : (K : ℝ) ≤ 8 * (A * B / p) := by
    have h1 : K * (p : ℤ) ≤ ((2 * (2 * A) * (2 * B) : ℕ) : ℤ) := Int.ediv_mul_le _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have h2 : (K : ℝ) * p ≤ 8 * A * B := by
      have : ((K * (p : ℤ) : ℤ) : ℝ) ≤ (((2 * (2 * A) * (2 * B) : ℕ) : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at this
      linarith
    rw [mul_div_assoc', le_div_iff₀ hp0]
    linarith
  set Y := (A : ℝ) * B / p
  have hY : 0 ≤ Y := by positivity
  set M := (A : ℝ) * B
  have hM : 1 ≤ M := by nlinarith
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have h_mem_hyp_784 : (4 * A + 1) * (4 * B + 1) ≤ 25 * M := by nlinarith
  have hsq : (2 * ((2 * A : ℕ) : ℝ) + 1) ^ 2 ≤ 25 * M := by push_cast; nlinarith
  have h_step_hyp_49376 : H ^ 2 ≤ 4 * L ^ 2 := by nlinarith
  have h_mem_hyp_2252 : 2 * ((2 * B : ℕ) : ℝ) * (4 * ((2 * A : ℕ) * H ^ 2)) + (2 * ((2 * A : ℕ) : ℝ) + 1) ^ 2 ≤
      153 * M * L ^ 2 := by
    push_cast at hsq ⊢
    nlinarith
  have h_eq_hyp_6100 : 2 * (K : ℝ) + 1 ≤ 16 * (1 + Y) := by linarith
  have hD : (D : ℝ) ≤ 16 * (1 + Y) * (153 * M * L ^ 2) := by
    refine hC.trans (mul_le_mul h_eq_hyp_6100 h_mem_hyp_2252 (by positivity) (by positivity))
  have hchain : ((IsCoreArithmeticIffPred16 A B ×ˢ IsCoreArithmeticIffPred16 A B).filter fun z => f z.1 = ((s : ℤ) : ZMod p) * f z.2).card ≤
      4 * (IsCoreArithmeticIffPred16 (2 * A) (2 * B)).card + D := hE.trans (hV.trans hO)
  have h_eq_hyp_6764 : (((IsCoreArithmeticIffPred16 A B ×ˢ IsCoreArithmeticIffPred16 A B).filter fun z =>
      f z.1 = ((s : ℤ) : ZMod p) * f z.2).card : ℝ) ≤ 4 * ((4 * A + 1) * (4 * B + 1)) + D := by
    rw [← prod_prop_lem]; exact_mod_cast hchain
  have hfin : 4 * ((4 * A + 1) * (4 * B + 1)) + (D : ℝ) ≤ 10 ^ 5 * (1 + Y) * M * L ^ 2 := by
    have : 0 ≤ Y * M * L ^ 2 := by positivity
    nlinarith
  exact h_eq_hyp_6764.trans hfin

end Corollaries
