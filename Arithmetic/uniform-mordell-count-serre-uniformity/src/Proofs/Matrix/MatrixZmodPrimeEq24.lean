import Proofs.Weierstrass.WeierstrassNumberFieldMatrix8
import Proofs.Finset.LogFinsetCardEq7

open Finset Real

namespace AuxNs3019

open LogFinsetNs5
private lemma aux_eq_lem_4826 {R : Type*} [CommRing R] (Q : QuadraticForm R (Fin 2 → R)) (x y : R) :
    Q ![x, y] = Q ![1, 0] * x ^ 2 + QuadraticMap.polar Q ![1, 0] ![0, 1] * x * y +
      Q ![0, 1] * y ^ 2 := by
  have aux_sym_6589 : (![x, y] : Fin 2 → R) = x • ![1, 0] + y • ![0, 1] := by
    ext i; fin_cases i <;> simp
  have hp : Q (x • ![1, 0] + y • ![0, 1]) = QuadraticMap.polar Q (x • ![1, 0]) (y • ![0, 1]) +
      Q (x • ![1, 0]) + Q (y • ![0, 1]) := by
    simp only [QuadraticMap.polar]; ring
  rw [aux_sym_6589, hp, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.map_smul,
    QuadraticMap.map_smul]
  simp only [smul_eq_mul]
  ring

private lemma aux_ne_zero_lem_999 {K : Type*} [Field K] (Q : QuadraticForm K (Fin 2 → K))
    (hQ : Q.Anisotropic) (h2 : (2 : K) ≠ 0) :
    Q ![1, 0] ≠ 0 ∧ Q ![0, 1] ≠ 0 ∧
      4 * Q ![1, 0] * Q ![0, 1] - QuadraticMap.polar Q ![1, 0] ![0, 1] ^ 2 ≠ 0 := by
  have h_step_42554 : Q ![1, 0] ≠ 0 := fun h => by
    have := congrFun (hQ _ h) 0; simp at this
  refine ⟨h_step_42554, fun h => by have := congrFun (hQ _ h) 1; simp at this, fun h => ?_⟩
  set β := QuadraticMap.polar Q ![1, 0] ![0, 1]
  have hz : Q ![β, -2 * Q ![1, 0]] = 0 := by
    rw [aux_eq_lem_4826]; linear_combination (Q ![1, 0]) * h
  have := congrFun (hQ _ hz) 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, neg_mul, neg_eq_zero,
    mul_eq_zero] at this
  tauto

private def finsetDef_39 (a b : ℕ) : Finset (ℤ × ℤ) := Icc (-(a : ℤ)) a ×ˢ Icc (-(b : ℤ)) b

private lemma aux_iff_lem_209 {a b : ℕ} {z : ℤ × ℤ} :
    z ∈ finsetDef_39 a b ↔ (-(a : ℤ) ≤ z.1 ∧ z.1 ≤ a) ∧ (-(b : ℤ) ≤ z.2 ∧ z.2 ≤ b) := by
  simp [finsetDef_39, mem_product, mem_Icc]

private lemma card_eq_lem_24 (a b : ℕ) : (finsetDef_39 a b).card = (2 * a + 1) * (2 * b + 1) := by
  simp only [finsetDef_39, card_product, Int.card_Icc]
  rw [show ((a : ℤ) + 1 - -(a : ℤ)).toNat = 2 * a + 1 by omega,
    show ((b : ℤ) + 1 - -(b : ℤ)).toNat = 2 * b + 1 by omega]

private def zmodDef_206 (p : ℕ) (α β γ : ZMod p) (s t : ℤ × ℤ) : ZMod p :=
  2 * α * s.1 * t.1 + β * (s.1 * t.2 + s.2 * t.1) + 2 * γ * s.2 * t.2

private lemma zmod_ne_zero_lem_2 {p : ℕ} {n : ℤ} (hn : n ≠ 0) (h : |n| < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact fun hd => hn (Int.eq_zero_of_abs_lt_dvd hd h)

private lemma eq_of_zmod_lem_196 {p : ℕ} {m n : ℤ} (h : |m - n| < p) (he : (m : ZMod p) = n) : m = n := by
  by_contra aux_sym_8036
  exact zmod_ne_zero_lem_2 (sub_ne_zero.2 aux_sym_8036) h (by push_cast; rw [he, sub_self])

private lemma eq_of_zmod_prime_lem_6 {p : ℕ} [Fact p.Prime] {α β γ : ZMod p} {b : ℕ} (hγ : 2 * γ ≠ 0)
    (hp : 2 * b < p) {s t t' : ℤ × ℤ} (hs : s.1 = 0) (aux_sym_4074 : s.2 ≠ 0) (aux_sym_8090 : |s.2| < p)
    (ht : -(b : ℤ) ≤ t.2 ∧ t.2 ≤ b) (ht' : -(b : ℤ) ≤ t'.2 ∧ t'.2 ≤ b) (h1 : t.1 = t'.1)
    (hP : zmodDef_206 p α β γ s t = 0) (hP' : zmodDef_206 p α β γ s t' = 0) : t.2 = t'.2 := by
  have hc := zmod_ne_zero_lem_2 (p := p) aux_sym_4074 aux_sym_8090
  simp only [zmodDef_206, hs, Int.cast_zero, h1] at hP hP'
  have e : (s.2 : ZMod p) * (2 * γ * (t.2 - t'.2)) = 0 := by linear_combination hP - hP'
  rcases mul_eq_zero.1 e with h | h
  · exact absurd h hc
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h hγ
  refine eq_of_zmod_lem_196 ?_ (sub_eq_zero.1 h)
  have : (2 * b : ℤ) < p := by exact_mod_cast hp
  rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]

private lemma eq_of_zmod_lem_269 {p : ℕ} (α β γ : ZMod p) (s t : ℤ × ℤ) :
    zmodDef_206 p α β γ s t = zmodDef_206 p α β γ t s := by
  simp only [zmodDef_206]; ring

private lemma card_of_zmod_lem {p : ℕ} [Fact p.Prime] (α β γ : ZMod p) (a b : ℕ) (hγ : 2 * γ ≠ 0)
    (hdisc : 4 * α * γ - β ^ 2 ≠ 0) (hab : a ≤ b) (hp : 2 * b < p) :
    ((finsetDef_39 a b ×ˢ finsetDef_39 a b).filter fun z => zmodDef_206 p α β γ z.1 z.2 = 0).card ≤
      4 * (finsetDef_39 a b).card + ((((finsetDef_39 a b).filter fun s => s.1 ≠ 0) ×ˢ
        ((finsetDef_39 a b).filter fun s => s.1 ≠ 0)).filter fun z =>
          ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card := by
  set aux_sym_8115 := finsetDef_39 a b
  set X := (aux_sym_8115 ×ˢ aux_sym_8115).filter fun z => zmodDef_206 p α β γ z.1 z.2 = 0
  have hpb : (2 * b : ℤ) < p := by exact_mod_cast hp
  have hab' : (a : ℤ) ≤ b := by exact_mod_cast hab
  have aux_sym_2749 : ∀ z ∈ aux_sym_8115, |z.1| < p := fun z hz => by
    rw [aux_iff_lem_209] at hz; rw [abs_lt]; constructor <;> linarith [hz.1.1, hz.1.2]
  have aux_sym_7395 : ∀ z ∈ aux_sym_8115, |z.2| < p := fun z hz => by
    rw [aux_iff_lem_209] at hz; rw [abs_lt]; constructor <;> linarith [hz.2.1, hz.2.2]
  have h_step_53824 : ∀ z, z ∈ X ↔ (z.1 ∈ aux_sym_8115 ∧ z.2 ∈ aux_sym_8115) ∧ zmodDef_206 p α β γ z.1 z.2 = 0 := fun z => by
    simp only [X, mem_filter, mem_product]
  set aux_sym_2679 := X.filter fun z => z.1 = 0
  set aux_sym_8729 := X.filter fun z => z.2 = 0
  set aux_sym_5471 := X.filter fun z => z.1 ≠ 0 ∧ z.1.1 = 0
  set aux_sym_5185 := X.filter fun z => z.2 ≠ 0 ∧ z.2.1 = 0
  set aux_sym_9015 := X.filter fun z => z.1.1 ≠ 0 ∧ z.2.1 ≠ 0
  have hcover : X ⊆ aux_sym_2679 ∪ aux_sym_8729 ∪ aux_sym_5471 ∪ aux_sym_5185 ∪ aux_sym_9015 := by
    intro z hz
    simp only [aux_sym_2679, aux_sym_8729, aux_sym_5471, aux_sym_5185, aux_sym_9015, mem_union, mem_filter]
    by_cases h0 : z.1 = 0
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hz, h0⟩)))
    by_cases h1 : z.2 = 0
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hz, h1⟩)))
    by_cases h2 : z.1.1 = 0
    · exact Or.inl (Or.inl (Or.inr ⟨hz, h0, h2⟩))
    by_cases h3 : z.2.1 = 0
    · exact Or.inl (Or.inr ⟨hz, h1, h3⟩)
    exact Or.inr ⟨hz, h2, h3⟩
  have c0 : aux_sym_2679.card ≤ aux_sym_8115.card := by
    refine card_le_card_of_injOn (fun z => z.2) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := mem_filter.1 (mem_coe.1 hz); exact mem_coe.2 ((h_step_53824 z).1 hz.1).1.2
    · have hz := mem_filter.1 (mem_coe.1 hz); have hz' := mem_filter.1 (mem_coe.1 hz')
      exact Prod.ext (hz.2.trans hz'.2.symm) h
  have c1 : aux_sym_8729.card ≤ aux_sym_8115.card := by
    refine card_le_card_of_injOn (fun z => z.1) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := mem_filter.1 (mem_coe.1 hz); exact mem_coe.2 ((h_step_53824 z).1 hz.1).1.1
    · have hz := mem_filter.1 (mem_coe.1 hz); have hz' := mem_filter.1 (mem_coe.1 hz')
      exact Prod.ext h (hz.2.trans hz'.2.symm)
  have c2 : aux_sym_5471.card ≤ aux_sym_8115.card := by
    refine card_le_card_of_injOn (fun z => (z.2.1, z.1.2)) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := (h_step_53824 z).1 (mem_filter.1 (mem_coe.1 hz)).1
      have h1 := aux_iff_lem_209.1 hz.1.1
      have h2 := aux_iff_lem_209.1 hz.1.2
      exact mem_coe.2 (aux_iff_lem_209.2 ⟨⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩,
        ⟨h1.2.1, h1.2.2⟩⟩)
    · have hz := mem_filter.1 (mem_coe.1 hz)
      have hz' := mem_filter.1 (mem_coe.1 hz')
      have h_step_37400 := (h_step_53824 z).1 hz.1
      have h_step_53396 := (h_step_53824 z').1 hz'.1
      simp only [Prod.mk.injEq] at h
      have hs : z.1 = z'.1 := Prod.ext (hz.2.2.trans hz'.2.2.symm) h.2
      have aux_sym_4074 : z.1.2 ≠ 0 := fun h0 => hz.2.1 (Prod.ext hz.2.2 h0)
      have ht := eq_of_zmod_prime_lem_6 hγ hp hz.2.2 aux_sym_4074 (aux_sym_7395 _ h_step_37400.1.1)
        (aux_iff_lem_209.1 h_step_37400.1.2).2 (aux_iff_lem_209.1 h_step_53396.1.2).2 h.1 h_step_37400.2 (hs ▸ h_step_53396.2)
      exact Prod.ext hs (Prod.ext h.1 ht)
  have aux_sym_10146 : aux_sym_5185.card ≤ aux_sym_8115.card := by
    refine card_le_card_of_injOn (fun z => (z.1.1, z.2.2)) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := (h_step_53824 z).1 (mem_filter.1 (mem_coe.1 hz)).1
      have h1 := aux_iff_lem_209.1 hz.1.1
      have h2 := aux_iff_lem_209.1 hz.1.2
      exact mem_coe.2 (aux_iff_lem_209.2 ⟨h1.1, h2.2⟩)
    · have hz := mem_filter.1 (mem_coe.1 hz)
      have hz' := mem_filter.1 (mem_coe.1 hz')
      have h_step_37400 := (h_step_53824 z).1 hz.1
      have h_step_53396 := (h_step_53824 z').1 hz'.1
      simp only [Prod.mk.injEq] at h
      have ht : z.2 = z'.2 := Prod.ext (hz.2.2.trans hz'.2.2.symm) h.2
      have aux_sym_4050 : z.2.2 ≠ 0 := fun h0 => hz.2.1 (Prod.ext hz.2.2 h0)
      have hP := h_step_37400.2
      have hP' := h_step_53396.2
      rw [eq_of_zmod_lem_269] at hP hP'
      have hs := eq_of_zmod_prime_lem_6 hγ hp hz.2.2 aux_sym_4050 (aux_sym_7395 _ h_step_37400.1.2)
        (aux_iff_lem_209.1 h_step_37400.1.1).2 (aux_iff_lem_209.1 h_step_53396.1.1).2 h.1 hP (ht ▸ hP')
      exact Prod.ext (Prod.ext h.1 hs) ht
  have aux_sym_10046 : aux_sym_9015.card ≤ ((((finsetDef_39 a b).filter fun s => s.1 ≠ 0) ×ˢ
      ((finsetDef_39 a b).filter fun s => s.1 ≠ 0)).filter fun z =>
        ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card := by
    set S := aux_sym_8115.filter fun s => s.1 ≠ 0
    let first : ℤ × ℤ → ZMod p := fun t => 2 * α * t.1 + β * t.2
    let second : ℤ × ℤ → ZMod p := fun t => β * t.1 + 2 * γ * t.2
    set T := aux_sym_8115.filter fun t => t.1 ≠ 0 ∧ second t ≠ 0
    let slope : ℤ × ℤ → ZMod p := fun s => (s.2 : ZMod p) / s.1
    let aux_sym_1099 : ℤ × ℤ → ZMod p := fun t => -first t / second t
    have hS : ∀ s ∈ S, (s.1 : ZMod p) ≠ 0 := fun s hs => by
      have hs := mem_filter.1 hs; exact zmod_ne_zero_lem_2 hs.2 (aux_sym_2749 _ hs.1)
    have hsub : aux_sym_9015 ⊆ (S ×ˢ T).filter fun z => slope z.1 = aux_sym_1099 z.2 := by
      intro z hz
      have hz := mem_filter.1 hz
      have h_step_37400 := (h_step_53824 z).1 hz.1
      have hs1 : (z.1.1 : ZMod p) ≠ 0 := zmod_ne_zero_lem_2 hz.2.1 (aux_sym_2749 _ h_step_37400.1.1)
      have aux_sym_799 : (z.2.1 : ZMod p) ≠ 0 := zmod_ne_zero_lem_2 hz.2.2 (aux_sym_2749 _ h_step_37400.1.2)
      have hP : first z.2 * z.1.1 + second z.2 * z.1.2 = 0 := by
        have := h_step_37400.2; simp only [zmodDef_206] at this; simp only [first, second]
        linear_combination this
      have h_step_6366 : second z.2 ≠ 0 := by
        intro h0
        rw [h0, zero_mul, add_zero] at hP
        have hf : first z.2 = 0 := (mul_eq_zero.1 hP).resolve_right hs1
        have : (4 * α * γ - β ^ 2) * z.2.1 = 0 := by
          simp only [first, second] at hf h0; linear_combination 2 * γ * hf - β * h0
        exact (mul_eq_zero.1 this).elim hdisc aux_sym_799
      simp only [mem_filter, mem_product, S, T]
      refine ⟨⟨⟨h_step_37400.1.1, hz.2.1⟩, h_step_37400.1.2, hz.2.2, h_step_6366⟩, ?_⟩
      simp only [slope, aux_sym_1099]
      rw [div_eq_div_iff hs1 h_step_6366]
      linear_combination hP
    have hT : ((T ×ˢ T).filter fun z => aux_sym_1099 z.1 = aux_sym_1099 z.2) ⊆
        (S ×ˢ S).filter fun z => slope z.1 = slope z.2 := by
      intro z hz
      simp only [mem_filter, mem_product, S, T] at hz ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5, aux_sym_10106⟩, h⟩ := hz
      refine ⟨⟨⟨h1, h2⟩, h4, h5⟩, ?_⟩
      have h_step_17152 := zmod_ne_zero_lem_2 (p := p) h2 (aux_sym_2749 _ h1)
      have h_step_50428 := zmod_ne_zero_lem_2 (p := p) h5 (aux_sym_2749 _ h4)
      simp only [aux_sym_1099, slope] at h ⊢
      rw [div_eq_div_iff h3 aux_sym_10106] at h
      rw [div_eq_div_iff h_step_17152 h_step_50428]
      have : (4 * α * γ - β ^ 2) * ((z.1.2 : ZMod p) * z.2.1 - z.2.2 * z.1.1) = 0 := by
        simp only [first, second] at h; linear_combination h
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdisc)
    have hD : ((S ×ˢ S).filter fun z => slope z.1 = slope z.2) =
        (S ×ˢ S).filter fun z => ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1 := by
      refine filter_congr fun z hz => ?_
      have hz := mem_product.1 hz
      simp only [slope]
      exact div_eq_div_iff (hS _ hz.1) (hS _ hz.2)
    have key := card_le_of_finset_lem_49 S T slope aux_sym_1099
    have hc1 := card_le_card hsub
    have aux_sym_514 := card_le_card hT
    rw [hD] at key aux_sym_514
    omega
  calc X.card ≤ (aux_sym_2679 ∪ aux_sym_8729 ∪ aux_sym_5471 ∪ aux_sym_5185 ∪ aux_sym_9015).card := card_le_card hcover
    _ ≤ aux_sym_2679.card + aux_sym_8729.card + aux_sym_5471.card + aux_sym_5185.card + aux_sym_9015.card := by
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        exact card_union_le _ _
    _ ≤ 4 * aux_sym_8115.card + aux_sym_9015.card := by omega
    _ ≤ _ := Nat.add_le_add_left aux_sym_10046 _
private lemma zmod_card_ne_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (a b : ℕ) :
    (((((finsetDef_39 a b).filter fun s => s.1 ≠ 0) ×ˢ ((finsetDef_39 a b).filter fun s => s.1 ≠ 0)).filter
      fun z => ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card : ℝ) ≤
      (2 * (((2 * a * b : ℕ) : ℤ) / p : ℤ) + 1) *
        (2 * b * (4 * (a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2)) + (2 * a + 1) ^ 2) := by
  set K : ℤ := ((2 * a * b : ℕ) : ℤ) / p
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hK : 0 ≤ K := Int.ediv_nonneg (by positivity) hp0.le
  set aux_sym_8820 := (Icc (-(a : ℤ)) a).filter (· ≠ 0)
  set h_step_13743 := Icc (-(b : ℤ)) b
  set T := (((aux_sym_8820 ×ˢ aux_sym_8820) ×ˢ Icc (-K) K) ×ˢ (h_step_13743 ×ˢ h_step_13743)).filter
    fun q : ((ℤ × ℤ) × ℤ) × (ℤ × ℤ) => q.1.1.1 * q.2.2 - q.1.1.2 * q.2.1 = q.1.2 * (p : ℤ)
  have h1 : ((((finsetDef_39 a b).filter fun s => s.1 ≠ 0) ×ˢ ((finsetDef_39 a b).filter fun s => s.1 ≠ 0)).filter
      fun z => ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card ≤ T.card := by
    refine card_le_card_of_injOn (fun z => (((z.1.1, z.2.1), (z.1.1 * z.2.2 - z.2.1 * z.1.2) / p),
      (z.1.2, z.2.2))) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := mem_filter.1 (mem_coe.1 hz)
      obtain ⟨⟨hs, hs1⟩, ht, aux_sym_799⟩ := And.intro (mem_filter.1 (mem_product.1 hz.1).1)
        (mem_filter.1 (mem_product.1 hz.1).2)
      rw [aux_iff_lem_209] at hs ht
      have hdvd : (p : ℤ) ∣ z.1.1 * z.2.2 - z.2.1 * z.1.2 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; linear_combination -hz.2
      have hk := Int.ediv_mul_cancel hdvd
      set k := (z.1.1 * z.2.2 - z.2.1 * z.1.2) / p
      have hxv : |z.1.1 * z.2.2| ≤ a * b := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 hs.1) (abs_le.2 ht.2) (abs_nonneg _) (by positivity)
      have h_step_241 : |z.2.1 * z.1.2| ≤ a * b := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ht.1) (abs_le.2 hs.2) (abs_nonneg _) (by positivity)
      have h_step_38898 := abs_le.1 hxv
      have h_step_31066 := abs_le.1 h_step_241
      have h_step_21922 : (((2 * a * b : ℕ) : ℤ)) = 2 * a * b := by push_cast; ring
      have aux_sym_6640 : k ≤ K := Int.le_ediv_of_mul_le hp0 (by rw [hk, h_step_21922]; linarith)
      have aux_sym_969 : -k ≤ K := Int.le_ediv_of_mul_le hp0 (by rw [neg_mul, hk, h_step_21922]; linarith)
      refine mem_coe.2 (mem_filter.2 ⟨?_, ?_⟩)
      · simp only [mem_product, mem_filter, mem_Icc, aux_sym_8820, h_step_13743]
        exact ⟨⟨⟨⟨hs.1, hs1⟩, ht.1, aux_sym_799⟩, by linarith, aux_sym_6640⟩, hs.2, ht.2⟩
      · simp only
        rw [hk]
    · simp only [Prod.mk.injEq] at h
      obtain ⟨⟨⟨h1, h2⟩, -⟩, h3, h4⟩ := h
      exact Prod.ext (Prod.ext h1 h3) (Prod.ext h2 h4)
  have h2 : T.card = ∑ q ∈ (aux_sym_8820 ×ˢ aux_sym_8820) ×ˢ Icc (-K) K,
      ((h_step_13743 ×ˢ h_step_13743).filter fun w => q.1.1 * w.2 - q.1.2 * w.1 = q.2 * (p : ℤ)).card :=
    sum_eq_of_finset_lem_144 _ _ (fun (q : (ℤ × ℤ) × ℤ) (w : ℤ × ℤ) => q.1.1 * w.2 - q.1.2 * w.1 = q.2 * (p : ℤ))
  have hb : (0 : ℤ) ≤ b := by positivity
  have h3 : (T.card : ℝ) ≤ ∑ q ∈ (aux_sym_8820 ×ˢ aux_sym_8820) ×ˢ Icc (-K) K,
      (2 * (b : ℤ) * Int.gcd q.1.1 q.1.2 / |((q.1.1 : ℤ) : ℝ)| + 1 : ℝ) := by
    rw [h2, Nat.cast_sum]
    refine sum_le_sum fun q hq => ?_
    have hx : q.1.1 ≠ 0 := (mem_filter.1 (mem_product.1 (mem_product.1 hq).1).1).2
    have := card_le_lem_432 q.1.1 q.1.2 (q.2 * (p : ℤ)) b hx hb
    push_cast at this ⊢
    exact this
  have h_step_33885 : (((Icc (-K) K).card : ℕ) : ℝ) = 2 * K + 1 := by
    rw [Int.card_Icc]
    have : (((K + 1 - -K).toNat : ℕ) : ℤ) = 2 * K + 1 := by omega
    exact_mod_cast this
  have h_step_5195 : ((aux_sym_8820.card : ℕ) : ℝ) ≤ 2 * a + 1 := by
    have : aux_sym_8820.card ≤ (Icc (-(a : ℤ)) a).card := card_filter_le _ _
    rw [Int.card_Icc] at this
    have h' : aux_sym_8820.card ≤ 2 * a + 1 := by omega
    exact_mod_cast h'
  have hsum : ∑ x ∈ aux_sym_8820, ∑ y ∈ aux_sym_8820, (Int.gcd x y : ℝ) / |(x : ℝ)| ≤
      4 * (a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2) := sum_ne_zero_lem_25 a
  rw [sum_product, sum_product] at h3
  simp only [sum_const, h_step_33885, nsmul_eq_mul] at h3
  simp only [← mul_sum] at h3
  push_cast at h3
  have h4 : ∑ x ∈ aux_sym_8820, ∑ y ∈ aux_sym_8820, (2 * (b : ℝ) * Int.gcd x y / |(x : ℝ)| + 1) ≤
      2 * b * (4 * (a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2)) + (2 * a + 1) ^ 2 := by
    have e : ∑ x ∈ aux_sym_8820, ∑ y ∈ aux_sym_8820, (2 * (b : ℝ) * Int.gcd x y / |(x : ℝ)| + 1) =
        2 * b * ∑ x ∈ aux_sym_8820, ∑ y ∈ aux_sym_8820, (Int.gcd x y : ℝ) / |(x : ℝ)| + (aux_sym_8820.card : ℝ) * aux_sym_8820.card := by
      rw [mul_sum]
      simp only [mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      congr 1
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      ring
    rw [e]
    have h_step_10812 : (0 : ℝ) ≤ aux_sym_8820.card := by positivity
    have : (aux_sym_8820.card : ℝ) * aux_sym_8820.card ≤ (2 * a + 1) ^ 2 := by nlinarith
    have hb' : (0 : ℝ) ≤ 2 * b := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsum hb']
  have hK' : (0 : ℝ) ≤ 2 * K + 1 := by
    have : (0 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  calc _ ≤ (T.card : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hK'

private lemma zmod_card_eq_zero_of_prime_lem {p : ℕ} [Fact p.Prime] (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (A B : ℕ) :
    ((finsetDef_39 A B ×ˢ finsetDef_39 A B).filter fun z =>
        Q ![(z.1.1 : ZMod p), z.1.2] = Q ![(z.2.1 : ZMod p), z.2.2]).card ≤
      ((finsetDef_39 (2 * A) (2 * B) ×ˢ finsetDef_39 (2 * A) (2 * B)).filter fun z =>
        zmodDef_206 p (Q ![1, 0]) (QuadraticMap.polar Q ![1, 0] ![0, 1]) (Q ![0, 1]) z.1 z.2 = 0).card := by
  refine card_le_card_of_injOn
    (fun z => ((z.1.1 - z.2.1, z.1.2 - z.2.2), (z.1.1 + z.2.1, z.1.2 + z.2.2)))
    (fun z hz => ?_) (fun z hz z' hz' h => ?_)
  · obtain ⟨hm, hq⟩ := mem_filter.1 (mem_coe.1 hz)
    obtain ⟨hu, aux_sym_6589⟩ := mem_product.1 hm
    rw [aux_iff_lem_209] at hu aux_sym_6589
    refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨aux_iff_lem_209.2 ?_, aux_iff_lem_209.2 ?_⟩, ?_⟩)
    · push_cast; omega
    · push_cast; omega
    · rw [aux_eq_lem_4826 Q (z.1.1 : ZMod p) (z.1.2 : ZMod p),
        aux_eq_lem_4826 Q (z.2.1 : ZMod p) (z.2.2 : ZMod p)] at hq
      simp only [zmodDef_206]
      push_cast
      linear_combination 2 * hq
  · simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext (by omega) (by omega))

theorem aux_lem_21386 : zmodPrimeLogDef_2 := by
  intro p _ Q A B s hQ hA1 hAB hp
  have hp2 : (2 : ZMod p) ≠ 0 := by
    have := zmod_ne_zero_lem_2 (p := p) (n := 2) (by norm_num)
      (by rw [abs_of_pos (by norm_num)]; exact_mod_cast (by omega : 2 < p))
    exact_mod_cast this
  obtain ⟨-, hγ, hdisc⟩ := aux_ne_zero_lem_999 Q hQ hp2
  set α := Q ![1, 0]
  set β := QuadraticMap.polar Q ![1, 0] ![0, 1]
  set γ := Q ![0, 1]
  set f : ℤ × ℤ → ZMod p := fun w => Q ![(w.1 : ZMod p), (w.2 : ZMod p)]
  have hs : ((s : ℤ) : ZMod p) ≠ 0 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have hE : ((finsetDef_39 A B ×ˢ finsetDef_39 A B).filter fun z => f z.1 = ((s : ℤ) : ZMod p) * f z.2).card ≤
      ((finsetDef_39 A B ×ˢ finsetDef_39 A B).filter fun z => f z.1 = f z.2).card := by
    have key := card_le_of_finset_lem_49 (finsetDef_39 A B) (finsetDef_39 A B) f (fun w => ((s : ℤ) : ZMod p) * f w)
    have hG : ((finsetDef_39 A B ×ˢ finsetDef_39 A B).filter fun z =>
        ((s : ℤ) : ZMod p) * f z.1 = ((s : ℤ) : ZMod p) * f z.2) =
        (finsetDef_39 A B ×ˢ finsetDef_39 A B).filter fun z => f z.1 = f z.2 :=
      filter_congr fun z _ => mul_right_inj' hs
    rw [hG] at key
    omega
  have hO := card_of_zmod_lem α β γ (2 * A) (2 * B) (mul_ne_zero hp2 hγ) hdisc (by omega) (by omega)
  have hC := zmod_card_ne_zero_of_prime_lem_2 (p := p) (2 * A) (2 * B)
  have hV := zmod_card_eq_zero_of_prime_lem Q A B
  set D := ((((finsetDef_39 (2 * A) (2 * B)).filter fun s => s.1 ≠ 0) ×ˢ
    ((finsetDef_39 (2 * A) (2 * B)).filter fun s => s.1 ≠ 0)).filter fun z =>
      ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card
  set K : ℤ := (((2 * (2 * A) * (2 * B) : ℕ) : ℤ) / p)
  set H := ∑ d ∈ Icc 1 (2 * A), (1 / (d : ℝ))
  have aux_sym_903 : ((finsetDef_39 (2 * A) (2 * B)).card : ℝ) = (4 * A + 1) * (4 * B + 1) := by
    rw [card_eq_lem_24]; push_cast; ring
  have h_step_29323 : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have h_step_37677 : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_step_46586 : 0 ≤ log (A : ℝ) := log_nonneg h_step_29323
  set L := 1 + log (A : ℝ)
  have hL : 1 ≤ L := by linarith
  have h_step_8519 : 0 ≤ H := sum_nonneg fun _ _ => by positivity
  have hH : H ≤ 2 * L := by
    have h1 := log_sum_le_lem_46 (2 * A)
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
  have h_step_9610 : (4 * A + 1) * (4 * B + 1) ≤ 25 * M := by nlinarith
  have hsq : (2 * ((2 * A : ℕ) : ℝ) + 1) ^ 2 ≤ 25 * M := by push_cast; nlinarith
  have h_step_43708 : H ^ 2 ≤ 4 * L ^ 2 := by nlinarith
  have h_step_29447 : 2 * ((2 * B : ℕ) : ℝ) * (4 * ((2 * A : ℕ) * H ^ 2)) + (2 * ((2 * A : ℕ) : ℝ) + 1) ^ 2 ≤
      153 * M * L ^ 2 := by
    push_cast at hsq ⊢
    nlinarith
  have h_step_35130 : 2 * (K : ℝ) + 1 ≤ 16 * (1 + Y) := by linarith
  have hD : (D : ℝ) ≤ 16 * (1 + Y) * (153 * M * L ^ 2) := by
    refine hC.trans (mul_le_mul h_step_35130 h_step_29447 (by positivity) (by positivity))
  have hchain : ((finsetDef_39 A B ×ˢ finsetDef_39 A B).filter fun z => f z.1 = ((s : ℤ) : ZMod p) * f z.2).card ≤
      4 * (finsetDef_39 (2 * A) (2 * B)).card + D := hE.trans (hV.trans hO)
  have h_step_38824 : (((finsetDef_39 A B ×ˢ finsetDef_39 A B).filter fun z =>
      f z.1 = ((s : ℤ) : ZMod p) * f z.2).card : ℝ) ≤ 4 * ((4 * A + 1) * (4 * B + 1)) + D := by
    rw [← aux_sym_903]; exact_mod_cast hchain
  have hfin : 4 * ((4 * A + 1) * (4 * B + 1)) + (D : ℝ) ≤ 10 ^ 5 * (1 + Y) * M * L ^ 2 := by
    have : 0 ≤ Y * M * L ^ 2 := by positivity
    nlinarith
  exact h_step_38824.trans hfin

end AuxNs3019
