import Proofs.CoreArithmetic.CoreArithmeticNs46CoreArithmeticEq

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46

variable {L : Type} [Field L]

private def PolynomialRingsSpanNs2 (d : ℤ) (c : L⸨X⸩) : Prop := ∀ n, c.coeff n ≠ 0 → -d ≤ n ∧ n ≤ 0

private lemma polynomial_rings_eq_lem_652 (d : ℤ) : PolynomialRingsSpanNs2 d (0 : L⸨X⸩) := by
  intro n hn
  simp at hn

private lemma PolynomialRingsSpanNs2.add {d : ℤ} {c c' : L⸨X⸩} (h : PolynomialRingsSpanNs2 d c) (h' : PolynomialRingsSpanNs2 d c') :
    PolynomialRingsSpanNs2 d (c + c') := by
  intro n hn
  rw [HahnSeries.coeff_add] at hn
  by_cases h1 : c.coeff n = 0
  · rw [h1, zero_add] at hn
    exact h' n hn
  · exact h n h1

private lemma PolynomialRingsSpanNs2.mvpoly_poly_eq_lem_14 {d : ℤ} {c : L⸨X⸩} (h : PolynomialRingsSpanNs2 d c) : PolynomialRingsSpanNs2 d (-c) := by
  intro n hn
  rw [HahnSeries.coeff_neg, neg_ne_zero] at hn
  exact h n hn

private lemma PolynomialRingsSpanNs2.mono {d d' : ℤ} (hd : d ≤ d') {c : L⸨X⸩} (h : PolynomialRingsSpanNs2 d c) :
    PolynomialRingsSpanNs2 d' c := by
  intro n hn
  obtain ⟨h1, h2⟩ := h n hn
  exact ⟨by linarith, h2⟩

private lemma PolynomialRingsSpanNs2.mul {d d' : ℤ} {c c' : L⸨X⸩} (h : PolynomialRingsSpanNs2 d c) (h' : PolynomialRingsSpanNs2 d' c') :
    PolynomialRingsSpanNs2 (d + d') (c * c') := by
  intro n hn
  obtain ⟨p, hp, q, hq, hpq⟩ := HahnSeries.support_mul_subset ((HahnSeries.mem_support _ _).2 hn)
  obtain ⟨hp1, hp2⟩ := h p hp
  obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := h' q hq
  subst hpq
  constructor <;> linarith

private lemma PolynomialRingsSpanNs2.smul (r : L) {d : ℤ} {c : L⸨X⸩} (h : PolynomialRingsSpanNs2 d c) :
    PolynomialRingsSpanNs2 d (r • c) := by
  intro n hn
  rw [HahnSeries.coeff_smul, smul_eq_mul] at hn
  exact h n (right_ne_zero_of_mul hn)

private lemma polynomial_rings_prop_lem_1464 (k : ℕ) (r : L) :
    PolynomialRingsSpanNs2 k (HahnSeries.single (-(k : ℤ)) r : L⸨X⸩) := by
  intro n hn
  rw [HahnSeries.coeff_single] at hn
  split_ifs at hn with h
  · subst h
    constructor <;> simp
  · exact absurd rfl hn

private lemma coeff_eq_lem_518 : PolynomialRingsSpanNs2 0 (1 : L⸨X⸩) := by
  intro n hn
  rw [HahnSeries.coeff_one] at hn
  split_ifs at hn with h
  · subst h
    simp
  · exact absurd rfl hn

private def PolynomialRingsSpanNs {ι : Type} [Fintype ι] (m : ι → L⸨X⸩) (w : ι → ℕ) (d : ℤ) (z : L⸨X⸩) :
    Prop :=
  ∃ c : ι → L⸨X⸩, z = ∑ i, c i * m i ∧ ∀ i, PolynomialRingsSpanNs2 (d - w i) (c i)

private def IsPolynomialRingsEqPred568 {ι : Type} [Fintype ι] (m : ι → L⸨X⸩) (w : ι → ℕ) : Prop :=
  ∀ i j, PolynomialRingsSpanNs m w (w i + w j) (m i * m j)

section Span

variable {ι : Type} [Fintype ι] {m : ι → L⸨X⸩} {w : ι → ℕ}

private lemma polynomial_rings_eq_lem_2586 (d : ℤ) : PolynomialRingsSpanNs m w d 0 := by
  exact ⟨0, by simp, fun _ => polynomial_rings_eq_lem_652 _⟩

private lemma PolynomialRingsSpanNs.add {d : ℤ} {z z' : L⸨X⸩} (h : PolynomialRingsSpanNs m w d z)
    (h' : PolynomialRingsSpanNs m w d z') : PolynomialRingsSpanNs m w d (z + z') := by
  obtain ⟨c, rfl, hc⟩ := h
  obtain ⟨c', rfl, hc'⟩ := h'
  exact ⟨c + c', by simp [add_mul, Finset.sum_add_distrib], fun i => (hc i).add (hc' i)⟩

private lemma PolynomialRingsSpanNs.mvpoly_poly_eq_lem_14 {d : ℤ} {z : L⸨X⸩} (h : PolynomialRingsSpanNs m w d z) :
    PolynomialRingsSpanNs m w d (-z) := by
  obtain ⟨c, rfl, hc⟩ := h
  exact ⟨-c, by simp [Finset.sum_neg_distrib], fun i => (hc i).mvpoly_poly_eq_lem_14⟩

private lemma PolynomialRingsSpanNs.core_arithmetic_prop_lem_12 {d : ℤ} {z z' : L⸨X⸩} (h : PolynomialRingsSpanNs m w d z)
    (h' : PolynomialRingsSpanNs m w d z') : PolynomialRingsSpanNs m w d (z - z') := by
  rw [sub_eq_add_neg]
  exact h.add h'.mvpoly_poly_eq_lem_14

private lemma PolynomialRingsSpanNs.mono {d d' : ℤ} (hd : d ≤ d') {z : L⸨X⸩} (h : PolynomialRingsSpanNs m w d z) :
    PolynomialRingsSpanNs m w d' z := by
  obtain ⟨c, hz, hc⟩ := h
  exact ⟨c, hz, fun i => (hc i).mono (by linarith)⟩

private lemma PolynomialRingsSpanNs.smul (r : L) {d : ℤ} {z : L⸨X⸩} (h : PolynomialRingsSpanNs m w d z) :
    PolynomialRingsSpanNs m w d (r • z) := by
  obtain ⟨c, rfl, hc⟩ := h
  refine ⟨r • c, ?_, fun i => (hc i).smul r⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Pi.smul_apply, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc]

private lemma PolynomialRingsSpanNs.core_arithmetic_prop_lem_8 {κ : Type} (s : Finset κ) {d : ℤ} (z : κ → L⸨X⸩)
    (h : ∀ k ∈ s, PolynomialRingsSpanNs m w d (z k)) : PolynomialRingsSpanNs m w d (∑ k ∈ s, z k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomial_rings_eq_lem_2586 d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private lemma PolynomialRingsSpanNs.polynomial_rings_prop_lem_1720 {a d : ℤ} {p z : L⸨X⸩} (hp : PolynomialRingsSpanNs2 a p)
    (hz : PolynomialRingsSpanNs m w d z) : PolynomialRingsSpanNs m w (a + d) (p * z) := by
  obtain ⟨c, rfl, hc⟩ := hz
  refine ⟨fun i => p * c i, by simp [Finset.mul_sum, mul_assoc], fun i => ?_⟩
  have := hp.mul (hc i)
  rwa [← add_sub_assoc] at this

private lemma polynomial_rings_eq_lem_5052 (i : ι) : PolynomialRingsSpanNs m w (w i) (m i) := by
  classical
  refine ⟨Pi.single i 1, by simp [Pi.single_apply], fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    simpa using coeff_eq_lem_518
  · rw [Pi.single_eq_of_ne hj]
    exact polynomial_rings_eq_lem_652 _

private lemma PolynomialRingsSpanNs.mul (hm : IsPolynomialRingsEqPred568 m w) {d d' : ℤ} {z z' : L⸨X⸩}
    (hz : PolynomialRingsSpanNs m w d z) (hz' : PolynomialRingsSpanNs m w d' z') :
    PolynomialRingsSpanNs m w (d + d') (z * z') := by
  obtain ⟨c, rfl, hc⟩ := hz
  obtain ⟨c', rfl, hc'⟩ := hz'
  rw [Finset.sum_mul_sum]
  refine PolynomialRingsSpanNs.core_arithmetic_prop_lem_8 _ _ fun i _ => PolynomialRingsSpanNs.core_arithmetic_prop_lem_8 _ _ fun j _ => ?_
  have h := PolynomialRingsSpanNs.polynomial_rings_prop_lem_1720 ((hc i).mul (hc' j)) (hm i j)
  have e : c i * m i * (c' j * m j) = c i * c' j * (m i * m j) := by ring
  rw [e]
  exact h.mono (by linarith)

private lemma PolynomialRingsSpanNs.pow (hm : IsPolynomialRingsEqPred568 m w) (h1 : PolynomialRingsSpanNs m w 0 1)
    {d : ℤ} {z : L⸨X⸩} (hz : PolynomialRingsSpanNs m w d z) (n : ℕ) :
    PolynomialRingsSpanNs m w (n * d) (z ^ n) := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    exact (PolynomialRingsSpanNs.mul hm ih hz).mono (by push_cast; linarith)

end Span

private structure PolynomialRingsSpanNs4 (L : Type) [Field L] where
  ι : Type
  [fintype : Fintype ι]
  m : ι → L⸨X⸩
  w : ι → ℕ
  val_fld_4496 : IsPolynomialRingsEqPred568 m w
  one_mem : PolynomialRingsSpanNs m w 0 1

attribute [local instance] PolynomialRingsSpanNs4.fintype

private def PolynomialRingsSpanNs4.IsSumExistsPred2 (F : PolynomialRingsSpanNs4 L) (d : ℤ) (z : L⸨X⸩) : Prop :=
  PolynomialRingsSpanNs F.m F.w d z

private lemma polynomial_rings_prop_of_card_lem_16 :
    ∃ F : PolynomialRingsSpanNs4 L, Fintype.card F.ι = 1 ∧
      ∀ k : ℕ, F.IsSumExistsPred2 k (HahnSeries.single (-(k : ℤ)) 1 : L⸨X⸩) := by
  have h1 : PolynomialRingsSpanNs (fun _ : Unit => (1 : L⸨X⸩)) (fun _ => 0) 0 1 :=
    ⟨fun _ => 1, by simp, fun _ => by simpa using coeff_eq_lem_518⟩
  refine ⟨PolynomialRingsSpanNs4.mk Unit (fun _ => 1) (fun _ => 0) (fun _ _ => by simpa using h1) h1,
    by simp, fun k => ?_⟩
  exact ⟨fun _ => HahnSeries.single (-(k : ℤ)) 1, by simp, fun _ => by simpa using polynomial_rings_prop_lem_1464 k 1⟩

private lemma PolynomialRingsSpanNs.card_sum_eq_lem_2 {ι κ : Type} [Fintype ι] {m : ι → L⸨X⸩} {w : ι → ℕ} (s : Finset κ)
    {d : ℤ} (e : κ → ℤ) (c y : κ → L⸨X⸩) (hc : ∀ k ∈ s, PolynomialRingsSpanNs2 (d - e k) (c k))
    (hy : ∀ k ∈ s, PolynomialRingsSpanNs m w (e k) (y k)) : PolynomialRingsSpanNs m w d (∑ k ∈ s, c k * y k) := by
  refine PolynomialRingsSpanNs.core_arithmetic_prop_lem_8 s (fun k => c k * y k) fun k hk => ?_
  have := (hy k hk).polynomial_rings_prop_lem_1720 (hc k hk)
  rwa [sub_add_cancel] at this

private def polynomialRingsDef_138 {ι : Type} (m : ι → L⸨X⸩) (v : L⸨X⸩) (a : ℕ) (p : ι × Fin a) : L⸨X⸩ :=
  m p.1 * v ^ (p.2 : ℕ)

private def IsPolynomialRingsLtPred68 {ι : Type} (w : ι → ℕ) (a b : ℕ) (p : ι × Fin a) : ℕ := w p.1 + p.2 * b

section Adjoin

variable {ι : Type} [Fintype ι] {m : ι → L⸨X⸩} {w : ι → ℕ} {a b : ℕ} {v : L⸨X⸩}

private lemma PolynomialRingsSpanNs.polynomial_rings_prop_lem_1212 {d : ℤ} {z : L⸨X⸩} (hz : PolynomialRingsSpanNs m w d z) {k : ℕ}
    (hk : k < a) :
    PolynomialRingsSpanNs (polynomialRingsDef_138 m v a) (IsPolynomialRingsLtPred68 w a b) (d + k * b) (z * v ^ k) := by
  obtain ⟨c, rfl, hc⟩ := hz
  have hsum : (∑ i, c i * m i) * v ^ k = ∑ i, c i * polynomialRingsDef_138 m v a (i, ⟨k, hk⟩) := by
    rw [Finset.sum_mul]
    simp only [polynomialRingsDef_138, mul_assoc]
  rw [hsum]
  refine PolynomialRingsSpanNs.card_sum_eq_lem_2 _ (fun i => ((IsPolynomialRingsLtPred68 w a b (i, ⟨k, hk⟩) : ℕ) : ℤ)) c
    (fun i => polynomialRingsDef_138 m v a (i, ⟨k, hk⟩)) (fun i _ => (hc i).mono (le_of_eq ?_))
    (fun i _ => polynomial_rings_eq_lem_5052 _)
  simp only [IsPolynomialRingsLtPred68]
  push_cast
  ring

private lemma PolynomialRingsSpanNs.IsProdAbsSumPropPred (ha : 0 < a) {d : ℤ} {z : L⸨X⸩} (hz : PolynomialRingsSpanNs m w d z) :
    PolynomialRingsSpanNs (polynomialRingsDef_138 m v a) (IsPolynomialRingsLtPred68 w a b) d z := by
  simpa using hz.polynomial_rings_prop_lem_1212 (v := v) (b := b) ha

private lemma PolynomialRingsSpanNs.polynomial_rings_prop_lem_1158 (hm : IsPolynomialRingsEqPred568 m w) {d d' : ℤ} {p z : L⸨X⸩}
    (hp : PolynomialRingsSpanNs m w d p) (hz : PolynomialRingsSpanNs (polynomialRingsDef_138 m v a) (IsPolynomialRingsLtPred68 w a b) d' z) :
    PolynomialRingsSpanNs (polynomialRingsDef_138 m v a) (IsPolynomialRingsLtPred68 w a b) (d + d') (p * z) := by
  obtain ⟨c, rfl, hc⟩ := hz
  rw [Finset.mul_sum]
  have h_abs_hyp_36 : ∀ q : ι × Fin a,
      p * (c q * polynomialRingsDef_138 m v a q) = c q * ((p * m q.1) * v ^ (q.2 : ℕ)) := by
    intro q
    simp only [polynomialRingsDef_138]
    ring
  simp only [h_abs_hyp_36]
  refine PolynomialRingsSpanNs.card_sum_eq_lem_2 _ (fun q => d + ((IsPolynomialRingsLtPred68 w a b q : ℕ) : ℤ)) c
    (fun q => (p * m q.1) * v ^ (q.2 : ℕ)) (fun q _ => (hc q).mono (le_of_eq (by ring))) (fun q _ => ?_)
  have h1 := (PolynomialRingsSpanNs.mul hm hp (polynomial_rings_eq_lem_5052 q.1)).polynomial_rings_prop_lem_1212 (v := v) (b := b) q.2.2
  refine h1.mono (le_of_eq ?_)
  simp only [IsPolynomialRingsLtPred68]
  push_cast
  ring

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_342 (hm : IsPolynomialRingsEqPred568 m w) (h1 : PolynomialRingsSpanNs m w 0 1) (ha : 0 < a)
    {u : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : PolynomialRingsSpanNs m w a u)
    (hP : IsMvpolyPolySuppEqZeroPred a b u v P) :
    PolynomialRingsSpanNs (polynomialRingsDef_138 m v a) (IsPolynomialRingsLtPred68 w a b) (a * b) (v ^ a) := by
  obtain ⟨hP0, hP1⟩ := hP
  set G := P - X 1 ^ a + X 0 ^ b with hG
  have core_arithmetic_eq_lem_15176 : v ^ a = u ^ b - aeval ![u, v] G := by
    have hPG : P = G + X 1 ^ a - X 0 ^ b := by rw [hG]; ring
    rw [hPG] at hP0
    simp only [map_add, map_sub, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hP0
    linear_combination hP0
  rw [core_arithmetic_eq_lem_15176]
  refine PolynomialRingsSpanNs.core_arithmetic_prop_lem_12 ?_ ?_
  · have := (PolynomialRingsSpanNs.pow hm h1 hu b).IsProdAbsSumPropPred (v := v) (b := b) ha
    exact this.mono (le_of_eq (by ring))
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine PolynomialRingsSpanNs.core_arithmetic_prop_lem_8 _ _ fun n hn => ?_
    have hw := hP1 n hn
    have hn1 : n 1 < a := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_left _ _) hw)
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [LaurentSeries.algebraMap_apply L, HahnSeries.C_mul_eq_smul]
    have := (PolynomialRingsSpanNs.pow hm h1 hu (n 0)).polynomial_rings_prop_lem_1212 (v := v) (b := b) hn1
    refine PolynomialRingsSpanNs.smul _ (this.mono ?_)
    exact_mod_cast hw.le

private lemma PolynomialRingsSpanNs.polynomial_rings_prop_of_mvpoly_poly_lem_144 (hm : IsPolynomialRingsEqPred568 m w) (h1 : PolynomialRingsSpanNs m w 0 1)
    (ha : 0 < a) {u : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : PolynomialRingsSpanNs m w a u)
    (hP : IsMvpolyPolySuppEqZeroPred a b u v P) {d : ℤ} {z : L⸨X⸩}
    (hz : PolynomialRingsSpanNs (polynomialRingsDef_138 m v a) (IsPolynomialRingsLtPred68 w a b) d z) :
    PolynomialRingsSpanNs (polynomialRingsDef_138 m v a) (IsPolynomialRingsLtPred68 w a b) (d + b) (v * z) := by
  have hva := polynomial_rings_prop_of_mvpoly_poly_lem_342 hm h1 ha hu hP
  obtain ⟨c, rfl, hc⟩ := hz
  rw [Finset.mul_sum]
  have h_abs_hyp_36 : ∀ q : ι × Fin a,
      v * (c q * polynomialRingsDef_138 m v a q) = c q * (m q.1 * v ^ ((q.2 : ℕ) + 1)) := by
    intro q
    simp only [polynomialRingsDef_138]
    ring
  simp only [h_abs_hyp_36]
  refine PolynomialRingsSpanNs.card_sum_eq_lem_2 _ (fun q => ((IsPolynomialRingsLtPred68 w a b q : ℕ) : ℤ) + b) c
    (fun q => m q.1 * v ^ ((q.2 : ℕ) + 1)) (fun q _ => (hc q).mono (le_of_eq (by ring))) (fun q _ => ?_)
  obtain ⟨i, k, hk⟩ := q
  rcases Nat.lt_or_ge (k + 1) a with hk' | hk'
  · have := polynomial_rings_eq_lem_5052 (m := polynomialRingsDef_138 m v a) (w := IsPolynomialRingsLtPred68 w a b) (i, ⟨k + 1, hk'⟩)
    refine (this.mono (le_of_eq ?_) : _)
    simp only [IsPolynomialRingsLtPred68]
    push_cast
    ring
  · have hka : k + 1 = a := by omega
    have := PolynomialRingsSpanNs.polynomial_rings_prop_lem_1158     hm (polynomial_rings_eq_lem_5052 i) hva
    show PolynomialRingsSpanNs _ _ _ (m       i * v ^ (k + 1))
    rw [hka]
    refine this.mono (le_of_eq ?_)
    simp only [IsPolynomialRingsLtPred68]
    rw [← hka]
    push_cast
    ring

private lemma PolynomialRingsSpanNs.polynomial_rings_prop_of_mvpoly_poly_lem_110 (hm : IsPolynomialRingsEqPred568 m w) (h1 : PolynomialRingsSpanNs m w 0 1)
    (ha : 0 < a) {u : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : PolynomialRingsSpanNs m w a u)
    (hP : IsMvpolyPolySuppEqZeroPred a b u v P) (n : ℕ) {d : ℤ} {z : L⸨X⸩}
    (hz : PolynomialRingsSpanNs (polynomialRingsDef_138 m v a) (IsPolynomialRingsLtPred68 w a b) d z) :
    PolynomialRingsSpanNs (polynomialRingsDef_138 m v a) (IsPolynomialRingsLtPred68 w a b) (d + n * b) (v ^ n * z) := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    have := PolynomialRingsSpanNs.polynomial_rings_prop_of_mvpoly_poly_lem_144 hm h1 ha hu hP ih
    rw [pow_succ', mul_assoc]
    refine this.mono (le_of_eq ?_)
    push_cast
    ring

end Adjoin

private lemma PolynomialRingsSpanNs4.card_eq_of_mvpoly_poly_lem (F : PolynomialRingsSpanNs4 L) {a b : ℕ} (ha : 0 < a)
    {u v : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : F.IsSumExistsPred2 a u) (hP : IsMvpolyPolySuppEqZeroPred a b u v P) :
    ∃ F' : PolynomialRingsSpanNs4 L, Fintype.card F'.ι = Fintype.card F.ι * a ∧
      (∀ d z, F.IsSumExistsPred2 d z → F'.IsSumExistsPred2 d z) ∧ F'.IsSumExistsPred2 b v := by
  refine ⟨@PolynomialRingsSpanNs4.mk L _ (F.ι × Fin a) inferInstance (polynomialRingsDef_138 F.m v a)
    (IsPolynomialRingsLtPred68 F.w a b) ?_ ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, k, hk⟩ ⟨j, l, hl⟩
    have h := PolynomialRingsSpanNs.polynomial_rings_prop_of_mvpoly_poly_lem_110 F.val_fld_4496 F.one_mem ha hu hP l
      ((F.val_fld_4496 i j).polynomial_rings_prop_lem_1212 (v := v) (b := b) hk)
    have he : polynomialRingsDef_138 F.m v a (i, ⟨k, hk⟩) * polynomialRingsDef_138 F.m v a (j, ⟨l, hl⟩) =
        v ^ l * (F.m i * F.m j * v ^ k) := by
      simp only [polynomialRingsDef_138]
      ring
    rw [he]
    refine h.mono (le_of_eq ?_)
    simp only [IsPolynomialRingsLtPred68]
    push_cast
    ring
  · exact F.one_mem.IsProdAbsSumPropPred ha
  · simp [Fintype.card_prod, Fintype.card_fin]
  · intro d z hz
    exact PolynomialRingsSpanNs.IsProdAbsSumPropPred ha hz
  · have := PolynomialRingsSpanNs.polynomial_rings_prop_of_mvpoly_poly_lem_144 F.val_fld_4496 F.one_mem ha hu hP (F.one_mem.IsProdAbsSumPropPred ha)
    show PolynomialRingsSpanNs _ _ _ _
    simpa using this

private lemma card_le_lem_502 {g : ℕ} (C : CoreArithmeticNs2430 L g) (hg : 0 < g) (hC : C.IsCoreArithmeticPropPred16) :
    ∀ n ≤ 2 * g, ∃ F : PolynomialRingsSpanNs4 L, Fintype.card F.ι ≤ (2 * g) ^ (n + 1) ∧
      F.IsSumExistsPred2 (2 * g : ℕ) (C.f (2 * g)) ∧ F.IsSumExistsPred2 (2 * g + 1 : ℕ) (C.f (2 * g + 1)) ∧
      ∀ h < n, F.IsSumExistsPred2 (2 * g + 1 : ℕ) (C.f (2 * g + 1) + C.f h) := by
  have ha : 0 < 2 * g := by omega
  have hb : 0 < 2 * g + 1 := by omega
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨F₀, h_card_le_hyp_378, h_prod_hyp_2⟩ := polynomial_rings_prop_of_card_lem_16 (L := L)
    have hu : F₀.IsSumExistsPred2 (2 * g : ℕ) (C.f (2 * g)) := by
      rw [hC.base.2.2]
      exact h_prod_hyp_2 (2 * g)
    obtain ⟨P, hP⟩ := (hC.chain (2 * g) ⟨le_rfl, by omega⟩).2
    obtain ⟨F, hcard, hsub, core_arithmetic_eq_lem_15176⟩ := F₀.card_eq_of_mvpoly_poly_lem ha hu hP
    refine ⟨F, ?_, hsub _ _ hu, core_arithmetic_eq_lem_15176, fun h hh => absurd hh (Nat.not_lt_zero _)⟩
    rw [hcard, h_card_le_hyp_378]
    simp
  | succ n ih =>
    intro hn
    obtain ⟨F, hcard, hu, hy, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := ih (by omega)
    obtain ⟨P, hP⟩ := (hC.low n (by omega)).2
    obtain ⟨F', h_card_le_hyp_198, hsub, core_arithmetic_eq_lem_15176⟩ := F.card_eq_of_mvpoly_poly_lem ha hu hP
    refine ⟨F', ?_, hsub _ _ hu, hsub _ _ hy, fun h hh => ?_⟩
    · rw [h_card_le_hyp_198, pow_succ]
      exact Nat.mul_le_mul_right _ hcard
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hh with hh | rfl
      · exact hsub _ _ (polynomial_rings_le_of_mvpoly_poly_lem_152 h hh)
      · exact core_arithmetic_eq_lem_15176

private lemma card_le_lem_544 {g : ℕ} (C : CoreArithmeticNs2430 L g) (hg : 0 < g) (hC : C.IsCoreArithmeticPropPred16) :
    ∀ n ≤ 2 * g, ∃ F : PolynomialRingsSpanNs4 L, Fintype.card F.ι ≤ (2 * g) ^ (2 * g + 1) * (4 * g) ^ n ∧
      F.IsSumExistsPred2 (2 * g : ℕ) (C.f (2 * g)) ∧ (∀ h < 2 * g, F.IsSumExistsPred2 (2 * g + 1 : ℕ) (C.f (2 * g + 1) + C.f h)) ∧
      ∀ j, 2 * g + 1 ≤ j → j ≤ 2 * g + 1 + n → F.IsSumExistsPred2 j (C.f j) := by
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := card_le_lem_502 C hg hC (2 * g) le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨F, hcard, hu, hy, hl⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152
    refine ⟨F, by simpa using hcard, hu, hl, fun j hj hj' => ?_⟩
    obtain rfl : j = 2 * g + 1 := by omega
    exact hy
  | succ n ih =>
    intro hn
    obtain ⟨F, hcard, hu, hl, hc⟩ := ih (by omega)
    have hj : 2 * g + 1 + n ∈ Set.Icc (2 * g) (4 * g) := ⟨by omega, by omega⟩
    obtain ⟨P, hP⟩ := (hC.chain _ hj).2
    obtain ⟨F', h_card_le_hyp_198, hsub, core_arithmetic_eq_lem_15176⟩ :=
      F.card_eq_of_mvpoly_poly_lem (by omega) (hc (2 * g + 1 + n) (by omega) le_rfl) hP
    refine ⟨F', ?_, hsub _ _ hu, fun h hh => hsub _ _ (hl h hh), fun j hj1 hj2 => ?_⟩
    · rw [h_card_le_hyp_198, pow_succ (4 * g) n, ← mul_assoc]
      exact Nat.mul_le_mul hcard (by omega)
    · rcases Nat.lt_or_ge j (2 * g + 1 + n + 1) with h | h
      · exact hsub _ _ (hc j hj1 (by omega))
      · obtain rfl : j = 2 * g + 1 + n + 1 := by omega
        exact core_arithmetic_eq_lem_15176

private lemma card_le_lem_902 {g : ℕ} (C : CoreArithmeticNs2430 L g) (hg : 0 < g) (hC : C.IsCoreArithmeticPropPred16) :
    ∃ F : PolynomialRingsSpanNs4 L, Fintype.card F.ι ≤ (4 * g) ^ (4 * g + 1) ∧
      ∀ l ≤ 8 * g + 2, F.IsSumExistsPred2 (4 * g + 1 + 2 * g * l : ℕ) (C.f l) := by
  obtain ⟨F, hcard, hu, hl, hc⟩ := card_le_lem_544 C hg hC (2 * g) le_rfl
  have hle : ∀ d, d ≤ 4 * g + 1 → ∀ l, ((d : ℕ) : ℤ) ≤ ((4 * g + 1 + 2 * g * l : ℕ) : ℤ) :=
    fun d hd l => Nat.cast_le.2 (le_trans hd (Nat.le_add_right _ _))
  have key : ∀ l, F.IsSumExistsPred2 (4 * g + 1 + 2 * g * l : ℕ) (C.f l) := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
    by_cases h1 : l < 2 * g
    · have := PolynomialRingsSpanNs.core_arithmetic_prop_lem_12 (hl l h1) (hc (2 * g + 1) le_rfl (by omega))
      rw [add_sub_cancel_left] at this
      exact PolynomialRingsSpanNs.mono (hle _ (by omega) l) this
    by_cases h2 : l = 2 * g
    · subst h2
      exact PolynomialRingsSpanNs.mono (hle _ (by omega) _) hu
    by_cases h3 : l ≤ 4 * g + 1
    · exact PolynomialRingsSpanNs.mono (hle _ h3 l) (hc l (by omega) (by omega))
    rw [hC.high l (by omega)]
    have mvpoly_poly_tot_deg_le_lem_206 : F.IsSumExistsPred2 (4 * g + 1 + 2 * g * l : ℕ) (C.f (2 * g) * C.f (l - 2 * g)) := by
      refine PolynomialRingsSpanNs.mono ?_ (PolynomialRingsSpanNs.mul F.val_fld_4496 hu (ih _ (by omega)))
      have h4 : 2 * g * (l - 2 * g) + 2 * g ≤ 2 * g * l := by
        rw [← mul_add_one]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [← Nat.cast_add]
      exact Nat.cast_le.2 (by omega)
    refine PolynomialRingsSpanNs.core_arithmetic_prop_lem_12 mvpoly_poly_tot_deg_le_lem_206 (PolynomialRingsSpanNs.core_arithmetic_prop_lem_8 _ _ fun k hk => PolynomialRingsSpanNs.smul _ ?_)
    have hk' : k < l := Finset.mem_range.1 hk
    refine PolynomialRingsSpanNs.mono (Nat.cast_le.2 ?_) (ih k hk')
    have : 2 * g * k ≤ 2 * g * l := Nat.mul_le_mul_left _ hk'.le
    omega
  refine ⟨F, ?_, fun l _ => key l⟩
  calc Fintype.card F.ι ≤ (2 * g) ^ (2 * g + 1) * (4 * g) ^ (2 * g) := hcard
    _ ≤ (4 * g) ^ (2 * g + 1) * (4 * g) ^ (2 * g) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (4 * g) ^ (4 * g + 1) := by
      rw [← pow_add]
      congr 1
      omega

private lemma polynomial_rings_le_lem_1096 {g N : ℕ} (hN : N ≤ (4 * g) ^ (4 * g + 1)) :
    N * (4 * g + 2) ^ 2 ≤ ex (ex (4 * g)) := by
  have hE : ∀ k, 1 ≤ k → k ≤ 4 * g + 2 → (4 * g + 2) ^ k ≤ ex (4 * g) := fun k hk hk' => by
    unfold ex
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : N ≤ ex (4 * g) :=
    hN.trans ((Nat.pow_le_pow_left (by omega) _).trans (hE _ (by omega) (by omega)))
  have h2 : (4 * g + 2) ^ 2 ≤ ex (4 * g) := hE 2 (by omega) (by omega)
  calc N * (4 * g + 2) ^ 2 ≤ ex (4 * g) * ex (4 * g) := Nat.mul_le_mul h1 h2
    _ ≤ (ex (4 * g) + 2) ^ 2 := by nlinarith
    _ ≤ ex (ex (4 * g)) := by
      unfold ex
      exact Nat.pow_le_pow_right (by omega) (by omega)

theorem polynomial_rings_eq_lem_6870 : PolynomialRingsNs336 := by
  intro witt_subspace_eq_zero_lem_174 L _ g C hg hC i hi j hj
  obtain ⟨F, hcard, hf⟩ := card_le_lem_902 C hg hC
  have h_prod_mem_hyp_4 : F.IsSumExistsPred2 ((4 * g + 2) ^ 2 : ℕ) (C.IsCombinatoricsGraphLtPred14 i j) := by
    unfold CoreArithmeticNs2430.IsCombinatoricsGraphLtPred14
    refine PolynomialRingsSpanNs.core_arithmetic_prop_lem_12 ?_ (PolynomialRingsSpanNs.core_arithmetic_prop_lem_8 _ _ fun l hl => PolynomialRingsSpanNs.smul _ ?_)
    · refine PolynomialRingsSpanNs.mono ?_ (PolynomialRingsSpanNs.mul F.val_fld_4496 (hf i (by omega)) (hf j (by omega)))
      push_cast
      nlinarith
    · have hl' : l ≤ 8 * g + 2 := by simp at hl; omega
      refine PolynomialRingsSpanNs.mono ?_ (hf      l hl')
      push_cast
      nlinarith
  have hmul : ∀ k, PolynomialRingsSpanNs F.m F.w (F.w k + (4 * g + 2) ^ 2 : ℕ) (C.IsCombinatoricsGraphLtPred14 i j * F.m k) := by
    intro k
    refine PolynomialRingsSpanNs.mono ?_ (PolynomialRingsSpanNs.mul F.val_fld_4496 h_prod_mem_hyp_4 (polynomial_rings_eq_lem_5052 k))
    push_cast
    omega
  choose A hA h_mem_hyp_2284 using hmul
  have coeff_ne_zero_of_val_lem : ∃ k, F.m k ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    obtain ⟨c, hc, -⟩ := F.one_mem
    simp [hcon] at hc
  have key := witt_subspace_eq_zero_lem_174 L F.ι F.m F.w (C.IsCombinatoricsGraphLtPred14 i j) ((4 * g + 2) ^ 2) (Matrix.of A) coeff_ne_zero_of_val_lem
    (fun k => by simpa using hA k) (fun k l n hn => by
      have := h_mem_hyp_2284 k l n (by simpa using hn)
      push_cast at this ⊢
      omega)
  calc (C.IsCombinatoricsGraphLtPred14 i j).order ≤ (Fintype.card F.ι * (4 * g + 2) ^ 2 : ℕ) := by exact_mod_cast key
    _ ≤ (ex (ex (4 * g)) : ℕ) := by exact_mod_cast polynomial_rings_le_lem_1096 hcard

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46
