module
public import Proofs.General.AuxLemmas67

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc.AuxNs3451
open Polynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V.aux_sym_280

section aux_sym_2770
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

theorem aux_lem_26 (aux_sym_9614 : wittPrimeDef_11) {x : η → WittVector p S} {s : S} {d : ℝ} (h : s ∈ submoduleDef_114 p K n x d) (e : ℕ) :
    s ^ e ∈ submoduleDef_114 p K n x (e * d) := by
  induction e with
  | zero => simpa using (aux_sym_9614 p K n η S x).2.1
  | succ e ih => simpa [pow_succ, add_mul] using (aux_sym_9614 p K n η S x).2.2.1 _ _ _ _ ih h

theorem prod_mem_lem (aux_sym_9614 : wittPrimeDef_11) {x : η → WittVector p S} {V : Type} (s : Finset V) (f : V → S) (d : V → ℝ)
    (h : ∀ v ∈ s, f v ∈ submoduleDef_114 p K n x (d v)) : ∏ v ∈ s, f v ∈ submoduleDef_114 p K n x (∑ v ∈ s, d v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (aux_sym_9614 p K n η S x).2.1
  | insert v s aux_sym_6589 ih =>
    rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
    exact (aux_sym_9614 p K n η S x).2.2.1 _ _ _ _ (h v (Finset.mem_insert_self v s))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

theorem aux_mem_lem_26 (aux_sym_9614 : wittPrimeDef_11) {x : η → WittVector p S} {s : S} {d d' : ℝ} (h : s ∈ submoduleDef_114 p K n x d)
    (hd : d ≤ d') : s ∈ submoduleDef_114 p K n x d' := (aux_sym_9614 p K n η S x).1 hd h

theorem of_witt_lem_48 (aux_sym_9614 : wittPrimeDef_11) {x : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : AuxNs1362 p K n x c a) (hc : c ≤ c') : AuxNs1362 p K n x c' a := fun j hj =>
  aux_mem_lem_26 aux_sym_9614 (h j hj) (by gcongr)

theorem aux_lem_13488 (aux_sym_9614 : wittPrimeDef_11) (x : η → WittVector p S) (c : ℕ) : AuxNs1362 p K n x c 0 :=
  of_witt_lem_48 aux_sym_9614 (by simpa using (aux_sym_9614 p K n η S x).2.2.2.2.1 0) (Nat.cast_nonneg c)

theorem sum_mem_of_finset_lem_37 (aux_sym_9614 : wittPrimeDef_11) (x : η → WittVector p S) (c : ℕ) {V : Type} (s : Finset V)
    (f : V → WittVector p S) (h : ∀ v ∈ s, AuxNs1362 p K n x c (f v)) : AuxNs1362 p K n x c (∑ v ∈ s, f v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_13488 aux_sym_9614 x c
  | insert v s aux_sym_6589 ih =>
    rw [Finset.sum_insert aux_sym_6589]
    exact ((aux_sym_9614 p K n η S x).2.2.2.2.2.1 c _ _ (h v (Finset.mem_insert_self v s))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).1

theorem of_witt_lem_43 (aux_sym_9614 : wittPrimeDef_11) (x : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (h : AuxNs1362 p K n x c a) (e : ℕ) : AuxNs1362 p K n x (e * c : ℕ) (a ^ e) := by
  induction e with
  | zero => simpa using (aux_sym_9614 p K n η S x).2.2.2.2.1 1
  | succ e ih => simpa [pow_succ, add_mul] using (aux_sym_9614 p K n η S x).2.2.2.2.2.2.1 _ _ _ _ ih h

theorem eval_of_witt_poly_lem_2 (aux_sym_9614 : wittPrimeDef_11) (x : η → WittVector p S) {c c₁ G : ℕ} (P : (WittVector p S)[X])
    (hP : P.natDegree ≤ G) (hc : ∀ k, AuxNs1362 p K n x c (P.coeff k)) {θ : WittVector p S}
    (hθ : AuxNs1362 p K n x c₁ θ) : AuxNs1362 p K n x (c + G * c₁ : ℕ) (P.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  refine sum_mem_of_finset_lem_37 aux_sym_9614 x _ _ _ fun k hk => ?_
  have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  exact of_witt_lem_48 aux_sym_9614 ((aux_sym_9614 p K n η S x).2.2.2.2.2.2.1 _ _ _ _ (hc k) (of_witt_lem_43 aux_sym_9614 x hθ k))
    (by push_cast; gcongr)

omit [CharP K p] in
theorem witt_coeff_lem_15 {x : η → WittVector p S} {c : ℝ} {a : WittVector p S}
    (h : AuxNs1362 p K n x c a) : AuxNs1362 p K n x c (WittVector.teichmuller p (a.coeff 0)) := fun j hj => by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simpa using h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hj0]; exact Submodule.zero_mem _

end aux_sym_2770


section auxDef_10763
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S]

omit [Fact p.Prime] in
theorem aux_lem_29723 (F : aux_sym_3628 p ι S) (m : aux_sym_87 dep) (c : K) :
    ev K dep F (MvPolynomial.monomial m c) = c • ∏ v ∈ m.support, (F v.1.1).coeff v.1.2 ^ m v := by
  rw [ev, MvPolynomial.aeval_monomial, Algebra.smul_def, Finsupp.prod]

omit [Fact p.Prime] in
theorem sum_eq_lem_934 (ω : ι → ℝ) (m : aux_sym_87 dep) :
    aux_sym_377 p ω m = ∑ v ∈ m.support, (m v : ℝ) * (ω v.1.1 * aux_sym_3308 p v) := by
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

end auxDef_10763

section clear
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

theorem mem_of_witt_option_lem (aux_sym_9614 : wittPrimeDef_11) (h_step_19932 : wittPrimeOptionDef_5) {ι η ζ S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (x : ι → WittVector p S) (v u : S) (hvu : v * u = 1) (aux_sym_6589 : AuxNs1362 p K n x 1 (WittVector.teichmuller p v))
    (Y : η → WittVector p S) (hY : ∀ j, AuxNs1362 p K n x 1 (Y j)) (Z : ζ → WittVector p S) (c : ℕ)
    (aux_sym_5944 : ∀ i, AuxNs1362 p K n (fun o : Option ι => o.elim (WittVector.teichmuller p u) x) c (Z i))
    (R : AuxStruct4 K fun _ : η ⊕ ζ => n) (k aux_sym_6518 : ℕ) (hk : R ∈ submoduleDef_45 p _ K 1 k) (hκ : R ∈ submoduleDef_45 p _ K (Sum.elim 0 1) aux_sym_6518) :
    v ^ (c * aux_sym_6518 * p ^ (n - 1)) * ev K _ (Sum.elim Y Z) R ∈ submoduleDef_114 p K n x (k + 2 * (c * aux_sym_6518) : ℕ) := by
  classical
  rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [aux_lem_29723, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun w => w.1.1.isLeft)]
  have hL : ∏ w ∈ m.support with w.1.1.isLeft, (Sum.elim Y Z w.1.1).coeff w.1.2 ^ m w ∈
      submoduleDef_114 p K n x (∑ w ∈ m.support with w.1.1.isLeft, (m w : ℝ) * aux_sym_3308 p w) := by
    refine prod_mem_lem aux_sym_9614 _ _ _ fun w hw => ?_
    rcases w with ⟨⟨j | i, l⟩, hl⟩
    · exact aux_lem_26 aux_sym_9614 (by simpa [aux_sym_3308] using hY j l hl) _
    · cases (Finset.mem_filter.1 hw).2
  have hR : ∏ w ∈ m.support with ¬ w.1.1.isLeft, (Sum.elim Y Z w.1.1).coeff w.1.2 ^ m w ∈
      submoduleDef_114 p K n (fun o : Option ι => o.elim (WittVector.teichmuller p u) x)
        (∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * (c * aux_sym_3308 p w)) := by
    refine prod_mem_lem aux_sym_9614 _ _ _ fun w hw => ?_
    rcases w with ⟨⟨j | i, l⟩, hl⟩
    · exact ((Finset.mem_filter.1 hw).2 rfl).elim
    · exact aux_lem_26 aux_sym_9614 (by simpa [aux_sym_3308, mul_div_assoc] using aux_sym_5944 i l hl) _
  have hsum := aux_sym_6919.1 hk m hm
  have h_step_47930 := aux_sym_6919.1 hκ m hm
  rw [sum_eq_lem_934, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft)] at hsum
  rw [sum_eq_lem_934, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft)] at h_step_47930
  have e1 : ∑ w ∈ m.support with w.1.1.isLeft, (m w : ℝ) * (Sum.elim (0 : η → ℝ) 1 w.1.1 * aux_sym_3308 p w) = 0 :=
    Finset.sum_eq_zero fun w hw => by
      rcases w with ⟨⟨j | i, l⟩, hl⟩
      · simp
      · cases (Finset.mem_filter.1 hw).2
  have e2 : ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * (Sum.elim (0 : η → ℝ) 1 w.1.1 * aux_sym_3308 p w) =
      ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * aux_sym_3308 p w :=
    Finset.sum_congr rfl fun w hw => by
      rcases w with ⟨⟨j | i, l⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw).2 rfl).elim
      · simp
  simp only [Pi.one_apply, one_mul] at hsum
  rw [e1, e2, zero_add] at h_step_47930
  have hnn : 0 ≤ ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * aux_sym_3308 p w :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (aux_lt_lem_377 w).le
  have hR' := h_step_19932 p K n ι S x v u 1 (c * aux_sym_6518) hn hvu (by simpa using aux_sym_6589) _ (aux_mem_lem_26 aux_sym_9614 hR (by
    simp only [mul_left_comm _ (c : ℝ), ← Finset.mul_sum]; push_cast; gcongr))
  have hmul := (aux_sym_9614 p K n ι S x).2.2.1 _ _ _ _ hL hR'
  refine aux_mem_lem_26 aux_sym_9614 (by rw [mul_left_comm]; exact hmul) ?_
  push_cast; linarith

end clear

section trace
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {Ω : Type} [Field Ω] [Algebra K Ω]
  {η' J A : Type} [Fintype J] [Fintype A] [DecidableEq J]

def aux_sym_104 (r : η' → WittVector p Ω) (t : J → A → Ω) : η' ⊕ J → WittVector p (A → Ω) :=
  Sum.elim (fun l => WittVector.map (Pi.constRingHom A Ω) (r l)) fun j => WittVector.teichmuller p (t j)

theorem aux_eq_lem_14565 (hn : 0 < n) {ι : Type} (w : aux_sym_384 fun _ : ι => n) : aux_sym_3308 p w = (p : ℝ) ^ w.1.2 / (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [aux_sym_3308, Nat.add_sub_cancel, pow_succ]
  field_simp

theorem aux_lem_22558 (aux_sym_9614 : wittPrimeDef_11) (h_step_39657 : coeffSumProdDef) [CharP K p] (hn : 0 < n) (r : η' → WittVector p Ω)
    (t : J → A → Ω) (e : A → Ω) (j₀ : J) (ht : ∀ a, t j₀ a = 1)
    (hchar : ∀ j k, (∏ a, (X - C (e a * t j a))).coeff k ∈ submoduleDef_114 p K n r (1 / (p : ℝ) ^ (n - 1)))
    (aux_sym_6778 : ∀ μ : J → ℕ, (∀ j, μ j < Fintype.card A) →
      ∑ a, ∏ j, (e a * t j a) ^ μ j ∈ submoduleDef_114 p K n r (1 / (p : ℝ) ^ (n - 1)))
    (Q : AuxStruct4 K fun _ : η' ⊕ J => n) (D : ℕ) (hQ : Q ∈ submoduleDef_45 p _ K 1 D) :
    ∑ a, e a ^ (p ^ (n - 1) * D) * ev K _ (aux_sym_104 r t) Q a ∈ submoduleDef_114 p K n r (2 * D + 1 : ℕ) := by
  classical
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hι : (1 : ℝ) ≤ (p : ℝ) ^ (n - 1) := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have h_step_49950 : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by linarith
  set N := p ^ (n - 1) * D with hN
  let aux_sym_5171 : ℕ → Submodule K Ω := fun d => submoduleDef_114 p K n r (d / (p : ℝ) ^ (n - 1))
  have aux_sym_6184 : Monotone aux_sym_5171 := fun a b h => (aux_sym_9614 p K n η' Ω r).1 (by gcongr)
  have hB1 : (1 : Ω) ∈ aux_sym_5171 0 := by simpa [aux_sym_5171] using (aux_sym_9614 p K n η' Ω r).2.1
  have h_step_54619 : ∀ a b, aux_sym_5171 a * aux_sym_5171 b ≤ aux_sym_5171 (a + b) := fun a b => Submodule.mul_le.2 fun y hy z hz => by
    simpa [aux_sym_5171, add_div] using (aux_sym_9614 p K n η' Ω r).2.2.1 _ _ y z hy hz
  rw [Q.as_sum, map_sum]
  simp_rw [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Submodule.sum_mem _ fun m hm => ?_
  have aux_sym_8921 := aux_sym_6919.1 hQ m hm
  simp_rw [aux_lem_29723, Pi.smul_apply, Finset.prod_apply, Pi.pow_apply, mul_smul_comm, ← Finset.smul_sum]
  refine Submodule.smul_mem _ _ ?_
  by_cases hz : ∃ w ∈ m.support, w.1.1.isRight ∧ w.1.2 ≠ 0
  · obtain ⟨⟨⟨l | j, lv⟩, hl⟩, hw, h1, h2⟩ := hz
    · cases h1
    have h0 : ∀ a, ((aux_sym_104 r t (Sum.inr j)).coeff lv a) ^ m ⟨(Sum.inr j, lv), hl⟩ = 0 := fun a => by
      simp [aux_sym_104, WittVector.teichmuller_coeff_pos p _ lv (Nat.pos_of_ne_zero h2),
        zero_pow (Finsupp.mem_support_iff.1 hw)]
    rw [Finset.sum_eq_zero fun a _ => by rw [Finset.prod_eq_zero hw (h0 a), mul_zero]]
    exact Submodule.zero_mem _
  push Not at hz
  set aux_sym_829 := m.support.filter fun w => w.1.1.isLeft
  set aux_sym_10836 := m.support.filter fun w => ¬ w.1.1.isLeft
  let g : (aux_sym_384 fun _ : η' ⊕ J => n) → J := fun w => w.1.1.elim (fun _ => j₀) id
  let μ₀ : J → ℕ := fun j => ∑ w ∈ aux_sym_10836 with g w = j, m w
  let aux_sym_1352 : ℕ := ∑ w ∈ aux_sym_829, m w * p ^ w.1.2
  let B : Ω := ∏ w ∈ aux_sym_829, (w.1.1.elim (fun l => (r l).coeff w.1.2) fun _ => 0) ^ m w
  have hμ₀ : ∑ j, μ₀ j = ∑ w ∈ aux_sym_10836, m w := Finset.sum_fiberwise aux_sym_10836 g _
  have h_step_13311 : ((aux_sym_1352 + ∑ j, μ₀ j : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ D := by
    refine le_trans (le_of_eq ?_) aux_sym_8921
    rw [sum_eq_lem_934, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft), hμ₀]
    simp only [aux_sym_1352, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Pi.one_apply, one_mul, aux_eq_lem_14565 hn]; ring
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [Pi.one_apply, one_mul, aux_eq_lem_14565 hn]
      rcases w with ⟨⟨l | j, lv⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw).2 rfl).elim
      · rw [hz _ (Finset.mem_filter.1 hw).1 rfl]; simp [div_eq_mul_inv]
  have h_step_47642 : aux_sym_1352 + ∑ j, μ₀ j ≤ N := by
    have := (div_le_iff₀ h_step_49950).1 h_step_13311
    rw [hN]; exact_mod_cast (by linarith : ((aux_sym_1352 + ∑ j, μ₀ j : ℕ) : ℝ) ≤ (p : ℝ) ^ (n - 1) * D)
  let μ : J → ℕ := fun j => μ₀ j + if j = j₀ then N - ∑ j, μ₀ j else 0
  have hμ : ∑ j, μ j = N := by
    simp only [μ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  have hB : B ∈ aux_sym_5171 aux_sym_1352 := by
    have := prod_mem_lem (K := K) (n := n) aux_sym_9614 (x := r) aux_sym_829
      (fun w => (w.1.1.elim (fun l => (r l).coeff w.1.2) fun _ => 0) ^ m w) (fun w => (m w : ℝ) * aux_sym_3308 p w) fun w hw => by
      rcases w with ⟨⟨l | j, lv⟩, hl⟩
      · have h := (aux_sym_9614 p K n η' Ω r).2.2.2.1 l lv hl
        rw [one_mul] at h
        exact aux_lem_26 aux_sym_9614 h _
      · cases (Finset.mem_filter.1 hw).2
    refine aux_mem_lem_26 aux_sym_9614 this (le_of_eq ?_)
    simp only [aux_sym_1352, aux_eq_lem_14565 hn]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by ring
  have key := h_step_39657 K Ω aux_sym_5171 J A (fun j a => e a * t j a) aux_sym_6184 hB1 h_step_54619
    (fun j k => by simpa [aux_sym_5171] using hchar j k) (fun μ hμ => by simpa [aux_sym_5171] using aux_sym_6778 μ hμ) B aux_sym_1352 μ hB
  rw [hμ] at key
  have hsum : ∑ a, e a ^ N * ∏ w ∈ m.support, (aux_sym_104 r t w.1.1).coeff w.1.2 a ^ m w =
      ∑ a, B * ∏ j, (e a * t j a) ^ μ j := Finset.sum_congr rfl fun a _ => by
    rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun w => w.1.1.isLeft)]
    have hL : ∏ w ∈ aux_sym_829, ((aux_sym_104 r t w.1.1).coeff w.1.2 a) ^ m w = B :=
      Finset.prod_congr rfl fun w hw => by
        rcases w with ⟨⟨l | j, lv⟩, hl⟩
        · simp [aux_sym_104, WittVector.map_coeff]
        · cases (Finset.mem_filter.1 hw).2
    have hR : ∏ w ∈ aux_sym_10836, ((aux_sym_104 r t w.1.1).coeff w.1.2 a) ^ m w = ∏ j, t j a ^ μ₀ j := by
      rw [← Finset.prod_fiberwise aux_sym_10836 g]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun w hw => ?_
      obtain ⟨hw1, aux_sym_5848⟩ := Finset.mem_filter.1 hw
      rcases w with ⟨⟨l | j', lv⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw1).2 rfl).elim
      · obtain rfl : lv = 0 := hz _ (Finset.mem_filter.1 hw1).1 rfl
        obtain rfl : j' = j := aux_sym_5848
        simp [aux_sym_104]
    rw [hL, hR]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hμ]
    rw [mul_left_comm]
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = j₀
    · subst hj; simp [ht]
    · simp [μ, hj]
  rw [hsum]
  refine aux_mem_lem_26 aux_sym_9614 key ?_
  rw [div_le_iff₀ h_step_49950]
  have h1 : ((aux_sym_1352 : ℕ) : ℝ) ≤ N := by exact_mod_cast le_trans (Nat.le_add_right _ _) h_step_47642
  have h2 : (N : ℝ) = (p : ℝ) ^ (n - 1) * D := by rw [hN]; push_cast; ring
  push_cast
  nlinarith

end trace

section aux_sym_2021
variable {p : ℕ} [Fact p.Prime] {Ω A : Type} [CommRing Ω]

def auxDef_165 (w : A → WittVector p Ω) : WittVector p (A → Ω) := WittVector.mk p fun j a => (w a).coeff j

def proj (a : A) : WittVector p (A → Ω) →+* WittVector p Ω := WittVector.map (Pi.evalRingHom (fun _ : A => Ω) a)

theorem eq_of_witt_lem_3 (w : A → WittVector p Ω) (a : A) : proj a (auxDef_165 w) = w a := by
  ext j; simp [proj, auxDef_165, WittVector.map_coeff]

theorem witt_ring_hom_eq_lem_5 (a : A) : (proj (p := p) a).comp (WittVector.map (Pi.constRingHom A Ω)) = RingHom.id _ :=
  RingHom.ext fun w => by ext j; simp [proj, WittVector.map_coeff]

theorem witt_eq_lem_9 (a : A) (f : A → Ω) : proj a (WittVector.teichmuller p f) = WittVector.teichmuller p (f a) :=
  WittVector.map_teichmuller _ _ _

theorem coeff_eq_of_witt_lem (w : WittVector p (A → Ω)) (j : ℕ) (a : A) : w.coeff j a = (proj a w).coeff j := by
  simp [proj, WittVector.map_coeff]

theorem eq_of_witt_lem_20 {w w' : WittVector p (A → Ω)} (h : ∀ a, proj a w = proj a w') : w = w' :=
  WittVector.ext fun j => funext fun a => by rw [coeff_eq_of_witt_lem, coeff_eq_of_witt_lem, h]

theorem eval_eq_lem_38 (a : A) (P : (WittVector p Ω)[X]) (w : WittVector p (A → Ω)) :
    proj a ((P.map (WittVector.map (Pi.constRingHom A Ω))).eval w) = P.eval (proj a w) := by
  rw [← eval_map_apply, Polynomial.map_map, witt_ring_hom_eq_lem_5, Polynomial.map_id]

theorem aux_eq_lem_10329 {K : Type} [Field K] [Algebra K Ω] {ι : Type} {dep : ι → ℕ} (F : aux_sym_3628 p ι (A → Ω)) (Q : AuxStruct4 K dep)
    (a : A) : ev K dep F Q a = ev K dep (fun l => proj a (F l)) Q := by
  have : (Pi.evalAlgHom K (fun _ : A => Ω) a).comp (ev K dep F) = ev K dep (fun l => proj a (F l)) :=
    MvPolynomial.algHom_ext fun v => by simp [ev, coeff_eq_of_witt_lem]
  exact DFunLike.congr_fun this Q

end aux_sym_2021

theorem coeff_of_witt_lem_6 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (w : WittVector p R) (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := map_pow WittVector.constantCoeff w m

theorem coeff_mem_of_witt_lem_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
    (hn : 0 < n) {x : η → WittVector p S} {w : WittVector p S} (h : AuxNs1362 p K n x 1 w) :
    w.coeff 0 ∈ submoduleDef_114 p K n x (1 / (p : ℝ) ^ (n - 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have := h 0 hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (1 : ℝ) * p ^ (0 + 1) / p ^ (m + 1) = 1 / p ^ (m + 1 - 1) := by
    rw [Nat.add_sub_cancel, pow_succ]; field_simp; ring
  rw [e] at this; exact this

theorem eq_of_prime_lem_18 {p : ℕ} [Fact p.Prime] (n : ℕ) : ((p ^ (n - 1) : ℕ) : ℝ) * (1 / (p : ℝ) ^ (n - 1)) = 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  push_cast; field_simp

theorem poly_le_lem_81 {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (θ a : ι → R) :
    (∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (θ σ'))).natDegree ≤ Fintype.card ι :=
  natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans <| (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans <| by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_erase_le).trans (Finset.card_univ (α := ι)).le

theorem poly_card_le_lem_2 {R ι : Type} [CommRing R] [Fintype ι] (θ : ι → R) :
    (∏ σ, (X - C (θ σ))).natDegree ≤ Fintype.card ι :=
  (natDegree_prod_le _ _).trans <| (Finset.sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans <| by simp

end aux_sym_5167.aux_sym_10678.Loc.AuxNs3451

namespace aux_sym_5167.aux_sym_10678.Loc
open Polynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V.aux_sym_280 aux_sym_5167.aux_sym_10678.Loc.AuxNs3451

theorem aux_lem_30728 : AuxNs3451 := by
  intro aux_sym_9614 h_step_45480 h_step_19932 h_step_10736 h_step_39657 δ n
  obtain ⟨c₁, hc₁⟩ := h_step_45480 δ 2 n
  obtain ⟨c₂, hc₂⟩ := h_step_45480 1 (3 + δ * c₁) n
  refine ⟨c₂ + 1, ?_⟩
  intro p _ K Ω _ _ _ _ aux_sym_6518 k η ζ A η' E _ _ _ _ _ _ T r c₀ R hn hE h_step_1921 hvp h_step_39156 h_step_52766 h_step_31924 hc₀
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set q := p ^ (n - 1) with hq
  set h_step_6658 := T.vp.coeff 0 with h_step_43645
  set k₂ := aux_sym_5555 (c₂ + 1) aux_sym_6518 k with hk₂
  let st : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → WittVector p Ω := fun j a =>
    j.elim ![1, T.vp, T.aux_sym_7971 a] (Sum.elim (T.y · a) fun v => ![T.aux_sym_5344 v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)
  let t : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → Ω := fun j a => (st j a).coeff 0
  let x := aux_sym_104 r t
  let u : A → Ω := fun _ => h_step_6658⁻¹
  let x' : Option (η' ⊕ (Fin 3 ⊕ η ⊕ Fin 3 × ζ)) → WittVector p (A → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u) x
  have hx : ∀ l, AuxNs1362 p K n x 1 (x l) := (aux_sym_9614 p K n _ _ x).2.2.2.1
  have hx' : ∀ o, AuxNs1362 p K n x' 1 (x' o) := (aux_sym_9614 p K n _ _ x').2.2.2.1
  have hmul' : ∀ (c c' : ℕ) a b, AuxNs1362 p K n x' c a → AuxNs1362 p K n x' c' b →
      AuxNs1362 p K n x' (c + c' : ℕ) (a * b) := (aux_sym_9614 p K n _ _ x').2.2.2.2.2.2.1
  have hconst : ∀ l, AuxNs1362 p K n x' (1 : ℕ) (WittVector.map (Pi.constRingHom A Ω) (r l)) := fun l => by
    rw [Nat.cast_one]; exact hx' (some (.inl l))
  have h_step_13405 : ∀ j, AuxNs1362 p K n x' (1 : ℕ) (WittVector.teichmuller p (t j)) := fun j => by
    rw [Nat.cast_one]; exact hx' (some (.inr j))
  have hu : AuxNs1362 p K n x' (1 : ℕ) (WittVector.teichmuller p u) := by rw [Nat.cast_one]; exact hx' none
  have hinv : ∀ j, AuxNs1362 p K n x' (2 : ℕ) (WittVector.teichmuller p fun a => t j a * h_step_6658⁻¹) := fun j => by
    have := hmul' 1 1 _ _ (h_step_13405 j) hu
    rw [← map_mul] at this
    exact this
  let Θ : ζ → WittVector p (A → Ω) := fun i => auxDef_165 fun a => T.aux_sym_5344 i (T.s i a)
  have h_step_32491 : ∀ i a, proj a (Θ i) = T.aux_sym_5344 i (T.s i a) := fun i a => eq_of_witt_lem_3 _ a
  have aux_sym_2511 : ∀ i τ, (derivative (∏ σ, (X - C (T.aux_sym_5344 i σ)))).eval (T.aux_sym_5344 i τ) = T.g' i τ := fun i τ => by
    have := h_step_10736 _ _ (T.aux_sym_5344 i) 1 τ
    simp only [Pi.one_apply, map_one, one_mul] at this
    rw [derivative_prod_finset, aux_sym_2427.g', ← this]
    simp
  have hΘ : ∀ i, AuxNs1362 p K n x' c₁ (Θ i) := fun i => by
    refine hc₁ p K _ (A → Ω) x' ((∏ σ, (X - C (T.aux_sym_5344 i σ))).map (WittVector.map (Pi.constRingHom A Ω))) (Θ i)
      (fun a => t (.inr (.inr (1, i))) a * h_step_6658⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
    · exact natDegree_map_le.trans ((poly_card_le_lem_2 _).trans (hE i))
    · intro m
      obtain ⟨l, hl⟩ := h_step_39156 (Or.inr (Or.inl ⟨i, m, Or.inl rfl⟩))
      rw [coeff_map, ← hl]
      exact of_witt_lem_48 aux_sym_9614 (hconst l) (by norm_num)
    · refine eq_of_witt_lem_20 fun a => ?_
      rw [eval_eq_lem_38, map_zero, h_step_32491, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (T.s i a)) (by simp)
    · funext a
      have h := congrArg (fun w => w.coeff 0) (h_step_1921.1 i a).1
      simp only [WittVector.mul_coeff_zero] at h
      rw [Pi.mul_apply, Pi.one_apply, coeff_eq_of_witt_lem, derivative_map, eval_eq_lem_38, h_step_32491, aux_sym_2511]
      show (T.ia i a).coeff 0 * h_step_6658⁻¹ * (T.g' i (T.s i a)).coeff 0 = 1
      rw [mul_right_comm, h, mul_inv_cancel₀ hvp]
    · exact of_witt_lem_48 aux_sym_9614 (h_step_13405 (.inr (.inr (0, i)))) (by norm_num)
    · exact hinv _
  let h_step_30609 : ∀ i, (E i → WittVector p Ω) → (WittVector p (A → Ω))[X] :=
    fun i b => (T.aux_sym_9907 i b).map (WittVector.map (Pi.constRingHom A Ω))
  let L' : ζ → WittVector p (A → Ω) := fun i => (h_step_30609 i (T.ep' i)).eval (Θ i)
  let L : ζ → WittVector p (A → Ω) := fun i => (h_step_30609 i (T.ep' i * T.z i)).eval (Θ i)
  let Z : ζ → WittVector p (A → Ω) := fun i => auxDef_165 fun a => T.z i (T.s i a)
  have h_step_50881 : ∀ i a, proj a (Z i) = T.z i (T.s i a) := fun i a => eq_of_witt_lem_3 _ a
  have h_step_52132 : ∀ i a, proj a (L' i) = T.ep' i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [eval_eq_lem_38, h_step_32491]; exact h_step_10736 _ _ (T.aux_sym_5344 i) (T.ep' i) (T.s i a)
  have hpL : ∀ i a, proj a (L i) = T.ep' i (T.s i a) * T.z i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [eval_eq_lem_38, h_step_32491]; exact h_step_10736 _ _ (T.aux_sym_5344 i) (T.ep' i * T.z i) (T.s i a)
  have hL' : ∀ i, AuxNs1362 p K n x' (1 + δ * c₁ : ℕ) (L' i) := fun i =>
    eval_of_witt_poly_lem_2 aux_sym_9614 x' _ (natDegree_map_le.trans ((poly_le_lem_81 _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := h_step_39156 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inl rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hL : ∀ i, AuxNs1362 p K n x' (1 + δ * c₁ : ℕ) (L i) := fun i =>
    eval_of_witt_poly_lem_2 aux_sym_9614 x' _ (natDegree_map_le.trans ((poly_le_lem_81 _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := h_step_39156 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inr rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have aux_sym_5944 : ∀ i, AuxNs1362 p K n x' c₂ (Z i) := fun i => by
    have hb : ∀ a, (T.ib i a).coeff 0 * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = h_step_6658 := by
      intro a
      have h := congrArg (fun w => w.coeff 0) (h_step_1921.1 i a).2
      simpa only [WittVector.mul_coeff_zero] using h
    refine hc₂ p K _ (A → Ω) x' (C (L' i) * X + C (-L i)) (Z i)
      (fun a => t (.inr (.inr (2, i))) a * h_step_6658⁻¹) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [add_zero]; exact of_witt_lem_48 aux_sym_9614 (hL' i) (by push_cast; linarith)
      · rw [zero_add]
        exact of_witt_lem_48 aux_sym_9614 (((aux_sym_9614 p K n _ _ x').2.2.2.2.2.1 _ _ _ (hL i) (hL i)).2) (by push_cast; linarith)
      · rw [add_zero]; exact of_witt_lem_48 aux_sym_9614 (aux_lem_13488 aux_sym_9614 x' 0) (by push_cast; positivity)
    · refine eq_of_witt_lem_20 fun a => ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_neg, map_add, map_mul, map_neg, map_zero, h_step_52132, hpL, h_step_50881]
      ring
    · funext a
      simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [Pi.mul_apply, Pi.one_apply, coeff_eq_of_witt_lem, h_step_52132, WittVector.mul_coeff_zero]
      show (T.ib i a).coeff 0 * h_step_6658⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = 1
      rw [mul_right_comm, hb, mul_inv_cancel₀ hvp]
    · have he : (Z i).coeff 0 = (fun a => t (.inr (.inr (2, i))) a * h_step_6658⁻¹) * (L i).coeff 0 := by
        funext a
        rw [Pi.mul_apply, coeff_eq_of_witt_lem (L i), hpL, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero]
        show (T.z i (T.s i a)).coeff 0 = (T.ib i a).coeff 0 * h_step_6658⁻¹ *
          ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)
        rw [show (T.ib i a).coeff 0 * h_step_6658⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 *
          (T.g' i (T.s i a)).coeff 0) = (T.z i (T.s i a)).coeff 0 * ((T.ib i a).coeff 0 *
          ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)) * h_step_6658⁻¹ by ring, hb, mul_assoc,
          mul_inv_cancel₀ hvp, mul_one]
      rw [he, map_mul]
      exact of_witt_lem_48 aux_sym_9614 (hmul' _ _ _ _ (hinv _) (witt_coeff_lem_15 (hL i))) (by push_cast; linarith)
    · exact of_witt_lem_48 aux_sym_9614 (hinv _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (δ * c₁)])
  let Y : η → WittVector p (A → Ω) := fun j => x (.inr (.inr (.inl j)))
  have aux_sym_6589 : AuxNs1362 p K n x 1 (WittVector.teichmuller p fun _ : A => h_step_6658) := hx (.inr (.inl 1))
  have h_step_45022 := mem_of_witt_option_lem aux_sym_9614 h_step_19932 hn x (fun _ => h_step_6658) u (funext fun _ => mul_inv_cancel₀ hvp) aux_sym_6589 Y (fun j => hx _)
    Z c₂ aux_sym_5944 R k aux_sym_6518 h_step_52766 h_step_31924
  have h_step_22354 := aux_lem_26 aux_sym_9614 (coeff_mem_of_witt_lem_2 hn (hx (.inr (.inl 2)))) q
  have h_step_51869 := aux_lem_26 aux_sym_9614 (coeff_mem_of_witt_lem_2 hn aux_sym_6589) (aux_sym_6518 * q)
  rw [eq_of_prime_lem_18] at h_step_22354
  rw [Nat.cast_mul, mul_assoc, eq_of_prime_lem_18, mul_one] at h_step_51869
  have hW := (aux_sym_9614 p K n _ _ x).2.2.1 _ _ _ _ ((aux_sym_9614 p K n _ _ x).2.2.1 _ _ _ _ h_step_22354 h_step_51869) h_step_45022
  obtain ⟨aux_sym_8990, hQW, h_step_34266⟩ := Submodule.mem_map.1 (aux_mem_lem_26 aux_sym_9614 hW (show _ ≤ ((k₂ : ℕ) : ℝ) by
    simp only [hk₂, aux_sym_5555]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) aux_sym_6518,
      Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) (c₂ * aux_sym_6518)]))
  have h_step_42474 : ∀ a, ev K _ x aux_sym_8990 a = (T.aux_sym_7971 a).coeff 0 ^ q * h_step_6658 ^ (aux_sym_6518 * q) * (h_step_6658 ^ (c₂ * aux_sym_6518 * q) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) := by
    intro a
    have h := congrFun h_step_34266 a
    rw [AlgHom.toLinearMap_apply] at h
    rw [h, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, aux_eq_lem_10329]
    congr 3
    refine congrArg _ (funext fun l => ?_)
    rcases l with j | i
    · simp [Y, x, aux_sym_104, witt_eq_lem_9, t, st]
    · exact h_step_50881 i a
  have htrace := aux_lem_22558 aux_sym_9614 h_step_39657 hn r t (fun a => (T.aux_sym_2 a).coeff 0) (.inl 0)
    (fun a => WittVector.one_coeff_zero p Ω) (fun j m => by
      obtain ⟨l, hl⟩ := h_step_39156 (Or.inr (Or.inr (Or.inl ⟨j, m, rfl⟩)))
      have aux_sym_5060 : (∏ a, (X - C (T.aux_sym_6666 j a))).map WittVector.constantCoeff =
          ∏ a, (X - C ((T.aux_sym_2 a).coeff 0 * t j a)) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Polynomial.map_sub, map_X, map_C]
        exact congrArg (fun c => X - C c) (WittVector.mul_coeff_zero _ _)
      rw [← aux_sym_5060, coeff_map, ← hl]
      exact coeff_mem_of_witt_lem_2 hn ((aux_sym_9614 p K n _ _ r).2.2.2.1 l)) (fun μ hμ => by
      obtain ⟨l, hl⟩ := h_step_39156 (Or.inr (Or.inr (Or.inr ⟨μ, hμ, rfl⟩)))
      have h : ∑ a, ∏ j, ((T.aux_sym_2 a).coeff 0 * t j a) ^ μ j =
          WittVector.constantCoeff (∑ a, ∏ j, T.aux_sym_6666 j a ^ μ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        exact congrArg (· ^ μ j) (WittVector.mul_coeff_zero _ _).symm
      rw [h, ← hl]
      exact coeff_mem_of_witt_lem_2 hn ((aux_sym_9614 p K n _ _ r).2.2.2.1 l)) aux_sym_8990 k₂ hQW
  obtain ⟨l₀, hl₀⟩ := h_step_39156 (Or.inl rfl)
  have h_step_48919 := aux_lem_26 aux_sym_9614 (coeff_mem_of_witt_lem_2 hn ((aux_sym_9614 p K n _ _ r).2.2.2.1 l₀)) q
  rw [eq_of_prime_lem_18, hl₀] at h_step_48919
  refine ⟨T.aux_sym_8261.coeff 0 ^ q * ∑ a, (T.aux_sym_2 a).coeff 0 ^ (q * k₂) * ev K _ x aux_sym_8990 a,
    aux_mem_lem_26 aux_sym_9614 ((aux_sym_9614 p K n _ _ r).2.2.1 _ _ _ _ h_step_48919 htrace) (by push_cast; linarith), ?_⟩
  have hbe : ∀ a, (T.be a).coeff 0 = (T.aux_sym_7971 a).coeff 0 * T.β.coeff 0 * h_step_6658 ^ ((c₂ + 1) * aux_sym_6518 + 1) := fun a => by
    rw [← (h_step_1921.2.1 a), WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeff_of_witt_lem_6]
  have h_step_691 : h_step_6658 = T.aux_sym_8261.coeff 0 * ∑ a, (T.aux_sym_2 a).coeff 0 ^ k₂ := by
    have h := congrArg WittVector.constantCoeff h_step_1921.2.2
    simp only [map_mul, map_sum, map_pow] at h
    exact h.symm
  have key : ∀ a, c₀ = T.β.coeff 0 ^ q * h_step_6658 ^ q * ev K _ x aux_sym_8990 a := fun a => by
    rw [h_step_42474 a, hc₀ a, hbe a]
    ring
  have h_step_34589 : (∑ a, (T.aux_sym_2 a).coeff 0 ^ k₂) ^ q = ∑ a, (T.aux_sym_2 a).coeff 0 ^ (q * k₂) := by
    rw [hq, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
  apply mul_right_cancel₀ (pow_ne_zero q hvp)
  rw [show c₀ * h_step_6658 ^ q = c₀ * (T.aux_sym_8261.coeff 0 ^ q * ∑ a, (T.aux_sym_2 a).coeff 0 ^ (q * k₂)) by
    rw [h_step_691, mul_pow, h_step_34589]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [key a]
  ring

end aux_sym_5167.aux_sym_10678.Loc
