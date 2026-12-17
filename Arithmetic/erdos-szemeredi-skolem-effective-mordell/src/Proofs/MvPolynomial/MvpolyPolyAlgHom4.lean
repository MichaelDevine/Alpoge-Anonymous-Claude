module
public import Proofs.MvPolynomial.MvpolyMatrixDet61

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Polynomial

section h_step_26532

variable {σ : Type*}

def mvpolyCoeffSumDef_4 (P : (MvPolynomial σ ℤ)[X]) : ℕ := ∑ n ∈ P.support, mvpolyCoeffSumDef_9 (P.coeff n)

def AuxNs6738 (D B : ℕ) (P : (MvPolynomial σ ℤ)[X]) : Prop :=
  P.natDegree ≤ D ∧ (∀ n, (P.coeff n).totalDegree ≤ D) ∧ mvpolyCoeffSumDef_4 P ≤ B

private theorem coeff_sum_eq_of_mvpoly_lem_74 {P : (MvPolynomial σ ℤ)[X]} {s : Finset ℕ}
    (h : P.support ⊆ s) : mvpolyCoeffSumDef_4 P = ∑ n ∈ s, mvpolyCoeffSumDef_9 (P.coeff n) := by
  unfold mvpolyCoeffSumDef_4
  refine Finset.sum_subset h fun n _ hn => ?_
  rw [notMem_support_iff.mp hn, mvpoly_eq_zero_lem_20]

theorem coeff_le_of_mvpoly_lem_19 (P : (MvPolynomial σ ℤ)[X]) (n : ℕ) :
    mvpolyCoeffSumDef_9 (P.coeff n) ≤ mvpolyCoeffSumDef_4 P := by
  by_cases hn : n ∈ P.support
  · exact Finset.single_le_sum (f := fun n => mvpolyCoeffSumDef_9 (P.coeff n)) (fun _ _ => Nat.zero_le _) hn
  · rw [notMem_support_iff.mp hn, mvpoly_eq_zero_lem_20]
    exact Nat.zero_le _

theorem le_of_mvpoly_lem_43 (P Q : (MvPolynomial σ ℤ)[X]) :
    mvpolyCoeffSumDef_4 (P + Q) ≤ mvpolyCoeffSumDef_4 P + mvpolyCoeffSumDef_4 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_74 (s := P.support ∪ Q.support) support_add,
    coeff_sum_eq_of_mvpoly_lem_74 (s := P.support ∪ Q.support) Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_74 (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [coeff_add]; exact le_of_mvpoly_lem_136 _ _

@[simp] theorem eq_of_mvpoly_lem_175 (P : (MvPolynomial σ ℤ)[X]) : mvpolyCoeffSumDef_4 (-P) = mvpolyCoeffSumDef_4 P := by
  simp [mvpolyCoeffSumDef_4, support_neg]

theorem sum_le_of_mvpoly_finset_lem_17 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X]) :
    mvpolyCoeffSumDef_4 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_4 (f i) := by
  classical
  refine Finset.induction_on s (by simp [mvpolyCoeffSumDef_4]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (le_of_mvpoly_lem_43 _ _).trans (Nat.add_le_add_left ih _)

theorem eq_of_mvpoly_lem_265 (p : MvPolynomial σ ℤ) (n : ℕ) :
    mvpolyCoeffSumDef_4 (C p * X ^ n) = mvpolyCoeffSumDef_9 p := by
  rw [coeff_sum_eq_of_mvpoly_lem_74 (support_C_mul_X_pow_subset n p), Finset.sum_singleton,
    coeff_C_mul_X_pow]
  simp

theorem le_of_mvpoly_lem_148 (P Q : (MvPolynomial σ ℤ)[X]) :
    mvpolyCoeffSumDef_4 (P * Q) ≤ mvpolyCoeffSumDef_4 P * mvpolyCoeffSumDef_4 Q := by
  classical
  have hP := P.as_sum_support_C_mul_X_pow
  have hQ := Q.as_sum_support_C_mul_X_pow
  calc mvpolyCoeffSumDef_4 (P * Q)
      = mvpolyCoeffSumDef_4 ((∑ i ∈ P.support, C (P.coeff i) * X ^ i) *
          ∑ j ∈ Q.support, C (Q.coeff j) * X ^ j) := by rw [← hP, ← hQ]
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support,
          mvpolyCoeffSumDef_4 (C (P.coeff i) * X ^ i * (C (Q.coeff j) * X ^ j)) := by
        rw [Finset.sum_mul_sum]
        exact (sum_le_of_mvpoly_finset_lem_17 _ _).trans (Finset.sum_le_sum fun i _ => sum_le_of_mvpoly_finset_lem_17 _ _)
    _ = ∑ i ∈ P.support, ∑ j ∈ Q.support, mvpolyCoeffSumDef_9 (P.coeff i * Q.coeff j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [show C (P.coeff i) * X ^ i * (C (Q.coeff j) * X ^ j) =
          C (P.coeff i * Q.coeff j) * X ^ (i + j) by rw [C_mul, pow_add]; ring,
          eq_of_mvpoly_lem_265]
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, mvpolyCoeffSumDef_9 (P.coeff i) * mvpolyCoeffSumDef_9 (Q.coeff j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_of_mvpoly_lem_49 _ _
    _ = mvpolyCoeffSumDef_4 P * mvpolyCoeffSumDef_4 Q := by rw [mvpolyCoeffSumDef_4, mvpolyCoeffSumDef_4, Finset.sum_mul_sum]

end h_step_26532

namespace AuxNs6738

variable {σ : Type*} {D D' B B' : ℕ} {P Q : (MvPolynomial σ ℤ)[X]}

theorem mono (h : AuxNs6738 D B P) (hD : D ≤ D') (hB : B ≤ B') : AuxNs6738 D' B' P :=
  ⟨h.1.trans hD, fun n => (h.2.1 n).trans hD, h.2.2.trans hB⟩

theorem coeff (h : AuxNs6738 D B P) (n : ℕ) : AuxNs6900 D B (P.coeff n) := by
  exact ⟨h.2.1 n, (coeff_le_of_mvpoly_lem_19 P n).trans h.2.2⟩

private theorem poly_of_mvpoly_lem_6 {p : MvPolynomial σ ℤ} (h : AuxNs6900 D B p) (n : ℕ) :
    AuxNs6738 (max D n) B (Polynomial.C p * Polynomial.X ^ n) := by
  refine ⟨(natDegree_C_mul_X_pow_le p n).trans (le_max_right _ _), fun m => ?_, ?_⟩
  · rw [coeff_C_mul_X_pow]
    split_ifs
    · exact h.1.trans (le_max_left _ _)
    · simp
  · rw [eq_of_mvpoly_lem_265]
    exact h.2

theorem aux_sym_256 (D B : ℕ) : AuxNs6738 D B (0 : (MvPolynomial σ ℤ)[X]) := by
  exact ⟨by simp, fun n => by simp, by simp [mvpolyCoeffSumDef_4]⟩

theorem aux_sym_62 (D : ℕ) : AuxNs6738 D 1 (1 : (MvPolynomial σ ℤ)[X]) := by
  simpa using poly_of_mvpoly_lem_6 (AuxNs6900.aux_sym_62 (σ := σ) D) 0

theorem C {p : MvPolynomial σ ℤ} (h : AuxNs6900 D B p) : AuxNs6738 D B (Polynomial.C p) := by
  simpa using poly_of_mvpoly_lem_6 h 0

theorem aux_lem_279 (D : ℕ) (c : ℤ) : AuxNs6738 D c.natAbs (c : (MvPolynomial σ ℤ)[X]) := by
  rw [← map_intCast (Polynomial.C (R := MvPolynomial σ ℤ)) c]
  simpa using poly_of_mvpoly_lem_6 (AuxNs6900.aux_lem_279 (σ := σ) D c) 0

theorem X : AuxNs6738 1 1 (Polynomial.X : (MvPolynomial σ ℤ)[X]) := by
  simpa using poly_of_mvpoly_lem_6 (AuxNs6900.aux_sym_62 (σ := σ) 1) 1

theorem poly_of_mvpoly_lem_19 {p : MvPolynomial σ ℤ} (h : AuxNs6900 D B p) (n : ℕ) :
    AuxNs6738 (max D n) B (Polynomial.C p * Polynomial.X ^ n) := by
  exact poly_of_mvpoly_lem_6 h n

theorem add (hP : AuxNs6738 D B P) (hQ : AuxNs6738 D' B' Q) :
    AuxNs6738 (max D D') (B + B') (P + Q) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le_max hP.1 hQ.1), fun n => ?_,
    (le_of_mvpoly_lem_43 _ _).trans (Nat.add_le_add hP.2.2 hQ.2.2)⟩
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max (hP.2.1 n) (hQ.2.1 n))

theorem aux_sym_191 (hP : AuxNs6738 D B P) : AuxNs6738 D B (-P) := by
  refine ⟨by rw [natDegree_neg]; exact hP.1, fun n => ?_, by rw [eq_of_mvpoly_lem_175]; exact hP.2.2⟩
  rw [coeff_neg, MvPolynomial.totalDegree_neg]
  exact hP.2.1 n

theorem aux_sym_60 (hP : AuxNs6738 D B P) (hQ : AuxNs6738 D' B' Q) :
    AuxNs6738 (max D D') (B + B') (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.aux_sym_191

theorem mul (hP : AuxNs6738 D B P) (hQ : AuxNs6738 D' B' Q) :
    AuxNs6738 (D + D') (B * B') (P * Q) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hP.1 hQ.1), fun n => ?_,
    (le_of_mvpoly_lem_148 _ _).trans (Nat.mul_le_mul hP.2.2 hQ.2.2)⟩
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hP.2.1 _) (hQ.2.1 _))

theorem pow (hP : AuxNs6738 D B P) (n : ℕ) : AuxNs6738 (n * D) (B ^ n) (P ^ n) := by
  induction n with
  | zero => simpa using aux_sym_62 (σ := σ) 0
  | succ n ih =>
    rw [pow_succ, pow_succ, add_mul, one_mul]
    exact ih.mul hP

theorem aux_sym_39 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (h : ∀ i ∈ s, AuxNs6738 D B (f i)) : AuxNs6738 D (s.card * B) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_256 (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by simp) (by rw [add_mul, one_mul, add_comm])

theorem aux_decl_100 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (h : ∀ i ∈ s, AuxNs6738 D B (f i)) :
    AuxNs6738 (s.card * D) (B ^ s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_62 (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by rw [add_mul, one_mul, add_comm]) (by rw [pow_succ, mul_comm])

private theorem sum_mem_of_mvpoly_finset_lem_5 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X]) (b : ι → ℕ)
    (h : ∀ i ∈ s, AuxNs6738 D (b i) (f i)) : AuxNs6738 D (∑ i ∈ s, b i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_256 (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).mono (by simp) le_rfl

private theorem sum_prod_mem_of_mvpoly_lem_13 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (d b : ι → ℕ) (h : ∀ i ∈ s, AuxNs6738 (d i) (b i) (f i)) :
    AuxNs6738 (∑ i ∈ s, d i) (∏ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_62 (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem coeff_lem_45 (hP : AuxNs6738 D B P) (n : ℕ) :
    AuxNs6900 D (mvpolyCoeffSumDef_9 (P.coeff n)) (P.coeff n) :=
  ⟨hP.2.1 n, le_rfl⟩

theorem aux_lem_224 (hP : AuxNs6738 D B P) : AuxNs6738 D (D * B) (Polynomial.derivative P) := by
  have h_step_12338 : ∀ n ∈ P.support, AuxNs6738 D (D * mvpolyCoeffSumDef_9 (P.coeff n))
      (Polynomial.C (P.coeff n * (n : MvPolynomial σ ℤ)) * Polynomial.X ^ (n - 1)) := by
    intro n hn
    have h_step_25156 : n ≤ D := (le_natDegree_of_mem_supp n hn).trans hP.1
    have hcast : AuxNs6900 0 n ((n : ℤ) : MvPolynomial σ ℤ) := by
      simpa using AuxNs6900.aux_lem_279 (σ := σ) 0 (n : ℤ)
    have hm : AuxNs6900 D (mvpolyCoeffSumDef_9 (P.coeff n) * n) (P.coeff n * (n : MvPolynomial σ ℤ)) := by
      have := (coeff_lem_45 hP n).mul hcast
      simpa using this
    refine (poly_of_mvpoly_lem_19 hm (n - 1)).mono (by omega) ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ h_step_25156
  have hs := sum_mem_of_mvpoly_finset_lem_5 _ _ _ h_step_12338
  rw [Polynomial.derivative_apply, Polynomial.sum_def]
  refine hs.mono le_rfl ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ hP.2.2

theorem comp (hP : AuxNs6738 D B P) (hQ : AuxNs6738 D' B' Q) :
    AuxNs6738 (D + D * D') (B * (B' + 1) ^ D) (P.comp Q) := by
  have h_step_12338 : ∀ e ∈ P.support, AuxNs6738 (D + D * D') (mvpolyCoeffSumDef_9 (P.coeff e) * (B' + 1) ^ D)
      (Polynomial.C (P.coeff e) * Q ^ e) := by
    intro e he
    have h_step_21329 : e ≤ D := (le_natDegree_of_mem_supp e he).trans hP.1
    refine ((C (coeff_lem_45 hP e)).mul (hQ.pow e)).mono ?_ ?_
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h_step_21329) _
    · exact Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (Nat.le_succ B') e).trans
          (Nat.pow_le_pow_right (Nat.succ_pos B') h_step_21329))
  have hs := sum_mem_of_mvpoly_finset_lem_5 _ _ _ h_step_12338
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ hP.2.2

private theorem poly_coeff_eq_of_mvpoly_lem_2 {c q : (MvPolynomial σ ℤ)[X]} (hc : c.Monic)
    (hq : q.natDegree ≤ c.natDegree) :
    q %ₘ c = q - Polynomial.C (q.coeff c.natDegree) * c := by
  refine (Polynomial.div_modByMonic_unique (Polynomial.C (q.coeff c.natDegree)) _ hc
    ⟨by ring, ?_⟩).2
  rw [Polynomial.degree_eq_natDegree hc.ne_zero, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  rcases hm.eq_or_lt with h | h
  · subst h; rw [hc.coeff_natDegree, mul_one, sub_self]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt h),
      Polynomial.coeff_eq_zero_of_natDegree_lt h, mul_zero, sub_zero]

private theorem mvpoly_poly_le_lem_64 {c : (MvPolynomial σ ℤ)[X]} (hc : c.Monic) (hc1 : c ≠ 1)
    (hcs : AuxNs6738 D' B' c) (n : ℕ) :
    (Polynomial.X ^ n %ₘ c).natDegree ≤ D' ∧
      (∀ k, ((Polynomial.X ^ n %ₘ c).coeff k).totalDegree ≤ n * D') ∧
      mvpolyCoeffSumDef_4 (Polynomial.X ^ n %ₘ c) ≤ (B' + 1) ^ n := by
  have aux_sym_8921 : ∀ p : (MvPolynomial σ ℤ)[X], (p %ₘ c).natDegree ≤ D' :=
    fun p => (Polynomial.natDegree_modByMonic_le p hc).trans hcs.1
  induction n with
  | zero =>
    have hpos : 0 < c.natDegree := by
      rcases Nat.eq_zero_or_pos c.natDegree with h | h
      · exact absurd (Polynomial.eq_one_of_monic_natDegree_zero hc h) hc1
      · exact h
    have h1 : (1 : (MvPolynomial σ ℤ)[X]) %ₘ c = 1 := by
      rw [Polynomial.modByMonic_eq_self_iff hc, Polynomial.degree_one,
        Polynomial.degree_eq_natDegree hc.ne_zero]
      exact_mod_cast hpos
    rw [pow_zero, h1]
    refine ⟨by simp, fun k => ?_, by simpa using (aux_sym_62 (σ := σ) 0).2.2⟩
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    obtain ⟨_, h_step_33523, h_step_31604⟩ := ih
    set r := Polynomial.X ^ n %ₘ c with hr
    have hlt : r.natDegree < c.natDegree := Polynomial.natDegree_modByMonic_lt _ hc hc1
    have hxr : (Polynomial.X * r).natDegree ≤ c.natDegree := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have : (Polynomial.X : (MvPolynomial σ ℤ)[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
      omega
    have aux_sym_5024 : Polynomial.X ^ (n + 1) %ₘ c = (Polynomial.X * r) %ₘ c := by
      have aux_sym_2075 := Polynomial.modByMonic_add_div (Polynomial.X ^ n) c
      rw [← hr] at aux_sym_2075
      have hx : Polynomial.X ^ (n + 1) =
          Polynomial.X * r + c * (Polynomial.X * (Polynomial.X ^ n /ₘ c)) := by
        linear_combination (-Polynomial.X : (MvPolynomial σ ℤ)[X]) * aux_sym_2075
      rw [hx, Polynomial.add_modByMonic,
        (Polynomial.modByMonic_eq_zero_iff_dvd hc).2 (dvd_mul_right _ _), add_zero]
    have hxc : ∀ k, ((Polynomial.X * r).coeff k).totalDegree ≤ n * D' := by
      intro k
      rcases k with _ | k
      · simp
      · rw [Polynomial.coeff_X_mul]; exact h_step_33523 k
    have hxs : mvpolyCoeffSumDef_4 (Polynomial.X * r) ≤ (B' + 1) ^ n := by
      refine (le_of_mvpoly_lem_148 _ _).trans ?_
      have := (X (σ := σ)).2.2
      calc mvpolyCoeffSumDef_4 Polynomial.X * mvpolyCoeffSumDef_4 r ≤ 1 * mvpolyCoeffSumDef_4 r := Nat.mul_le_mul_right _ this
        _ ≤ (B' + 1) ^ n := by rw [one_mul]; exact h_step_31604
    have hq := poly_coeff_eq_of_mvpoly_lem_2 hc hxr
    set q := Polynomial.X * r
    set a := q.coeff c.natDegree
    have ha : mvpolyCoeffSumDef_9 a ≤ (B' + 1) ^ n := (coeff_le_of_mvpoly_lem_19 q _).trans hxs
    refine ⟨aux_sym_8921 _, fun k => ?_, ?_⟩
    · rw [aux_sym_5024, hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (hxc k).trans (Nat.mul_le_mul_right _ (Nat.le_succ n))
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := hcs.2.1 k
        have h2 : a.totalDegree ≤ n * D' := hxc _
        rw [Nat.succ_mul]; omega
    · rw [aux_sym_5024, hq]
      refine (le_of_mvpoly_lem_43 _ _).trans ?_
      rw [sub_eq_add_neg] at *
      rw [eq_of_mvpoly_lem_175]
      have h_step_43722 : mvpolyCoeffSumDef_4 (Polynomial.C a) ≤ mvpolyCoeffSumDef_9 a :=
        (C (σ := σ) (D := a.totalDegree) ⟨le_rfl, le_rfl⟩).2.2
      have hmul := (le_of_mvpoly_lem_148 (Polynomial.C a) c).trans
        (Nat.mul_le_mul (h_step_43722.trans ha) hcs.2.2)
      calc mvpolyCoeffSumDef_4 q + mvpolyCoeffSumDef_4 (Polynomial.C a * c)
          ≤ (B' + 1) ^ n + (B' + 1) ^ n * B' := Nat.add_le_add hxs hmul
        _ = (B' + 1) ^ (n + 1) := by ring

theorem of_poly_lem_4 {c : (MvPolynomial σ ℤ)[X]} (hc : c.Monic) (hcs : AuxNs6738 D' B' c)
    (hP : AuxNs6738 D B P) :
    AuxNs6738 ((D + 1) * (D' + 1)) (B * (B' + 1) ^ D) (P %ₘ c) := by
  by_cases hc1 : c = 1
  · subst hc1; rw [Polynomial.modByMonic_one]; exact aux_sym_256 _ _
  have h_step_12338 : ∀ n ∈ P.support, AuxNs6738 ((D + 1) * (D' + 1))
      (mvpolyCoeffSumDef_9 (P.coeff n) * (B' + 1) ^ D)
      (Polynomial.C (P.coeff n) * (Polynomial.X ^ n %ₘ c)) := by
    intro n hn
    have h_step_25156 : n ≤ D := (le_natDegree_of_mem_supp n hn).trans hP.1
    obtain ⟨h1, h2, h3⟩ := mvpoly_poly_le_lem_64 hc hc1 hcs n
    have hr : AuxNs6738 (max D' (n * D')) ((B' + 1) ^ n) (Polynomial.X ^ n %ₘ c) :=
      ⟨h1.trans (le_max_left _ _), fun k => (h2 k).trans (le_max_right _ _), h3⟩
    refine ((C (coeff_lem_45 hP n)).mul hr).mono ?_ ?_
    · have : n * D' ≤ D * D' := Nat.mul_le_mul_right _ h_step_25156
      have : max D' (n * D') ≤ D * D' + D' := max_le (by omega) (by omega)
      nlinarith
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos B') h_step_25156)
  have hs := sum_mem_of_mvpoly_finset_lem_5 _ _ _ h_step_12338
  have hsum : P %ₘ c = ∑ n ∈ P.support, Polynomial.C (P.coeff n) * (Polynomial.X ^ n %ₘ c) := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow P]
    induction P.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih,
        Polynomial.C_mul', Polynomial.C_mul', Polynomial.smul_modByMonic]
  rw [hsum]
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ hP.2.2

theorem aeval {τ : Type*} [Finite τ] (G : MvPolynomial τ ℤ) (x : τ → (MvPolynomial σ ℤ)[X])
    (hx : ∀ v, AuxNs6738 D B (x v)) :
    AuxNs6738 (G.totalDegree * D) (mvpolyCoeffSumDef_9 G * (B + 1) ^ G.totalDegree)
      (MvPolynomial.aeval x G) := by
  classical
  have := Fintype.ofFinite τ
  have h_step_12338 : ∀ m ∈ G.support, AuxNs6738 (G.totalDegree * D)
      ((G.coeff m).natAbs * (B + 1) ^ G.totalDegree)
      (algebraMap ℤ (MvPolynomial σ ℤ)[X] (G.coeff m) * ∏ v, x v ^ m v) := by
    intro m hm
    have aux_sym_8921 : (∑ v, m v) ≤ G.totalDegree := by
      have := MvPolynomial.le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (by simp)] at this
    have aux_sym_8200 := sum_prod_mem_of_mvpoly_lem_13 Finset.univ (fun v => x v ^ m v) (fun v => m v * D)
      (fun v => B ^ m v) (fun v _ => (hx v).pow (m v))
    rw [← Finset.sum_mul, Finset.prod_pow_eq_pow_sum] at aux_sym_8200
    have hc : AuxNs6738 0 (G.coeff m).natAbs
        (algebraMap ℤ (MvPolynomial σ ℤ)[X] (G.coeff m)) := by
      rw [eq_intCast]; exact aux_lem_279 0 _
    refine (hc.mul aux_sym_8200).mono ?_ ?_
    · simpa using Nat.mul_le_mul_right D aux_sym_8921
    · exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ B) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos B) aux_sym_8921))
  have hs := sum_mem_of_mvpoly_finset_lem_5 _ _ _ h_step_12338
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact le_rfl

end AuxNs6738

end aux_sym_5167.aux_sym_6953
