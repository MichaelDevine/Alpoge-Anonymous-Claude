module
public import Mathlib

@[expose] public section

namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearSaturationNs
open Polynomial

section saturation
variable {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]

def IsAbsExistsPred10 (W : Submodule A M) : Submodule A M where
  carrier := {x | ∃ a : A, a ≠ 0 ∧ a • x ∈ W}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    have : (a * b) • (x + y) = b • a • x + a • b • y := by
      rw [smul_add, smul_smul, smul_smul, mul_comm b a]
    rw [this]
    exact W.add_mem (W.smul_mem _ hx) (W.smul_mem _ hy)
  smul_mem' := by
    rintro c x ⟨a, ha, hx⟩
    exact ⟨a, ha, by rw [smul_comm]; exact W.smul_mem _ hx⟩

theorem ideal_le_lem_92 (W : Submodule A M) : W ≤ IsAbsExistsPred10 W := fun x hx => ⟨1, one_ne_zero, by simpa using hx⟩

theorem matrix_linear_mem_of_submodule_lem_2 {W : Submodule A M} {a : A} {x : M} (ha : a ≠ 0) (h : a • x ∈ IsAbsExistsPred10 W) : x ∈ IsAbsExistsPred10 W := by
  obtain ⟨b, hb, hx⟩ := h
  exact ⟨b * a, mul_ne_zero hb ha, by rwa [mul_smul]⟩

theorem submodule_exists_of_lin_indep_lem {n : ℕ} (v : ℕ → M) (h : ¬ LinearIndependent A fun i : Fin n => v i) :
    ∃ m < n, v m ∈ IsAbsExistsPred10 (Submodule.span A (Set.range fun i : Fin m => v i)) := by
  induction n with
  | zero => exact absurd linearIndependent_empty_type h
  | succ n ih =>
    by_cases hn : LinearIndependent A fun i : Fin n => v i
    · refine ⟨n, n.lt_succ_self, ?_⟩
      by_contra core_arithmetic_eq_lem_15176
      refine h ?_
      have hs : (fun i : Fin (n + 1) => v i) = Fin.snoc (fun i : Fin n => v i) (v n) := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      rw [hs]
      refine hn.finSnoc' _ _ fun c x hx hc => ?_
      by_contra hc0
      refine core_arithmetic_eq_lem_15176 ⟨c, hc0, ?_⟩
      rw [eq_neg_of_add_eq_zero_left hc]
      exact Submodule.neg_mem _ hx
    · obtain ⟨m, hm, core_arithmetic_eq_lem_15176⟩ := ih hn
      exact ⟨m, hm.trans n.lt_succ_self, core_arithmetic_eq_lem_15176⟩

theorem submodule_mem_lem_26 (T : M →+ M) (hT : ∀ a : A, ∃ b : A, ∀ x, T (a • x) = a • T x + b • x) {x : M} {m : ℕ}
    (hm : T^[m] x ∈ IsAbsExistsPred10 (Submodule.span A (Set.range fun i : Fin m => T^[i] x))) (k : ℕ) :
    T^[k] x ∈ IsAbsExistsPred10 (Submodule.span A (Set.range fun i : Fin m => T^[i] x)) := by
  set W := Submodule.span A (Set.range fun i : Fin m => T^[i] x) with hW
  have hle : ∀ i ≤ m, T^[i] x ∈ IsAbsExistsPred10 W := fun i hi => by
    rcases hi.lt_or_eq with hi | rfl
    · exact ideal_le_lem_92 W (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · exact hm
  have h_mem_hyp_2074 : ∀ z ∈ W, T z ∈ IsAbsExistsPred10 W := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      have := hle (i + 1) i.2
      rwa [Function.iterate_succ_apply'] at this
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact (IsAbsExistsPred10 W).add_mem hy hz
    | smul a z hz' hz =>
      obtain ⟨b, hb⟩ := hT a
      rw [hb]
      exact (IsAbsExistsPred10 W).add_mem ((IsAbsExistsPred10 W).smul_mem _ hz) ((IsAbsExistsPred10 W).smul_mem _ (ideal_le_lem_92 W hz'))
  have h_exists_hyp_278 : ∀ z ∈ IsAbsExistsPred10 W, T z ∈ IsAbsExistsPred10 W := fun z hz => by
    obtain ⟨a, ha, h_eventually_hyp_194⟩ := id hz
    obtain ⟨b, hb⟩ := hT a
    have h1 := h_mem_hyp_2074 _ h_eventually_hyp_194
    rw [hb] at h1
    exact matrix_linear_mem_of_submodule_lem_2 ha ((Submodule.add_mem_iff_left _ ((IsAbsExistsPred10 W).smul_mem b hz)).1 h1)
  induction k with
  | zero => exact hle 0 m.zero_le
  | succ k ih => rw [Function.iterate_succ_apply']; exact h_exists_hyp_278 _ ih

theorem matrix_linear_le_of_lin_indep_submodule_lem_2 {m n : ℕ} {v : Fin m → M} {w : Fin n → M} (hw : LinearIndependent A w)
    (h : ∀ i, w i ∈ IsAbsExistsPred10 (Submodule.span A (Set.range v))) : n ≤ m := by
  classical
  choose a ha haw using h
  have hli : LinearIndependent A fun i => a i • w i := by
    rw [Fintype.linearIndependent_iff] at hw ⊢
    intro g hg i
    have := hw (fun i => g i * a i) (by simpa [mul_smul] using hg) i
    exact (mul_eq_zero.1 this).resolve_right (ha i)
  have h1 := linearIndependent_le_span_aux' _ hli (Set.range v) (by rintro _ ⟨i, rfl⟩; exact haw i)
  have h2 := Fintype.card_range_le v
  simp only [Fintype.card_fin] at h1 h2
  exact h1.trans (by convert h2)
end saturation

section polynomial
variable {A : Type*} [CommRing A]

structure CoreArithmeticNs1322 (T : A[X] →+ A[X]) : Prop where
  mul : ∀ f g, T (f * g) = f * T g + g * T f
  const : ∀ a, ∃ b, T (C a) = C b
  var : ∃ c, T X = C c

variable {T : A[X] →+ A[X]}

theorem CoreArithmeticNs1322.smul (h : CoreArithmeticNs1322 T) (a : A) : ∃ b : A, ∀ f, T (a • f) = a • T f + b • f := by
  obtain ⟨b, hb⟩ := h.const a
  exact ⟨b, fun f => by rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, h.mul, hb, mul_comm f]⟩

theorem CoreArithmeticNs1322.nat_deg_abs_le_lem (h : CoreArithmeticNs1322 T) (k : ℕ) : (T (X ^ k)).natDegree ≤ k := by
  induction k with
  | zero =>
    obtain ⟨b, hb⟩ := h.const 1
    rw [pow_zero, ← C_1, hb, natDegree_C]
  | succ k ih =>
    obtain ⟨c, hc⟩ := h.var
    rw [pow_succ, h.mul, hc]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact (natDegree_mul_C_le _ _).trans ((natDegree_X_pow_le k).trans k.le_succ)
    · refine natDegree_mul_le.trans ?_
      have := natDegree_X_le (R := A)
      omega

theorem CoreArithmeticNs1322.nat_deg_abs_le_lem_2 (h : CoreArithmeticNs1322 T) (f : A[X]) : (T f).natDegree ≤ f.natDegree := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' : k ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  obtain ⟨b, hb⟩ := h.smul (f.coeff k)
  rw [← smul_eq_C_mul, hb]
  refine natDegree_add_le_of_degree_le ?_ ?_
  · exact (natDegree_smul_le _ _).trans ((h.nat_deg_abs_le_lem k).trans hk')
  · exact (natDegree_smul_le _ _).trans ((natDegree_X_pow_le k).trans hk')

theorem CoreArithmeticNs1322.matrix_coeff_nat_deg_le_lem_2 (h : CoreArithmeticNs1322 T) (f : A[X]) (i : ℕ) : (T^[i] f).natDegree ≤ f.natDegree := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact (h.nat_deg_abs_le_lem_2 _).trans ih

theorem matrix_coeff_eq_of_nat_deg_sum_lem {d : ℕ} {v : Fin (d + 1) → A[X]} (core_arithmetic_eq_lem_15176 : ∀ i, (v i).natDegree ≤ d) (g : Fin (d + 1) → A) :
    ∑ i, g i • v i =
      ∑ k : Fin (d + 1), monomial k (Matrix.vecMul g (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k) k) := by
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [(v i).as_sum_range' (d + 1) (Nat.lt_succ_of_le (core_arithmetic_eq_lem_15176 i)), Finset.sum_range, Finset.smul_sum]
  simp [smul_monomial]

theorem matrix_det_eq_of_nat_deg_lem {d : ℕ} {v : Fin (d + 1) → A[X]} (core_arithmetic_eq_lem_15176 : ∀ i, (v i).natDegree ≤ d) :
    ∃ g : Fin (d + 1) → A, C (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k).det = ∑ i, g i • v i := by
  set M : Matrix (Fin (d + 1)) (Fin (d + 1)) A := Matrix.of fun i k : Fin (d + 1) => (v i).coeff k with hM
  refine ⟨M.adjugate 0, ?_⟩
  rw [matrix_coeff_eq_of_nat_deg_sum_lem core_arithmetic_eq_lem_15176, ← hM]
  have h (k : Fin (d + 1)) : Matrix.vecMul (M.adjugate 0) M k = if 0 = k then M.det else 0 := by
    have := congrFun (congrFun (Matrix.adjugate_mul M) 0) k
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    exact this
  simp only [h]
  rw [Fin.sum_univ_succ]
  simp [(Fin.succ_ne_zero _).symm]

variable [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p]

theorem deriv_nat_deg_eq_of_lin_indep_lem {f : A[X]} (hf : f ≠ 0) (hp : f.natDegree < p) :
    LinearIndependent A fun i : Fin (f.natDegree + 1) => derivative^[i] f := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  induction i using Fin.strong_induction_on with
  | _ i ih =>
  have hi : (i : ℕ) ≤ f.natDegree := Nat.lt_succ_iff.1 i.2
  have h := congrArg (fun q : A[X] => q.coeff (f.natDegree - i)) hg
  simp only [finsetSum_coeff, coeff_smul, coeff_zero, coeff_iterate_derivative] at h
  rw [Finset.sum_eq_single i] at h
  · rw [Nat.sub_add_cancel hi, smul_eq_mul, nsmul_eq_mul, mul_eq_zero, mul_eq_zero] at h
    rcases h with h | h | h
    · exact h
    · rw [CharP.cast_eq_zero_iff A p] at h
      have hd := h.trans (Dvd.intro_left _ (Nat.factorial_mul_descFactorial hi))
      exact absurd (((Fact.out : p.Prime).dvd_factorial).1 hd) (not_le.2 hp)
    · exact absurd h (mt leadingCoeff_eq_zero.1 hf)
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [ih j hj, zero_smul]
    · have hj' : (i : ℕ) < j := hj
      rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero, smul_zero]
  · simp

theorem CoreArithmeticNs1322.nat_deg_eq_of_lin_indep_deriv_lem (h : CoreArithmeticNs1322 T) (hT : ∀ f, T^[p] f = derivative f) {f : A[X]} (hf : f ≠ 0)
    (hp : f.natDegree < p) : LinearIndependent A fun i : Fin (f.natDegree + 1) => T^[i] f := by
  by_contra h_lin_indep_not_hyp
  obtain ⟨m, hm, core_arithmetic_eq_lem_15176⟩ := submodule_exists_of_lin_indep_lem (fun i => T^[i] f) h_lin_indep_not_hyp
  have hd : (T^[p] : A[X] → A[X]) = derivative := funext hT
  refine absurd (matrix_linear_le_of_lin_indep_submodule_lem_2 (v := fun i : Fin m => T^[i] f) (deriv_nat_deg_eq_of_lin_indep_lem hf hp) fun i => ?_)
    (not_le.2 hm)
  rw [← hd, ← Function.iterate_mul]
  exact submodule_mem_lem_26 T h.smul core_arithmetic_eq_lem_15176 _

theorem CoreArithmeticNs1322.det_ne_zero_of_fin_place_matrix_lem (h : CoreArithmeticNs1322 T) (hT : ∀ f, T^[p] f = derivative f) {f : A[X]} (hf : f ≠ 0)
    (hp : f.natDegree < p) :
    (Matrix.of fun i k : Fin (f.natDegree + 1) => (T^[i] f).coeff k).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg, h_le_hyp_15442⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hg (funext (Fintype.linearIndependent_iff.1 (h.nat_deg_eq_of_lin_indep_deriv_lem hT hf hp) g ?_))
  rw [matrix_coeff_eq_of_nat_deg_sum_lem fun i => h.matrix_coeff_nat_deg_le_lem_2 f i, h_le_hyp_15442]
  simp
end polynomial

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearSaturationNs
