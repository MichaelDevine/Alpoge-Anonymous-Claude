module
public import Mathlib

@[expose] public section

namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearSaturationNs
open Polynomial

section saturation
variable {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]

def IsAbsExistsPred10 (W : Submodule A M) : Submodule A M where
  carrier := {x | ∃ a : A, a ≠ 0 ∧ a • x ∈ W}
  zero_mem' := ⟨1, one_ne_zero, by rw [smul_zero]; exact W.zero_mem⟩
  add_mem' := fun ⟨a, ha, hx⟩ ⟨b, hb, hy⟩ => ⟨b * a, mul_ne_zero hb ha, by
    rw [smul_add, mul_smul, mul_comm, mul_smul]
    exact W.add_mem (W.smul_mem b hx) (W.smul_mem a hy)⟩
  smul_mem' := fun c _ ⟨a, ha, hx⟩ => ⟨a, ha, by rw [smul_comm]; exact W.smul_mem c hx⟩

theorem ideal_le_lem_92 (W : Submodule A M) : W ≤ IsAbsExistsPred10 W := fun x hx => ⟨1, one_ne_zero, by rwa [one_smul]⟩

theorem matrix_linear_mem_of_submodule_lem_2 {W : Submodule A M} {a : A} {x : M} (ha : a ≠ 0) (h : a • x ∈ IsAbsExistsPred10 W) :
    x ∈ IsAbsExistsPred10 W :=
  let ⟨b, hb, hbx⟩ := h
  ⟨b * a, mul_ne_zero hb ha, by rw [mul_smul]; exact hbx⟩

theorem submodule_exists_of_lin_indep_lem {n : ℕ} (v : ℕ → M) (h : ¬ LinearIndependent A fun i : Fin n => v i) :
    ∃ m < n, v m ∈ IsAbsExistsPred10 (Submodule.span A (Set.range fun i : Fin m => v i)) := by
  classical
  have hex : ∃ k, ¬ LinearIndependent A fun i : Fin k => v i := ⟨n, h⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
    exact Nat.exists_eq_succ_of_ne_zero fun h0 =>
      (h0 ▸ Nat.find_spec hex) linearIndependent_empty_type
  have hind : LinearIndependent A fun i : Fin m => v i :=
    not_not.1 (Nat.find_min hex (by omega : m < Nat.find hex))
  obtain ⟨g, hsum, j, hj⟩ := Fintype.not_linearIndependent_iff.1 (hm ▸ Nat.find_spec hex)
  simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last] at hsum
  have hl : g (Fin.last m) ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hsum
    have hz := Fintype.linearIndependent_iff.1 hind _ hsum
    induction j using Fin.lastCases with
    | last => exact hj h0
    | cast i => exact hj (hz i)
  refine ⟨m, by have := Nat.find_min' hex h; omega, g (Fin.last m), hl, ?_⟩
  rw [eq_neg_of_add_eq_zero_right hsum]
  exact Submodule.neg_mem _
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem submodule_mem_lem_26 (T : M →+ M) (hT : ∀ a : A, ∃ b : A, ∀ x, T (a • x) = a • T x + b • x)
    {x : M} {m : ℕ}
    (hm : T^[m] x ∈ IsAbsExistsPred10 (Submodule.span A (Set.range fun i : Fin m => T^[i] x))) (k : ℕ) :
    T^[k] x ∈ IsAbsExistsPred10 (Submodule.span A (Set.range fun i : Fin m => T^[i] x)) := by
  set W := Submodule.span A (Set.range fun i : Fin m => T^[i] x)
  have base : ∀ i ≤ m, T^[i] x ∈ IsAbsExistsPred10 W := fun i hi => hi.lt_or_eq.elim
    (fun hi => ideal_le_lem_92 W (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)) fun h => h ▸ hm
  let U : Submodule A M :=
    { carrier := {z | z ∈ IsAbsExistsPred10 W ∧ T z ∈ IsAbsExistsPred10 W}
      zero_mem' := ⟨(IsAbsExistsPred10 W).zero_mem, by rw [map_zero]; exact (IsAbsExistsPred10 W).zero_mem⟩
      add_mem' := fun ⟨hy, h_step_hyp_5276⟩ ⟨hz, h_step_hyp_17190⟩ =>
        ⟨(IsAbsExistsPred10 W).add_mem hy hz, by rw [map_add]; exact (IsAbsExistsPred10 W).add_mem h_step_hyp_5276 h_step_hyp_17190⟩
      smul_mem' := fun a _ ⟨hz, h_step_hyp_17190⟩ => ⟨(IsAbsExistsPred10 W).smul_mem a hz, by
        obtain ⟨b, hb⟩ := hT a
        rw [hb]; exact (IsAbsExistsPred10 W).add_mem ((IsAbsExistsPred10 W).smul_mem a h_step_hyp_17190) ((IsAbsExistsPred10 W).smul_mem b hz)⟩ }
  have hWU : W ≤ U := Submodule.span_le.2 <| by
    rintro _ ⟨i, rfl⟩
    refine ⟨base i i.2.le, ?_⟩
    have hs := base (i + 1) i.2
    rwa [Function.iterate_succ_apply'] at hs
  have step : ∀ z ∈ IsAbsExistsPred10 W, T z ∈ IsAbsExistsPred10 W := fun z hz => by
    obtain ⟨a, ha, h_eventually_hyp_194⟩ := hz
    obtain ⟨b, hb⟩ := hT a
    obtain ⟨-, h1⟩ := hWU h_eventually_hyp_194
    rw [hb] at h1
    exact matrix_linear_mem_of_submodule_lem_2 ha
      ((Submodule.add_mem_iff_left _ ((IsAbsExistsPred10 W).smul_mem b ⟨a, ha, h_eventually_hyp_194⟩)).1 h1)
  induction k with
  | zero => exact base 0 (Nat.zero_le m)
  | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih

theorem matrix_linear_le_of_lin_indep_submodule_lem_2 {m n : ℕ} {v : Fin m → M} {w : Fin n → M} (hw : LinearIndependent A w)
    (h : ∀ i, w i ∈ IsAbsExistsPred10 (Submodule.span A (Set.range v))) : n ≤ m := by
  classical
  choose a ha haw using h
  have hli : LinearIndependent A fun i => a i • w i := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have hgi := Fintype.linearIndependent_iff.1 hw (fun j => g j * a j)
      (by simpa only [mul_smul] using hg) i
    exact (mul_eq_zero.1 hgi).resolve_right (ha i)
  have hc := (linearIndependent_le_span_aux' _ hli (Set.range v)
    (by rintro _ ⟨i, rfl⟩; exact haw i)).trans (Fintype.card_range_le v)
  simpa only [Fintype.card_fin] using hc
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
  exact ⟨b, fun f => by simp only [smul_eq_C_mul, h.mul, hb]; ring⟩

theorem CoreArithmeticNs1322.nat_deg_abs_le_lem (h : CoreArithmeticNs1322 T) (k : ℕ) : (T (X ^ k)).natDegree ≤ k := by
  obtain ⟨c, hc⟩ := h.var
  induction k with
  | zero => obtain ⟨b, hb⟩ := h.const 1; rw [pow_zero, ← C_1, hb]; exact (natDegree_C b).le
  | succ k ih =>
    rw [pow_succ, h.mul, hc]
    refine natDegree_add_le_of_degree_le ((natDegree_mul_C_le _ _).trans ?_)
      (natDegree_mul_le.trans ?_)
    exacts [(natDegree_X_pow_le k).trans (Nat.le_succ k),
      by have := natDegree_X_le (R := A); omega]

theorem CoreArithmeticNs1322.nat_deg_abs_le_lem_2 (h : CoreArithmeticNs1322 T) (f : A[X]) : (T f).natDegree ≤ f.natDegree := by
  have hs := natDegree_sum_le_of_forall_le (Finset.range (f.natDegree + 1))
    (fun k => T (C (f.coeff k) * X ^ k)) (n := f.natDegree) fun k hk => by
      have hk' : k ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      obtain ⟨b, hb⟩ := h.const (f.coeff k)
      rw [h.mul, hb]
      exact natDegree_add_le_of_degree_le
        ((natDegree_C_mul_le _ _).trans ((h.nat_deg_abs_le_lem k).trans hk'))
        ((natDegree_mul_C_le _ _).trans ((natDegree_X_pow_le k).trans hk'))
  rwa [← map_sum, ← f.as_sum_range_C_mul_X_pow] at hs

theorem CoreArithmeticNs1322.matrix_coeff_nat_deg_le_lem_2 (h : CoreArithmeticNs1322 T) (f : A[X]) (i : ℕ) :
    (T^[i] f).natDegree ≤ f.natDegree := by
  induction i generalizing f with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]; exact (ih (T f)).trans (h.nat_deg_abs_le_lem_2 f)

theorem matrix_coeff_eq_of_nat_deg_sum_lem {d : ℕ} {v : Fin (d + 1) → A[X]} (core_arithmetic_eq_lem_15176 : ∀ i, (v i).natDegree ≤ d)
    (g : Fin (d + 1) → A) :
    ∑ i, g i • v i =
      ∑ k : Fin (d + 1),
        monomial k (Matrix.vecMul g (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k) k) := by
  have h_eq_hyp_7176 : ∀ i, v i = ∑ k : Fin (d + 1), monomial k ((v i).coeff k) := fun i => by
    rw [← Finset.sum_range fun k => monomial k ((v i).coeff k)]
    exact (v i).as_sum_range' _ (Nat.lt_succ_of_le (core_arithmetic_eq_lem_15176 i))
  conv_lhs => enter [2, i]; rw [h_eq_hyp_7176 i]
  simp only [Finset.smul_sum, smul_monomial, smul_eq_mul, Matrix.vecMul, dotProduct,
    Matrix.of_apply, map_sum]
  exact Finset.sum_comm

theorem matrix_det_eq_of_nat_deg_lem {d : ℕ} {v : Fin (d + 1) → A[X]} (core_arithmetic_eq_lem_15176 : ∀ i, (v i).natDegree ≤ d) :
    ∃ g : Fin (d + 1) → A,
      C (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k).det = ∑ i, g i • v i := by
  set M := Matrix.of fun i k : Fin (d + 1) => (v i).coeff k with hM
  refine ⟨M.adjugate 0, ?_⟩
  have key : ∀ k, Matrix.vecMul (M.adjugate 0) M k =
      (M.det • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) A)) 0 k :=
    fun k => congrFun (congrFun (Matrix.adjugate_mul M) 0) k
  rw [matrix_coeff_eq_of_nat_deg_sum_lem core_arithmetic_eq_lem_15176, ← hM]
  simp [key, Matrix.one_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm]

variable [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p]

theorem deriv_nat_deg_eq_of_lin_indep_lem {f : A[X]} (hf : f ≠ 0) (hp : f.natDegree < p) :
    LinearIndependent A fun i : Fin (f.natDegree + 1) => derivative^[i] f := by
  have hlc : f.leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.1 hf
  have hfac : ∀ i ≤ f.natDegree, ((f.natDegree.descFactorial i : ℕ) : A) ≠ 0 := fun i hi h0 => by
    rw [CharP.cast_eq_zero_iff A p] at h0
    have hd := h0.trans (Dvd.intro_left _ (Nat.factorial_mul_descFactorial hi))
    exact absurd ((Fact.out : p.Prime).dvd_factorial.1 hd) (by omega)
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have key : ∀ i : Fin (f.natDegree + 1), (∀ j < i, g j = 0) → g i = 0 := fun i hlt => by
    have hi : (i : ℕ) ≤ f.natDegree := Nat.lt_succ_iff.1 i.2
    have hc := congrArg (fun q : A[X] => q.coeff (f.natDegree - i)) hg
    simp only [finsetSum_coeff, coeff_smul, coeff_zero, coeff_iterate_derivative, smul_eq_mul] at hc
    rw [Finset.sum_eq_single i] at hc
    · rw [Nat.sub_add_cancel hi, nsmul_eq_mul] at hc
      exact (mul_eq_zero.1 hc).resolve_right (mul_ne_zero (hfac _ hi) hlc)
    · intro j _ hji
      obtain hj | hj := lt_or_gt_of_ne hji
      · rw [hlt j hj, zero_mul]
      · have hj' : (i : ℕ) < j := hj
        rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < f.natDegree - i + j), smul_zero,
          mul_zero]
    · simp
  exact fun i => WellFoundedLT.induction i key

theorem CoreArithmeticNs1322.nat_deg_eq_of_lin_indep_deriv_lem (h : CoreArithmeticNs1322 T) (hT : ∀ f, T^[p] f = derivative f) {f : A[X]} (hf : f ≠ 0)
    (hp : f.natDegree < p) : LinearIndependent A fun i : Fin (f.natDegree + 1) => T^[i] f := by
  by_contra h_lin_indep_not_hyp
  obtain ⟨m, hm, core_arithmetic_eq_lem_15176⟩ := submodule_exists_of_lin_indep_lem (fun i => T^[i] f) h_lin_indep_not_hyp
  have hd : (⇑T)^[p] = ⇑derivative := funext hT
  have hle := matrix_linear_le_of_lin_indep_submodule_lem_2 (v := fun i : Fin m => T^[i] f) (deriv_nat_deg_eq_of_lin_indep_lem hf hp)
    fun i => by
      have hi := submodule_mem_lem_26 T h.smul core_arithmetic_eq_lem_15176 (p * i)
      rwa [Function.iterate_mul, hd] at hi
  omega

theorem CoreArithmeticNs1322.det_ne_zero_of_fin_place_matrix_lem (h : CoreArithmeticNs1322 T) (hT : ∀ f, T^[p] f = derivative f) {f : A[X]} (hf : f ≠ 0)
    (hp : f.natDegree < p) :
    (Matrix.of fun i k : Fin (f.natDegree + 1) => (T^[i] f).coeff k).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg0, h_le_hyp_15442⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hg0 (funext fun i => Fintype.linearIndependent_iff.1 (h.nat_deg_eq_of_lin_indep_deriv_lem hT hf hp) g ?_ i)
  rw [matrix_coeff_eq_of_nat_deg_sum_lem fun i => h.matrix_coeff_nat_deg_le_lem_2 f i, h_le_hyp_15442]
  simp
end polynomial

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearSaturationNs
