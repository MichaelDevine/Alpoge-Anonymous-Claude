import Mathlib
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.aux_sym_5531
open IsNilpotent hiding pow_succ
section
variable {A : Type} [Ring A] [Module ℚ A]
theorem aux_lem_14521 {x : A} (h : IsNilpotent x) : ∃ c, exp x = 1 + x + x * x * c ∧ ∀ y, Commute y x → Commute y c := by
  obtain ⟨k, hk⟩ := h
  refine ⟨∑ i ∈ Finset.range k, (((i + 1 + 1).factorial : ℕ) : ℚ)⁻¹ • x ^ i, ?_,
    fun y e => Commute.sum_right _ _ _ fun i _ => (e.pow_right i).smul_right _⟩
  rw [exp_eq_sum (k := k + 1 + 1) (by rw [pow_succ, pow_succ, hk, zero_mul, zero_mul]), Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.mul_sum]
  simp only [pow_succ', mul_assoc, mul_smul_comm, pow_zero, mul_one, zero_add, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul]
  abel
theorem exp_lem_35 {x y : A} (k : Commute y x) : Commute y (exp x) := Commute.sum_right _ _ _ fun i _ => (k.pow_right i).smul_right _
theorem exp_eq_zero_lem_5 (k : ℕ) : ∀ x : A, x ^ (k + 1) = 0 → ∃ N, IsNilpotent N ∧ exp N = 1 + x ∧ ∀ y, Commute y x → Commute y N := by
  induction k with
  | zero => exact fun x h => ⟨0, .zero, by rw [exp_zero, ← pow_one x, h, add_zero], fun y _ => .zero_right y⟩
  | succ k ih =>
    intro x h
    have aux_sym_8270 : IsNilpotent x := ⟨_, h⟩
    obtain ⟨c, e, hc⟩ := aux_lem_14521 aux_sym_8270.neg
    have d : ∀ y, Commute y x → Commute y (c - 1 + x * c) := fun y f =>
      ((hc y f.neg_right).sub_right (.one_right y)).add_right (f.mul_right (hc y f.neg_right))
    obtain ⟨N, n1, aux_sym_6544, aux_sym_1186⟩ := ih (x * x * (c - 1 + x * c)) (by
      rw [((d x rfl).mul_left (d x rfl)).mul_pow, ← pow_two, ← pow_mul, pow_eq_zero_of_le (by omega) h, zero_mul])
    have aux_sym_9071 : ∀ y, Commute y x → Commute y N := fun y f => aux_sym_1186 y ((f.mul_right f).mul_right (d y f))
    refine ⟨N + x, (aux_sym_9071 x rfl).symm.isNilpotent_add n1 aux_sym_8270, ?_, fun y f => (aux_sym_9071 y f).add_right f⟩
    rw [exp_add_of_commute (aux_sym_9071 x rfl).symm n1 aux_sym_8270, aux_sym_6544, show 1 + x * x * (c - 1 + x * c) = (1 + x) * exp (-x) by rw [e]; noncomm_ring,
      mul_assoc, exp_neg_mul_exp_self aux_sym_8270, mul_one]
end
variable {K : Type} [Field K]
section
variable {V : Type} [AddCommGroup V] [Module K V]
theorem submodule_eq_zero_of_linear_map_lem {T : Module.End K V} (h : T.IsSemisimple) (M : V →ₗ[K] V) (c : ∀ v, M v = 0 → M (T v) = 0) :
    ∃ q : Submodule K V, (∀ v ∈ q, T v ∈ q) ∧ (∀ v ∈ q, M v = 0 → v = 0) ∧ ∀ v, ∃ w ∈ q, M w = M v := by
  obtain ⟨q, a, b⟩ := Module.End.isSemisimple_iff.1 h (LinearMap.ker M) ((Module.End.mem_invtSubmodule _).2 fun v aux_sym_6589 => c v aux_sym_6589)
  refine ⟨q, fun v aux_sym_6589 => (Module.End.mem_invtSubmodule _).1 a aux_sym_6589, fun v p r => Submodule.disjoint_def.1 b.disjoint v r p, fun v => ?_⟩
  obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.1 (show v ∈ LinearMap.ker M ⊔ q by rw [b.sup_eq_top]; trivial)
  exact ⟨w, hw, by rw [map_add, LinearMap.mem_ker.1 hk, zero_add]⟩
theorem aux_sym_7980 {D M : Module.End K V} (h : D.IsSemisimple) (n : IsNilpotent M) (c : Commute D M) {β : V} (e : D β = M β) : D β = 0 := by
  have p : ∀ k, (D ^ k) β = (M ^ k) β := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Module.End.mul_apply, e, ← Module.End.mul_apply, (c.pow_left k).eq, Module.End.mul_apply, ih, pow_succ',
        Module.End.mul_apply]
  obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := submodule_eq_zero_of_linear_map_lem h D fun v z => by rw [z, map_zero]
  have r : ∀ k, ∀ w ∈ q, (D ^ k) w = 0 → w = 0 := fun k => by
    induction k with
    | zero => exact fun _ _ z => z
    | succ k ih => exact fun w a z => aux_sym_1492 w a (ih _ (aux_sym_1323 w a) (by rwa [pow_succ, Module.End.mul_apply] at z))
  obtain ⟨w, a, b⟩ := aux_sym_4257 β
  obtain ⟨k, hk⟩ := n
  rw [← b]
  exact r k _ (aux_sym_1323 w a) (by rw [b, ← Module.End.mul_apply, ← pow_succ, p, pow_succ, hk, zero_mul]; rfl)
variable {A : Type} [Ring A] [Algebra K A] {Φ : A →ₗ[K] Module.End K V}
variable (Φ) in
structure aux_sym_1634 : Prop where
  one : Φ 1 = 1
  mul : ∀ {a b}, Commute a b → Φ (a * b) = Φ a * Φ b
theorem aux_sym_1634.pow (h : aux_sym_1634 Φ) (a) (k : ℕ) : Φ (a ^ k) = Φ a ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, h.one]
  | succ k ih => rw [pow_succ, pow_succ, h.mul ((Commute.refl a).pow_left k), ih]
theorem aux_sym_1634.aux_lem_290 (h : aux_sym_1634 Φ) {a b} (c : Commute a b) : Commute (Φ a) (Φ b) := (h.mul c).symm.trans (c.eq ▸ h.mul c.symm)
theorem aux_sym_1634.aux_sym_209 (h : aux_sym_1634 Φ) {a} (n : IsNilpotent a) : IsNilpotent (Φ a) := n.imp fun k e => by rw [← h.pow, e, map_zero]
theorem aux_sym_1634.aux_sym_9323 (h : aux_sym_1634 Φ) {a} {p : Polynomial K} (s : Squarefree p) (e : Polynomial.aeval a p = 0) : (Φ a).IsSemisimple :=
  Module.End.isSemisimple_of_squarefree_aeval_eq_zero s (by
    rw [Polynomial.aeval_eq_sum_range] at e ⊢
    simpa only [map_sum, map_smul, h.pow, map_zero] using congrArg Φ e)
variable [Module ℚ A] [Module ℚ (Module.End K V)]
theorem aux_sym_1634.exp (h : aux_sym_1634 Φ) {a} (n : IsNilpotent a) : Φ (exp a) = exp (Φ a) := by
  obtain ⟨k, e⟩ := n
  rw [exp_eq_sum e, exp_eq_sum (k := k) (by rw [← h.pow, e, map_zero]), map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_rat_smul, h.pow]
theorem aux_decl_453 [FiniteDimensional K V] [PerfectField K] {L P R : A →ₗ[K] Module.End K V} (hL : aux_sym_1634 L) (hP : aux_sym_1634 P) (hR : aux_sym_1634 R)
    (lp : ∀ a b, Commute (L a) (P b)) (aux_sym_8942 : ∀ a b, Commute (L a) (R b)) (pr : ∀ a b, Commute (P a) (R b)) {s s' N : A} (i : s' * s = 1)
    (i' : s * s' = 1) (c : Commute s N) (n : IsNilpotent N) {p : Polynomial K} (sq : Squarefree p) (e : Polynomial.aeval s p = 0) {β : V}
    (h : L (s * IsNilpotent.exp N) β = (P (s * IsNilpotent.exp N) * R (s * IsNilpotent.exp N)) β) :
    L s β = (P s * R s) β ∧ L N β = (P N + R N) β := by
  have n1 := (pr N N).isNilpotent_add (hP.aux_sym_209 n) (hR.aux_sym_209 n)
  have c1 := (lp N N).add_right (aux_sym_8942 N N)
  have aux_sym_6544 := c1.isNilpotent_sub (hL.aux_sym_209 n) n1
  have c2 : Commute (L N - (P N + R N)) (P N + R N) := c1.sub_left rfl
  have aux_sym_2778 : Commute (L s) (P N + R N) := (lp s N).add_right (aux_sym_8942 s N)
  have y2 : Commute (P s * R s) (P N + R N) := ((hP.aux_lem_290 c).add_right (pr s N)).mul_left ((pr N s).symm.add_right (hR.aux_lem_290 c))
  have x1 : Commute (L s) (L N - (P N + R N)) := (hL.aux_lem_290 c).sub_right aux_sym_2778
  have aux_sym_9368 : Commute (P s * R s) (L N - (P N + R N)) := ((lp N s).mul_right (aux_sym_8942 N s)).symm.sub_right y2
  have aux_sym_10146 := (lp s s).mul_right (aux_sym_8942 s s)
  rw [hL.mul (exp_lem_35 c), hP.mul (exp_lem_35 c), hR.mul (exp_lem_35 c), (pr _ s).mul_mul_mul_comm, hL.exp n, hP.exp n, hR.exp n,
    ← exp_add_of_commute (pr N N) (hP.aux_sym_209 n) (hR.aux_sym_209 n), ← add_sub_cancel (P N + R N) (L N),
    exp_add_of_commute c2.symm n1 aux_sym_6544, ← mul_assoc, (exp_lem_35 aux_sym_2778).eq, (exp_lem_35 y2).eq, mul_assoc, Module.End.mul_apply,
    Module.End.mul_apply (IsNilpotent.exp _)] at h
  have h := ((Module.End.isUnit_iff _).1 (isUnit_exp n1)).1 h
  rw [← sub_eq_zero (a := L N β), ← LinearMap.sub_apply]
  generalize L N - (P N + R N) = X at *
  have aux_sym_10046 := (exp_lem_35 x1).sub_right (.one_right _)
  have e1 : (P s * R s - L s) β = (L s * (IsNilpotent.exp X - 1)) β := by
    rw [mul_sub, mul_one, LinearMap.sub_apply, LinearMap.sub_apply, h]
  have e2 := aux_sym_7980 (.sub_of_commute aux_sym_10146.symm (.mul_of_commute (pr s s) (hP.aux_sym_9323 sq e) (hR.aux_sym_9323 sq e)) (hL.aux_sym_9323 sq e))
    ((isNilpotent_exp_sub_one aux_sym_6544).imp fun k z => by rw [aux_sym_10046.mul_pow, z, mul_zero])
    ((aux_sym_10146.symm.sub_left rfl).mul_right (((exp_lem_35 aux_sym_9368).sub_right (.one_right _)).sub_left aux_sym_10046)) e1
  refine ⟨(sub_eq_zero.1 e2).symm, ?_⟩
  obtain ⟨d, d1, d2⟩ := aux_lem_14521 aux_sym_6544
  have aux_sym_7858 := congrArg (L s') (e1.symm.trans e2)
  rw [← Module.End.mul_apply, ← mul_assoc, ← hL.mul (i.trans i'.symm), i, hL.one, one_mul, map_zero, d1,
    show 1 + X + X * X * d - 1 = (1 + X * d) * X by rw [add_mul, mul_assoc X d, ← (d2 X rfl).eq]; noncomm_ring, Module.End.mul_apply] at aux_sym_7858
  exact ((Module.End.isUnit_iff _).1 (IsNilpotent.isUnit_one_add (aux_sym_6544.imp fun k z => by rw [(d2 X rfl).mul_pow, z, zero_mul]))).1
    (aux_sym_7858.trans (map_zero _).symm)
end
variable {A : Type} [Ring A] [Algebra K A] {E X Y : A}
theorem aux_lem_18595 [CharZero K] (n : IsNilpotent E) (h : E * X = X * E + Y) (c : Commute E Y) : IsNilpotent Y := by
  obtain ⟨δ, d, k, hk⟩ : ∃ δ : Module.End K A, (∀ M, δ M = E * M - M * E) ∧ IsNilpotent δ := ⟨_, fun _ => rfl,
    (LinearMap.commute_mulLeft_right E E).isNilpotent_sub ((LinearMap.isNilpotent_mulLeft_iff K E).2 n)
      ((LinearMap.isNilpotent_mulRight_iff K E).2 n)⟩
  have d1 : ∀ M, δ (M * X) = δ M * X + M * Y := fun M => by rw [d, d, sub_mul, mul_assoc M E, h]; noncomm_ring
  have d2 : ∀ M, δ (M * Y) = δ M * Y := fun M => by rw [d, d, sub_mul, mul_assoc M E, c.eq]; noncomm_ring
  have f1 : ∀ (k : ℕ) M, (δ ^ (k + 1)) (M * X) = (δ ^ (k + 1)) M * X + (k + 1 : K) • ((δ ^ k) M * Y) := fun k M => by
    induction k with
    | zero => simp [d1]
    | succ k ih =>
      rw [pow_succ' δ (k + 1), Module.End.mul_apply, ih, map_add, map_smul, d1, d2, Module.End.mul_apply, pow_succ' δ k, Module.End.mul_apply]
      push_cast; module
  have f2 : ∀ k : ℕ, (δ ^ k) (X ^ k) = (k.factorial : K) • Y ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ X, f1, pow_succ' δ, Module.End.mul_apply, ih, map_smul, d, (c.pow_right k).eq, sub_self, smul_zero, zero_mul, zero_add,
        smul_mul_assoc, smul_smul, ← pow_succ, Nat.factorial_succ]
      push_cast; rfl
  have := f2 k
  rw [hk] at this
  exact ⟨k, (smul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 k.factorial_ne_zero)⟩
variable (K) in
theorem aux_lem_32594 [CharZero K] (n : IsNilpotent E) (h : E * X = X * E + Y) (c : Commute E Y) : IsNilpotent (X * E) := by
  obtain ⟨m, hm⟩ := aux_lem_18595 (K := K) n h c
  have g1 : ∀ p : ℕ, E ^ p * (X * E) = (X * E + (p : K) • Y) * E ^ p := fun p => by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [mul_add, ← mul_assoc, h, mul_smul_comm, c.eq, add_mul, add_mul, smul_mul_assoc]
      push_cast; module
  have g2 : ∀ p j : ℕ, ∃ a, E ^ p * (X * E) ^ j = a * E ^ (p + 1) + ((p : K) • Y) ^ j * E ^ p := fun p j => by
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨a, e⟩ := ih
      refine ⟨a * (X * E + ((p + 1 : ℕ) : K) • Y) + ((p : K) • Y) ^ j * X, ?_⟩
      rw [pow_succ (X * E), ← mul_assoc, e, add_mul, mul_assoc a, mul_assoc _ (E ^ p), g1, g1, pow_succ (_ • Y), pow_succ' E p]
      noncomm_ring
  have aux_sym_8244 : ∀ p : ℕ, ∃ a, ((X * E) ^ m) ^ p = a * E ^ p := fun p => by
    induction p with
    | zero => exact ⟨1, by simp⟩
    | succ p ih =>
      obtain ⟨a, e⟩ := ih
      obtain ⟨b, f⟩ := g2 p m
      exact ⟨a * b, by rw [pow_succ, e, mul_assoc, f, smul_pow, hm, smul_zero, zero_mul, add_zero, mul_assoc]⟩
  obtain ⟨k, hk⟩ := n
  obtain ⟨a, e⟩ := aux_sym_8244 k
  exact ⟨m * k, by rw [pow_mul, e, hk, mul_zero]⟩
theorem aux_eq_lem_3277 (h : E * X = X * E + Y) (c : E * Y = Y * E - (2 : K) • E) (i : ℕ) :
    E ^ (i + 1) * X = X * E ^ (i + 1) + (i + 1 : K) • (Y * E ^ i) - ((i + 1) * i : K) • E ^ i := by
  induction i with
  | zero => simp [h]
  | succ i ih =>
    rw [pow_succ' E (i + 1), mul_assoc, ih, mul_sub, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc E X, ← mul_assoc E Y, h, c, add_mul,
      sub_mul, smul_mul_assoc, mul_assoc, mul_assoc, ← pow_succ' E i]
    push_cast; module

end aux_sym_6671.aux_sym_5566.aux_sym_5531
