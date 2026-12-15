module
public import Proofs.MatrixLinear.CoreArithmeticNs172CombinatoricsGraphNs372
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticNs868
public import Proofs.PolynomialRings.CoreArithmeticNs172PrimeZmodEq

@[expose] public section

namespace Corollaries.CoreArithmeticNs172

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private lemma zmod_eq_lem_674 {p : ℕ} [NeZero p] (x : ZMod p) :
    zmodDef_408 p ^ x.val = ZMod.stdAddChar x := by
  conv_rhs => rw [← ZMod.natCast_zmod_val x, ← nsmul_one]
  rw [AddChar.map_nsmul_eq_pow]
  rfl

private lemma zmod_mem_lem_44 {p : ℕ} [Fact (1 < p)] (x : ZMod p) :
    (ZMod.stdAddChar x : ℂ) ∈ matrixZmodPrimeDef p := by
  rw [← zmod_eq_lem_674]
  refine Subring.pow_mem _ ?_ _
  unfold matrixZmodPrimeDef zmodDef_408
  exact Subring.subset_closure (Set.mem_singleton _)

private lemma zmod_eq_lem_274 {p : ℕ} [NeZero p] (x : ZMod p) :
    (ZMod.stdAddChar x : ℂ) ^ p = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

private lemma zmod_eq_lem_730 {p : ℕ} [NeZero p] (x : ZMod p) :
    (ZMod.stdAddChar x : ℂ) * ZMod.stdAddChar (-x) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private lemma sum_mem_lem_1022 (u : ℂ) (n : ℕ) :
    (1 - u) * ∑ j ∈ Finset.range (n + 1), (j : ℂ) * u ^ j =
      ∑ j ∈ Finset.range (n + 1), u ^ j - 1 - n * u ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun j => (j : ℂ) * u ^ j), mul_add, ih,
      Finset.sum_range_succ (fun j => u ^ j) (n + 1)]
    push_cast
    ring

private lemma zmod_exists_of_prime_lem_12 {p : ℕ} [Fact (1 < p)] {x x' : ZMod p} (h : x ≠ x') :
    ∃ y ∈ matrixZmodPrimeDef p, ((ZMod.stdAddChar x : ℂ) - ZMod.stdAddChar x') * y = p := by
  have hp := (matrix_linear_eq_lem_8250 p)
  set u : ℂ := ZMod.stdAddChar (x' - x) with hu
  have hu1 : u ≠ 1 := by
    intro h1
    rw [hu, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p)),
      ZMod.injective_stdAddChar.eq_iff] at h1
    exact h (sub_eq_zero.1 h1).symm
  have mvpoly_poly_ideal_exists_lem_42 : u ^ p = 1 := zmod_eq_lem_274 _
  have h_eq_hyp_9550 : ∑ j ∈ Finset.range p, u ^ j = 0 := by
    have := geom_sum_mul u p
    rw [mvpoly_poly_ideal_exists_lem_42, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hu1)
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have key := sum_mem_lem_1022 u (p - 1)
  rw [hp1, h_eq_hyp_9550, mvpoly_poly_ideal_exists_lem_42, Nat.cast_sub hp.one_le] at key
  refine ⟨ZMod.stdAddChar (-x) * -∑ j ∈ Finset.range p, (j : ℂ) * u ^ j, ?_, ?_⟩
  · refine Subring.mul_mem _ (zmod_mem_lem_44 _)
      (Subring.neg_mem _ (Subring.sum_mem _ fun j _ => ?_))
    exact Subring.mul_mem _ (natCast_mem _ j) (Subring.pow_mem _ (zmod_mem_lem_44 _) _)
  · have hx' : (ZMod.stdAddChar x' : ℂ) = ZMod.stdAddChar x * u := by
      rw [hu, ← AddChar.map_add_eq_mul, add_sub_cancel]
    rw [hx']
    calc _ = ((ZMod.stdAddChar x : ℂ) * ZMod.stdAddChar (-x)) *
          -((1 - u) * ∑ j ∈ Finset.range p, (j : ℂ) * u ^ j) := by ring
      _ = p := by rw [zmod_eq_lem_730, key]; push_cast; ring

private lemma coeff_eq_zero_lem_246 (p a : ℕ) (w : ℂ) :
    PowerSeries.coeff 0 (IsSumEqZeroPred28 p a w) =
      1 / 12 + (if a = 0 then w / (1 - w) ^ 2 else 0) := by
  simp [IsSumEqZeroPred28]

private lemma coeff_eq_lem_748 {p a N : ℕ} (w : ℂ) (hN : 0 < N) (h_step_hyp_62530 : N ≤ a)
    (h_lt_hyp_628 : N + a ≤ p) :
    PowerSeries.coeff N (IsSumEqZeroPred28 p a w) =
      (if N = a then w else 0) + (if N + a = p then w⁻¹ else 0) := by
  rw [IsSumEqZeroPred28, PowerSeries.coeff_mk, ite_eq_right hN.ne', zero_add]
  congr 1
  · by_cases h : N = a
    · subst h
      simp [hN, Nat.div_self hN]
    · rw [ite_eq_right h, ite_eq_right]
      rintro ⟨-, hd, -⟩
      exact h (le_antisymm h_step_hyp_62530 (Nat.le_of_dvd hN hd))
  · have h_abs_hyp_36 : ∀ n ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Icc 1 N,
        (k : ℂ) * ((if p * n * k + k * a = N then w ^ k else 0) +
          (if p * n * k = N + k * a then w⁻¹ ^ k else 0) - (if p * n * k = N then 2 else 0)) =
        if n = 1 ∧ k = 1 ∧ N + a = p then w⁻¹ else 0 := by
      intro n hn k hk
      rw [Finset.mem_Icc] at hn hk
      have hpn : p ≤ p * n * k :=
        calc p = p * 1 * 1 := by ring
          _ ≤ p * n * k := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn.1) hk.1
      rw [ite_eq_right (show ¬(p * n * k + k * a = N) by omega),
        ite_eq_right (show ¬(p * n * k = N) by omega), zero_add, sub_zero]
      by_cases h : n = 1 ∧ k = 1 ∧ N + a = p
      · obtain ⟨rfl, rfl, h3⟩ := h
        rw [ite_eq_left (by omega), ite_eq_left ⟨rfl, rfl, h3⟩]
        simp
      · rw [ite_eq_right h, ite_eq_right, mul_zero]
        intro he
        apply h
        have hap : a < p := by omega
        have hn1 : n = 1 := by
          by_contra coeff_ne_zero_of_val_lem
          have h2 : 2 ≤ n := by omega
          have e1 : p * n * k = n * (k * p) := by ring
          have e2 : 2 * (k * p) ≤ n * (k * p) := Nat.mul_le_mul_right _ h2
          have matrix_linear_eq_lem_9940 : k * a + k ≤ k * p :=
            calc k * a + k = k * (a + 1) := by ring
              _ ≤ k * p := Nat.mul_le_mul_left _ hap
          have matrix_linear_eq_lem_662 : p ≤ k * p := Nat.le_mul_of_pos_left p (by omega)
          omega
        subst hn1
        have schemes_curves_mem_lem_272 : k = 1 := by
          by_contra coeff_ne_zero_of_val_lem
          have h2 : 2 ≤ k := by omega
          have e1 : p * 1 * k = k * p := by ring
          have e2 := Nat.mul_le_mul_right (p - a) h2
          rw [Nat.mul_sub, Nat.mul_sub] at e2
          have matrix_linear_eq_lem_9940 : k * a ≤ k * p := Nat.mul_le_mul_left _ hap.le
          omega
        subst schemes_curves_mem_lem_272
        exact ⟨rfl, rfl, by omega⟩
    rw [Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => h_abs_hyp_36 n hn k hk]
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨le_rfl, hN⟩
    rw [Finset.sum_eq_single_of_mem 1 h1 fun n _ hn =>
        Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hn h.1,
      Finset.sum_eq_single_of_mem 1 h1 fun k _ hk => ite_eq_right fun h => hk h.2.1]
    simp

private lemma coeff_eq_zero_lem_254 {p a N : ℕ} (w : ℂ) (ha : a ≠ 0) (h_step_hyp_62530 : N < a)
    (h_lt_hyp_628 : N + a < p) :
    PowerSeries.coeff N (IsSumEqZeroPred28 p a w) = if N = 0 then 1 / 12 else 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [coeff_eq_zero_lem_246, ite_eq_right ha, add_zero, ite_eq_left rfl]
  · rw [coeff_eq_lem_748 w hN h_step_hyp_62530.le h_lt_hyp_628.le, ite_eq_right h_step_hyp_62530.ne, ite_eq_right h_lt_hyp_628.ne,
      add_zero, ite_eq_right hN.ne']

private lemma coeff_lt_lem_40 {p a : ℕ} (w : ℂ) (ha : a ≠ 0) (hap : a < p)
    (h2 : 2 * a ≠ p) :
    PowerSeries.coeff (min a (p - a)) (IsSumEqZeroPred28 p a w) = if a < p - a then w else w⁻¹ := by
  rw [coeff_eq_lem_748 w (by omega) (min_le_left _ _) (by omega)]
  by_cases h : a < p - a
  · rw [ite_eq_left h, min_eq_left h.le, ite_eq_left rfl, ite_eq_right (by omega), add_zero]
  · rw [ite_eq_right h, min_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      zero_add]

private lemma zmod_eq_lem_616 {p : ℕ} [NeZero p] (v : Fin 2 → ZMod p) :
    zmodDef_114 p v = IsSumEqZeroPred28 p (v 1).val (ZMod.stdAddChar (-(v 0))) := by
  rw [zmodDef_114, zmod_eq_lem_674, AddChar.map_neg_eq_inv]

private lemma zmod_eq_lem_236 {p : ℕ} [NeZero p] (x : ZMod p) :
    (ZMod.stdAddChar (-x) : ℂ)⁻¹ = ZMod.stdAddChar x := by
  rw [← AddChar.map_neg_eq_inv, neg_neg]

private lemma zmod_ne_zero_lem_94 {p : ℕ} [NeZero p] {x : ZMod p} (hx : x ≠ 0) :
    (1 : ℂ) - ZMod.stdAddChar x ≠ 0 := by
  rw [sub_ne_zero, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p)), Ne,
    ZMod.injective_stdAddChar.eq_iff]
  exact fun h => hx h.symm

private lemma complex_analytic_eq_lem_190 {p : ℕ} {v w : Fin 2 → ZMod p} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w :=
  funext_iff.2 (Fin.forall_fin_two.2 ⟨h0, h1⟩)

theorem coeff_exists_of_prime_zmod_lem (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ (r m : ℕ) (y : ℂ), y ∈ matrixZmodPrimeDef p ∧ r ≤ p ∧
      (∀ N < r, PowerSeries.coeff N (zmodDef_114 p a - zmodDef_114 p b) = 0) ∧
      PowerSeries.coeff r (zmodDef_114 p a - zmodDef_114 p b) * y = (p : ℂ) ^ m := by
  have hA := ZMod.val_lt (a 1)
  have hB := ZMod.val_lt (b 1)
  have witt_subspace_eq_zero_lem_174 : ∀ v : Fin 2 → ZMod p, v ≠ 0 → (v 1).val = 0 → v 0 ≠ 0 := fun v core_arithmetic_eq_lem_15176 h1 h0 =>
    core_arithmetic_eq_lem_15176 (complex_analytic_eq_lem_190 h0 ((ZMod.val_eq_zero _).1 h1))
  have hmem : ∀ x : ZMod p, (1 : ℂ) - ZMod.stdAddChar x ∈ matrixZmodPrimeDef p := fun x =>
    Subring.sub_mem _ (Subring.one_mem _) (zmod_mem_lem_44 x)
  rw [zmod_eq_lem_616 a, zmod_eq_lem_616 b]
  by_cases h_ne_zero_hyp_1368 : (a 1).val = 0
  · have polynomial_rings_lt_lem_106 := zmod_ne_zero_lem_94 (neg_ne_zero.2 (witt_subspace_eq_zero_lem_174 a ha h_ne_zero_hyp_1368))
    by_cases hB0 : (b 1).val = 0
    ·
      have hb1 := zmod_ne_zero_lem_94 (neg_ne_zero.2 (witt_subspace_eq_zero_lem_174 b hb hB0))
      have h_le_hyp_6916 : a 1 = 0 := (ZMod.val_eq_zero _).1 h_ne_zero_hyp_1368
      have h_le_hyp_7696 : b 1 = 0 := (ZMod.val_eq_zero _).1 hB0
      obtain ⟨core_arithmetic_le_lem_1694, hy1, he1⟩ := zmod_exists_of_prime_lem_12 (p := p) (x := -(a 0)) (x' := -(b 0))
        fun h => hab (complex_analytic_eq_lem_190 (neg_inj.1 h) (h_le_hyp_6916.trans h_le_hyp_7696.symm))
      obtain ⟨y2, hy2, matrix_linear_eq_lem_6442⟩ := zmod_exists_of_prime_lem_12 (p := p) (x := 0) (x' := -(a 0) + -(b 0))
        fun h => hab' (complex_analytic_eq_lem_190 (by rw [Pi.neg_apply]; linear_combination h)
          (by rw [Pi.neg_apply, h_le_hyp_6916, h_le_hyp_7696, neg_zero]))
      rw [AddChar.map_zero_eq_one, AddChar.map_add_eq_mul] at matrix_linear_eq_lem_6442
      refine ⟨0, 2, (1 - ZMod.stdAddChar (-(a 0))) ^ 2 * (1 - ZMod.stdAddChar (-(b 0))) ^ 2 *
        core_arithmetic_le_lem_1694 * y2, ?_, Nat.zero_le _, fun N hN => absurd hN (Nat.not_lt_zero _), ?_⟩
      · exact Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (Subring.pow_mem _
          (hmem _) _) (Subring.pow_mem _ (hmem _) _)) hy1) hy2
      · rw [map_sub, coeff_eq_zero_lem_246, coeff_eq_zero_lem_246, ite_eq_left h_ne_zero_hyp_1368,
          ite_eq_left hB0]
        calc _ = ((ZMod.stdAddChar (-(a 0)) - ZMod.stdAddChar (-(b 0))) * core_arithmetic_le_lem_1694) *
              ((1 - ZMod.stdAddChar (-(a 0)) * ZMod.stdAddChar (-(b 0))) * y2) := by
              field_simp
              ring
          _ = (p : ℂ) ^ 2 := by rw [he1, matrix_linear_eq_lem_6442]; ring
    ·
      refine ⟨0, 0, ZMod.stdAddChar (a 0) * (1 - ZMod.stdAddChar (-(a 0))) ^ 2,
        Subring.mul_mem _ (zmod_mem_lem_44 _) (Subring.pow_mem _ (hmem _) _), Nat.zero_le _,
        fun N hN => absurd hN (Nat.not_lt_zero _), ?_⟩
      rw [map_sub, coeff_eq_zero_lem_246, coeff_eq_zero_lem_246, ite_eq_left h_ne_zero_hyp_1368,
        ite_eq_right hB0]
      calc _ = (ZMod.stdAddChar (-(a 0)) : ℂ) * ZMod.stdAddChar (a 0) := by
            field_simp
            ring
        _ = (p : ℂ) ^ 0 := by rw [mul_comm, zmod_eq_lem_730, pow_zero]
  by_cases hB0 : (b 1).val = 0
  ·
    have hb1 := zmod_ne_zero_lem_94 (neg_ne_zero.2 (witt_subspace_eq_zero_lem_174 b hb hB0))
    refine ⟨0, 0, -(ZMod.stdAddChar (b 0) * (1 - ZMod.stdAddChar (-(b 0))) ^ 2),
      Subring.neg_mem _ (Subring.mul_mem _ (zmod_mem_lem_44 _) (Subring.pow_mem _ (hmem _) _)),
      Nat.zero_le _, fun N hN => absurd hN (Nat.not_lt_zero _), ?_⟩
    rw [map_sub, coeff_eq_zero_lem_246, coeff_eq_zero_lem_246, ite_eq_right h_ne_zero_hyp_1368,
      ite_eq_left hB0]
    calc _ = (ZMod.stdAddChar (-(b 0)) : ℂ) * ZMod.stdAddChar (b 0) := by
          field_simp
          ring
      _ = (p : ℂ) ^ 0 := by rw [mul_comm, zmod_eq_lem_730, pow_zero]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ N < min (min (a 1).val (p - (a 1).val)) (min (b 1).val (p - (b 1).val)),
      PowerSeries.coeff N (IsSumEqZeroPred28 p (a 1).val (ZMod.stdAddChar (-(a 0))) -
        IsSumEqZeroPred28 p (b 1).val (ZMod.stdAddChar (-(b 0)))) = 0 := by
    intro N hN
    rw [map_sub, coeff_eq_zero_lem_254 _ h_ne_zero_hyp_1368 (by omega) (by omega),
      coeff_eq_zero_lem_254 _ hB0 (by omega) (by omega), sub_self]
  rcases lt_trichotomy (min (a 1).val (p - (a 1).val)) (min (b 1).val (p - (b 1).val)) with
    hlt | heq | hgt
  ·
    have h_step_hyp_25644 : 2 * (a 1).val ≠ p := by omega
    refine ⟨_, 0, if (a 1).val < p - (a 1).val then ZMod.stdAddChar (a 0)
      else ZMod.stdAddChar (-(a 0)), ?_, by omega, polynomial_rings_le_of_mvpoly_poly_lem_152, ?_⟩
    · split_ifs <;> exact zmod_mem_lem_44 _
    · rw [min_eq_left hlt.le, map_sub, coeff_lt_lem_40 _ h_ne_zero_hyp_1368 hA h_step_hyp_25644,
        coeff_eq_zero_lem_254 _ hB0 (by omega) (by omega),
        ite_eq_right (show ¬(min (a 1).val (p - (a 1).val) = 0) by omega), sub_zero,
        zmod_eq_lem_236, pow_zero]
      split_ifs
      · rw [mul_comm, zmod_eq_lem_730]
      · exact zmod_eq_lem_730 _
  · by_cases h_step_hyp_34306 : 2 * (a 1).val = p
    ·
      have h_step_hyp_13094 : a 1 = b 1 := ZMod.val_injective p (by omega)
      have h_eq_zero_hyp_118 : (b 1) + b 1 = 0 := by
        have : ((2 * (b 1).val : ℕ) : ZMod p) = 0 := by
          rw [show 2 * (b 1).val = p by omega, ZMod.natCast_self]
        push_cast [ZMod.natCast_zmod_val] at this
        rw [← two_mul]; exact this
      have hneg : (-b) 1 = b 1 := by rw [Pi.neg_apply]; exact neg_eq_of_add_eq_zero_right h_eq_zero_hyp_118
      obtain ⟨core_arithmetic_le_lem_1694, hy1, he1⟩ := zmod_exists_of_prime_lem_12 (p := p) (x := -(a 0)) (x' := -(b 0))
        fun h => hab (complex_analytic_eq_lem_190 (neg_inj.1 h) h_step_hyp_13094)
      obtain ⟨y2, hy2, matrix_linear_eq_lem_6442⟩ := zmod_exists_of_prime_lem_12 (p := p) (x := 0) (x' := a 0 + b 0)
        fun h => hab' (complex_analytic_eq_lem_190 (by rw [Pi.neg_apply]; linear_combination -h)
          (by rw [hneg]; exact h_step_hyp_13094))
      rw [AddChar.map_zero_eq_one, AddChar.map_add_eq_mul, ← zmod_eq_lem_236 (a 0),
        ← zmod_eq_lem_236 (b 0)] at matrix_linear_eq_lem_6442
      have hw : (ZMod.stdAddChar (-(a 0)) : ℂ) * (ZMod.stdAddChar (-(a 0)))⁻¹ = 1 := by
        rw [zmod_eq_lem_236, mul_comm, zmod_eq_lem_730]
      have hw' : (ZMod.stdAddChar (-(b 0)) : ℂ) * (ZMod.stdAddChar (-(b 0)))⁻¹ = 1 := by
        rw [zmod_eq_lem_236, mul_comm, zmod_eq_lem_730]
      refine ⟨_, 2, core_arithmetic_le_lem_1694 * y2, Subring.mul_mem _ hy1 hy2, by omega, polynomial_rings_le_of_mvpoly_poly_lem_152, ?_⟩
      rw [show min (min (a 1).val (p - (a 1).val)) (min (b 1).val (p - (b 1).val)) = (a 1).val
          by omega, map_sub, coeff_eq_lem_748 _ (by omega) le_rfl (by omega),
        coeff_eq_lem_748 (a := (b 1).val) _ (by omega) (by omega) (by omega),
        ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      calc _ = ((ZMod.stdAddChar (-(a 0)) - ZMod.stdAddChar (-(b 0))) * core_arithmetic_le_lem_1694) *
            ((1 - (ZMod.stdAddChar (-(a 0)) : ℂ)⁻¹ * (ZMod.stdAddChar (-(b 0)))⁻¹) * y2) := by
            linear_combination (core_arithmetic_le_lem_1694 * y2) * ((ZMod.stdAddChar (-(b 0)) : ℂ)⁻¹ * hw -
              (ZMod.stdAddChar (-(a 0)) : ℂ)⁻¹ * hw')
        _ = (p : ℂ) ^ 2 := by rw [he1, matrix_linear_eq_lem_6442]; ring
    ·
      have h_step_hyp_25644 : 2 * (a 1).val ≠ p := h_step_hyp_34306
      have h2B : 2 * (b 1).val ≠ p := by omega
      obtain ⟨x, x', hxx, hx, hx'⟩ : ∃ x x' : ZMod p, x ≠ x' ∧
          (if (a 1).val < p - (a 1).val then (ZMod.stdAddChar (-(a 0)) : ℂ)
            else (ZMod.stdAddChar (-(a 0)))⁻¹) = ZMod.stdAddChar x ∧
          (if (b 1).val < p - (b 1).val then (ZMod.stdAddChar (-(b 0)) : ℂ)
            else (ZMod.stdAddChar (-(b 0)))⁻¹) = ZMod.stdAddChar x' := by
        have h_step_hyp_50286 : (a 1).val = (b 1).val → a 1 = b 1 := fun h => ZMod.val_injective p h
        have h_eq_hyp_3362 : (a 1).val + (b 1).val = p → a 1 = -(b 1) := fun h => by
          have : (((a 1).val + (b 1).val : ℕ) : ZMod p) = 0 := by rw [h, ZMod.natCast_self]
          push_cast [ZMod.natCast_zmod_val] at this
          exact eq_neg_of_add_eq_zero_left this
        simp only [zmod_eq_lem_236]
        by_cases hAs : (a 1).val < p - (a 1).val <;> by_cases hBs : (b 1).val < p - (b 1).val
        · exact ⟨-(a 0), -(b 0), fun h => hab (complex_analytic_eq_lem_190 (neg_inj.1 h) (h_step_hyp_50286 (by omega))),
            by simp [hAs], by simp [hBs]⟩
        · have h1 : a 1 = (-b) 1 := by rw [Pi.neg_apply]; exact h_eq_hyp_3362 (by omega)
          exact ⟨-(a 0), b 0, fun h => hab' (complex_analytic_eq_lem_190 (by rw [Pi.neg_apply, ← h, neg_neg]) h1),
            by simp [hAs], by simp [hBs]⟩
        · have h1 : a 1 = (-b) 1 := by rw [Pi.neg_apply]; exact h_eq_hyp_3362 (by omega)
          exact ⟨a 0, -(b 0), fun h => hab' (complex_analytic_eq_lem_190 (by rw [Pi.neg_apply, h]) h1),
            by simp [hAs], by simp [hBs]⟩
        · exact ⟨a 0, b 0, fun h => hab (complex_analytic_eq_lem_190 h (h_step_hyp_50286 (by omega))), by simp [hAs],
            by simp [hBs]⟩
      obtain ⟨y, hy, he⟩ := zmod_exists_of_prime_lem_12 hxx
      refine ⟨_, 1, y, hy, by omega, polynomial_rings_le_of_mvpoly_poly_lem_152, ?_⟩
      rw [min_eq_left heq.le, map_sub, coeff_lt_lem_40 _ h_ne_zero_hyp_1368 hA h_step_hyp_25644, heq,
        coeff_lt_lem_40 _ hB0 hB h2B, hx, hx', he, pow_one]
  ·
    have h2B : 2 * (b 1).val ≠ p := by omega
    refine ⟨_, 0, -(if (b 1).val < p - (b 1).val then ZMod.stdAddChar (b 0)
      else ZMod.stdAddChar (-(b 0))), ?_, by omega, polynomial_rings_le_of_mvpoly_poly_lem_152, ?_⟩
    · split_ifs <;> exact Subring.neg_mem _ (zmod_mem_lem_44 _)
    · rw [min_eq_right hgt.le, map_sub, coeff_eq_zero_lem_254 _ h_ne_zero_hyp_1368 (by omega) (by omega),
        ite_eq_right (show ¬(min (b 1).val (p - (b 1).val) = 0) by omega),
        coeff_lt_lem_40 _ hB0 hB h2B, zero_sub,
        zmod_eq_lem_236, pow_zero, neg_mul_neg]
      split_ifs
      · rw [mul_comm, zmod_eq_lem_730]
      · exact zmod_eq_lem_730 _

end Corollaries.CoreArithmeticNs172
