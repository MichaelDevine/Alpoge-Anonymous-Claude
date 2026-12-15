import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5
import Proofs.CoreArithmetic.CoreArithmeticNs3952CoreArithmeticEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs578CoreArithmeticEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphBasicNBasicCombinatoricsGraphEq

open Equiv Equiv.Perm Function Finset Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.ConvexMeasureConeNs2.CombinatoricsGraphBasicNs

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52



section Core
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma abs_lt_lem_420 {col : Fin (d + 2) → ℕ} :
    coreArithmeticDef_36 ({j | col j < 0} : Finset (Fin (d + 2))) = 1 := by
  have h : ({j | col j < 0} : Finset (Fin (d + 2))) = ∅ := by
    ext j
    simp
  rw [h, mono_abs_le_lem_8]

omit [Fintype V] in
private lemma abs_lt_lem_336 {ε : Fin (d + 2) → Sym2 V} {col : Fin (d + 2) → ℕ} {v : V}
    (hno : ∀ n t : ℕ, ¬MatrixLinearNs2764 ε univ v (coreArithmeticDef_36 univ ^ n * coreArithmeticDef_36 ({j | col j ≤ t} : Finset (Fin (d + 2)))))
    (n t : ℕ) : ∃ m : ℤ, derivDef_8 ε v (coreArithmeticDef_36 univ ^ n * coreArithmeticDef_36 ({j | col j < t} : Finset (Fin (d + 2)))) =
      derivDef_8 ε v (coreArithmeticDef_36 univ ^ m) := by
  rcases t with _ | s
  · refine ⟨n, ?_⟩
    rw [abs_lt_lem_420, mul_one, zpow_natCast]
  · have h := hno n s
    unfold MatrixLinearNs2764 at h
    push Not at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    convert hm using 4
    ext j
    simp only [mem_filter, mem_univ, true_and]
    omega

private lemma core_arithmetic_le_lem_6356 (hW : IsCombinatoricsGraphMemPred) {ε : Fin (d + 2) → Sym2 V} (hr : IsCombinatoricsGraphExistsPred4 ε) {col : Fin (d + 2) → ℕ}
    (hcol : Monotone col) {v : V}
    (hno : ∀ n t : ℕ, ¬MatrixLinearNs2764 ε univ v (coreArithmeticDef_36 univ ^ n * coreArithmeticDef_36 ({j | col j ≤ t} : Finset (Fin (d + 2)))))
    (w : V) (t : ℕ) : ∃ m : ℤ, derivDef_8 ε w (coreArithmeticDef_36 ({j | col j = t} : Finset (Fin (d + 2)))) =
      derivDef_8 ε w (coreArithmeticDef_36 univ ^ m) := by
  obtain ⟨n, hn⟩ := hr.2 v (combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 ({j | col j < t} : Finset (Fin (d + 2))))⁻¹)
  obtain ⟨m₀, h₀⟩ := abs_lt_lem_336 hno n t
  obtain ⟨m₁, h₁⟩ := abs_lt_lem_336 hno n (t + 1)
  have hw : combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 univ ^ n * coreArithmeticDef_36 ({j | col j < t} : Finset (Fin (d + 2)))) = w := by
    rw [combinatorics_graph_eq_lem_4512 hW, hn, ← combinatorics_graph_eq_lem_4512 hW, inv_mul_cancel, combinatorics_graph_eq_lem_112 hW]
  have hw₀ : combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 univ ^ m₀) = w := by
    rw [← combinatorics_graph_eq_lem_5230 hW, ← h₀, combinatorics_graph_eq_lem_5230 hW, hw]
  refine ⟨m₁ - m₀, ?_⟩
  have e1 := h₁
  rw [abs_lt_of_mono_lem hcol, ← mul_assoc, combinatorics_graph_eq_lem_3182 hW, h₀, hw] at e1
  have e2 : derivDef_8 ε v (coreArithmeticDef_36 univ ^ m₁) =
      derivDef_8 ε v (coreArithmeticDef_36 univ ^ m₀) * derivDef_8 ε w (coreArithmeticDef_36 univ ^ (m₁ - m₀)) := by
    rw [← hw₀, ← combinatorics_graph_eq_lem_3182 hW, ← zpow_add]
    congr 2
    omega
  rw [e2] at e1
  exact mul_left_cancel e1

private lemma card_sum_mem_of_mono_abs_lem (hW : IsCombinatoricsGraphMemPred) (hC : Chain2) {ε : Fin (d + 2) → Sym2 V} (hr : IsCombinatoricsGraphExistsPred4 ε)
    {v : V} (core_arithmetic_eq_lem_15176 : ¬Closed2 ε univ v) {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {T : ℕ} (hT : ∀ j, col j < T)
    (M : V → ℕ → ℤ)
    (hM : ∀ w t, derivDef_8 ε w (coreArithmeticDef_36 ({j | col j = t} : Finset (Fin (d + 2)))) = derivDef_8 ε w (coreArithmeticDef_36 univ ^ M w t)) :
    ∑ t ∈ range T, ∑ u, M u t = Fintype.card V := by
  have hinj : ∀ w, Function.Injective fun m : ℤ => derivDef_8 ε w (coreArithmeticDef_36 univ ^ m) :=
    fun w => ((hC d V ε univ w).1 (combinatorics_graph_not_lem_68 hW hr core_arithmetic_eq_lem_15176 w)).1
  have h_finrank_sum_mem_hyp : ∀ w t, derivDef_8 ε w (coreArithmeticDef_36 ({j | col j < t} : Finset (Fin (d + 2)))) =
      derivDef_8 ε w (coreArithmeticDef_36 univ ^ ∑ s ∈ range t, M (combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 ({j | col j < s} : Finset (Fin (d + 2))))) s) := by
    intro w t
    induction t with
    | zero => rw [abs_lt_lem_420, range_zero, sum_empty, zpow_zero]
    | succ t ih =>
      have hd : combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 univ ^ ∑ s ∈ range t,
          M (combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 ({j | col j < s} : Finset (Fin (d + 2))))) s) =
          combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 ({j | col j < t} : Finset (Fin (d + 2)))) := by
        rw [← combinatorics_graph_eq_lem_5230 hW, ← ih, combinatorics_graph_eq_lem_5230 hW]
      rw [abs_lt_of_mono_lem hcol, combinatorics_graph_eq_lem_3182 hW, ih, hM, sum_range_succ, zpow_add,
        combinatorics_graph_eq_lem_3182 hW _ w (coreArithmeticDef_36 univ ^ _), hd]
  have h1 : ∀ w, ∑ s ∈ range T, M (combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 ({j | col j < s} : Finset (Fin (d + 2))))) s = 1 := by
    intro w
    apply hinj w
    simp only
    rw [← h_finrank_sum_mem_hyp, abs_lt_lem_218 hT, zpow_one]
  calc ∑ t ∈ range T, ∑ u, M u t
      = ∑ t ∈ range T, ∑ w, M (combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 ({j | col j < t} : Finset (Fin (d + 2))))) t := by
        refine sum_congr rfl fun t _ => ?_
        exact (Equiv.sum_comp (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 ({j | col j < t} : Finset (Fin (d + 2)))))
          (fun u => M u t)).symm
    _ = ∑ w, ∑ t ∈ range T, M (combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 ({j | col j < t} : Finset (Fin (d + 2))))) t := sum_comm
    _ = ∑ _w : V, (1 : ℤ) := sum_congr rfl fun w _ => h1 w
    _ = Fintype.card V := by simp

private lemma sum_mem_lem_1900 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, derivDef_8 ε w (coreArithmeticDef_36 S) = derivDef_8 ε w (coreArithmeticDef_36 univ ^ M w)) (w : V) (n : ℕ) :
    derivDef_8 ε w (coreArithmeticDef_36 S ^ n) = derivDef_8 ε w (coreArithmeticDef_36 univ ^
      ∑ j ∈ range n, M ((combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S))^[j] w)) := by
  induction n with
  | zero => simp [combinatorics_graph_eq_lem_2404 hW]
  | succ n ih =>
    have hx : combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 univ ^ ∑ j ∈ range n, M ((combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S))^[j] w)) =
        (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S))^[n] w := by
      rw [← combinatorics_graph_eq_lem_5230 hW ε w (coreArithmeticDef_36 univ ^ _), ← ih, combinatorics_graph_eq_lem_5230 hW, combinatorics_graph_eq_lem_698 hW]
    rw [pow_succ, combinatorics_graph_eq_lem_3182 hW, ih, ← combinatorics_graph_eq_lem_698 hW ε (coreArithmeticDef_36 S) n w, hM, Finset.sum_range_succ,
      zpow_add, combinatorics_graph_eq_lem_3182 hW, hx]

private lemma core_arithmetic_lt_lem_268 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, derivDef_8 ε w (coreArithmeticDef_36 S) = derivDef_8 ε w (coreArithmeticDef_36 univ ^ M w)) (w : V) :
    derivDef_8 ε w (coreArithmeticDef_36 S ^ minimalPeriod (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S)) w) = derivDef_8 ε w (coreArithmeticDef_36 univ ^
      ∑ j ∈ range (minimalPeriod (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S)) w), M ((combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S))^[j] w)) :=
  sum_mem_lem_1900 hW ε S M hM w _

omit [DecidableEq V] in
private lemma combinatorics_graph_lt_lem_796 (τ : Perm V) (v : V) : 0 < minimalPeriod τ v := by
  have h : IsPeriodicPt τ (orderOf τ) v := by
    show τ^[orderOf τ] v = v
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl
  exact h.minimalPeriod_pos (orderOf_pos τ)

private lemma combinatorics_graph_eq_lem_2490 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (w : V) : combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S ^ minimalPeriod (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S)) w) = w := by
  rw [← combinatorics_graph_eq_lem_698 hW]
  exact isPeriodicPt_minimalPeriod _ w

private lemma sum_iff_lem_52 (hW : IsCombinatoricsGraphMemPred) (hC : Chain2) {ε : Fin (d + 2) → Sym2 V} (hr : IsCombinatoricsGraphExistsPred4 ε)
    {v : V} (core_arithmetic_eq_lem_15176 : ¬Closed2 ε univ v) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, derivDef_8 ε w (coreArithmeticDef_36 S) = derivDef_8 ε w (coreArithmeticDef_36 univ ^ M w)) (w : V) :
    ∑ j ∈ range (minimalPeriod (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S)) w), M ((combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S))^[j] w) = 0 ↔
      Closed2 ε S w := by
  set ℓ := minimalPeriod (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S)) w
  set s := ∑ j ∈ range ℓ, M ((combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S))^[j] w)
  have hℓ : 0 < ℓ := combinatorics_graph_lt_lem_796 _ w
  have h_step_hyp_38038 := combinatorics_graph_eq_lem_2490 hW ε S w
  have hγ : derivDef_8 ε w (coreArithmeticDef_36 S ^ ℓ) = derivDef_8 ε w (coreArithmeticDef_36 univ ^ s) := core_arithmetic_lt_lem_268 hW ε S M hM w
  have hds : combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 univ ^ s) = w := by
    rw [← combinatorics_graph_eq_lem_5230 hW ε w (coreArithmeticDef_36 univ ^ s), ← hγ, combinatorics_graph_eq_lem_5230 hW, h_step_hyp_38038]
  have hinj := ((hC d V ε univ w).1 (combinatorics_graph_not_lem_68 hW hr core_arithmetic_eq_lem_15176 w)).1
  constructor
  · intro h0
    refine ⟨ℓ, hℓ, ?_⟩
    rw [hγ, h0, zpow_zero, combinatorics_graph_eq_lem_2404 hW]
  · rintro ⟨n, hn, h1⟩
    have hdn : combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S ^ n) = w := by rw [← combinatorics_graph_eq_lem_5230 hW, h1, combinatorics_graph_eq_lem_112 hW]
    have e1 : derivDef_8 ε w (coreArithmeticDef_36 S ^ (ℓ * n)) = (derivDef_8 ε w (coreArithmeticDef_36 univ ^ s)) ^ n := by
      rw [pow_mul, combinatorics_graph_eq_lem_3408 hW ε _ w h_step_hyp_38038, hγ]
    have e2 : derivDef_8 ε w (coreArithmeticDef_36 S ^ (ℓ * n)) = 1 := by
      rw [mul_comm, pow_mul, combinatorics_graph_eq_lem_3408 hW ε _ w hdn, h1, one_pow]
    have matrix_linear_eq_lem_9940 : (derivDef_8 ε w (coreArithmeticDef_36 univ ^ s)) ^ n = derivDef_8 ε w (coreArithmeticDef_36 univ ^ (s * (n : ℤ))) := by
      rw [← combinatorics_graph_eq_lem_3408 hW ε _ w hds, zpow_mul, zpow_natCast]
    have h3 : derivDef_8 ε w (coreArithmeticDef_36 univ ^ (s * (n : ℤ))) = derivDef_8 ε w (coreArithmeticDef_36 univ ^ (0 : ℤ)) := by
      rw [← matrix_linear_eq_lem_9940, ← e1, e2, zpow_zero, combinatorics_graph_eq_lem_2404 hW]
    rcases mul_eq_zero.1 (hinj h3) with h | h
    · exact h
    · exact absurd h (by exact_mod_cast hn.ne')

private lemma card_sum_eq_zero_lem_8 (hB : MatrixLinearNs118) (hW : IsCombinatoricsGraphMemPred) (hC : Chain2) {ε : Fin (d + 2) → Sym2 V}
    (hr : IsCombinatoricsGraphExistsPred4 ε) {v : V} (core_arithmetic_eq_lem_15176 : ¬Closed2 ε univ v) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, derivDef_8 ε w (coreArithmeticDef_36 S) = derivDef_8 ε w (coreArithmeticDef_36 univ ^ M w)) (w : V) :
    ∑ j ∈ range (minimalPeriod (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S)) w), M ((combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S))^[j] w) = 0 ∨
      (Fintype.card V : ℤ) ≤ ∑ j ∈ range (minimalPeriod (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S)) w),
        M ((combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S))^[j] w) := by
  have hiff := sum_iff_lem_52 hW hC hr core_arithmetic_eq_lem_15176 S M hM w
  set ℓ := minimalPeriod (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S)) w
  set s := ∑ j ∈ range ℓ, M ((combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S))^[j] w)
  have hℓ : 0 < ℓ := combinatorics_graph_lt_lem_796 _ w
  have h_step_hyp_38038 := combinatorics_graph_eq_lem_2490 hW ε S w
  have hγ : derivDef_8 ε w (coreArithmeticDef_36 S ^ ℓ) = derivDef_8 ε w (coreArithmeticDef_36 univ ^ s) := core_arithmetic_lt_lem_268 hW ε S M hM w
  have hds : combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 univ ^ s) = w := by
    rw [← combinatorics_graph_eq_lem_5230 hW ε w (coreArithmeticDef_36 univ ^ s), ← hγ, combinatorics_graph_eq_lem_5230 hW, h_step_hyp_38038]
  rcases lt_trichotomy s 0 with hs | hs | hs
  · exfalso
    have hnS : ¬Closed2 ε S w := fun h => hs.ne (hiff.2 h)
    set γ := derivDef_8 ε w (coreArithmeticDef_36 univ ^ s) with h_step_hyp_14522
    have hS2 := ((hC d V ε S w).1 hnS).2 (ℓ : ℤ) ((2 * ℓ : ℕ) : ℤ) (by push_cast; omega)
      (Or.inl (by exact_mod_cast hℓ))
    have a1 : derivDef_8 ε w (coreArithmeticDef_36 S ^ (ℓ : ℤ)) = γ := by rw [zpow_natCast, hγ]
    have a2 : derivDef_8 ε w (coreArithmeticDef_36 S ^ ((2 * ℓ : ℕ) : ℤ)) = γ ^ 2 := by
      rw [zpow_natCast, mul_comm, pow_mul, combinatorics_graph_eq_lem_3408 hW ε _ w h_step_hyp_38038, hγ]
    have hU := ((hC d V ε univ w).1 (combinatorics_graph_not_lem_68 hW hr core_arithmetic_eq_lem_15176 w)).2 (2 * s) s (by omega) (Or.inr hs)
    have mvpoly_poly_eq_lem_1986 : derivDef_8 ε w (coreArithmeticDef_36 univ ^ (2 * s)) = γ ^ 2 := by
      have : (coreArithmeticDef_36 univ ^ (2 * s) : Order.CoreArithmeticNs212 (d + 2)) = (coreArithmeticDef_36 univ ^ s) ^ 2 := by
        rw [pow_two, ← zpow_add, two_mul]
      rw [this, combinatorics_graph_eq_lem_3408 hW ε _ w hds]
    rw [a1, a2] at hS2
    rw [mvpoly_poly_eq_lem_1986, ← h_step_hyp_14522] at hU
    unfold coreArithmeticDef_2784 at hS2 hU
    have core_arithmetic_le_lem_4728 : γ⁻¹ * γ ^ 2 = γ := by group
    have core_arithmetic_le_lem_2850 : (γ ^ 2)⁻¹ * γ = γ⁻¹ := by group
    rw [core_arithmetic_le_lem_4728] at hS2
    rw [core_arithmetic_le_lem_2850, (hB (d + 2)).2.2.1] at hU
    omega
  · exact Or.inl hs
  · right
    obtain ⟨k, hk⟩ : ∃ k : ℕ, s = k := ⟨s.toNat, (Int.toNat_of_nonneg hs.le).symm⟩
    rw [hk, zpow_natCast] at hds
    rw [hk]
    exact_mod_cast card_le_lem_136 hW hr w k (by omega) hds

omit [DecidableEq V] in
private lemma combinatorics_graph_iff_lem_256 (τ : Perm V) (v w : V) :
    SameCycle τ v w ↔ ∃ j < minimalPeriod τ v, τ^[j] v = w := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨n % minimalPeriod τ v, Nat.mod_lt _ (combinatorics_graph_lt_lem_796 τ v), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hn]
  · rintro ⟨j, -, rfl⟩
    exact ⟨j, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩

open scoped Classical in
private lemma sum_mem_lem_2086 (τ : Perm V) (f : V → ℤ) :
    ∑ v, f v = ∑ q : Quotient (SameCycle.setoid τ), ∑ j ∈ range (minimalPeriod τ q.out), f (τ^[j] q.out) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun v => (⟦v⟧ : Quotient (SameCycle.setoid τ))) f]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h_closed_hyp_32 : Finset.univ.filter (fun v => (⟦v⟧ : Quotient (SameCycle.setoid τ)) = q) =
      (Finset.range (minimalPeriod τ q.out)).image (τ^[·] q.out) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    rw [← (combinatorics_graph_iff_lem_256 τ q.out v)]
    conv_lhs => rw [← Quotient.out_eq q]
    rw [Quotient.eq]
    exact ⟨fun core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.symm, fun core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.symm⟩
  rw [h_closed_hyp_32, Finset.sum_image fun a ha b hb e => iterate_injOn_Iio_minimalPeriod (by simpa using ha)
    (by simpa using hb) e]

private lemma abs_sum_exists_of_mono_lem (hB : MatrixLinearNs118) (hW : IsCombinatoricsGraphMemPred) (hC : Chain2) {ε : Fin (d + 2) → Sym2 V}
    (hr : IsCombinatoricsGraphExistsPred4 ε) {v : V} (core_arithmetic_eq_lem_15176 : ¬Closed2 ε univ v) {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {T : ℕ}
    (hT : ∀ j, col j < T) (M : V → ℕ → ℤ)
    (hM : ∀ w t, derivDef_8 ε w (coreArithmeticDef_36 ({j | col j = t} : Finset (Fin (d + 2)))) = derivDef_8 ε w (coreArithmeticDef_36 univ ^ M w t)) :
    ∃ t₀ < T, ∃ u₀, ∑ j ∈ range (minimalPeriod (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 ({j | col j = t₀} : Finset (Fin (d + 2))))) u₀),
        M ((combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 ({j | col j = t₀} : Finset (Fin (d + 2)))))^[j] u₀) t₀ = Fintype.card V ∧
      ∀ t < T, ∀ w, ¬Closed2 ε ({j | col j = t} : Finset (Fin (d + 2))) w →
        t = t₀ ∧ SameCycle (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 ({j | col j = t₀} : Finset (Fin (d + 2))))) u₀ w := by
  classical
  set τ : ℕ → Perm V := fun t => combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 ({j | col j = t} : Finset (Fin (d + 2)))) with hτ
  set IsTendstoNeZeroPred2 : ℕ → V → ℤ := fun t w => ∑ j ∈ range (minimalPeriod (τ t) w), M ((τ t)^[j] w) t with hCS
  have hnn : ∀ t w, 0 ≤ IsTendstoNeZeroPred2 t w := fun t w => by
    rcases card_sum_eq_zero_lem_8 hB hW hC hr core_arithmetic_eq_lem_15176 _ (M · t) (hM · t) w with h | h
    · exact h.ge
    · exact le_trans (by positivity) h
  have IsSumExistsPred28 : ∀ t w, IsTendstoNeZeroPred2 t w ≠ 0 → (Fintype.card V : ℤ) ≤ IsTendstoNeZeroPred2 t w := fun t w h0 =>
    (card_sum_eq_zero_lem_8 hB hW hC hr core_arithmetic_eq_lem_15176 _ (M · t) (hM · t) w).resolve_left h0
  have witt_subspace_eq_zero_lem_174 : ∀ t w, IsTendstoNeZeroPred2 t w = 0 ↔ Closed2 ε ({j | col j = t} : Finset (Fin (d + 2))) w := fun t w =>
    sum_iff_lem_52 hW hC hr core_arithmetic_eq_lem_15176 _ (M · t) (hM · t) w
  have hsum := card_sum_mem_of_mono_abs_lem hW hC hr core_arithmetic_eq_lem_15176 hcol hT M hM
  have hcyc : ∀ t, ∑ u, M u t = ∑ q : Quotient (SameCycle.setoid (τ t)), IsTendstoNeZeroPred2 t q.out := fun t =>
    sum_mem_lem_2086 (τ t) (M · t)
  simp only [hcyc] at hsum
  have hcard : (0 : ℤ) < Fintype.card V := by
    have : Nonempty V := ⟨v⟩
    exact_mod_cast Fintype.card_pos
  obtain ⟨t₀, ht₀, q₀, hq₀⟩ : ∃ t₀ ∈ range T, ∃ q₀ : Quotient (SameCycle.setoid (τ t₀)), IsTendstoNeZeroPred2 t₀ q₀.out ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun q _ => h t ht q] at hsum
    omega
  have hF : ∀ t, 0 ≤ ∑ q : Quotient (SameCycle.setoid (τ t)), IsTendstoNeZeroPred2 t q.out := fun t =>
    Finset.sum_nonneg fun q _ => hnn t q.out
  rw [← Finset.add_sum_erase _ _ ht₀, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)] at hsum
  have h_mem_hyp_3628 := Finset.sum_nonneg fun t (_ : t ∈ (range T).erase t₀) => hF t
  have h_mem_hyp_3660 := Finset.sum_nonneg fun q (_ : q ∈ (Finset.univ : Finset (Quotient (SameCycle.setoid (τ t₀)))).erase q₀) =>
    hnn t₀ q.out
  have h_eq_hyp_2072 := IsSumExistsPred28 t₀ q₀.out hq₀
  have hr1 : ∑ t ∈ (range T).erase t₀, ∑ q : Quotient (SameCycle.setoid (τ t)), IsTendstoNeZeroPred2 t q.out = 0 := by linarith
  have norm_le_lem_480 : ∑ q ∈ (Finset.univ : Finset (Quotient (SameCycle.setoid (τ t₀)))).erase q₀, IsTendstoNeZeroPred2 t₀ q.out = 0 := by
    linarith
  have hout : ∀ t (w : V), Closed2 ε ({j | col j = t} : Finset (Fin (d + 2)))
      (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out → Closed2 ε ({j | col j = t} : Finset (Fin (d + 2))) w := by
    intro t w h
    have hs : SameCycle (τ t) (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out w := Quotient.mk_out (s := SameCycle.setoid (τ t)) w
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [← hk, ← Equiv.Perm.iterate_eq_pow]
    clear hk hs
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact core_arithmetic_prop_lem_494 hW ε _ _ ih
  refine ⟨t₀, Finset.mem_range.1 ht₀, q₀.out, by linarith, fun t ht w hw => ?_⟩
  have coeff_ne_zero_of_val_lem : IsTendstoNeZeroPred2 t (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out ≠ 0 := fun h0 => hw (hout t w ((witt_subspace_eq_zero_lem_174 t _).1 h0))
  have h_ne_hyp_304 : t = t₀ := by
    by_contra h_ne_hyp_304
    have hmem : t ∈ (range T).erase t₀ := Finset.mem_erase.2 ⟨h_ne_hyp_304, Finset.mem_range.2 ht⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hF t).1 hr1 t hmem
    exact coeff_ne_zero_of_val_lem ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnn t q.out).1 h1 _ (Finset.mem_univ _))
  subst h_ne_hyp_304
  refine ⟨rfl, ?_⟩
  have hq : (⟦w⟧ : Quotient (SameCycle.setoid (τ t))) = q₀ := by
    by_contra hq
    exact coeff_ne_zero_of_val_lem ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnn t q.out).1 norm_le_lem_480 _
      (Finset.mem_erase.2 ⟨hq, Finset.mem_univ _⟩))
  rw [← hq]
  exact Quotient.mk_out (s := SameCycle.setoid (τ t)) w

omit [DecidableEq V] in
private lemma sum_mem_lem_1100 (τ : Perm V) (f : V → ℤ) (w : V) (m : ℕ) :
    ∑ j ∈ range (minimalPeriod τ (τ^[m] w)), f (τ^[j] (τ^[m] w)) =
      ∑ j ∈ range (minimalPeriod τ w), f (τ^[j] w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih, Function.iterate_succ_apply']
    generalize τ^[m] w = x
    have hx : x ∈ periodicPts τ := mk_mem_periodicPts (combinatorics_graph_lt_lem_796 τ x) (isPeriodicPt_minimalPeriod τ x)
    rw [minimalPeriod_apply hx]
    obtain ⟨k, hk⟩ : ∃ k, minimalPeriod τ x = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (combinatorics_graph_lt_lem_796 τ x).ne'
    have h2 : τ^[k + 1] x = x := by rw [← hk]; exact isPeriodicPt_minimalPeriod τ x
    rw [hk]
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ']
    have h1 : ∀ j, τ^[j] (τ x) = τ^[j + 1] x := fun j => (Function.iterate_succ_apply τ j x).symm
    simp only [h1, h2, Function.iterate_zero_apply]

private lemma combinatorics_graph_prop_of_card_lem_26 (hN : DyadicSignedPlaquetteExpansion) (hB : MatrixLinearNs118) (hW : IsCombinatoricsGraphMemPred) (hBC : IsCardAbsSumExistsPred)
    {ε : Fin (d + 2) → Sym2 V} (hr : IsCombinatoricsGraphExistsPred4 ε) {v : V} (core_arithmetic_eq_lem_15176 : ¬Closed2 ε univ v) (S : Finset (Fin (d + 2))) (u₀ : V)
    (h_ne_zero_hyp_810 : derivDef_8 ε u₀ (coreArithmeticDef_36 S ^ minimalPeriod (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S)) u₀) =
      derivDef_8 ε u₀ (coreArithmeticDef_36 univ ^ Fintype.card V))
    (hnc : ¬Closed2 ε S u₀)
    (polynomial_rings_eq_lem_148 : ∀ w, ¬SameCycle (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S)) u₀ w →
      derivDef_8 ε w (coreArithmeticDef_36 S ^ minimalPeriod (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S)) w) = 1) :
    S.card + cardDef_74 ε S = d + 3 := by
  classical
  set τ := combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S) with hτ
  set σ := combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 (univ : Finset (Fin (d + 2)))) with hσ
  set polynomialRingsDef_1050 : V → ℤ := fun w => ((sum_exists_of_lin_indep_lem (derivDef_8 ε w (coreArithmeticDef_36 S))).length : ℤ) with h_step_hyp_19120
  set h_step_hyp_27776 : V → ℤ := fun w => ((sum_exists_of_lin_indep_lem (derivDef_8 ε w (coreArithmeticDef_36 (univ : Finset (Fin (d + 2)))))).length : ℤ) with h_mem_hyp_2372
  have coeff_ne_zero_of_val_lem : ∀ i, ∃ x, x ∈ ε i := fun i => Sym2.ind (fun a b => ⟨a, Sym2.mem_mk_left a b⟩) (ε i)
  have h_eq_hyp_2060 : ∑ w, polynomialRingsDef_1050 w = 2 * S.card := by
    have h := (hBC d V ε S).2 hr.1 univ (fun _ _ _ _ => mem_univ _)
    have hf : ({i ∈ S | ∃ x ∈ (univ : Finset V), x ∈ ε i} : Finset _) = S := by
      ext i
      simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
      exact fun _ => coeff_ne_zero_of_val_lem i
    rw [hf] at h
    simp only [h_step_hyp_19120]
    exact_mod_cast h
  have h_sum_hyp_20 : ∑ w, h_step_hyp_27776 w = 2 * (d + 2) := by
    have h := (hBC d V ε univ).2 hr.1 univ (fun _ _ _ _ => mem_univ _)
    have hf : ({i ∈ (univ : Finset (Fin (d + 2))) | ∃ x ∈ (univ : Finset V), x ∈ ε i} : Finset _) = univ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, iff_true]
      exact coeff_ne_zero_of_val_lem i
    rw [hf, card_univ, Fintype.card_fin] at h
    simp only [h_mem_hyp_2372]
    exact_mod_cast h
  have h_lt_hyp_1058 : 0 < minimalPeriod τ u₀ := combinatorics_graph_lt_lem_796 τ u₀
  obtain ⟨n, hn⟩ : ∃ n, minimalPeriod τ u₀ = n + 1 := ⟨minimalPeriod τ u₀ - 1, by omega⟩
  have h_step_hyp_60128 := (hBC d V ε S).1 u₀ n (fun j hj h1 => hnc ⟨j, by simp at hj; omega, h1⟩)
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
  have h_eq_hyp_2426 := combinatorics_graph_not_lem_68 hW hr core_arithmetic_eq_lem_15176 u₀
  have h_mem_hyp_2694 := (hBC d V ε univ).1 u₀ m (fun j hj h1 => h_eq_hyp_2426 ⟨j, by simp at hj; omega, h1⟩)
  rw [← hn, h_ne_zero_hyp_810, hm] at h_step_hyp_60128
  rw [h_step_hyp_60128] at h_mem_hyp_2694
  have hp : Fintype.card V ≤ minimalPeriod σ u₀ := by
    apply card_le_lem_136 hW hr u₀ _ (combinatorics_graph_lt_lem_796 σ u₀)
    rw [← combinatorics_graph_eq_lem_698 hW]
    exact isPeriodicPt_minimalPeriod σ u₀
  have hinj : ∀ a ∈ range (Fintype.card V), ∀ b ∈ range (Fintype.card V), σ^[a] u₀ = σ^[b] u₀ → a = b := by
    intro a ha b hb e
    simp only [mem_range] at ha hb
    exact iterate_injOn_Iio_minimalPeriod (by simp; omega) (by simp; omega) e
  have h_step_hyp_6472 : (range (Fintype.card V)).image (fun j => σ^[j] u₀) = univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn (fun a ha b hb e => hinj a ha b hb e), card_range]
  have hU : ∑ j ∈ range (m + 1), h_step_hyp_27776 (combinatoricsGraphDef_16 ε u₀ (coreArithmeticDef_36 univ ^ j)) = 2 * (d + 2) := by
    rw [← hm, ← h_sum_hyp_20, ← h_step_hyp_6472, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [combinatorics_graph_eq_lem_698 hW]
  have hL : ∑ j ∈ range (minimalPeriod τ u₀), polynomialRingsDef_1050 (τ^[j] u₀) =
      2 * (d + 2) - 2 * (Fintype.card V : ℤ) + 2 * (minimalPeriod τ u₀ : ℤ) := by
    have e : ∑ j ∈ range (minimalPeriod τ u₀), polynomialRingsDef_1050 (τ^[j] u₀) =
        ∑ j ∈ range (n + 1), ((sum_exists_of_lin_indep_lem (derivDef_8 ε (combinatoricsGraphDef_16 ε u₀ (coreArithmeticDef_36 S ^ j)) (coreArithmeticDef_36 S))).length : ℤ) := by
      rw [hn]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [h_step_hyp_19120, hτ, combinatorics_graph_eq_lem_698 hW]
    rw [e, hn, hm]
    rw [hn] at h_mem_hyp_2694
    simp only [h_mem_hyp_2372] at hU
    push_cast
    linarith
  have hcyc : ∀ w, ¬SameCycle τ u₀ w →
      ∑ j ∈ range (minimalPeriod τ w), polynomialRingsDef_1050 (τ^[j] w) = 2 * (minimalPeriod τ w : ℤ) - 2 := by
    intro w hw
    have artin_galois_exists_of_submodule_matrix_lem : ∀ j, 0 < j → j < minimalPeriod τ w → derivDef_8 ε w (coreArithmeticDef_36 S ^ j) ≠ 1 := by
      intro j hj h_le_hyp_8252 h
      have hd : τ^[j] w = w := by
        rw [hτ, combinatorics_graph_eq_lem_698 hW, ← combinatorics_graph_eq_lem_5230 hW, h, combinatorics_graph_eq_lem_112 hW]
      exact absurd ((IsPeriodicPt.minimalPeriod_le hj hd)) (by omega)
    have h := Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.CoreArithmeticNs360.CoreArithmeticNs3952.sum_mem_lem_1826 hN hB hW hBC ε S w
      (minimalPeriod τ w) (combinatorics_graph_lt_lem_796 τ w) (polynomial_rings_eq_lem_148 w hw) artin_galois_exists_of_submodule_matrix_lem
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h_step_hyp_19120, hτ, combinatorics_graph_eq_lem_698 hW]
  set c : ℤ := 2 * (d + 2) - 2 * (Fintype.card V : ℤ) + 2 with hc
  set f : V → ℤ := fun w => polynomialRingsDef_1050 w - 2 - if w = u₀ then c else 0 with hf
  have hfc : ∀ w, ∑ j ∈ range (minimalPeriod τ w), f (τ^[j] w) = -2 := by
    intro w
    by_cases h : SameCycle τ u₀ w
    · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      rw [← Equiv.Perm.iterate_eq_pow] at hk
      rw [← hk, sum_mem_lem_1100]
      simp only [hf, Finset.sum_sub_distrib, hL, Finset.sum_const, card_range, nsmul_eq_mul]
      have matrix_linear_le_lem_796 : ∑ j ∈ range (minimalPeriod τ u₀), (if τ^[j] u₀ = u₀ then c else 0) = c := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j hj hj0
          rw [ite_eq_right_iff]
          intro e
          simp only [mem_range] at hj
          exact absurd (IsPeriodicPt.minimalPeriod_le (Nat.pos_of_ne_zero hj0) e) (by omega)
        · intro h0
          simp at h0
          omega
      rw [matrix_linear_le_lem_796, hc]
      ring
    · have hz : ∀ j, (if τ^[j] w = u₀ then c else 0) = 0 := by
        intro j
        rw [ite_eq_right_iff]
        intro e
        exact (h ⟨-(j : ℤ), by rw [← e, zpow_neg, zpow_natCast, Equiv.Perm.iterate_eq_pow]; simp⟩).elim
      simp only [hf, Finset.sum_sub_distrib, hcyc w h, hz, Finset.sum_const_zero, Finset.sum_const, card_range,
        nsmul_eq_mul]
      ring
  have h_le_hyp_7034 := Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.CoreArithmeticNs360.CombinatoricsGraphNs578.sum_eq_lem_194 τ f (-2) hfc
  have hcc : cardDef_74 ε S = Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.CoreArithmeticNs360.CombinatoricsGraphNs578.cardDef_96 τ :=
    Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.CoreArithmeticNs360.CombinatoricsGraphNs578.card_eq_lem_296 τ
  simp only [hf, Finset.sum_sub_distrib, h_eq_hyp_2060, Finset.sum_const, card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', mem_univ, ite_true] at h_le_hyp_7034
  rw [hcc]
  have : (S.card : ℤ) + (Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.CoreArithmeticNs360.CombinatoricsGraphNs578.cardDef_96 τ : ℤ) = d + 3 := by
    rw [hc] at h_le_hyp_7034
    linarith
  exact_mod_cast this

private lemma combinatorics_graph_eq_lem_4884 (hW : IsCombinatoricsGraphMemPred) (hC : Chain2) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (u₀ : V) (polynomial_rings_eq_lem_148 : ∀ w, ¬SameCycle (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S)) u₀ w → Closed2 ε S w) (w : V)
    (g : Order.CoreArithmeticNs212 (d + 2)) (hg : g ∈ core_arithmetic_prop_lem_12 S) : ∃ n : ℕ, combinatoricsGraphDef_16 ε w g = combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S ^ n) := by
  have hA : ∀ x, Closed2 ε S x → ∀ h ∈ core_arithmetic_prop_lem_12 S, SameCycle (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S)) x (combinatoricsGraphDef_16 ε x h) := by
    intro x hx h hh
    have h_step_hyp_47692 : ¬MatrixLinearNs2764 ε S x h := fun hoff => ((hC d V ε S x).2 h hh hoff).1 hx
    simp only [MatrixLinearNs2764, not_forall, not_not] at h_step_hyp_47692
    obtain ⟨n, hn⟩ := h_step_hyp_47692
    refine ⟨n, ?_⟩
    rw [combinatorics_graph_eq_lem_1288, ← combinatorics_graph_eq_lem_5230 hW ε x h, hn, combinatorics_graph_eq_lem_5230 hW]
  have mvpoly_poly_supp_mem_lem_114 : SameCycle (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S)) w (combinatoricsGraphDef_16 ε w g) := by
    by_cases hw : Closed2 ε S w
    · exact hA w hw g hg
    have hw' : SameCycle (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S)) u₀ w := by
      by_contra h
      exact hw (polynomial_rings_eq_lem_148 w h)
    by_cases hx : Closed2 ε S (combinatoricsGraphDef_16 ε w g)
    · have h := hA _ hx g⁻¹ (inv_mem hg)
      rw [← combinatorics_graph_eq_lem_4512 hW, mul_inv_cancel, combinatorics_graph_eq_lem_112 hW] at h
      exact h.symm
    · have hx' : SameCycle (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 S)) u₀ (combinatoricsGraphDef_16 ε w g) := by
        by_contra h
        exact hx (polynomial_rings_eq_lem_148 _ h)
      exact hw'.symm.trans hx'
  obtain ⟨n, hn⟩ := mvpoly_poly_supp_mem_lem_114.exists_nat_pow_eq
  exact ⟨n, by rw [← hn, combinatorics_graph_eq_lem_638]⟩

end Core

theorem abs_exists_lem_290 : IsCoreArithmeticEqPred2540 := by
  intro hN hB hW hC hBC d V _ _ ε col v hr hcol core_arithmetic_eq_lem_15176
  classical
  by_cases hoff : ∃ n t : ℕ, MatrixLinearNs2764 ε univ v (coreArithmeticDef_36 univ ^ n * coreArithmeticDef_36 ({j | col j ≤ t} : Finset (Fin (d + 2))))
  · exact Or.inl hoff
  right
  push Not at hoff
  choose M hM using core_arithmetic_le_lem_6356 hW hr hcol hoff
  set T := (univ : Finset (Fin (d + 2))).sup col + 1 with h_step_hyp_60652
  have hT : ∀ j, col j < T := fun j => Nat.lt_succ_of_le (le_sup (mem_univ j))
  obtain ⟨t₀, ht₀, u₀, h_ne_zero_hyp_810, huniq⟩ := abs_sum_exists_of_mono_lem hB hW hC hr core_arithmetic_eq_lem_15176 hcol hT M hM
  set B : Finset (Fin (d + 2)) := {j | col j = t₀} with h_step_hyp_21066
  have val_fld_5832 : ∀ w, derivDef_8 ε w (coreArithmeticDef_36 B) = derivDef_8 ε w (coreArithmeticDef_36 univ ^ M w t₀) := fun w => hM w t₀
  have : Nonempty V := ⟨v⟩
  have h_exp_le_hyp_16 : Fintype.card V ≠ 0 := Fintype.card_ne_zero
  have hnc : ¬Closed2 ε B u₀ := by
    rw [← sum_iff_lem_52 hW hC hr core_arithmetic_eq_lem_15176 B (M · t₀) val_fld_5832 u₀, h_ne_zero_hyp_810]
    exact_mod_cast h_exp_le_hyp_16
  have polynomial_rings_eq_lem_148 : ∀ w, ¬SameCycle (combinatoricsGraphDef_108 hW ε (coreArithmeticDef_36 B)) u₀ w → Closed2 ε B w := by
    intro w hw
    by_contra h
    exact hw (huniq t₀ ht₀ w h).2
  obtain ⟨i, hi⟩ : ∃ i, col i = t₀ := by
    by_contra h
    push Not at h
    have hB0 : B = ∅ := by
      ext j
      simp [h_step_hyp_21066, h j]
    have : Closed2 ε B u₀ := ⟨1, one_pos, by rw [hB0, mono_abs_le_lem_8, one_pow, combinatorics_graph_eq_lem_2404 hW]⟩
    exact hnc this
  have h_step_hyp_9594 : core_arithmetic_prop_of_matrix_lem col i = B := by
    ext j
    simp [core_arithmetic_prop_of_matrix_lem, h_step_hyp_21066, hi]
  refine ⟨i, ?_, ?_, ?_⟩
  · intro j hj w
    by_contra h
    have hj' : core_arithmetic_prop_of_matrix_lem col j = ({j' | col j' = col j} : Finset (Fin (d + 2))) := rfl
    rw [hj'] at h
    exact hj ((huniq (col j) (hT j) w h).1.trans hi.symm)
  · rw [h_step_hyp_9594]
    refine combinatorics_graph_prop_of_card_lem_26 hN hB hW hBC hr core_arithmetic_eq_lem_15176 B u₀ ?_ hnc ?_
    · rw [core_arithmetic_lt_lem_268 hW ε B (M · t₀) val_fld_5832 u₀, h_ne_zero_hyp_810, zpow_natCast]
    · intro w hw
      have h0 := (sum_iff_lem_52 hW hC hr core_arithmetic_eq_lem_15176 B (M · t₀) val_fld_5832 w).2 (polynomial_rings_eq_lem_148 w hw)
      rw [core_arithmetic_lt_lem_268 hW ε B (M · t₀) val_fld_5832 w, h0, zpow_zero, combinatorics_graph_eq_lem_2404 hW]
  · rw [h_step_hyp_9594]
    exact combinatorics_graph_eq_lem_4884 hW hC ε B u₀ polynomial_rings_eq_lem_148

end Arithmetic2.MilnorWood.CoreArithmeticNs52
