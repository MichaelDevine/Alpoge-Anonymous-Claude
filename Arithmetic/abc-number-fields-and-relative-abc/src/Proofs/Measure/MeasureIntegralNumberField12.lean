import Proofs.NumberField.NumberFieldMatrixLog12

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs3377
variable {A : AuxStruct6} {k : ℕ} (E : A.B.AuxNs3693 k)

theorem aux_lem_12051 (e : ℕ) : A.B.toAuxStruct53.AuxNs457 (E.aux_decl_973 e) :=
  (E.aux_lem_23312 (fun v => (E.fin v).2) e e).2

theorem aux_lem_29929 {q : A.F × A.F} (hq : E.aux_sym_10349 q) : A.AuxNs1526 (E.aux_sym_347 q) := by
  rw [← E.aux_eq_lem_13012 hq]
  refine ⟨(E.aux_lem_23067.image (·.aux_sym_347 q)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
      fun a => ?_⟩
  rw [aux_sym_10033.AuxStruct29.aux_eq_lem_9634, E.aux_eq_lem_8791 _ hq.1]
  exact AuxStruct26.AuxNs457.map _ (E.aux_lem_23312 (fun v => (E.fin v).2) _ _).1

theorem aux_lem_3719 {q : A.F × A.F} (hq : E.aux_sym_10349 q) : aux_sym_10033.AuxNs2652 (E.aux_sym_347 q) E.aux_sym_5734 :=
  E.aux_eq_lem_13012 hq ▸ E.aux_lem_3719 hq.1

theorem aux_eq_zero_lem_1641 (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.aux_sym_7820 ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [AuxNs4244.aux_sym_7820, A.B.fld_2772, (A.aux_sym_68 ℓ).aux_eq_lem_7196, aux_sym_223.aux_eq_zero_lem_1671 n.pt.2]

theorem aux_eq_zero_lem_800 (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.aux_sym_68 ℓ).aux_sym_10069 n = 0) :
    A.B.aux_sym_7820 ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := aux_sym_223.card_eq_lem_13 (ι := Unit) n.pt.2
  rw [aux_sym_223.aux_eq_lem_16223] at top
  rw [AuxNs4244.aux_sym_7820, A.B.fld_2772, (A.aux_sym_68 ℓ).aux_eq_lem_9487, top]
  exact mul_eq_zero_of_right _ hn

theorem finset_sum_eq_lem_53 (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R) {n : A.X ℓ}
    (hn : (A.aux_sym_68 ℓ).aux_sym_10069 n = 0) :
    (A.aux_sym_68 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.aux_sym_7820 ℓ (y.step i) n := by
  have hy' := aux_iff_lem_984.2 hy
  have integral : (A.aux_sym_68 ℓ).b y n = ∫ c, A.B.aux_sym_7820 ℓ (y.step c) n := by
    simp only [(A.aux_sym_68 ℓ).integral_eq_lem_105 y (hy'.aux_lem_204 one_pos) n hn, AuxNs4244.aux_sym_7820,
        A.B.fld_2772]
  rw [integral, hy'.integral_lem_8 one_pos (fun S => A.B.aux_sym_7820 ℓ S n) (aux_eq_zero_lem_1641 ℓ n) (aux_eq_zero_lem_800 ℓ hn)
      (mul_one _).ge]
  simp

theorem finset_sum_eq_lem_159 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_)
      (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem finset_sum_eq_lem_91 {y : A.M.F} {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R) :
    ∑ j ∈ Finset.range (2 * R), aux_sym_3844.aux_sym_6360 (y.step (R - j)) = R + y.aux_sym_181 := by
  rw [← hy.aux_sym_5814, A.aux_sym_127, mul_one, add_comm]

theorem finset_sum_eq_lem_128 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem finset_sum_mem_lem_47 {q : A.F × A.F} (hq : E.aux_sym_10349 q) :
    ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (aux_sym_3844.aux_sym_6360 (E.aux_decl_973 j) - j * aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 q).step (E.aux_sym_5734 - j))) =
      aux_sym_2804 (E.aux_sym_347 q) ^ 2 - E.aux_sym_5734 ^ 2 := by
  simp only [E.finset_sum_eq_lem_157 hq.1, E.aux_eq_lem_13012 hq]
  rw [(aux_lem_3719 E hq).aux_sym_9005, A.aux_sym_127, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib,
      finset_sum_eq_lem_128,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem aux_le_lem_7763 (R : ℕ) : (2 * R : ℕ) * (5 * aux_sym_9945 (4 * R + 1)) ≤
    200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : aux_sym_9945 (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [aux_sym_9945, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

end AuxNs3377

open AuxNs3377 in
theorem aux_lem_7758 (h_step_49494 : AuxNs6244) (h_step_48409 : auxDef_3456) (h_step_5812 : AuxNs5685) :
    AuxNs3377 := by
  intro A k E p 𝔓 hc hp hd
  have int := aux_lem_3719 E hp
  have fin := aux_lem_29929 E hp
  have h_step_14755 := finset_sum_mem_lem_47 E hp
  have aux_sym_9676 := A.dg.nonpos _ (aux_lem_12051 E 0)
  set y := E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F))
  set L := ∑ v, (E.R v - (E.z v).aux_sym_181) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (auxDef_8944 E v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.aux_sym_7820 ℓ (y.step ((E.aux_sym_5734 : ℝ) - j))
    ((A.aux_sym_68 ℓ).aux_sym_344 ((padicValInt ℓ (auxDef_8944 E v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.aux_sym_5734), ((A.dg.deg (E.aux_decl_973 (j + 1)) - A.dg.deg (E.aux_decl_973 j)) +
      ht p * (aux_sym_3844.aux_sym_6360 (E.aux_decl_973 j) - j * aux_sym_3844.aux_sym_6360 (y.step ((E.aux_sym_5734 : ℝ) - j))) + aux_sym_3844.aux_sym_6360
          (y.step ((E.aux_sym_5734 : ℝ) - j)) * L -
      5 * aux_sym_9945 (4 * E.aux_sym_5734 + 1)) ≤ ∑ j ∈ Finset.range (2 * E.aux_sym_5734),
          (b j + A.aux_sym_377 (y.step ((E.aux_sym_5734 : ℝ) - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [h_step_49494 A E p 𝔓 j hc hp hd, h_step_48409 A E p j hc hp hj,
        aux_lem_27594 (show 2 * j + 1 ≤ 4 * E.aux_sym_5734 + 1 by omega)]
  have aux_sym_6923 : ∑ j ∈ Finset.range (2 * E.aux_sym_5734), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.aux_sym_68 ℓ).b y
      ((A.aux_sym_68 ℓ).aux_sym_344 ((padicValInt ℓ (auxDef_8944 E v p) : ℝ≥0) • E.z v)) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ =>
        Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [finset_sum_eq_lem_53 ℓ int ((A.aux_sym_68 ℓ).dist_nnreal_eq_zero_lem _ 0).2.1, ← Finset.mul_sum,
      finset_sum_eq_lem_159 _ fun a => A.B.aux_sym_7820 ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.aux_sym_5734), A.aux_sym_377 (y.step ((E.aux_sym_5734 : ℝ) - j)) = -A.D y := by
    rw [h_step_5812 A y E.aux_sym_5734 fin int, neg_neg, finset_sum_eq_lem_159 _ fun a => A.aux_sym_377 (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * aux_sym_9945 _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => A.dg.deg (E.aux_decl_973 j), h_step_14755, finset_sum_eq_lem_91 int, aux_sym_6923, height,
      Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at steps
  linarith [aux_le_lem_7763 E.aux_sym_5734]

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
