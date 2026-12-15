module

public import Proofs.ConvexMeasure.MatrixLinearNs370SplitNatDeg16

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570

variable {k : Type} [Field k]

@[simp] theorem combinatorics_graph_eq_lem_6290 (f g : k[X]) : convexMeasureDef_430 OnePoint.infty f g = f := rfl
@[simp] theorem nat_deg_eq_lem_40 (v : k) (f g : k[X]) : convexMeasureDef_430 (v : OnePoint k) f g = g - C v * f := rfl
@[simp] theorem nat_deg_eq_lem_32 (D : ℕ) (q : k[X]) : valPrimeSpectrumDef_6 OnePoint.infty D q = D - q.natDegree := rfl
@[simp] theorem nat_deg_le_lem_122 (v : k) (D : ℕ) (q : k[X]) : valPrimeSpectrumDef_6 (v : OnePoint k) D q = rootMultiplicity v q := rfl

theorem nat_deg_le_lem_150 (f g : k[X]) : f.natDegree ≤ natDegDef_16 f g := le_max_left _ _
theorem coeff_nat_deg_le_lem_52 (f g : k[X]) : g.natDegree ≤ natDegDef_16 f g := le_max_right _ _

theorem poly_coprime_nat_deg_le_lem (l : OnePoint k) (f g : k[X]) : (convexMeasureDef_430 l f g).natDegree ≤ natDegDef_16 f g := by
  induction l using OnePoint.rec with
  | infty => exact nat_deg_le_lem_150 f g
  | coe v =>
    refine (natDegree_sub_le _ _).trans (max_le (coeff_nat_deg_le_lem_52 f g) ?_)
    exact (natDegree_C_mul_le _ _).trans (nat_deg_le_lem_150 f g)

theorem sum_le_of_nat_deg_lem {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, valPrimeSpectrumDef_6 v D q ≤ D := by
  classical
  let S : Finset (OnePoint k) := q.roots.toFinset.map ⟨(↑), OnePoint.coe_injective⟩
  have hS : OnePoint.infty ∉ S := by simp [S]
  have h₁ : ∑ v ∈ N, valPrimeSpectrumDef_6 v D q ≤ ∑ v ∈ insert OnePoint.infty S, valPrimeSpectrumDef_6 v D q := by
    refine Finset.sum_le_sum_of_ne_zero fun v _ core_arithmetic_eq_lem_15176 => ?_
    induction v using OnePoint.rec with
    | infty => exact Finset.mem_insert_self _ _
    | coe v =>
      refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨v, ?_, rfl⟩)
      rw [Multiset.mem_toFinset, mem_roots hq]
      exact (rootMultiplicity_pos hq).1 (Nat.pos_of_ne_zero core_arithmetic_eq_lem_15176)
  have h₂ : ∑ v ∈ S, valPrimeSpectrumDef_6 v D q = q.roots.card := by
    rw [Finset.sum_map, ← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_congr rfl fun v _ => (count_roots q).symm
  rw [Finset.sum_insert hS, h₂, nat_deg_eq_lem_32] at h₁
  have := card_roots' q
  omega

theorem combinatorics_graph_ne_zero_of_nat_deg_lem {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (v : OnePoint k) : valPrimeSpectrumDef_6 v D q ≤ D := by
  simpa using sum_le_of_nat_deg_lem hq hD {v}

theorem combinatorics_graph_eq_lem_854 {q : k[X]} (hq : q ≠ 0) (v : k) (n : ℕ) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  induction n with
  | zero => simp [rootMultiplicity_eq_zero]
  | succ n ih => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq) hq), ih, Nat.succ_mul]

theorem val_iff_lem_470 {q : k[X]} (hq : q ≠ 0) (v : OnePoint k) (D n : ℕ) :
    valPrimeSpectrumDef_6 v (n * D) (q ^ n) = n * valPrimeSpectrumDef_6 v D q := by
  induction v using OnePoint.rec with
  | infty => rw [nat_deg_eq_lem_32, nat_deg_eq_lem_32, natDegree_pow, Nat.mul_sub]
  | coe v => exact combinatorics_graph_eq_lem_854 hq v n

theorem coprime_nat_deg_eq_zero_lem (f g : k[X]) (n : ℕ) : natDegDef_16 (f ^ n) (g ^ n) = n * natDegDef_16 f g := by
  rw [natDegDef_16, natDegDef_16, natDegree_pow, natDegree_pow, Nat.mul_max_mul_left]

theorem combinatorics_graph_eq_zero_of_coprime_lem {f g : k[X]} (h : IsCoprime f g) {l : OnePoint k} (hl : convexMeasureDef_430 l f g = 0) :
    natDegDef_16 f g = 0 := by
  induction l using OnePoint.rec with
  | infty =>
    obtain rfl : f = 0 := hl
    rw [natDegDef_16, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 h)]
    rfl
  | coe v =>
    obtain rfl : g = C v * f := sub_eq_zero.1 hl
    have hf : f.natDegree = 0 := natDegree_eq_zero_of_isUnit (h.isUnit_of_dvd (dvd_mul_left _ _))
    have := natDegree_C_mul_le v f
    rw [natDegDef_16]
    omega

theorem combinatorics_graph_eq_of_coprime_lem_12 {f g : k[X]} (h : IsCoprime f g) {l l' : OnePoint k} (hl : convexMeasureDef_430 l f g = 0)
    (hl' : convexMeasureDef_430 l' f g = 0) : l = l' := by
  have coeff_ne_zero_of_val_lem : ¬ (f = 0 ∧ g = 0) := fun e => not_isCoprime_zero_zero (e.1 ▸ e.2 ▸ h)
  induction l using OnePoint.rec with
  | infty =>
    induction l' using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd ⟨hl, by simpa [show f = 0 from hl] using hl'⟩ coeff_ne_zero_of_val_lem
  | coe v =>
    induction l' using OnePoint.rec with
    | infty => exact absurd ⟨hl', by simpa [show f = 0 from hl'] using hl⟩ coeff_ne_zero_of_val_lem
    | coe w =>
      have e : g = C v * f := sub_eq_zero.1 hl
      have e' : g = C w * f := sub_eq_zero.1 hl'
      have hf : f ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem ⟨h0, by simp [e, h0]⟩
      rw [C_injective (mul_right_cancel₀ hf (e.symm.trans e'))]

theorem combinatorics_graph_eq_lem_4130 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (hl : convexMeasureDef_430 l f g ≠ 0) :
    convex_measure_eq_lem_1400 a b l f g = min (a : ℤ) (2 * valPrimeSpectrumDef_6 b (natDegDef_16 f g) (convexMeasureDef_430 l f g) - a) := ite_eq_right hl

theorem coprime_card_eq_zero_lem (a : ℕ) (b l : OnePoint k) (f g : k[X]) : convex_measure_eq_lem_1400 a b l f g ≤ a := by
  unfold convex_measure_eq_lem_1400
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem card_le_of_coprime_lem_10 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : natDegDef_16 f g = 0) : convexMeasureDef_200 (fun _ => a) N f g ≤ (2 - N.card) * a := by
  classical
  have hc : ∀ v ∈ N, convex_measure_eq_lem_1400 a v v f g ≤ (if convexMeasureDef_430 v f g = 0 then 2 * (a : ℤ) else 0) - a := by
    intro v _
    split_ifs with core_arithmetic_eq_lem_15176
    · linarith [coprime_card_eq_zero_lem a v v f g]
    · have := combinatorics_graph_ne_zero_of_nat_deg_lem core_arithmetic_eq_lem_15176 (poly_coprime_nat_deg_le_lem v f g) v
      rw [combinatorics_graph_eq_lem_4130 a v v core_arithmetic_eq_lem_15176]
      refine (min_le_right _ _).trans ?_
      omega
  have hcard : (N.filter fun v => convexMeasureDef_430 v f g = 0).card ≤ 1 :=
    Finset.card_le_one.2 fun v core_arithmetic_eq_lem_15176 w hw =>
      combinatorics_graph_eq_of_coprime_lem_12 h (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2 (Finset.mem_filter.1 hw).2
  have hs := Finset.sum_le_sum hc
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at hs
  have h_card_le_hyp_198 : ((N.filter fun v => convexMeasureDef_430 v f g = 0).card : ℤ) ≤ 1 := by exact_mod_cast hcard
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  simp only [convexMeasureDef_200, sumDef_72, id, hD]
  nlinarith

theorem sum_mem_of_coprime_lem (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : natDegDef_16 f g ≠ 0) :
    convexMeasureDef_200 (fun _ => a) N f g =
      ∑ v ∈ N, min (a : ℤ) (2 * valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) - a) - 2 * natDegDef_16 f g := by
  simp only [convexMeasureDef_200, sumDef_72, id]
  congr 1
  exact Finset.sum_congr rfl fun v _ => combinatorics_graph_eq_lem_4130 a v v fun e => hD (combinatorics_graph_eq_zero_of_coprime_lem h e)

theorem combinatorics_graph_le_of_coprime_lem_2 {f g : k[X]} (h : IsCoprime f g) (hD : natDegDef_16 f g ≠ 0) (v : OnePoint k) :
    valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) ≤ natDegDef_16 f g :=
  combinatorics_graph_ne_zero_of_nat_deg_lem (fun e => hD (combinatorics_graph_eq_zero_of_coprime_lem h e)) (poly_coprime_nat_deg_le_lem v f g) v

theorem card_le_of_coprime_lem_8 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : natDegDef_16 f g ≠ 0) :
    convexMeasureDef_200 (fun _ => a) N f g ≤ N.card * min (a : ℤ) (2 * natDegDef_16 f g - a) - 2 * natDegDef_16 f g := by
  rw [sum_mem_of_coprime_lem a N h hD, ← nsmul_eq_mul, ← Finset.sum_const]
  refine sub_le_sub_right (Finset.sum_le_sum fun v _ => min_le_min_left _ ?_) _
  have := combinatorics_graph_le_of_coprime_lem_2 h hD v
  omega

theorem combinatorics_graph_le_of_coprime_card_lem_2 (a : ℕ) {N : Finset (OnePoint k)} (h2 : N.card = 2) {f g : k[X]}
    (h : IsCoprime f g) : convexMeasureDef_200 (fun _ => a) N f g ≤ 0 := by
  by_cases hD : natDegDef_16 f g = 0
  · simpa [h2] using card_le_of_coprime_lem_10 a N h hD
  · have := card_le_of_coprime_lem_8 a N h hD
    rw [h2] at this
    omega

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570
