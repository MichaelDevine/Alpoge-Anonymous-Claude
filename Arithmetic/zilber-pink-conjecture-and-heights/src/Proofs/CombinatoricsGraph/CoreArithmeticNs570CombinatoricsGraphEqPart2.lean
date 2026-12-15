module
public import Proofs.ConvexMeasure.MatrixLinearNs370SplitNatDeg16Part2

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570

variable {k : Type} [Field k]

@[simp] theorem combinatorics_graph_eq_lem_6290 (f g : k[X]) : convexMeasureDef_430 OnePoint.infty f g = f := rfl
@[simp] theorem nat_deg_eq_lem_40 (v : k) (f g : k[X]) : convexMeasureDef_430 (v : OnePoint k) f g = g - C v * f := rfl
@[simp] theorem nat_deg_eq_lem_32 (D : ℕ) (q : k[X]) : valPrimeSpectrumDef_6 OnePoint.infty D q = D - q.natDegree := rfl
@[simp] theorem nat_deg_le_lem_122 (v : k) (D : ℕ) (q : k[X]) :
    valPrimeSpectrumDef_6 (v : OnePoint k) D q = rootMultiplicity v q := rfl

theorem nat_deg_le_lem_150 (f g : k[X]) : f.natDegree ≤ natDegDef_16 f g := le_max_left _ _
theorem coeff_nat_deg_le_lem_52 (f g : k[X]) : g.natDegree ≤ natDegDef_16 f g := le_max_right _ _

theorem poly_coprime_nat_deg_le_lem (l : OnePoint k) (f g : k[X]) :
    (convexMeasureDef_430 l f g).natDegree ≤ natDegDef_16 f g := by
  cases l with
  | infty => exact nat_deg_le_lem_150 f g
  | coe v =>
    exact (natDegree_sub_le _ _).trans
      (max_le (coeff_nat_deg_le_lem_52 f g)
        ((natDegree_C_mul_le v f).trans (nat_deg_le_lem_150 f g)))

private theorem nat_deg_sum_le_lem_2 {q : k[X]} (S : Finset k) :
    ∑ x ∈ S, rootMultiplicity x q ≤ q.natDegree := by
  classical
  calc ∑ x ∈ S, rootMultiplicity x q = ∑ x ∈ S, q.roots.count x := by simp [count_roots]
    _ ≤ ∑ x ∈ S ∪ q.roots.toFinset, q.roots.count x :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = Multiset.card q.roots := Multiset.sum_count_eq_card fun x hx => by simp [hx]
    _ ≤ q.natDegree := card_roots' q

theorem sum_le_of_nat_deg_lem {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D)
    (N : Finset (OnePoint k)) :
    ∑ v ∈ N, valPrimeSpectrumDef_6 v D q ≤ D := by
  classical
  let e : k ↪ OnePoint k := ⟨(↑), OnePoint.coe_injective⟩
  let S : Finset k := N.preimage (↑) OnePoint.coe_injective.injOn
  have hN : N ⊆ insert OnePoint.infty (S.map e) := by
    intro v core_arithmetic_eq_lem_15176
    cases v with
    | infty => exact Finset.mem_insert_self _ _
    | coe x => exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem e (by simpa [S] using core_arithmetic_eq_lem_15176))
  calc ∑ v ∈ N, valPrimeSpectrumDef_6 v D q ≤ ∑ v ∈ insert OnePoint.infty (S.map e), valPrimeSpectrumDef_6 v D q :=
        Finset.sum_le_sum_of_subset hN
    _ = (D - q.natDegree) + ∑ x ∈ S, rootMultiplicity x q := by
        rw [Finset.sum_insert (by simp [e]), Finset.sum_map]
        rfl
    _ ≤ (D - q.natDegree) + q.natDegree := Nat.add_le_add_left (nat_deg_sum_le_lem_2 S) _
    _ = D := Nat.sub_add_cancel hD

theorem combinatorics_graph_ne_zero_of_nat_deg_lem {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (v : OnePoint k) :
    valPrimeSpectrumDef_6 v D q ≤ D := by
  simpa using sum_le_of_nat_deg_lem hq hD {v}

theorem combinatorics_graph_eq_lem_854 {q : k[X]} (hq : q ≠ 0) (v : k) (n : ℕ) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  induction n with
  | zero => rw [pow_zero, zero_mul, ← C_1, rootMultiplicity_C]
  | succ n ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hq) hq), ih]
    ring

theorem val_iff_lem_470 {q : k[X]} (hq : q ≠ 0) (v : OnePoint k) (D n : ℕ) :
    valPrimeSpectrumDef_6 v (n * D) (q ^ n) = n * valPrimeSpectrumDef_6 v D q := by
  cases v with
  | infty =>
    show n * D - (q ^ n).natDegree = n * (D - q.natDegree)
    rw [natDegree_pow, mul_tsub]
  | coe x => exact combinatorics_graph_eq_lem_854 hq x n

theorem coprime_nat_deg_eq_zero_lem (f g : k[X]) (n : ℕ) : natDegDef_16 (f ^ n) (g ^ n) = n * natDegDef_16 f g := by
  unfold natDegDef_16
  rw [natDegree_pow, natDegree_pow, mul_max_of_nonneg _ _ n.zero_le]

theorem combinatorics_graph_eq_zero_of_coprime_lem {f g : k[X]} (h : IsCoprime f g) {l : OnePoint k}
    (hl : convexMeasureDef_430 l f g = 0) :
    natDegDef_16 f g = 0 := by
  cases l with
  | infty =>
    have hf : f = 0 := hl
    subst hf
    have hg := natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp h)
    simp [natDegDef_16, hg]
  | coe v =>
    have hg : g = C v * f := sub_eq_zero.mp hl
    subst hg
    have hf := natDegree_eq_zero_of_isUnit (isCoprime_self.mp h.of_mul_right_right)
    have hvf := natDegree_C_mul_le v f
    unfold natDegDef_16
    omega

theorem combinatorics_graph_eq_of_coprime_lem_12 {f g : k[X]} (h : IsCoprime f g) {l l' : OnePoint k}
    (hl : convexMeasureDef_430 l f g = 0) (hl' : convexMeasureDef_430 l' f g = 0) : l = l' := by
  have hinf : ∀ w : k, f = 0 → g - C w * f ≠ 0 := by
    intro w hf hw
    rw [hf, mul_zero, sub_zero] at hw
    rw [hf, hw] at h
    exact not_isUnit_zero (isCoprime_zero_left.mp h)
  cases l with
  | infty =>
    cases l' with
    | infty => rfl
    | coe w => exact absurd hl' (hinf w hl)
  | coe v =>
    cases l' with
    | infty => exact absurd hl (hinf v hl')
    | coe w =>
      have core_arithmetic_eq_lem_15176 : g - C v * f = 0 := hl
      have hw : g - C w * f = 0 := hl'
      have hf : f ≠ 0 := fun hf => hinf v hf core_arithmetic_eq_lem_15176
      have hC : C v * f = C w * f := by linear_combination hw - core_arithmetic_eq_lem_15176
      rw [C_inj.mp (mul_right_cancel₀ hf hC)]

theorem combinatorics_graph_eq_lem_4130 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (hl : convexMeasureDef_430 l f g ≠ 0) :
    convex_measure_eq_lem_1400 a b l f g = min (a : ℤ) (2 * valPrimeSpectrumDef_6 b (natDegDef_16 f g) (convexMeasureDef_430 l f g) - a) := by
  simp only [convex_measure_eq_lem_1400, hl, ↓reduceIte]

theorem coprime_card_eq_zero_lem (a : ℕ) (b l : OnePoint k) (f g : k[X]) : convex_measure_eq_lem_1400 a b l f g ≤ a := by
  unfold convex_measure_eq_lem_1400
  split_ifs
  exacts [le_rfl, min_le_left _ _]

theorem card_le_of_coprime_lem_10 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : natDegDef_16 f g = 0) : convexMeasureDef_200 (fun _ => a) N f g ≤ (2 - N.card) * a := by
  classical
  have h_abs_hyp_36 : ∀ v ∈ N,
      convex_measure_eq_lem_1400 a v v f g ≤ -a + if convexMeasureDef_430 v f g = 0 then 2 * (a : ℤ) else 0 := by
    intro v _
    by_cases h0 : convexMeasureDef_430 v f g = 0
    · simp only [h0, ↓reduceIte]
      linarith [coprime_card_eq_zero_lem a v v f g]
    · simp only [h0, ↓reduceIte]
      rw [combinatorics_graph_eq_lem_4130 a v v h0, hD]
      have h_step_hyp_49946 : valPrimeSpectrumDef_6 v 0 (convexMeasureDef_430 v f g) = 0 :=
        Nat.le_zero.mp (combinatorics_graph_ne_zero_of_nat_deg_lem h0 ((poly_coprime_nat_deg_le_lem v f g).trans hD.le) v)
      rw [h_step_hyp_49946]
      simp
  have matrix_linear_le_lem_796 : (N.filter fun v => convexMeasureDef_430 v f g = 0).card ≤ 1 :=
    Finset.card_le_one.mpr fun x hx y hy =>
      combinatorics_graph_eq_of_coprime_lem_12 h (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hsum := Finset.sum_le_sum h_abs_hyp_36
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  have h_submodule_mem_hyp_18 : ((N.filter fun v => convexMeasureDef_430 v f g = 0).card : ℤ) ≤ 1 := by exact_mod_cast matrix_linear_le_lem_796
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  have val_fld_2332 : convexMeasureDef_200 (fun _ => a) N f g = ∑ v ∈ N, convex_measure_eq_lem_1400 a v v f g := by
    simp [convexMeasureDef_200, sumDef_72, hD]
  rw [val_fld_2332]
  nlinarith

theorem sum_mem_of_coprime_lem (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : natDegDef_16 f g ≠ 0) :
    convexMeasureDef_200 (fun _ => a) N f g =
      ∑ v ∈ N, min (a : ℤ) (2 * valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) - a) - 2 * natDegDef_16 f g := by
  unfold convexMeasureDef_200 sumDef_72
  congr 1
  exact Finset.sum_congr rfl fun v _ =>
    combinatorics_graph_eq_lem_4130 a v v fun h0 => hD (combinatorics_graph_eq_zero_of_coprime_lem h h0)

theorem combinatorics_graph_le_of_coprime_lem_2 {f g : k[X]} (h : IsCoprime f g) (hD : natDegDef_16 f g ≠ 0) (v : OnePoint k) :
    valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) ≤ natDegDef_16 f g :=
  combinatorics_graph_ne_zero_of_nat_deg_lem (fun h0 => hD (combinatorics_graph_eq_zero_of_coprime_lem h h0)) (poly_coprime_nat_deg_le_lem v f g) v

theorem card_le_of_coprime_lem_8 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : natDegDef_16 f g ≠ 0) :
    convexMeasureDef_200 (fun _ => a) N f g ≤ N.card * min (a : ℤ) (2 * natDegDef_16 f g - a) - 2 * natDegDef_16 f g := by
  rw [sum_mem_of_coprime_lem a N h hD]
  have hsum : ∑ v ∈ N, min (a : ℤ) (2 * valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) - a) ≤
      ∑ v ∈ N, min (a : ℤ) (2 * natDegDef_16 f g - a) :=
    Finset.sum_le_sum fun v _ =>
      min_le_min le_rfl (by
        have := combinatorics_graph_le_of_coprime_lem_2 h hD v
        omega)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

theorem combinatorics_graph_le_of_coprime_card_lem_2 (a : ℕ) {N : Finset (OnePoint k)} (h2 : N.card = 2) {f g : k[X]}
    (h : IsCoprime f g) : convexMeasureDef_200 (fun _ => a) N f g ≤ 0 := by
  by_cases hD : natDegDef_16 f g = 0
  · simpa [h2] using card_le_of_coprime_lem_10 a N h hD
  · have ht := card_le_of_coprime_lem_8 a N h hD
    simp only [h2, Nat.cast_ofNat] at ht
    linarith [min_le_left (a : ℤ) (2 * natDegDef_16 f g - a), min_le_right (a : ℤ) (2 * natDegDef_16 f g - a)]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570
