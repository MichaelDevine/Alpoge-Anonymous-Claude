module

public import Proofs.CoreArithmetic.CoreArithmeticNs3556StepCoreArithmeticStep

@[expose] public section

open Polynomial
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3556

variable {k : Type} [Field k] {ι : Type}

open Classical in
def coreArithmeticDef_282 (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℕ :=
  if convexMeasureDef_430 l f g = 0 then 0 else a - valPrimeSpectrumDef_6 b (natDegDef_16 f g) (convexMeasureDef_430 l f g)

def sumDef_602 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℕ :=
  ∑ v ∈ N, coreArithmeticDef_282 (a v) (b v) (l v) f g + natDegDef_16 f g

theorem sum_mem_lem_1148 (a : ℕ) (b l : OnePoint k) (f g : k[X]) : convex_measure_eq_lem_1400 a b l f g = a - 2 * coreArithmeticDef_282 a b l f g := by
  unfold convex_measure_eq_lem_1400 coreArithmeticDef_282
  split_ifs
  · simp
  · omega

theorem sum_mem_lem_812 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    sumDef_72 a N b l f g = (∑ v ∈ N, a v : ℕ) - 2 * sumDef_602 a N b l f g := by
  simp only [sumDef_72, sumDef_602, sum_mem_lem_1148, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  ring

theorem nat_deg_exists_lem_36 (l : OnePoint k) (f g : k[X]) : (convexMeasureDef_430 l f g).natDegree ≤ natDegDef_16 f g :=
  nat_deg_le_lem_64 l (le_max_left _ _) (le_max_right _ _)

variable {a : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' f g : k[X]}

theorem core_arithmetic_ne_zero_lem_316 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    ∃ c : k[X], c ≠ 0 ∧ CoreArithmeticStepNs2 a N b l (sumDef_602 a N b l f g) (c * f) (c * g) := by
  classical
  have h : CoreArithmeticStepNs2 (fun v => a v - coreArithmeticDef_282 (a v) (b v) (l v) f g) N b l (natDegDef_16 f g) f g := by
    refine ⟨le_max_left _ _, le_max_right _ _, fun v _ => (polynomial_rings_iff_lem_258 (nat_deg_exists_lem_36 _ f g)).2 ?_⟩
    unfold coreArithmeticDef_282
    split_ifs with h0
    · exact Or.inl h0
    · exact Or.inr (by omega)
  exact ⟨_, nat_deg_sum_ne_zero_lem_8 _ N b, h.mul (nat_deg_sum_le_lem_20 _ N b) (fun v core_arithmetic_eq_lem_15176 => sum_mem_lem_2040 _ b core_arithmetic_eq_lem_15176)
    fun v _ => by omega⟩

theorem sum_le_lem_590 (hb : Set.InjOn b N) (h : CoreArithmeticStepNs2 a N b l D x y) (coeff_ne_zero_of_val_lem : f * y ≠ g * x) :
    ∑ v ∈ N, a v ≤ sumDef_602 a N b l f g + D := by
  obtain ⟨c, hc, hs⟩ := core_arithmetic_ne_zero_lem_316 a N b l f g
  refine hs.log_card_sum_le_lem_2 hb h fun e => mul_ne_zero hc (sub_ne_zero.2 coeff_ne_zero_of_val_lem) ?_
  rw [← e]
  ring

theorem core_arithmetic_exists_of_coprime_lem_4 (hfg : IsCoprime f g) (e : f * y = g * x) : ∃ c, x = c * f ∧ y = c * g := by
  obtain ⟨p, q, hpq⟩ := hfg
  exact ⟨p * x + q * y, by linear_combination (-x) * hpq - q * e, by linear_combination (-y) * hpq + p * e⟩

theorem nat_deg_eq_of_coprime_lem_4 {c : k[X]} (hc : c ≠ 0) (hfg : IsCoprime f g) :
    natDegDef_16 (c * f) (c * g) = c.natDegree + natDegDef_16 f g := by
  unfold natDegDef_16
  by_cases hf : f = 0
  · have hg : g ≠ 0 := hfg.ne_zero_or_ne_zero.resolve_left (not_not.2 hf)
    simp [hf, natDegree_mul hc hg]
  by_cases hg : g = 0
  · simp [hg, natDegree_mul hc hf]
  rw [natDegree_mul hc hf, natDegree_mul hc hg]
  omega

theorem core_arithmetic_le_of_coprime_lem_4 (hb : Set.InjOn b N) (hfg : IsCoprime f g) {c : k[X]} (hc : c ≠ 0)
    (h : CoreArithmeticStepNs2 a N b l D (c * f) (c * g)) : sumDef_602 a N b l f g ≤ D := by
  have hD : c.natDegree + natDegDef_16 f g ≤ D := nat_deg_eq_of_coprime_lem_4 hc hfg ▸ max_le h.derivDef_58 h.matrix_exists_lem_224
  obtain ⟨E, rfl⟩ : ∃ E, D = E + natDegDef_16 f g := ⟨D - natDegDef_16 f g, by omega⟩
  have hE : c.natDegree ≤ E := by omega
  have core_arithmetic_eq_lem_15176 : ∀ v ∈ N, PolynomialRingsNs2168 (b v) E (coreArithmeticDef_282 (a v) (b v) (l v) f g) c := fun v core_arithmetic_eq_lem_15176 => by
    unfold coreArithmeticDef_282
    split_ifs with h0
    · exact core_arithmetic_eq_lem_15982 _ _ _
    · have h1 := (core_arithmetic_iff_of_nat_deg_lem (abs_eq_lem_1316 (l v) c f g ▸ mul_ne_zero hc h0) (h.matrixDef_2 v)).1 (h.matrix_det_eq_lem_252 v core_arithmetic_eq_lem_15176)
      rw [abs_eq_lem_1316, abelian_heights_eq_lem_828 _ hE (nat_deg_exists_lem_36 _ f g) hc h0] at h1
      exact (core_arithmetic_iff_of_nat_deg_lem hc hE).2 (by omega)
  obtain ⟨e, -, he, -⟩ := nat_deg_sum_exists_lem_4 _ b N hb hc hE core_arithmetic_eq_lem_15176
  unfold sumDef_602
  omega

theorem core_arithmetic_eq_of_coprime_sum_lem_4 (hb : Set.InjOn b N) (h : CoreArithmeticStepNs2 a N b l D x y) (h' : CoreArithmeticStepNs2 a N b l D' x' y')
    (hD : D + D' = ∑ v ∈ N, a v) (hd : x * y' - y * x' ≠ 0) (hfg : IsCoprime f g) (e : f * y = g * x) :
    sumDef_602 a N b l f g = D := by
  obtain ⟨c, rfl, rfl⟩ := core_arithmetic_exists_of_coprime_lem_4 hfg e
  have hc : c ≠ 0 := fun e => hd (by simp [e])
  have coeff_ne_zero_of_val_lem : f * y' ≠ g * x' := fun e => hd (by linear_combination c * e)
  have h1 := sum_le_lem_590 hb h' coeff_ne_zero_of_val_lem
  have h2 := core_arithmetic_le_of_coprime_lem_4 hb hfg hc h
  omega

theorem coprime_eq_lem (x y : k[X]) : ∃ f g : k[X], IsCoprime f g ∧ f * y = g * x := by
  classical
  obtain ⟨f, g, hf, hg, hu⟩ := extract_gcd x y
  exact ⟨f, g, (gcd_isUnit_iff f g).1 hu, by linear_combination f * hg - g * hf⟩

theorem core_arithmetic_ne_zero_lem_6 {u : k} (hu : u ≠ 0) (s t : k) : artin_galois_eq_lem_56 (u * s) (u * t) = artin_galois_eq_lem_56 s t := by
  unfold artin_galois_eq_lem_56
  by_cases hs : s = 0
  · simp [hs]
  · rw [ite_eq_right hs, ite_eq_right (mul_ne_zero hu hs), mul_div_mul_left _ _ hu]

theorem nat_deg_abs_le_lem_6 {u : k} (hu : u ≠ 0) (f g : k[X]) : coeffDef_78 (C u * f) (C u * g) = coeffDef_78 f g := by
  funext s
  induction s using OnePoint.rec with
  | infty => simp [coeffDef_78, natDegDef_16, natDegree_C_mul hu, core_arithmetic_ne_zero_lem_6 hu]
  | coe v => simp [coeffDef_78, core_arithmetic_ne_zero_lem_6 hu]

theorem abs_le_lem_1734 (a a' : ℕ) (b l : OnePoint k) (f g : k[X]) :
    |convex_measure_eq_lem_1400 a b l f g - convex_measure_eq_lem_1400 a' b l f g| ≤ |(a : ℤ) - a'| := by
  unfold convex_measure_eq_lem_1400
  split_ifs
  · exact le_rfl
  · rw [abs_le]
    rcases abs_cases ((a : ℤ) - a') with h | h <;> omega

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3556
