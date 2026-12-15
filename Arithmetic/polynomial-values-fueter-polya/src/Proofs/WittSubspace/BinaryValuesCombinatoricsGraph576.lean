module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
open MvPolynomial
open scoped Polynomial

namespace WittSubspaceNs674

def combinatoricsGraphDef_576 (n : ℕ) : Fin 2 → ℕ := ![n, 1]

theorem witt_subspace_eq_lem_1078 (n : ℕ) (m : Fin 2 →₀ ℕ) :
    wt (n : ℚ) m = ((Finsupp.weight (combinatoricsGraphDef_576 n) m : ℕ) : ℚ) := by
  simp [wt, Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, combinatoricsGraphDef_576]

def wittSubspaceDef_306 (n : ℕ) (a s : ℚ) : Fin 2 → BinaryPolynomial := ![C s * X 0 + C a * X 1 ^ n, X 1]

def mvpolyPolyPrimeDef_12 (n : ℕ) (a s : ℚ) : BinaryPolynomial →ₐ[ℚ] BinaryPolynomial := aeval (wittSubspaceDef_306 n a s)

def wittSubspaceDef_790 (n : ℕ) (a s : ℚ) : BinaryPolynomial →ₐ[ℚ] BinaryPolynomial :=
  aeval ![C s⁻¹ * X 0 - C (s⁻¹ * a) * X 1 ^ n, X 1]

def coreArithmeticDef_1764 (n : ℕ) (a s : ℚ) (hs : s ≠ 0) : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial :=
  AlgEquiv.ofAlgHom (mvpolyPolyPrimeDef_12 n a s) (wittSubspaceDef_790 n a s)
    (by
      have h : C s * C s⁻¹ = (1 : BinaryPolynomial) := by rw [← C_mul, mul_inv_cancel₀ hs, C_1]
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · simp only [mvpolyPolyPrimeDef_12, wittSubspaceDef_790, wittSubspaceDef_306, AlgHom.comp_apply, aeval_X, map_sub, map_mul,
          Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, AlgHom.coe_id, id_eq, aeval_C,
          algebraMap_eq, map_pow]
        linear_combination X 0 * h
      · simp [mvpolyPolyPrimeDef_12, wittSubspaceDef_790, wittSubspaceDef_306])
    (by
      have h : C s * C s⁻¹ = (1 : BinaryPolynomial) := by rw [← C_mul, mul_inv_cancel₀ hs, C_1]
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · simp only [mvpolyPolyPrimeDef_12, wittSubspaceDef_790, wittSubspaceDef_306, AlgHom.comp_apply, aeval_X, map_add, map_mul,
          Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, AlgHom.coe_id, id_eq, aeval_C,
          algebraMap_eq, map_pow]
        linear_combination (X 0 - C a * X 1 ^ n) * h
      · simp [mvpolyPolyPrimeDef_12, wittSubspaceDef_790, wittSubspaceDef_306])

theorem weighted_homog_prop_lem_18 (n : ℕ) (a s : ℚ) (i : Fin 2) :
    IsWeightedHomogeneous (combinatoricsGraphDef_576 n) (wittSubspaceDef_306 n a s i) (combinatoricsGraphDef_576 n i) := by
  fin_cases i
  · have h1 := ((isWeightedHomogeneous_X ℚ (combinatoricsGraphDef_576 n) 1).pow n).C_mul a
    have h0 := (isWeightedHomogeneous_X ℚ (combinatoricsGraphDef_576 n) 0).C_mul s
    simp only [combinatoricsGraphDef_576, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      mul_one] at h0 h1
    exact h0.add h1
  · exact isWeightedHomogeneous_X ℚ (combinatoricsGraphDef_576 n) 1

theorem weighted_homog_prop_lem_22 {w : Fin 2 → ℕ} (φ : Fin 2 → BinaryPolynomial)
    (hφ : ∀ i, IsWeightedHomogeneous w (φ i) (w i)) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    IsWeightedHomogeneous w (aeval φ (monomial m c)) (Finsupp.weight w m) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    algebraMap_eq]
  have hw : Finsupp.weight w m = 0 + (m 0 • w 0 + m 1 • w 1) := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
  rw [hw]
  exact (isWeightedHomogeneous_C w c).mul (((hφ 0).pow _).mul ((hφ 1).pow _))

theorem witt_subspace_eq_of_weighted_homog_lem_4 {w : Fin 2 → ℕ} (φ : Fin 2 → BinaryPolynomial)
    (hφ : ∀ i, IsWeightedHomogeneous w (φ i) (w i)) (d : ℕ) (g : BinaryPolynomial) :
    weightedHomogeneousComponent w d (aeval φ g) =
      aeval φ (weightedHomogeneousComponent w d g) := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [weightedHomogeneousComponent_of_mem (n := Finsupp.weight w m)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2
          (weighted_homog_prop_lem_22 φ hφ m c)),
      weightedHomogeneousComponent_of_mem (n := Finsupp.weight w m)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2
          (isWeightedHomogeneous_monomial w m c rfl))]
    split_ifs <;> simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

theorem poly_eq_lem_180 (g : BinaryPolynomial) (n d : ℕ) :
    core_arithmetic_eq_lem_258 g n d = aeval ![(Polynomial.X : ℚ[X]), 1]
      (weightedHomogeneousComponent (combinatoricsGraphDef_576 n) d g) := by
  classical
  rw [weightedHomogeneousComponent_apply, map_sum, core_arithmetic_eq_lem_258]
  refine Finset.sum_congr ?_ fun m _ => ?_
  · ext m
    simp only [Finset.mem_filter, witt_subspace_eq_lem_1078, Nat.cast_inj]
  · rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul_X_pow_eq_monomial]

theorem witt_subspace_eq_lem_2294 {g : BinaryPolynomial} {n : ℕ} {μ : ℚ} (h : CoreArithmeticNs54 g n μ) : ∃ d : ℕ, μ = d := by
  obtain ⟨m, -, hm⟩ := h.2
  exact ⟨_, hm.symm.trans (witt_subspace_eq_lem_1078 n m)⟩

theorem supp_exists_lem_8 {w : Fin 2 → ℕ} {g : BinaryPolynomial} {d : ℕ}
    (h : weightedHomogeneousComponent w d g ≠ 0) :
    ∃ m ∈ g.support, Finsupp.weight w m = d := by
  classical
  obtain ⟨m, hm⟩ := ne_zero_iff.1 h
  rw [coeff_weightedHomogeneousComponent] at hm
  split_ifs at hm with hw
  · exact ⟨m, mem_support_iff.2 hm, hw⟩
  · exact absurd rfl hm

theorem witt_subspace_ne_zero_of_supp_lem {w : Fin 2 → ℕ} {g : BinaryPolynomial} {m : Fin 2 →₀ ℕ} (hm : m ∈ g.support) :
    weightedHomogeneousComponent w (Finsupp.weight w m) g ≠ 0 := by
  classical
  intro h
  have := congrArg (fun p : BinaryPolynomial => p.coeff m) h
  simp only [coeff_weightedHomogeneousComponent, ite_true] at this
  exact mem_support_iff.1 hm (by simpa using this)

theorem supp_exists_lem_26 {n : ℕ} {a s : ℚ} {g : BinaryPolynomial} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (mvpolyPolyPrimeDef_12 n a s g).support) :
    ∃ m' ∈ g.support, Finsupp.weight (combinatoricsGraphDef_576 n) m' = Finsupp.weight (combinatoricsGraphDef_576 n) m := by
  classical
  apply supp_exists_lem_8
  intro h0
  have hc := congrArg (fun p : BinaryPolynomial => p.coeff m)
    (witt_subspace_eq_of_weighted_homog_lem_4 (wittSubspaceDef_306 n a s) (weighted_homog_prop_lem_18 n a s)
      (Finsupp.weight (combinatoricsGraphDef_576 n) m) g)
  rw [coeff_weightedHomogeneousComponent, h0, map_zero] at hc
  exact mem_support_iff.1 hm (by simpa [mvpolyPolyPrimeDef_12] using hc)

theorem witt_subspace_prop_lem_350 {g : BinaryPolynomial} {n : ℕ} {μ a s : ℚ} (hs : s ≠ 0) (h : CoreArithmeticNs54 g n μ) :
    CoreArithmeticNs54 (mvpolyPolyPrimeDef_12 n a s g) n μ := by
  classical
  refine ⟨fun m hm => ?_, ?_⟩
  · obtain ⟨m', hm', hw⟩ := supp_exists_lem_26 hm
    rw [witt_subspace_eq_lem_1078, ← hw, ← witt_subspace_eq_lem_1078]
    exact h.1 m' hm'
  · obtain ⟨m₀, hm₀, hμ⟩ := h.2
    set d := Finsupp.weight (combinatoricsGraphDef_576 n) m₀
    have coeff_ne_zero_of_val_lem : mvpolyPolyPrimeDef_12 n a s (weightedHomogeneousComponent (combinatoricsGraphDef_576 n) d g) ≠ 0 := by
      intro h0
      apply witt_subspace_ne_zero_of_supp_lem (w := combinatoricsGraphDef_576 n) hm₀
      exact (coreArithmeticDef_1764 n a s hs).injective (h0.trans (map_zero _).symm)
    rw [mvpolyPolyPrimeDef_12, ← witt_subspace_eq_of_weighted_homog_lem_4 _ (weighted_homog_prop_lem_18 n a s)] at coeff_ne_zero_of_val_lem
    obtain ⟨m, hm⟩ := ne_zero_iff.1 coeff_ne_zero_of_val_lem
    rw [coeff_weightedHomogeneousComponent] at hm
    split_ifs at hm with hw
    · refine ⟨m, mem_support_iff.2 hm, ?_⟩
      rw [witt_subspace_eq_lem_1078, hw, ← hμ, witt_subspace_eq_lem_1078]
    · exact absurd rfl hm

theorem poly_eq_lem_262 (g : BinaryPolynomial) (n d : ℕ) (a s : ℚ) :
    core_arithmetic_eq_lem_258 (mvpolyPolyPrimeDef_12 n a s g) n d =
      (core_arithmetic_eq_lem_258 g n d).comp (Polynomial.C s * Polynomial.X + Polynomial.C a) := by
  rw [poly_eq_lem_180, poly_eq_lem_180, mvpolyPolyPrimeDef_12,
    witt_subspace_eq_of_weighted_homog_lem_4 _ (weighted_homog_prop_lem_18 n a s), Polynomial.comp_eq_aeval,
    ← AlgHom.comp_apply, comp_aeval, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  fin_cases i <;> simp [wittSubspaceDef_306]

theorem poly_eq_lem_192 (p : ℚ[X]) (a s : ℚ) (hs : s ≠ 0) :
    (p.comp (Polynomial.C s * Polynomial.X + Polynomial.C a)).natTrailingDegree =
      p.rootMultiplicity a := by
  rw [← Polynomial.rootMultiplicity_eq_natTrailingDegree',
    Polynomial.rootMultiplicity_comp_C_mul_X_add_C _ _ _ _ (isUnit_iff_ne_zero.2 hs)]
  simp

theorem witt_subspace_eq_lem_1950 (g : BinaryPolynomial) (lam μ a : ℚ) :
    sumDef_10 g lam μ a = (core_arithmetic_eq_lem_258 g lam μ).rootMultiplicity a := by
  rw [sumDef_10, Polynomial.eq_rootMultiplicity_map (algebraMap ℚ ℝ).injective a]
  simp

theorem poly_eq_of_mvpoly_lem_170 (n : ℕ) (a s : ℚ) (g : BinaryPolynomial) :
    finSuccEquiv ℚ 1 (mvpolyPolyPrimeDef_12 n a s g) = (finSuccEquiv ℚ 1 g).comp
      (Polynomial.C (C s) * Polynomial.X + Polynomial.C (C a * X 0 ^ n)) := by
  have hX1 : finSuccEquiv ℚ 1 (X 1) = Polynomial.C (X 0) := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl, finSuccEquiv_X_succ]
  have hC : ∀ r : ℚ, finSuccEquiv ℚ 1 (C r) = Polynomial.C (C r) := fun r => by
    rw [← algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply, algebraMap_eq]
  induction g using MvPolynomial.induction_on with
  | C r => rw [mvpolyPolyPrimeDef_12, aeval_C, algebraMap_eq, hC, Polynomial.C_comp]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.add_comp]
  | mul_X p i hp =>
    rw [map_mul (mvpolyPolyPrimeDef_12 n a s), map_mul (finSuccEquiv ℚ 1), map_mul (finSuccEquiv ℚ 1) p, hp,
      Polynomial.mul_comp]
    refine congrArg (HMul.hMul _) ?_
    fin_cases i
    · simp [mvpolyPolyPrimeDef_12, wittSubspaceDef_306, hX1, hC, finSuccEquiv_X_zero]
    · simp [mvpolyPolyPrimeDef_12, wittSubspaceDef_306, hX1]

theorem deg_eq_lem_92 (n : ℕ) (a s : ℚ) (hs : s ≠ 0) (g : BinaryPolynomial) :
    (mvpolyPolyPrimeDef_12 n a s g).degreeOf 0 = g.degreeOf 0 := by
  rw [← natDegree_finSuccEquiv, ← natDegree_finSuccEquiv, poly_eq_of_mvpoly_lem_170,
    Polynomial.natDegree_comp, Polynomial.natDegree_linear (by simpa using hs), mul_one]

theorem tot_deg_eq_lem_4 {g : BinaryPolynomial} {μ : ℚ} (h : CoreArithmeticNs54 g 1 μ) : (g.totalDegree : ℚ) = μ := by
  have hsum : ∀ m : Fin 2 →₀ ℕ, ((m.sum fun _ e => e : ℕ) : ℚ) = wt 1 m := by
    intro m
    simp [wt, Finsupp.sum_fintype, Fin.sum_univ_two]
  obtain ⟨m₀, hm₀, hμ⟩ := h.2
  apply le_antisymm
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup g.support (support_nonempty.2
      (ne_zero_iff.2 ⟨m₀, mem_support_iff.1 hm₀⟩)) (fun m => m.sum fun _ e => e)
    rw [totalDegree, hmax, hsum]
    exact h.1 m hm
  · rw [← hμ, ← hsum]
    exact_mod_cast le_totalDegree hm₀

end WittSubspaceNs674

open WittSubspaceNs674 in
theorem witt_subspace_eq_lem_3216 : IsDegTotDegExistsPred := by
  intro f n μ a s hf hn hs
  obtain ⟨d, rfl⟩ := witt_subspace_eq_lem_2294 hf
  refine ⟨coreArithmeticDef_1764 n a s hs, fun z => ?_, witt_subspace_prop_lem_350 hs hf, ?_, deg_eq_lem_92 n a s hs f,
    fun h1 => ?_⟩
  · simp [CombinatoricsGraphNs350, ev, coreArithmeticDef_1764, mvpolyPolyPrimeDef_12, wittSubspaceDef_306]
  · change (core_arithmetic_eq_lem_258 (mvpolyPolyPrimeDef_12 n a s f) n d).natTrailingDegree = _
    rw [poly_eq_lem_262, poly_eq_lem_192 _ _ _ hs, witt_subspace_eq_lem_1950]
  · subst h1
    have h1 := witt_subspace_prop_lem_350 (a := a) hs hf
    rw [Nat.cast_one] at hf h1
    change (mvpolyPolyPrimeDef_12 1 a s f).totalDegree = _
    exact_mod_cast (tot_deg_eq_lem_4 h1).trans (tot_deg_eq_lem_4 hf).symm

end Arithmetic2.Deduction.BinaryValues
