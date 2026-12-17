module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
open MvPolynomial
open scoped Polynomial

namespace MvpolyPolyNs51

def auxDef_11607 (n : ℕ) : Fin 2 → ℕ := ![n, 1]

theorem finsupp_eq_lem_49 (n : ℕ) (m : Fin 2 →₀ ℕ) :
    wt (n : ℚ) m = ((Finsupp.weight (auxDef_11607 n) m : ℕ) : ℚ) := by
  simp [wt, Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, auxDef_11607]

def auxDef_3787 (n : ℕ) (a s : ℚ) : Fin 2 → aux_sym_3199 := ![C s * X 0 + C a * X 1 ^ n, X 1]

def auxDef_3437 (n : ℕ) (a s : ℚ) : aux_sym_3199 →ₐ[ℚ] aux_sym_3199 := aeval (auxDef_3787 n a s)

def algHomAevalDef_7 (n : ℕ) (a s : ℚ) : aux_sym_3199 →ₐ[ℚ] aux_sym_3199 :=
  aeval ![C s⁻¹ * X 0 - C (s⁻¹ * a) * X 1 ^ n, X 1]

def auxDef_8393 (n : ℕ) (a s : ℚ) (hs : s ≠ 0) : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199 :=
  AlgEquiv.ofAlgHom (auxDef_3437 n a s) (algHomAevalDef_7 n a s)
    (by
      have h : C s * C s⁻¹ = (1 : aux_sym_3199) := by rw [← C_mul, mul_inv_cancel₀ hs, C_1]
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · simp only [auxDef_3437, algHomAevalDef_7, auxDef_3787, AlgHom.comp_apply, aeval_X, map_sub, map_mul,
          Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, AlgHom.coe_id, id_eq, aeval_C,
          algebraMap_eq, map_pow]
        linear_combination X 0 * h
      · simp [auxDef_3437, algHomAevalDef_7, auxDef_3787])
    (by
      have h : C s * C s⁻¹ = (1 : aux_sym_3199) := by rw [← C_mul, mul_inv_cancel₀ hs, C_1]
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · simp only [auxDef_3437, algHomAevalDef_7, auxDef_3787, AlgHom.comp_apply, aeval_X, map_add, map_mul,
          Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, AlgHom.coe_id, id_eq, aeval_C,
          algebraMap_eq, map_pow]
        linear_combination (X 0 - C a * X 1 ^ n) * h
      · simp [auxDef_3437, algHomAevalDef_7, auxDef_3787])

theorem aux_lem_18499 (n : ℕ) (a s : ℚ) (i : Fin 2) :
    IsWeightedHomogeneous (auxDef_11607 n) (auxDef_3787 n a s i) (auxDef_11607 n i) := by
  fin_cases i
  · have h1 := ((isWeightedHomogeneous_X ℚ (auxDef_11607 n) 1).pow n).C_mul a
    have h0 := (isWeightedHomogeneous_X ℚ (auxDef_11607 n) 0).C_mul s
    simp only [auxDef_11607, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      mul_one] at h0 h1
    exact h0.add h1
  · exact isWeightedHomogeneous_X ℚ (auxDef_11607 n) 1

theorem aeval_lem_59 {w : Fin 2 → ℕ} (φ : Fin 2 → aux_sym_3199)
    (hφ : ∀ i, IsWeightedHomogeneous w (φ i) (w i)) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    IsWeightedHomogeneous w (aeval φ (monomial m c)) (Finsupp.weight w m) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    algebraMap_eq]
  have hw : Finsupp.weight w m = 0 + (m 0 • w 0 + m 1 • w 1) := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
  rw [hw]
  exact (isWeightedHomogeneous_C w c).mul (((hφ 0).pow _).mul ((hφ 1).pow _))

theorem aeval_lem_49 {w : Fin 2 → ℕ} (φ : Fin 2 → aux_sym_3199)
    (hφ : ∀ i, IsWeightedHomogeneous w (φ i) (w i)) (d : ℕ) (g : aux_sym_3199) :
    weightedHomogeneousComponent w d (aeval φ g) =
      aeval φ (weightedHomogeneousComponent w d g) := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [weightedHomogeneousComponent_of_mem (n := Finsupp.weight w m)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2
          (aeval_lem_59 φ hφ m c)),
      weightedHomogeneousComponent_of_mem (n := Finsupp.weight w m)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2
          (isWeightedHomogeneous_monomial w m c rfl))]
    split_ifs <;> simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

theorem poly_aeval_eq_lem_17 (g : aux_sym_3199) (n d : ℕ) :
    aux_decl_391 g n d = aeval ![(Polynomial.X : ℚ[X]), 1]
      (weightedHomogeneousComponent (auxDef_11607 n) d g) := by
  classical
  rw [weightedHomogeneousComponent_apply, map_sum, aux_decl_391]
  refine Finset.sum_congr ?_ fun m _ => ?_
  · ext m
    simp only [Finset.mem_filter, finsupp_eq_lem_49, Nat.cast_inj]
  · rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul_X_pow_eq_monomial]

theorem aux_eq_lem_10685 {g : aux_sym_3199} {n : ℕ} {μ : ℚ} (h : AuxNs103 g n μ) : ∃ d : ℕ, μ = d := by
  obtain ⟨m, -, hm⟩ := h.2
  exact ⟨_, hm.symm.trans (finsupp_eq_lem_49 n m)⟩

theorem finsupp_eq_lem_33 {w : Fin 2 → ℕ} {g : aux_sym_3199} {d : ℕ}
    (h : weightedHomogeneousComponent w d g ≠ 0) :
    ∃ m ∈ g.support, Finsupp.weight w m = d := by
  classical
  obtain ⟨m, hm⟩ := ne_zero_iff.1 h
  rw [coeff_weightedHomogeneousComponent] at hm
  split_ifs at hm with hw
  · exact ⟨m, mem_support_iff.2 hm, hw⟩
  · exact absurd rfl hm

theorem finsupp_ne_zero_lem {w : Fin 2 → ℕ} {g : aux_sym_3199} {m : Fin 2 →₀ ℕ} (hm : m ∈ g.support) :
    weightedHomogeneousComponent w (Finsupp.weight w m) g ≠ 0 := by
  classical
  intro h
  have := congrArg (fun p : aux_sym_3199 => p.coeff m) h
  simp only [coeff_weightedHomogeneousComponent, ite_true] at this
  exact mem_support_iff.1 hm (by simpa using this)

theorem finsupp_eq_lem_96 {n : ℕ} {a s : ℚ} {g : aux_sym_3199} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (auxDef_3437 n a s g).support) :
    ∃ m' ∈ g.support, Finsupp.weight (auxDef_11607 n) m' = Finsupp.weight (auxDef_11607 n) m := by
  classical
  apply finsupp_eq_lem_33
  intro h0
  have hc := congrArg (fun p : aux_sym_3199 => p.coeff m)
    (aeval_lem_49 (auxDef_3787 n a s) (aux_lem_18499 n a s)
      (Finsupp.weight (auxDef_11607 n) m) g)
  rw [coeff_weightedHomogeneousComponent, h0, map_zero] at hc
  exact mem_support_iff.1 hm (by simpa [auxDef_3437] using hc)

theorem aux_lem_12157 {g : aux_sym_3199} {n : ℕ} {μ a s : ℚ} (hs : s ≠ 0) (h : AuxNs103 g n μ) :
    AuxNs103 (auxDef_3437 n a s g) n μ := by
  classical
  refine ⟨fun m hm => ?_, ?_⟩
  · obtain ⟨m', hm', hw⟩ := finsupp_eq_lem_96 hm
    rw [finsupp_eq_lem_49, ← hw, ← finsupp_eq_lem_49]
    exact h.1 m' hm'
  · obtain ⟨m₀, hm₀, hμ⟩ := h.2
    set d := Finsupp.weight (auxDef_11607 n) m₀
    have aux_sym_8036 : auxDef_3437 n a s (weightedHomogeneousComponent (auxDef_11607 n) d g) ≠ 0 := by
      intro h0
      apply finsupp_ne_zero_lem (w := auxDef_11607 n) hm₀
      exact (auxDef_8393 n a s hs).injective (h0.trans (map_zero _).symm)
    rw [auxDef_3437, ← aeval_lem_49 _ (aux_lem_18499 n a s)] at aux_sym_8036
    obtain ⟨m, hm⟩ := ne_zero_iff.1 aux_sym_8036
    rw [coeff_weightedHomogeneousComponent] at hm
    split_ifs at hm with hw
    · refine ⟨m, mem_support_iff.2 hm, ?_⟩
      rw [finsupp_eq_lem_49, hw, ← hμ, finsupp_eq_lem_49]
    · exact absurd rfl hm

theorem poly_lem_135 (g : aux_sym_3199) (n d : ℕ) (a s : ℚ) :
    aux_decl_391 (auxDef_3437 n a s g) n d =
      (aux_decl_391 g n d).comp (Polynomial.C s * Polynomial.X + Polynomial.C a) := by
  rw [poly_aeval_eq_lem_17, poly_aeval_eq_lem_17, auxDef_3437,
    aeval_lem_49 _ (aux_lem_18499 n a s), Polynomial.comp_eq_aeval,
    ← AlgHom.comp_apply, comp_aeval, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  fin_cases i <;> simp [auxDef_3787]

theorem poly_lem_97 (p : ℚ[X]) (a s : ℚ) (hs : s ≠ 0) :
    (p.comp (Polynomial.C s * Polynomial.X + Polynomial.C a)).natTrailingDegree =
      p.rootMultiplicity a := by
  rw [← Polynomial.rootMultiplicity_eq_natTrailingDegree',
    Polynomial.rootMultiplicity_comp_C_mul_X_add_C _ _ _ _ (isUnit_iff_ne_zero.2 hs)]
  simp

theorem aux_eq_lem_9051 (g : aux_sym_3199) (lam μ a : ℚ) :
    aux_sym_199 g lam μ a = (aux_decl_391 g lam μ).rootMultiplicity a := by
  rw [aux_sym_199, Polynomial.eq_rootMultiplicity_map (algebraMap ℚ ℝ).injective a]
  simp

theorem poly_lem_170 (n : ℕ) (a s : ℚ) (g : aux_sym_3199) :
    finSuccEquiv ℚ 1 (auxDef_3437 n a s g) = (finSuccEquiv ℚ 1 g).comp
      (Polynomial.C (C s) * Polynomial.X + Polynomial.C (C a * X 0 ^ n)) := by
  have hX1 : finSuccEquiv ℚ 1 (X 1) = Polynomial.C (X 0) := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl, finSuccEquiv_X_succ]
  have hC : ∀ r : ℚ, finSuccEquiv ℚ 1 (C r) = Polynomial.C (C r) := fun r => by
    rw [← algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply, algebraMap_eq]
  induction g using MvPolynomial.induction_on with
  | C r => rw [auxDef_3437, aeval_C, algebraMap_eq, hC, Polynomial.C_comp]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.add_comp]
  | mul_X p i hp =>
    rw [map_mul (auxDef_3437 n a s), map_mul (finSuccEquiv ℚ 1), map_mul (finSuccEquiv ℚ 1) p, hp,
      Polynomial.mul_comp]
    refine congrArg (HMul.hMul _) ?_
    fin_cases i
    · simp [auxDef_3437, auxDef_3787, hX1, hC, finSuccEquiv_X_zero]
    · simp [auxDef_3437, auxDef_3787, hX1]

theorem aux_eq_lem_12373 (n : ℕ) (a s : ℚ) (hs : s ≠ 0) (g : aux_sym_3199) :
    (auxDef_3437 n a s g).degreeOf 0 = g.degreeOf 0 := by
  rw [← natDegree_finSuccEquiv, ← natDegree_finSuccEquiv, poly_lem_170,
    Polynomial.natDegree_comp, Polynomial.natDegree_linear (by simpa using hs), mul_one]

theorem mvpoly_eq_lem_71 {g : aux_sym_3199} {μ : ℚ} (h : AuxNs103 g 1 μ) : (g.totalDegree : ℚ) = μ := by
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

end MvpolyPolyNs51

open MvpolyPolyNs51 in
theorem aux_sym_9961 : mvpolyAlgHomDef_18 := by
  intro f n μ a s hf hn hs
  obtain ⟨d, rfl⟩ := aux_eq_lem_10685 hf
  refine ⟨auxDef_8393 n a s hs, fun z => ?_, aux_lem_12157 hs hf, ?_, aux_eq_lem_12373 n a s hs f,
    fun h1 => ?_⟩
  · simp [aux_sym_3472, ev, auxDef_8393, auxDef_3437, auxDef_3787]
  · change (aux_decl_391 (auxDef_3437 n a s f) n d).natTrailingDegree = _
    rw [poly_lem_135, poly_lem_97 _ _ _ hs, aux_eq_lem_9051]
  · subst h1
    have h1 := aux_lem_12157 (a := a) hs hf
    rw [Nat.cast_one] at hf h1
    change (auxDef_3437 1 a s f).totalDegree = _
    exact_mod_cast (mvpoly_eq_lem_71 h1).trans (mvpoly_eq_lem_71 hf).symm

end aux_sym_5167.AuxNs288.AuxNs4518
